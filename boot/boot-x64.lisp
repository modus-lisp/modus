;;;; boot-x64.lisp - x86-64 Boot Sequence for Modus
;;;;
;;;; Refactored from the original monolithic boot code.
;;;; This file contains the x86-64-specific boot sequence that runs
;;;; before the platform-independent kernel-main.
;;;;
;;;; Boot protocol for x86-64 (BIOS/Multiboot):
;;;;   1. Multiboot header at 0x100000
;;;;   2. 32-bit protected mode entry (from GRUB/bootloader)
;;;;   3. Set up page tables (identity map + higher half)
;;;;   4. Enable long mode (64-bit)
;;;;   5. Jump to 64-bit entry point
;;;;   6. Set up GDT, IDT, TSS
;;;;   7. Initialize serial console
;;;;   8. Set up GC metadata, NFN table, symbol table
;;;;   9. Initialize allocation registers (R12=alloc, R14=limit, R15=NIL)
;;;;  10. Call kernel-main

(in-package :modus.mvm)

;;; ============================================================
;;; x86-64 Boot Constants
;;; ============================================================

(defconstant +x64-kernel-load-addr+ #x100000)     ; 1MB - multiboot load address
;; Page tables and the IDT page MUST live OUTSIDE the kernel image range,
;; otherwise paging setup / IDT writes overlay native code or constant
;; pool bytes that the linker happened to place there.  Symptom: a call
;; to such a clobbered function lands on PDPT/IDT byte garbage (e.g.
;; `push rax` byte 0x50 at 0x501002, RSP=0 the moment the fault frame
;; couldn't be pushed, triple-fault).
;;
;; Conventional memory between 0x1000 and 0x80000 (just above the legacy
;; IVT/BDA, below the EBDA) is free RAM on every BIOS/UEFI x86-64 host
;; and is well BELOW the kernel load address — the image can grow to
;; fill all 4GB of identity-mapped RAM without ever colliding.  We
;; bundle: PML4 / PDPT / PD0..3 / IDT / handlers in 0x10000..0x1A000.
(defconstant +x64-page-tables-addr+ #x10000)      ; 64KB - PML4 + PDPT + 4xPD (24KB)
(defconstant +x64-idt-addr+         #x18000)      ; 96KB - IDT + #PF/#GP/PIT ISRs
(defun x64-pde-addr (va)
  "The 2 MB page directory entry that maps VA: four contiguous PDs at +X64-PAGE-TABLES-ADDR+ +
   0x2000.  A function, so a file loaded before this one (snp-x64.lisp) can use the layout:
   the self-hosting compiler folds a constant only once it has seen the DEFCONSTANT, and reads
   one it has not as a global -- NIL in modus-sh."
  (+ +x64-page-tables-addr+ #x2000 (* 8 (ash va -21))))
(defconstant +x64-stack-top+        #x800000)     ; 8MB - initial stack top (must stay above page tables, below image growth)

;; Stack-top override for LARGE images.  The default 0x800000 sits INSIDE any
;; image bigger than 7MB (kernel loads at 0x100000 and the ANSI runner is
;; >100MB) — the stack then silently DESTROYS the native code mapped in the
;; band below 0x800000.  Diagnosed 2026-07-09 on the bare-metal x64 ANSI
;; runner: STRING-LESSP's code spanned 0x7f8df0..0x801520, deep-stack tests
;; shredded it, and every later call into the clobbered band executed
;; garbage (the nunion TYPE-ERROR cascade -> triple fault at T:11090; the
;; old tree-walker fork's permanent T:10633 wedge was the same class).
;; Big-image builds (build-x64.lisp) set this to an address ABOVE the heap
;; and MCGC metadata (e.g. #x20000000 = top of QEMU -m 512 RAM).  NIL keeps
;; the historical layout — all small-image bare-metal x64 builds emit
;; byte-identical boot code.
(defvar *x64-stack-top-override* nil)

;; Heap-end override for LARGE workloads.  The bare-metal x64 heap is two Cheney
;; semispaces carved from [0x10001000, heap-end - 16 MB guard); the default
;; heap end 0x1E000000 gives ~104 MB per semispace, and a Cheney collector
;; cannot copy an object larger than a semispace -- the in-image fixpoint
;; translator allocates a 128 MB AArch64 code array (make-a64-buffer: 16M
;; entries x 8 bytes) and an 81 MB label array, so its first collection
;; overflowed to-space and the immediate second one copied back over live
;; data (#252: Gen0 died at marker b0 with the function table reading as
;; empty).  A build that needs more sets this (and its QEMU -m, and the
;; stack top) -- everything below derives from it, so NIL is byte-identical
;; to the historic literals.
(defvar *x64-heap-end-override* nil)
;; THE HEAP SIZED TO THE MACHINE (MODUS_X64_DYN_HEAP: UEFI big-heap images).  The fixed layout
;; gives every machine the same two ~216 MB semispaces, whatever RAM it has.  With this set the
;; UEFI stub, once ExitBootServices has handed it the machine, reads the memory map and takes
;; the RAM that runs on unbroken from *X64-DYN-HEAP-BASE* (conventional, loader-code and
;; boot-services pages, all free by then; the JIT arena's pages and a core's buffer are loader
;; DATA, so the run stops at them) up to *X64-DYN-HEAP-CAP*: semispaces, guard and collector
;; metadata all go there (boot-uefi-x64 EMIT-UEFI-DYN-HEAP-LAYOUT).  It leaves the geometry in
;; a block at *X64-DYN-LAYOUT-AT*, which the kernel entry loads instead of baking; everything
;; after the entry reads the geometry from the GC words already.  A run that would hold less
;; than *X64-DYN-MIN-SEMISPACE* a semispace gets the fixed layout (word +#x60 of the block: 1 sized, 2 fixed;
;; +#x58 is where the run ended).  The base is fixed, so a core saved under QEMU restores on a
;; machine with any other amount of RAM: save-image wants the same from_start, and only that
;; the saved heap fit.
(defvar *x64-dyn-heap* nil)
(defvar *x64-dyn-heap-base* #x50000000)
;; The least semispace the sized layout takes, rather than the fixed one: 128 MB.  Not "bigger than
;; the fixed layout's" (215 MB): a desk's core is saved under the sized layout, so the fixed one
;; never restores it -- on a machine with 2 GB the fixed layout was a plain REPL where a 190 MB
;; sized heap holds the desk.  The restore still checks that the saved heap fits.
(defvar *x64-dyn-min-semispace* #x8000000)
;; below NIL's #xDEAD0001 and the PCI hole; the T420's blit passes 32-bit addresses
(defvar *x64-dyn-heap-cap* #xDE000000)
(defvar *x64-dyn-layout-at* #x6F000)
(defun x64-effective-stack-top ()
  (or *x64-stack-top-override* +x64-stack-top+))

;; NX (no-execute) for data pages — gated, default OFF (byte-identical boot
;; for existing builds).  When enabled, the boot32 PD fill sets bit 63 on
;; every 2MB identity-map entry with phys >= 0x10000000 (heap, MCGC
;; metadata, relocated stack) and EFER gets NXE (bit 11).  Purpose: on
;; Linux, funcalling a non-function jumps into PROT_RW heap and the SIGSEGV
;; handler recovers; on bare metal the identity map was RWX, so the same
;; jump EXECUTED heap garbage and triple-faulted (ANSI funcall.error tests:
;; deterministic run-ender at T:12234, (funcall 'progn 1)).  With NX, the
;; jump becomes an instruction-fetch #PF -> IDT-14 handler -> handler-case
;; longjmp — same recoverability as Linux.  Code (image at 0x100000, can
;; grow to 0x0FE00000) stays executable.
(defvar *x64-nx-data-enable* nil)
;; (LO . HI): physical addresses, 2 MB aligned, left executable although they lie above
;; 0x10000000 -- the runtime JIT's code arena.  Without it every page the JIT builds in a
;; multiboot image faults on its first instruction, and the handler reports whatever
;; condition was signalled last.  NIL emits nothing.
(defvar *x64-nx-exec-range* nil)
(defconstant +x64-kernel64-addr+    #x100100)     ; 64-bit entry point

;; Memory regions
(defconstant +x64-wired-base+    #x02000000)      ; 32MB - wired memory
(defconstant +x64-pinned-base+   #x03000000)      ; 48MB - pinned memory
(defconstant +x64-fn-base+       #x03800000)      ; 56MB - function space
(defconstant +x64-cons-base+     #x04000000)      ; 64MB - cons space
(defconstant +x64-general-base+  #x05000000)      ; 80MB - general heap

;; Mostly-Copying GC (MCGC) metadata for bare-metal x64.  The Cheney
;; semispaces live in [0x10001000, 0x1DFFF000); the MCGC metadata region
;; is placed ABOVE the heap at 0x1E000000.  Through stages 1-2 the old
;; collector still runs and these config words are unused/write-only;
;; they keep the bare-metal image building and ready for stage 3.
;; Config-word BSS slots match boot-linux-x64 (+mcgc-cfg-*+ there).
(defconstant +x64-mcgc-data-base+  #x10001000)    ; first allocatable data byte
(defconstant +x64-mcgc-data-end+   #x1DFFF000)    ; one past data region
(defconstant +x64-mcgc-meta-base+  #x1E000000)    ; metadata region base
(defconstant +x64-mcgc-page-size+  #x1000)
(defconstant +x64-mcgc-page-count+
  (truncate (- +x64-mcgc-data-end+ +x64-mcgc-data-base+) +x64-mcgc-page-size+))
(defconstant +x64-mcgc-descriptor-base+ +x64-mcgc-meta-base+)
(defconstant +x64-mcgc-bitmap-base+
  (logand (+ +x64-mcgc-descriptor-base+ +x64-mcgc-page-count+ 63) (lognot 63)))
(defconstant +x64-mcgc-freelist-base+
  (logand (+ +x64-mcgc-bitmap-base+
             (truncate (- +x64-mcgc-data-end+ +x64-mcgc-data-base+) (* 16 8)) 63)
          (lognot 63)))

;; The geometry FUNCTIONS live BELOW the constants they use.  The MVM compiler
;; folds a defconstant only if it appeared EARLIER in the source stream; placed
;; above them, +x64-mcgc-data-base+ / +x64-mcgc-page-size+ read as NIL in the
;; self-hosted image and modus-sh emitted page_count = 0 (the UEFI DDC caught
;; it: SBCL 0xDFFE vs modus-sh 0, then every address after it).  Divisions are
;; ASH by a constant, never TRUNCATE, for the same host-vs-image reason.
(defun x64-heap-end () (or *x64-heap-end-override* #x1E000000))
(defun x64-heap-geometry ()
  "(values from-start to-start space-size): semispaces below a 16 MB guard
   that ends at (x64-heap-end).  Default: 0x10001000 / 0x16800000 / 0x067FF000."
  (let* ((from #x10001000)
         (guard-lo (- (x64-heap-end) #x1000000))
         (size (logand (ash (- guard-lo from) -1) (lognot #xFFF))))
    (values from (+ from size) size)))
(defun x64-mcgc-data-end () (- (x64-heap-end) #x1000))
(defun x64-mcgc-meta-base () (x64-heap-end))
(defun x64-mcgc-page-count ()
  (ash (- (x64-mcgc-data-end) +x64-mcgc-data-base+) -12))   ; / +x64-mcgc-page-size+ (4096)
(defun x64-mcgc-descriptor-base () (x64-mcgc-meta-base))
(defun x64-mcgc-bitmap-base ()
  (logand (+ (x64-mcgc-descriptor-base) (x64-mcgc-page-count) 63) (lognot 63)))
(defun x64-mcgc-freelist-base ()
  (logand (+ (x64-mcgc-bitmap-base)
             (ash (- (x64-mcgc-data-end) +x64-mcgc-data-base+) -7) 63)   ; / (* 16 8)
          (lognot 63)))
(defun x64-kind-delta ()
  (let ((s (find-symbol "*MCGC-KINDBITMAP-DELTA*" "MODUS.MVM.X64")))
    (if (and s (boundp s)) (symbol-value s) #xFE4000)))
(defun x64-mcgc-meta-end ()
  "One past the fixed layout's collector metadata (the cons-kind bitmap's end), page-rounded."
  (logand (+ (x64-mcgc-bitmap-base) (x64-kind-delta)
             (ash (- (x64-mcgc-data-end) +x64-mcgc-data-base+) -7) #xFFF)
          (lognot #xFFF)))
(defun x64-static-layout ()
  "The fixed layout as *X64-DYN-LAYOUT-AT*'s words +0..+#x50: from, to, size, limit, metadata
   base, page count, bitmap, freelist, kind delta, data end, metadata end -- what the kernel
   entry bakes when the layout is not sized (see *X64-DYN-HEAP*)."
  (multiple-value-bind (from to size) (x64-heap-geometry)
    (list from to size (- to (min #x1000000 (ash size -4)))
          (x64-mcgc-meta-base) (x64-mcgc-page-count) (x64-mcgc-bitmap-base)
          (x64-mcgc-freelist-base) (x64-kind-delta) (x64-mcgc-data-end) (x64-mcgc-meta-end))))

;; Per-CPU structures
(defconstant +x64-percpu-base+   #x360000)        ; Per-CPU data area
(defconstant +x64-percpu-stride+ #x40)            ; 64 bytes per CPU

;; AP trampoline
(defconstant +x64-ap-trampoline+ #x8000)          ; Real-mode AP startup code

;;; ============================================================
;;; x86-64 Boot Code Generation
;;; ============================================================

(defun emit-x64-multiboot-header (buf)
  "Emit Multiboot1 header with aout-kludge for QEMU -kernel loading.
   32 bytes: magic(4) flags(4) checksum(4) header_addr(4) load_addr(4)
   load_end_addr(4) bss_end_addr(4) entry_addr(4).
   Entry point (boot32 code) starts immediately after at load_addr + 32."
  (let* ((magic #x1BADB002)
         (flags (logior #x00000003   ; page-align + memory info
                        #x00010000)) ; aout-kludge (address fields)
         (load-addr +x64-kernel-load-addr+)
         (entry-addr (+ load-addr 32)))  ; boot32 starts right after header
    (mvm-emit-u32 buf magic)
    (mvm-emit-u32 buf flags)
    ;; Checksum: -(magic + flags) mod 2^32
    ;; Emit as bytes to avoid i386 30-bit fixnum overflow.
    ;; For magic=#x1BADB002, flags=#x10003: checksum = #xE4514FFB
    (let ((neg-sum (- (+ magic flags))))
      (mvm-emit-byte buf (logand neg-sum 255))
      (mvm-emit-byte buf (logand (ash neg-sum -8) 255))
      (mvm-emit-byte buf (logand (ash neg-sum -16) 255))
      (mvm-emit-byte buf (logand (ash neg-sum -24) 255)))
    ;; Address fields
    (mvm-emit-u32 buf load-addr)     ; header_addr
    (mvm-emit-u32 buf load-addr)     ; load_addr
    (mvm-emit-u32 buf 0)            ; load_end_addr (0 = whole file)
    (mvm-emit-u32 buf 0)            ; bss_end_addr
    (mvm-emit-u32 buf entry-addr))) ; entry_addr → boot32 code

(defun emit-x64-boot32 (buf)
  "Emit 32-bit protected mode boot stub.
   Multiboot enters here in 32-bit protected mode with flat segments.
   Sets up page tables at 0x110000, enables PAE + long mode + paging,
   then far-jumps to 64-bit code segment.
   The 64-bit entry follows immediately after this code."
  (let ((base-addr +x64-kernel-load-addr+)
        (pml4-addr +x64-page-tables-addr+)
        (boot32-start (mvm-buffer-position buf)))
    ;; cli
    (mvm-emit-byte buf #xFA)

    ;; Save multiboot info: mov [0x500], ebx
    (mvm-emit-byte buf #x89)
    (mvm-emit-byte buf #x1D)
    (mvm-emit-u32 buf #x500)

    ;; Set up stack: mov esp, stack-top (see *x64-stack-top-override*)
    (mvm-emit-byte buf #xBC)
    (mvm-emit-u32 buf (x64-effective-stack-top))

    ;; Clear page table area (28KB at pml4-addr: PML4+PDPT+4xPD)
    ;; mov edi, pml4-addr
    (mvm-emit-byte buf #xBF)
    (mvm-emit-u32 buf pml4-addr)
    ;; mov ecx, 7168  (28KB / 4 bytes)
    (mvm-emit-byte buf #xB9)
    (mvm-emit-u32 buf 7168)
    ;; xor eax, eax
    (mvm-emit-byte buf #x31)
    (mvm-emit-byte buf #xC0)
    ;; rep stosd
    (mvm-emit-byte buf #xF3)
    (mvm-emit-byte buf #xAB)

    ;; PML4[0] -> PDPT  (pml4_addr+0x1000 | 3)
    (mvm-emit-byte buf #xC7)  ; mov [addr], imm32
    (mvm-emit-byte buf #x05)
    (mvm-emit-u32 buf pml4-addr)
    (mvm-emit-u32 buf (logior (+ pml4-addr #x1000) 3))

    ;; PDPT[0] -> PD0  (pml4_addr+0x2000 | 3)
    (mvm-emit-byte buf #xC7)
    (mvm-emit-byte buf #x05)
    (mvm-emit-u32 buf (+ pml4-addr #x1000))
    (mvm-emit-u32 buf (logior (+ pml4-addr #x2000) 3))

    ;; PDPT[1] -> PD1  (pml4_addr+0x3000 | 3)
    (mvm-emit-byte buf #xC7)
    (mvm-emit-byte buf #x05)
    (mvm-emit-u32 buf (+ pml4-addr #x1008))
    (mvm-emit-u32 buf (logior (+ pml4-addr #x3000) 3))

    ;; PDPT[2] -> PD2  (pml4_addr+0x4000 | 3)
    (mvm-emit-byte buf #xC7)
    (mvm-emit-byte buf #x05)
    (mvm-emit-u32 buf (+ pml4-addr #x1010))
    (mvm-emit-u32 buf (logior (+ pml4-addr #x4000) 3))

    ;; PDPT[3] -> PD3  (pml4_addr+0x5000 | 3)
    (mvm-emit-byte buf #xC7)
    (mvm-emit-byte buf #x05)
    (mvm-emit-u32 buf (+ pml4-addr #x1018))
    (mvm-emit-u32 buf (logior (+ pml4-addr #x5000) 3))

    ;; Fill 4 PDs with 2048 x 2MB pages (identity map first 4GB)
    ;; mov edi, pd0_addr
    (mvm-emit-byte buf #xBF)
    (mvm-emit-u32 buf (+ pml4-addr #x2000))
    ;; mov eax, 0x83  (present + writable + 2MB page)
    (mvm-emit-byte buf #xB8)
    (mvm-emit-u32 buf #x83)
    ;; mov ecx, 2048
    (mvm-emit-byte buf #xB9)
    (mvm-emit-u32 buf 2048)
    (if *x64-nx-data-enable*
        ;; NX variant: high dword = 0x80000000 (bit 63 = NX) for entries with
        ;; phys >= 0x10000000, else 0.  eax holds phys|0x83 for the CURRENT
        ;; entry until the add, so compare before advancing.
        ;; loop: stosd; cmp eax,0x10000000; jb lo; mov [edi],0x80000000;
        ;;       jmp next; lo: mov [edi],0; next: add eax,0x200000;
        ;;       add edi,4; loop
        (let ((loop-start (mvm-buffer-position buf)))
          (mvm-emit-byte buf #xAB)        ; stosd (low dword, edi+=4)
          (mvm-emit-byte buf #x3D)        ; cmp eax, 0x10000000
          (mvm-emit-u32 buf #x10000000)
          (mvm-emit-byte buf #x72)        ; jb +8 (to the zero store)
          (mvm-emit-byte buf #x08)
          (mvm-emit-byte buf #xC7)        ; mov dword [edi], 0x80000000
          (mvm-emit-byte buf #x07)
          (mvm-emit-byte buf #x00) (mvm-emit-byte buf #x00)
          (mvm-emit-byte buf #x00) (mvm-emit-byte buf #x80)
          (mvm-emit-byte buf #xEB)        ; jmp +6 (past the zero store)
          (mvm-emit-byte buf #x06)
          (mvm-emit-byte buf #xC7)        ; mov dword [edi], 0
          (mvm-emit-byte buf #x07)
          (mvm-emit-u32 buf 0)
          (mvm-emit-byte buf #x05)        ; add eax, 0x200000
          (mvm-emit-u32 buf #x200000)
          (mvm-emit-byte buf #x83)        ; add edi, 4
          (mvm-emit-byte buf #xC7)
          (mvm-emit-byte buf #x04)
          (mvm-emit-byte buf #xE2)        ; loop
          (mvm-emit-byte buf (logand #xFF (- loop-start (mvm-buffer-position buf) 1))))
        ;; Historical variant (byte-identical for existing builds):
        ;; loop: stosd; add eax,0x200000; mov [edi],0; add edi,4; loop
        (let ((loop-start (mvm-buffer-position buf)))
          (mvm-emit-byte buf #xAB)        ; stosd (store eax to [edi], edi+=4)
          (mvm-emit-byte buf #x05)        ; add eax, 0x200000
          (mvm-emit-u32 buf #x200000)
          (mvm-emit-byte buf #xC7)        ; mov dword [edi], 0  (high 32 bits)
          (mvm-emit-byte buf #x07)
          (mvm-emit-u32 buf 0)
          (mvm-emit-byte buf #x83)        ; add edi, 4
          (mvm-emit-byte buf #xC7)
          (mvm-emit-byte buf #x04)
          (mvm-emit-byte buf #xE2)        ; loop
          (mvm-emit-byte buf (logand #xFF (- loop-start (mvm-buffer-position buf) 1)))))
    (when (and *x64-nx-data-enable* *x64-nx-exec-range*)
      (let ((lo (car *x64-nx-exec-range*)) (hi (cdr *x64-nx-exec-range*)))
        (unless (and (zerop (logand (logior lo hi) #x1FFFFF)) (< lo hi) (<= hi #x100000000))
          (error "*X64-NX-EXEC-RANGE* is not a run of 2 MB pages below 4 GB: ~X" *x64-nx-exec-range*))
        ;; mov edi, the first entry's high dword; mov ecx, pages
        (mvm-emit-byte buf #xBF)
        (mvm-emit-u32 buf (+ pml4-addr #x2004 (* 8 (ash lo -21))))
        (mvm-emit-byte buf #xB9)
        (mvm-emit-u32 buf (ash (- hi lo) -21))
        ;; loop: mov dword [edi], 0; add edi, 8; loop
        (let ((loop-start (mvm-buffer-position buf)))
          (mvm-emit-byte buf #xC7)
          (mvm-emit-byte buf #x07)
          (mvm-emit-u32 buf 0)
          (mvm-emit-byte buf #x83)
          (mvm-emit-byte buf #xC7)
          (mvm-emit-byte buf #x08)
          (mvm-emit-byte buf #xE2)
          (mvm-emit-byte buf (logand #xFF (- loop-start (mvm-buffer-position buf) 1))))))

    ;; Load CR3 with PML4
    (mvm-emit-byte buf #xB8)          ; mov eax, pml4
    (mvm-emit-u32 buf pml4-addr)
    (mvm-emit-byte buf #x0F)          ; mov cr3, eax
    (mvm-emit-byte buf #x22)
    (mvm-emit-byte buf #xD8)

    ;; Enable PAE (CR4.PAE = bit 5) + OSFXSR (bit 9) + OSXMMEXCPT (bit 10).
    ;; OSFXSR was MISSING until 2026-07-09: without it every SSE instruction
    ;; (#UD) — and the x64 translator emits SSE (cvtsi2sd etc.) for ALL
    ;; float opcodes — so every float operation on bare-metal x64 faulted
    ;; and was "recovered" as an error by the #GP handler.  Linux sets
    ;; OSFXSR for userland, which is why the same image logic worked there.
    (mvm-emit-byte buf #x0F)          ; mov eax, cr4
    (mvm-emit-byte buf #x20)
    (mvm-emit-byte buf #xE0)
    (mvm-emit-byte buf #x0D)          ; or eax, imm32
    (mvm-emit-u32 buf #x620)          ; PAE | OSFXSR | OSXMMEXCPT
    (mvm-emit-byte buf #x0F)          ; mov cr4, eax
    (mvm-emit-byte buf #x22)
    (mvm-emit-byte buf #xE0)

    ;; Enable long mode (IA32_EFER.LME = bit 8; + NXE bit 11 when the
    ;; NX-for-data gate is on)
    (mvm-emit-byte buf #xB9)          ; mov ecx, 0xC0000080 (IA32_EFER)
    ;; Emit as bytes (0xC0000080 overflows i386 30-bit fixnum)
    (mvm-emit-byte buf #x80) (mvm-emit-byte buf #x00)
    (mvm-emit-byte buf #x00) (mvm-emit-byte buf #xC0)
    (mvm-emit-byte buf #x0F)          ; rdmsr
    (mvm-emit-byte buf #x32)
    (mvm-emit-byte buf #x0D)          ; or eax, 0x100 (| 0x800 NXE if gated)
    (mvm-emit-u32 buf (if *x64-nx-data-enable* #x900 #x100))
    (mvm-emit-byte buf #x0F)          ; wrmsr
    (mvm-emit-byte buf #x30)

    ;; Enable paging (CR0.PG = bit 31)
    (mvm-emit-byte buf #x0F)          ; mov eax, cr0
    (mvm-emit-byte buf #x20)
    (mvm-emit-byte buf #xC0)
    (mvm-emit-byte buf #x0D)          ; or eax, 0x80000000
    ;; Emit as bytes (0x80000000 overflows i386 30-bit fixnum)
    (mvm-emit-byte buf #x00) (mvm-emit-byte buf #x00)
    (mvm-emit-byte buf #x00) (mvm-emit-byte buf #x80)
    (mvm-emit-byte buf #x0F)          ; mov cr0, eax
    (mvm-emit-byte buf #x22)
    (mvm-emit-byte buf #xC0)

    ;; We need a GDT with a 64-bit code segment for the far jump.
    ;; Emit GDT inline, then lgdt, then far jump.
    ;; GDT is right here in the code stream — we jump over it.
    ;; jmp short past_gdt (2-byte instruction, patched below)
    (let ((jmp-pos (mvm-buffer-position buf)))
      (mvm-emit-byte buf #xEB)        ; jmp rel8
      (mvm-emit-byte buf 0)           ; placeholder

      ;; GDT data (3 descriptors = 24 bytes)
      (let ((gdt-pos (mvm-buffer-position buf)))
        ;; Null descriptor
        (mvm-emit-u32 buf 0) (mvm-emit-u32 buf 0)
        ;; 32-bit code (selector 0x08) — not needed after jump but harmless
        (mvm-emit-u32 buf #x0000FFFF) (mvm-emit-u32 buf #x00CF9A00)
        ;; 64-bit code (selector 0x10)
        (mvm-emit-u32 buf #x0000FFFF) (mvm-emit-u32 buf #x00AF9A00)

        ;; GDTR (6 bytes: limit u16 + base u32)
        (let ((gdtr-pos (mvm-buffer-position buf))
              (gdt-addr (+ base-addr gdt-pos)))
          (mvm-emit-u16 buf 23)       ; limit = 3*8 - 1
          (mvm-emit-u32 buf gdt-addr)

          ;; Patch jmp rel8 to skip past GDT+GDTR (land here)
          (let ((after-gdt (mvm-buffer-position buf))
                (bytes (mvm-buffer-bytes buf)))
            (setf (aref bytes (1+ jmp-pos))
                  (logand #xFF (- after-gdt jmp-pos 2)))

            ;; lgdt [gdtr_addr]
            (mvm-emit-byte buf #x0F)
            (mvm-emit-byte buf #x01)
            (mvm-emit-byte buf #x15)  ; lgdt [disp32]
            (mvm-emit-u32 buf (+ base-addr gdtr-pos))

            ;; Far jump to 64-bit code: jmp far 0x10:entry64_addr
            ;; entry64 is the next thing emitted (by emit-x64-kernel64-entry)
            ;; We don't know the exact offset yet, so emit placeholder and patch
            (let ((jmp64-pos (mvm-buffer-position buf)))
              (mvm-emit-byte buf #xEA)  ; jmp far ptr16:32
              (mvm-emit-u32 buf 0)      ; placeholder entry64 addr
              (mvm-emit-u16 buf #x0010) ; 64-bit code selector

              ;; hlt (shouldn't reach)
              (mvm-emit-byte buf #xF4)

              ;; Record the patch location for emit-x64-kernel64-entry to fill
              ;; Store it as a property on the buffer's labels hash
              (setf (gethash :jmp64-patch (mvm-buffer-labels buf))
                    (1+ jmp64-pos)))))))))

;;; MODUS_SNP_SPIN_AT points INSIDE the kernel entry (the UEFI stub's own points stop at
;;; pre-kernel, and the first Lisp form is far below this): k-entry, k-segments,
;;; k-regs, k-gcmeta, k-idt.  Same knob, nothing emitted when unset (nor in the
;;; in-image compiler, which has no SBCL).
(defun emit-x64-kernel-spin (buf name)
  (let ((at #+sbcl (let ((v (sb-ext:posix-getenv "MODUS_SNP_SPIN_AT")))
                     (and v (plusp (length v)) (string-downcase v)))
            #-sbcl nil))
    (when (and at (string= at name))
      (format t "~&;; x64 kernel entry: SPIN POINT at ~A~%" name)
      (mvm-emit-byte buf #xEB) (mvm-emit-byte buf #xFE))))

;; mov REG, [ADDR] (absolute disp32; REX and ModRM pick the register: #x48 #x04 rax, #x4C #x24
;; r12, #x4C #x34 r14) and [ADDR] -> [TO] through RAX: the sized layout's loads (*X64-DYN-HEAP*).
(defun x64-emit-load-abs (buf rex modrm addr)
  (mvm-emit-byte buf rex) (mvm-emit-byte buf #x8B) (mvm-emit-byte buf modrm) (mvm-emit-byte buf #x25)
  (mvm-emit-u32 buf addr))
(defun x64-emit-copy-abs (buf from to)
  (x64-emit-load-abs buf #x48 #x04 from)
  (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x04) (mvm-emit-byte buf #x25)
  (mvm-emit-u32 buf to))

(defun emit-x64-kernel64-entry (buf)
  "Emit 64-bit kernel entry point.
   Called after long mode is established by boot32."
  (let ((base-addr +x64-kernel-load-addr+)
        (entry64-pos (mvm-buffer-position buf)))
    ;; Patch boot32's far-jump target to point here
    (let ((patch-offset (gethash :jmp64-patch (mvm-buffer-labels buf))))
      (when patch-offset
        (let ((entry64-addr (+ base-addr entry64-pos))
              (bytes (mvm-buffer-bytes buf)))
          (setf (aref bytes (+ patch-offset 0)) (ldb (byte 8  0) entry64-addr))
          (setf (aref bytes (+ patch-offset 1)) (ldb (byte 8  8) entry64-addr))
          (setf (aref bytes (+ patch-offset 2)) (ldb (byte 8 16) entry64-addr))
          (setf (aref bytes (+ patch-offset 3)) (ldb (byte 8 24) entry64-addr)))))

    (emit-x64-kernel-spin buf "k-entry")
    ;; Reload data segments with 64-bit selector (GDT entry 2 = 0x10 is code;
    ;; we don't have a separate 64-bit data selector, use null/0 which is fine
    ;; in long mode where segment bases are ignored except FS/GS)
    ;; mov ax, 0
    (mvm-emit-byte buf #x66)
    (mvm-emit-byte buf #xB8)
    (mvm-emit-u16 buf #x0000)
    ;; mov ds, ax
    (mvm-emit-byte buf #x8E) (mvm-emit-byte buf #xD8)
    ;; mov es, ax
    (mvm-emit-byte buf #x8E) (mvm-emit-byte buf #xC0)
    ;; mov ss, ax
    (mvm-emit-byte buf #x8E) (mvm-emit-byte buf #xD0)

    ;; Set up 64-bit stack: mov rsp, stack-top (see *x64-stack-top-override*)
    (mvm-emit-byte buf #x48)          ; REX.W
    (mvm-emit-byte buf #xBC)          ; mov rsp, imm64
    (mvm-emit-u32 buf (x64-effective-stack-top))
    (mvm-emit-u32 buf 0)              ; high 32 bits
    ;; (not an SNP guest: its measured entry stays as it was, and it has no such devices)
    (unless (and (boundp '*x64-snp-mode*) (symbol-value '*x64-snp-mode*))
      (emit-x64-early buf))

    ;; ZERO THE WHOLE RUNTIME-METADATA PAGE [0x10000000, 0x10001000) first.
    ;; Hosted, it is ELF BSS and the kernel zero-fills it, and the runtime
    ;; relies on that ("zero means region 0", the threads gate at 0x10000DB8,
    ;; the per-CPU mode word, the atomics lock, the TLS self slot, ...).  The
    ;; stores further down zero an enumerated LIST of its words, which is the
    ;; trap the RPi image fell into: QEMU hands out zero RAM, nothing else does.
    ;; Under SEV-SNP it is never zero -- a page the guest has not written
    ;; through its encrypted mapping decrypts to garbage.  Reproduced under QEMU
    ;; with a random-poisoned memory backend: the CL image stopped right after
    ;; its banner, and zeroing this page fixed it (on the VPS the image had gone
    ;; idle early in kernel-main).  Must precede every store into the page below.
    ;; mov rdi, 0x10000000 ; mov ecx, 512 ; xor eax, eax ; cld ; rep stosq
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF) (mvm-emit-u32 buf #x10000000) (mvm-emit-u32 buf 0)
    (mvm-emit-byte buf #xB9) (mvm-emit-u32 buf 512)
    (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xC0)
    (mvm-emit-byte buf #xFC)
    (mvm-emit-byte buf #xF3) (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xAB)
    ;; ... and net/bare-sync.lisp's mutex arena [0x50000, 0x58000) (the CL image's
    ;; %BARE-SYNC-ARENA, build-cl-repl-common): its cells are not in a saved core,
    ;; so every boot, a restored one's included, starts them unlocked.
    ;; mov rdi, 0x50000 ; mov ecx, 4096 ; rep stosq  (EAX still 0, DF clear)
    (unless (and (boundp '*x64-snp-mode*) *x64-snp-mode*)
      (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF) (mvm-emit-u32 buf #x50000) (mvm-emit-u32 buf 0)
      (mvm-emit-byte buf #xB9) (mvm-emit-u32 buf 4096)
      (mvm-emit-byte buf #xF3) (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xAB))

    ;; (an SNP guest's port I/O goes through the GHCB, and QEMU's UART needs no setup)
    (unless (and (boundp '*x64-snp-mode*) (symbol-value '*x64-snp-mode*))
      ;; Initialize serial console (COM1 = 0x3F8)
      ;; Disable interrupts
      (mvm-emit-byte buf #x66) (mvm-emit-byte buf #xBA) (mvm-emit-u16 buf #x03F9)
      (mvm-emit-byte buf #xB0) (mvm-emit-byte buf #x00)
      (mvm-emit-byte buf #xEE)
      ;; DLAB
      (mvm-emit-byte buf #x66) (mvm-emit-byte buf #xBA) (mvm-emit-u16 buf #x03FB)
      (mvm-emit-byte buf #xB0) (mvm-emit-byte buf #x80)
      (mvm-emit-byte buf #xEE)
      ;; Baud 115200 (divisor=1)
      (mvm-emit-byte buf #x66) (mvm-emit-byte buf #xBA) (mvm-emit-u16 buf #x03F8)
      (mvm-emit-byte buf #xB0) (mvm-emit-byte buf #x01)
      (mvm-emit-byte buf #xEE)
      (mvm-emit-byte buf #x66) (mvm-emit-byte buf #xBA) (mvm-emit-u16 buf #x03F9)
      (mvm-emit-byte buf #xB0) (mvm-emit-byte buf #x00)
      (mvm-emit-byte buf #xEE)
      ;; 8N1
      (mvm-emit-byte buf #x66) (mvm-emit-byte buf #xBA) (mvm-emit-u16 buf #x03FB)
      (mvm-emit-byte buf #xB0) (mvm-emit-byte buf #x03)
      (mvm-emit-byte buf #xEE)
      ;; FIFO
      (mvm-emit-byte buf #x66) (mvm-emit-byte buf #xBA) (mvm-emit-u16 buf #x03FA)
      (mvm-emit-byte buf #xB0) (mvm-emit-byte buf #xC7)
      (mvm-emit-byte buf #xEE))

    (emit-x64-kernel-spin buf "k-segments")
    ;; Initialize runtime registers for MVM-compiled code
    ;; R15 = NIL (must match +nil-value+ = #xDEAD0001 used by MVM compiler)
    ;; mov r15, #xDEAD0001
    (mvm-emit-byte buf #x49)          ; REX.WB (W=64-bit, B=R15 extended)
    (mvm-emit-byte buf #xBF)          ; mov r15, imm64
    ;; Emit as bytes (0xDEAD0001 overflows i386 30-bit fixnum)
    (mvm-emit-byte buf #x01) (mvm-emit-byte buf #x00)
    (mvm-emit-byte buf #xAD) (mvm-emit-byte buf #xDE)
    (mvm-emit-u32 buf 0)              ; high 32 bits

    ;; R12 = allocation pointer.  Heap region is 0x10000000+ but the
    ;; first 4KB (0x10000000-0x10000FFF) is reserved for runtime metadata
    ;; (GC slots, global-alist head, symbol intern table, keyword intern
    ;; table, handler-case state, SIGSEGV diag slots, etc. — see CLAUDE.md
    ;; "Linux x64 Memory Layout").  On Linux those are part of the ELF
    ;; BSS segment and the mmap'd heap lives elsewhere; on bare-metal the
    ;; same address space is shared, so we start the alloc pointer past
    ;; the metadata reservation.  Anything below 0x10001000 is metadata.
    ;;
    ;; Heap split into two Cheney semispaces of ~103MB each, with a ~16MB
    ;; OVERSHOOT GUARD below the metadata region:
    ;;   from-space: [0x10001000, 0x16800000)
    ;;   to-space:   [0x16800000, 0x1CFFF000)
    ;;   guard:      [0x1CFFF000, 0x1E000000)  (~16.8MB, mapped, unused)
    ;;   space_size: 0x067FF000
    ;; R14 = from_start + space_size = 0x16800000, so the FIRST overflow
    ;; trips the GC trampoline at the correct from-space boundary.
    ;;
    ;; The guard is NOT optional — it is x64-linux's +linux-x64-gc-guard+ (16MB)
    ;; applied to bare.  The gc-check is POST-allocation: R12 overshoots R14 by up
    ;; to a whole object.  In the FIRST semispace that overshoot lands in the
    ;; (mapped) second semispace -- NOT harmless: that is the to-space the next
    ;; collection copies into, over the straddling object's tail, so R14 now
    ;; stops short of to_start (below); in the SECOND semispace, without
    ;; a guard it runs off the end onto the GC config page at 0x1E000000 and
    ;; corrupts from_start/to_start/space_size/bitmap — every later collection then
    ;; uses garbage geometry (empty-name symbols, wild copies).  Bare shipped with
    ;; the second from_end (0x1DFFF000) only 4KB below the metadata, so any alloc
    ;; that outgrew the first semispace and reached the second corrupted it — the
    ;; JIT (heavier allocation) hit this on the alexandria install; the interpreter
    ;; stayed inside the first semispace and never did.
    ;; mov r12, 0x10001000 -- or the sized layout's from (*X64-DYN-HEAP*): mov r12, [block]
    (if *x64-dyn-heap*
        (x64-emit-load-abs buf #x4C #x24 *x64-dyn-layout-at*)
        (progn
          (mvm-emit-byte buf #x49)          ; REX.WB
          (mvm-emit-byte buf #xBC)          ; mov r12, imm64
          (mvm-emit-u32 buf #x10001000)
          (mvm-emit-u32 buf 0)))

    ;; R14 = from-space end (alloc limit) = to_start (see x64-heap-geometry).
    ;; mov r14, 0x16800000 by default; the sized layout's limit: mov r14, [block+#x18]
    (if *x64-dyn-heap*
        (x64-emit-load-abs buf #x4C #x34 (+ *x64-dyn-layout-at* #x18))
        (progn
          (mvm-emit-byte buf #x49)          ; REX.WB
          (mvm-emit-byte buf #xBE)          ; mov r14, imm64
          ;; ...minus the limit headroom: the semispaces are ADJACENT, so a limit AT
          ;; to_start lets the allocation after a passing gc-check straddle into the
          ;; to-space the first collection copies into (translate-x64
          ;; X64-GC-LIMIT-MARGIN / the LIMIT HEADROOM note; the trampoline applies
          ;; the same min(16 MB, space_size/16) after every flip).
          (mvm-emit-u32 buf (multiple-value-bind (from to size) (x64-heap-geometry)
                              (declare (ignore from))
                              (- to (min #x1000000 (ash size -4)))))
          (mvm-emit-u32 buf 0)))

    ;; Initialize GC metadata at 0x10000040..0x10000058.  The x64 GC
    ;; trampoline (translate-x64.lisp emit-gc-trampoline) reads these
    ;; slots as RAW byte addresses — NOT as tagged Lisp values.  So
    ;; we must store RAW addresses via asm, NOT via Lisp's
    ;; (setf (mem-ref ADDR :u64) val) which auto-stores the
    ;; fixnum-tagged form (2*val).  Without this initialization, any
    ;; GC trigger reads zero metadata, swaps both semispaces to
    ;; address 0, and sets R14 := 0 — after which every cons triggers
    ;; another zero-metadata GC, allocating cons cells at address 0
    ;; (overwriting BIOS/IDT/page tables/etc.).  Worth ~1000 extra
    ;; ANSI passes on bare-metal x64 by neutralising the
    ;; (make-array '(N)) compile-time bug's runaway allocations.
    ;;
    (if *x64-dyn-heap*
        ;; the sized layout's from / to / size (block +0 / +8 / +#x10)
        (progn
          (x64-emit-copy-abs buf *x64-dyn-layout-at* +gc-from-start-addr+)
          (x64-emit-copy-abs buf (+ *x64-dyn-layout-at* 8) +gc-to-start-addr+)
          (x64-emit-copy-abs buf (+ *x64-dyn-layout-at* #x10) +gc-space-size-addr+))
        (progn
          ;; Slot 0x10000040 = from_start = 0x10001000
          (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF)
          (mvm-emit-u32 buf +gc-from-start-addr+) (mvm-emit-u32 buf 0)
          (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xB8)
          (mvm-emit-u32 buf #x10001000) (mvm-emit-u32 buf 0)
          (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x07)
          ;; Slot 0x10000048 = to_start = 0x16800000  (from_start + space_size)
          (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF)
          (mvm-emit-u32 buf +gc-to-start-addr+) (mvm-emit-u32 buf 0)
          (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xB8)
          (mvm-emit-u32 buf (nth-value 1 (x64-heap-geometry))) (mvm-emit-u32 buf 0)
          (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x07)
          ;; Slot 0x10000050 = space_size = 0x067FF000  (leaves the ~16MB guard)
          (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF)
          (mvm-emit-u32 buf +gc-space-size-addr+) (mvm-emit-u32 buf 0)
          (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xB8)
          (mvm-emit-u32 buf (nth-value 2 (x64-heap-geometry))) (mvm-emit-u32 buf 0)
          (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x07)))
    ;; Slot 0x10000058 = stack_base = top of stack (GC conservative-root
    ;; scan upper bound; must match the effective stack top).
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF)
    (mvm-emit-u32 buf +gc-stack-base-addr+) (mvm-emit-u32 buf 0)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xB8)
    (mvm-emit-u32 buf (x64-effective-stack-top)) (mvm-emit-u32 buf 0)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x07)

    (emit-x64-kernel-spin buf "k-regs")
    ;; ---- MCGC config words (bare-metal: physical addresses) ----
    ;; Mirror boot-linux-x64's config block so the bare-metal image carries
    ;; the same metadata layout.  Stages 1-2: written, unused by old GC.
    (flet ((mcgc-store (slot val)
             ;; mov rdi, slot ; mov rax, val ; mov [rdi], rax
             (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF)
             (mvm-emit-u32 buf slot) (mvm-emit-u32 buf 0)
             (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xB8)
             (mvm-emit-u32 buf (logand val #xFFFFFFFF))
             (mvm-emit-u32 buf (logand (ash val -32) #xFFFFFFFF))
             (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x07)))
      (if *x64-dyn-heap*
          ;; the sized layout's (the block's words: page_base is from, +0)
          (loop for (slot off) in '((#x10000E00 0) (#x10000E08 #x28) (#x10000E10 #x20)
                                    (#x10000E18 #x30) (#x10000E20 #x38) (#x10000E38 #x48)
                                    (#x10000F98 #x40))
                do (x64-emit-copy-abs buf (+ *x64-dyn-layout-at* off) slot)
                finally (mcgc-store #x10000E28 0) (mcgc-store #x10000E30 0))
          (progn
            (mcgc-store #x10000E00 +x64-mcgc-data-base+)        ; page_base
            (mcgc-store #x10000E08 (x64-mcgc-page-count))       ; page_count
            (mcgc-store #x10000E10 (x64-mcgc-descriptor-base))  ; descriptor
            (mcgc-store #x10000E18 (x64-mcgc-bitmap-base))      ; bitmap
            (mcgc-store #x10000E20 (x64-mcgc-freelist-base))    ; freelist
            (mcgc-store #x10000E28 0)                           ; freelist_count
            (mcgc-store #x10000E30 0)                           ; alloc_page
            (mcgc-store #x10000E38 (x64-mcgc-data-end))         ; data_end
            ;; the cons-kind bitmap's offset from the start bitmap, which translate-x64
            ;; reads from this word (EMIT-X64-ADD-KIND-DELTA): the default layout's
            (mcgc-store #x10000F98 (x64-kind-delta)))))

    ;; ZERO THE COLLECTOR'S METADATA: descriptors, the object-start bitmap, the
    ;; free list and the CONS-KIND bitmap (at bitmap_base + the translator's
    ;; delta).  QEMU hands us zero RAM so this changed nothing there; real DRAM
    ;; does not, and a stale bit is a wrongly accepted or rejected root.  The
    ;; range is computed from the same geometry the config words above store.
    (let* ((bm-bytes (ash (- (x64-mcgc-data-end) +x64-mcgc-data-base+) -7))
           (delta (let ((s (find-symbol "*MCGC-KINDBITMAP-DELTA*" "MODUS.MVM.X64")))
                    (if (and s (boundp s)) (symbol-value s) #xFE4000)))
           (lo (x64-mcgc-meta-base))
           (hi (logand (+ (x64-mcgc-bitmap-base) delta bm-bytes #xFFF) (lognot #xFFF)))
           (stack-top (x64-effective-stack-top)))
      (when (and (> stack-top lo) (> (+ hi #x800000) stack-top))
        (error "x64 GC metadata/kind bitmap end ~X is within 8 MB of the stack top ~X" hi stack-top))
      (if *x64-dyn-heap*
          ;; the sized layout's [metadata base +#x20, metadata end +#x50):
          ;; mov rdi, [blk+#x20] ; mov rcx, [blk+#x50] ; sub rcx, rdi ; shr rcx, 3 ; xor eax, eax
          (progn
            (x64-emit-load-abs buf #x48 #x3C (+ *x64-dyn-layout-at* #x20))
            (x64-emit-load-abs buf #x48 #x0C (+ *x64-dyn-layout-at* #x50))
            (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x29) (mvm-emit-byte buf #xF9)
            (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xC1) (mvm-emit-byte buf #xE9) (mvm-emit-byte buf 3))
          ;; mov rdi, lo ; mov rcx, qwords ; xor eax, eax ; rep stosq
          (progn
            (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF) (mvm-emit-u32 buf lo) (mvm-emit-u32 buf 0)
            (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xB9) (mvm-emit-u32 buf (ash (- hi lo) -3)) (mvm-emit-u32 buf 0)))
      (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xC0)
      (mvm-emit-byte buf #xF3) (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xAB))

    (emit-x64-kernel-spin buf "k-gcmeta")
    ;; RBP = frame pointer (same as RSP initially)
    ;; mov rbp, rsp
    (mvm-emit-byte buf #x48)          ; REX.W
    (mvm-emit-byte buf #x89)          ; mov r/m64, r64
    (mvm-emit-byte buf #xE5)          ; ModRM: reg=RSP(4), rm=RBP(5)

    ;; Set up timer interrupt for HLT-based io-delay.  Not in an SNP guest: its IDT is the one the
    ;; entry shim left, where every vector stops the machine (boot/snp-x64.lisp), it takes no
    ;; interrupts, and the page zeroed above holds the handler-case words cleared here.
    (unless (and (boundp '*x64-snp-mode*) (symbol-value '*x64-snp-mode*))
      (emit-x64-interrupt-setup buf))

    (emit-x64-kernel-spin buf "k-idt")
    ;; NOP-pad so (boot-preamble + the 5-byte JMP cross.lisp emits before
    ;; native code) is 16-aligned.  The translator 16-aligns function
    ;; entries relative to (*x64-native-code-offset* + P); builds that
    ;; leave the offset at 0 then get fn entry addresses at a residue
    ;; equal to (boot-len + 5) mod 16.  Aligning here makes raw fn
    ;; entries end in nibble 0 for EVERY bare-metal x64 build, so
    ;; mvm-fn-addr's OR-3 yields clean nibble-3 fn tags (functionp's
    ;; fast path) regardless of whether the build script measures the
    ;; offset (build-x64.lisp does) or leaves it 0.
    (loop until (zerop (mod (+ (length (mvm-buffer-used-bytes buf)) 5) 16))
          do (mvm-emit-byte buf #x90))

    ;; Fall through to native code
    ))

(defun emit-x64-out (buf port val)
  "Emit: mov al, val; mov dx, port; out dx, al"
  (mvm-emit-byte buf #xB0) (mvm-emit-byte buf val)         ; mov al, imm8
  (mvm-emit-byte buf #x66) (mvm-emit-byte buf #xBA)        ; mov dx, imm16
  (mvm-emit-u16 buf port)
  (mvm-emit-byte buf #xEE))                                 ; out dx, al

;;; THE STACK GUARD (*X64-STACK-GUARD*: the UEFI big-heap layout).  The stack grows down from its
;;; top toward the collector's metadata with nothing between: a runaway recursion (measured: an
;;; error whose signalling read a special whose lookup signalled again, 650,000 frames) wrote 129 MB
;;; down through the kind bitmap and into the heap, and what failed next was anywhere.  So the
;;; 2 MB page below the stack's last 32 MB is unmapped, and the faults that can hit it -- #PF, and
;;; #GP / #DF behind it -- run on IST1, a stack of their own below the guard; the recovery
;;; handler then longjmps to the innermost handler-case as for any fault.  The UEFI stub's page
;;; tables (2 MB pages, PD0 at +x64-page-tables-addr+ + 0x2000) and GDT (0x600) are the ones live
;;; here; the TSS goes at 0x700 and a new GDT with its descriptor at 0x640.
(defvar *x64-stack-guard* nil)
(defun x64-stack-guard-base () (- (x64-effective-stack-top) #x2200000))   ; 2 MB under the last 32 MB

(defun emit-x64-stack-guard (buf)
  (let* ((guard (x64-stack-guard-base))
         (ist-top guard)                                       ; IST1 grows down from the guard
         (bm-end (+ (x64-mcgc-bitmap-base)
                    (let ((sym (find-symbol "*MCGC-KINDBITMAP-DELTA*" "MODUS.MVM.X64")))
                      (if (and sym (boundp sym)) (symbol-value sym) #xFE4000))
                    (ash (- (x64-mcgc-data-end) +x64-mcgc-data-base+) -7)))
         (pde (+ +x64-page-tables-addr+ #x2000 (* 8 (ash guard -21)))))
    ;; (a stack BELOW the heap -- the attested builder's layout -- is clear of the metadata)
    (unless (or (< (+ bm-end #x200000) ist-top) (<= ist-top #x10000000))
      (error "x64 stack guard: the IST stack below ~X would run into the GC metadata ending ~X" ist-top bm-end))
    (flet ((b (&rest xs) (dolist (x xs) (mvm-emit-byte buf x)))
           (abs32 (a) (mvm-emit-u32 buf a))
           (q (addr val)                                       ; mov rax, val ; mov [addr], rax
             (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xB8)
             (mvm-emit-u32 buf (logand val #xFFFFFFFF)) (mvm-emit-u32 buf (ash val -32))
             (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x04) (mvm-emit-byte buf #x25)
             (mvm-emit-u32 buf addr)))
      ;; the TSS: 104 bytes at 0x700, IST1 at +0x24, no I/O bitmap
      (b #x48 #xBF) (abs32 #x700) (abs32 0)                   ; mov rdi, 0x700
      (b #xB9) (abs32 13) (b #x31 #xC0) (b #xF3 #x48 #xAB)    ; 13 qwords of zero
      (q #x724 ist-top)
      (b #x66 #xC7 #x04 #x25) (abs32 #x766) (mvm-emit-u16 buf 104)
      ;; the GDT at 0x640: null, the stub's 32- and 64-bit code (0x08, 0x10), the TSS (0x18)
      (q #x640 0) (q #x648 #x00CF9A000000FFFF) (q #x650 #x00AF9A000000FFFF)
      (q #x658 (logior 103 (ash #x700 16) (ash #x89 40)))     ; base 0x700, limit 103, 64-bit TSS
      (q #x660 0)
      (b #x66 #xC7 #x04 #x25) (abs32 #x670) (mvm-emit-u16 buf 39)
      (q #x672 #x640)
      (b #x0F #x01 #x14 #x25) (abs32 #x670)                   ; lgdt [0x670]
      (b #x66 #xB8) (mvm-emit-u16 buf #x18) (b #x0F #x00 #xD8) ; ltr 0x18
      ;; the guard: its page-directory entry not present, the TLB flushed
      (b #x48 #xC7 #x04 #x25) (abs32 pde) (abs32 0)           ; mov qword [pde], 0
      (b #x0F #x20 #xD8 #x0F #x22 #xD8))))                    ; mov rax, cr3 ; mov cr3, rax

;;; THE FIRMWARE'S INTERRUPTS, QUIETED before this kernel turns its own on (2026-12-16).  The only
;;; gates here are the 8259's timer and the faults, so any other vector is a #GP on the IDT's
;;; limit, and with no handler armed yet the machine halts before its first character.  A firmware
;;; that keeps time with the local APIC's timer leaves it ticking across ExitBootServices:
;;; reproduced under OVMF with the timer left on vector 0x68, which stops where a MacBookAir3,1 did
;;; (past the stub, before the first character).  What it does, position independent, every register but RBX scratch:
;;;   the 8259s masked (EMIT-X64-INTERRUPT-SETUP programs them next);
;;;   HPET (0xFED00000, if one answers): legacy replacement and the counter off, so IRQ 0 is the
;;;   8254's;
;;;   the IOAPIC (0xFEC00000, if one answers): every pin masked, except an unmasked ExtINT one,
;;;   which is the 8259 wired through it;
;;;   the local APIC (by its MSR: skipped when globally off, through MSRs when in x2APIC mode):
;;;   enabled, timer / thermal / performance / error masked, LINT0 the 8259 unless the IOAPIC has it;
;;;   an interrupt ALREADY PENDING is not recalled by masking its source: 256 gates that only say
;;;   EOI are built on the stack and interrupts let in for 20,000 PAUSEs;
;;;   last, task priority 0 (0xFEE00080).  It was 0xFF, to hold every vector back for good, on the
;;;   reading that ExtINT does not ask it -- true of Intel's hardware, not of KVM: under QEMU/KVM
;;;   the 8259's timer stayed pending in its IRR, so a VM had no tick (bare threads never
;;;   preempted, the profiler never sampled).  And no priority could have helped: the 8259's
;;;   vector 0x20 is class 2, so a priority that lets it in holds back nothing a device can send.
;;;   The masking above is what keeps the firmware's sources quiet.
(defparameter *x64-quiet-firmware-code*
  #(#x53 #xB0 #xFF #xE6 #x21 #xE6 #xA1 #xBF #x00 #x00 #xD0 #xFE #x8B #x07 #xFF #xC0
    #x83 #xF8 #x01 #x76 #x04 #x83 #x67 #x10 #xFC #x45 #x31 #xC0 #xBE #x00 #x00 #xC0
    #xFE #xC7 #x06 #x01 #x00 #x00 #x00 #x8B #x4E #x10 #xC1 #xE9 #x10 #x0F #xB6 #xC9
    #x81 #xF9 #xFF #x00 #x00 #x00 #x74 #x35 #x8D #x3C #x4D #x10 #x00 #x00 #x00 #x89
    #x3E #x8B #x46 #x10 #x0F #xBA #xE0 #x10 #x72 #x1F #x89 #xC2 #x81 #xE2 #x00 #x07
    #x00 #x00 #x81 #xFA #x00 #x07 #x00 #x00 #x74 #x09 #x0F #xBA #xE8 #x10 #x89 #x46
    #x10 #xEB #x06 #x41 #xB8 #x01 #x00 #x00 #x00 #xFF #xC9 #x79 #xCB #xB9 #x1B #x00
    #x00 #x00 #x0F #x32 #x0F #xBA #xE0 #x0B #x0F #x83 #x26 #x01 #x00 #x00 #x45 #x31
    #xC9 #x0F #xBA #xE0 #x0A #x41 #x83 #xD1 #x01 #x48 #xC1 #xE2 #x20 #x89 #xC3 #x81
    #xE3 #x00 #xF0 #xFF #xFF #x48 #x09 #xD3 #x48 #x8D #x35 #x21 #x00 #x00 #x00 #x8B
    #x0E #x48 #x83 #xC6 #x04 #x0F #xB7 #xC1 #xC1 #xE9 #x10 #x74 #x64 #x3D #x00 #x07
    #x00 #x00 #x75 #x05 #x45 #x85 #xC0 #x75 #xE6 #xE8 #x26 #x00 #x00 #x00 #xEB #xDF
    #xFF #x01 #xF0 #x00 #xFE #xFF #x20 #x03 #xFE #xFF #x30 #x03 #xFE #xFF #x40 #x03
    #xFE #xFF #x70 #x03 #x00 #x07 #x50 #x03 #xFD #xFF #x80 #x03 #xFD #xFF #x80 #x00
    #x00 #x00 #x00 #x00 #x3D #xFE #xFF #x00 #x00 #x75 #x05 #xB8 #x00 #x00 #x01 #x00
    #x3D #xFD #xFF #x00 #x00 #x75 #x02 #x31 #xC0 #x41 #x83 #xF9 #x02 #x74 #x04 #x89
    #x04 #x0B #xC3 #xC1 #xE9 #x04 #x81 #xC1 #x00 #x08 #x00 #x00 #x31 #xD2 #x0F #x30
    #xC3 #x48 #x81 #xEC #x10 #x10 #x00 #x00 #x48 #x89 #xE7 #x48 #x8D #x15 #x6E #x00
    #x00 #x00 #xB9 #x00 #x01 #x00 #x00 #x89 #xD0 #x25 #xFF #xFF #x00 #x00 #x0D #x00
    #x00 #x10 #x00 #x89 #x07 #x89 #xD0 #x66 #xB8 #x00 #x8E #x89 #x47 #x04 #x48 #x89
    #xD0 #x48 #xC1 #xE8 #x20 #x48 #x89 #x47 #x08 #x48 #x83 #xC7 #x10 #xFF #xC9 #x75
    #xD6 #x66 #xC7 #x84 #x24 #x00 #x10 #x00 #x00 #xFF #x0F #x48 #x89 #xA4 #x24 #x02
    #x10 #x00 #x00 #x0F #x01 #x9C #x24 #x00 #x10 #x00 #x00 #xFB #xB9 #x20 #x4E #x00
    #x00 #xF3 #x90 #xFF #xC9 #x75 #xFA #xFA #x48 #x81 #xC4 #x10 #x10 #x00 #x00 #xB9
    #x80 #x00 #x00 #x00 #xB8 #x00 #x00 #x00 #x00 #xE8 #x56 #xFF #xFF #xFF #xEB #x14
    #x50 #x51 #x52 #xB9 #xB0 #x00 #x00 #x00 #x31 #xC0 #xE8 #x45 #xFF #xFF #xFF #x5A
    #x59 #x58 #x48 #xCF #x5B))

;;; THE FIRST MOMENTS, ONE BLOB (boot/x64-early/x64-early.c, built by x64-early.sh there):
;;;   offset 0, EARLY, called as soon as the stack is set: bus mastering off for USB controllers
;;;   and wireless cards, whose firmware schedules and rings are still written after
;;;   ExitBootServices into memory that is ours by then (our drivers turn it on again), and the
;;;   kernel compared with the copy in the loaded image (the UEFI stub leaves where that is at
;;;   +X64-EARLY-WORDS+) and put right;
;;;   offset 8, PANIC, where the recovery ISR goes when a fault has no handler: registers, code,
;;;   stack, kernel damage, memory map and PCI as text on the stub's screen and on COM1, then HLT.
(defconstant +x64-early-words+ #x1D200)
(defparameter *x64-early-code*
  #(#xE9 #xC7 #x03 #x00 #x00 #x66 #x90 #x90 #x50 #x41 #x57 #x41 #x56 #x41 #x55 #x41
    #x54 #x41 #x53 #x41 #x52 #x41 #x51 #x41 #x50 #x57 #x56 #x55 #x53 #x52 #x51 #xFC
    #x48 #x89 #xE7 #x48 #x83 #xE4 #xF0 #xE8 #x63 #x05 #x00 #x00 #xF4 #xEB #xFD #xC1
    #xE7 #x10 #xC1 #xE2 #x08 #x09 #xCF #xC1 #xE6 #x0B #x09 #xD7 #xBA #xF8 #x0C #x00
    #x00 #x09 #xF7 #x89 #xF8 #x0D #x00 #x00 #x00 #x80 #xEF #xBA #xFC #x0C #x00 #x00
    #xED #xC3 #x8B #x47 #x1C #x8B #x57 #x20 #x89 #x47 #x14 #x8B #x47 #x18 #x8D #x44
    #xD0 #x02 #x89 #x47 #x18 #xC3 #x44 #x8B #x57 #x20 #x89 #xF0 #xBA #xF8 #x03 #x00
    #x00 #xEE #x4C #x8B #x1F #x42 #x8D #x34 #xD5 #x00 #x00 #x00 #x00 #x4D #x85 #xDB
    #x0F #x84 #xAF #x00 #x00 #x00 #x8D #x50 #xE0 #x80 #xFA #x5E #x0F #x87 #xA3 #x00
    #x00 #x00 #x8B #x57 #x18 #x01 #xF2 #x39 #x57 #x10 #x0F #x82 #x95 #x00 #x00 #x00
    #x8B #x57 #x14 #x01 #xF2 #x39 #x57 #x0C #x0F #x82 #x87 #x00 #x00 #x00 #x0F #xB6
    #xC0 #x48 #x8D #x15 #xC8 #x0F #x00 #x00 #x41 #x55 #x45 #x31 #xC0 #x83 #xE8 #x20
    #x41 #x54 #x48 #x98 #x55 #xBD #x80 #x00 #x00 #x00 #x53 #x48 #x8D #x1C #xC2 #x8B
    #x47 #x14 #x41 #x39 #xF0 #x75 #x0A #x5B #x01 #x77 #x14 #x5D #x41 #x5C #x41 #x5D
    #xC3 #x8B #x57 #x08 #x44 #x89 #xC1 #x03 #x4F #x18 #x48 #x0F #xAF #xCA #x31 #xD2
    #x48 #x01 #xC1 #x44 #x89 #xC0 #x41 #xF7 #xF2 #x44 #x0F #xB6 #x24 #x03 #x85 #xF6
    #x75 #x05 #x41 #xFF #xC0 #xEB #xC8 #x4D #x8D #x2C #x8B #x45 #x31 #xC9 #x44 #x89
    #xC8 #x31 #xD2 #x41 #xF7 #xF2 #x89 #xEA #x89 #xC1 #x31 #xC0 #xD3 #xFA #x44 #x85
    #xE2 #x74 #x03 #x8B #x47 #x24 #x43 #x89 #x44 #x8D #x00 #x49 #xFF #xC1 #x41 #x39
    #xF1 #x72 #xDB #xEB #xCD #x01 #x77 #x14 #xC3 #x55 #xBD #xF8 #x03 #x00 #x00 #x53
    #x48 #x89 #xF3 #x8A #x03 #x84 #xC0 #x74 #x1B #x3C #x0A #x75 #x0A #x89 #xEA #xEE
    #xE8 #xFD #xFE #xFF #xFF #xEB #x08 #x0F #xB6 #xF0 #xE8 #x07 #xFF #xFF #xFF #x48
    #xFF #xC3 #xEB #xDF #x5B #x5D #xC3 #x41 #x54 #x4C #x8D #x25 #x29 #x0D #x00 #x00
    #x55 #x48 #x89 #xF5 #x53 #x8D #x5A #xFF #x8D #x0C #x9D #x00 #x00 #x00 #x00 #x48
    #x89 #xE8 #x48 #xD3 #xE8 #x83 #xE0 #x0F #x41 #x0F #xB6 #x34 #x04 #xE8 #xD4 #xFE
    #xFF #xFF #x83 #xEB #x01 #x73 #xE1 #x5B #x5D #x41 #x5C #xC3 #x41 #x54 #x49 #x89
    #xF4 #xBE #x20 #x00 #x00 #x00 #x55 #x89 #xCD #x53 #x48 #x89 #xD3 #xE8 #xB4 #xFE
    #xFF #xFF #x4C #x89 #xE6 #xE8 #x7F #xFF #xFF #xFF #x89 #xEA #x48 #x89 #xDE #x5B
    #x5D #x41 #x5C #xEB #xA2 #x48 #x8B #x14 #x25 #x00 #xD2 #x01 #x00 #x8B #x04 #x25
    #x08 #xD2 #x01 #x00 #x31 #xC9 #x8B #x34 #x25 #x0C #xD2 #x01 #x00 #x81 #xFE #x43
    #x52 #x53 #x4B #x75 #x20 #x48 #x81 #xEA #x00 #x10 #x00 #x00 #xBE #xFF #xEF #xFF
    #xFF #x48 #x39 #xD6 #x72 #x0F #x2D #x01 #x10 #x00 #x00 #x31 #xC9 #x3D #xFE #xEF
    #xFF #x0F #x0F #x96 #xC1 #x89 #xC8 #xC3 #x48 #x8B #x04 #x25 #x00 #xD2 #x01 #x00
    #x41 #x89 #xD1 #x41 #x89 #xF0 #xB9 #x00 #x00 #x10 #x00 #x8B #x14 #x25 #x08 #xD2
    #x01 #x00 #xC1 #xEA #x02 #x8D #x34 #x95 #x00 #x00 #x00 #x00 #x31 #xD2 #x48 #x01
    #xC6 #x48 #x39 #xF0 #x74 #x24 #x44 #x8B #x19 #x44 #x39 #x18 #x74 #x12 #x44 #x39
    #xC2 #x72 #x1A #x45 #x85 #xC9 #x74 #x06 #x44 #x8B #x10 #x44 #x89 #x11 #xFF #xC2
    #x48 #x83 #xC1 #x04 #x48 #x83 #xC0 #x04 #xEB #xD7 #x89 #xD0 #xC3 #x53 #x6B #xDA
    #x03 #x89 #x0C #x9F #x49 #x89 #xDA #x8D #x5B #x01 #x44 #x89 #x1C #x9F #x44 #x8B
    #x18 #x41 #x83 #xC2 #x02 #x46 #x89 #x1C #x97 #x45 #x85 #xC9 #x74 #x06 #x44 #x8B
    #x10 #x44 #x89 #x11 #xFF #xC2 #x48 #x83 #xC0 #x04 #x48 #x83 #xC1 #x04 #x48 #x39
    #xF0 #x74 #x0F #x44 #x8B #x19 #x44 #x39 #x18 #x74 #xEB #x44 #x39 #xC2 #x73 #xD9
    #xEB #xBC #x89 #xD0 #x5B #xC3 #x41 #x56 #x4C #x8D #x35 #xE2 #x0C #x00 #x00 #x41
    #x55 #x41 #x89 #xD5 #x41 #x54 #x49 #x89 #xF4 #x55 #x31 #xED #x53 #x31 #xDB #x49
    #x39 #xDD #x74 #x65 #x48 #x85 #xDB #x74 #x0A #xF6 #xC3 #x03 #x75 #x05 #xE8 #x7F
    #xFD #xFF #xFF #x89 #xE8 #xBA #x08 #x00 #x00 #x00 #x48 #xFF #xC3 #x41 #x8B #x34
    #x84 #xE8 #x81 #xFE #xFF #xFF #xBE #x3A #x00 #x00 #x00 #xE8 #x76 #xFD #xFF #xFF
    #x8D #x45 #x01 #xBA #x08 #x00 #x00 #x00 #x41 #x8B #x34 #x84 #xE8 #x66 #xFE #xFF
    #xFF #xBE #x2F #x00 #x00 #x00 #xE8 #x5B #xFD #xFF #xFF #x8D #x45 #x02 #xBA #x08
    #x00 #x00 #x00 #x83 #xC5 #x03 #x41 #x8B #x34 #x84 #xE8 #x48 #xFE #xFF #xFF #x4C
    #x89 #xF6 #xE8 #x12 #xFE #xFF #xFF #xEB #x96 #x5B #x5D #x41 #x5C #x41 #x5D #x41
    #x5E #xE9 #x1C #xFD #xFF #xFF #x48 #x8B #x34 #x25 #x00 #xB0 #x01 #x00 #x8B #x14
    #x25 #xD0 #xB0 #x01 #x00 #x85 #xD2 #x75 #x07 #x8B #x14 #x25 #x08 #xB0 #x01 #x00
    #x89 #x57 #x08 #x8B #x0C #x25 #x24 #xB0 #x01 #x00 #x89 #x4F #x0C #x8B #x04 #x25
    #x28 #xB0 #x01 #x00 #x89 #x47 #x10 #x44 #x8B #x04 #x25 #x20 #xB0 #x01 #x00 #x31
    #xC0 #x41 #xFF #xC8 #x75 #x2F #x48 #x89 #xF0 #x41 #xB8 #xFF #xFF #xEF #xFF #x48
    #xD1 #xE8 #x48 #x8D #xB0 #x00 #x00 #xF0 #xFF #x49 #x39 #xF0 #x41 #x0F #x93 #xC0
    #x81 #xF9 #x7F #x02 #x00 #x00 #x40 #x0F #x97 #xC6 #x41 #x84 #xF0 #x74 #x04 #x39
    #xCA #x73 #x02 #x31 #xC0 #x48 #x89 #x07 #x48 #xB8 #x1E #x00 #x00 #x00 #x08 #x00
    #x00 #x00 #x48 #x89 #x47 #x18 #x48 #xB8 #x01 #x00 #x00 #x00 #xFF #xFF #xFF #x00
    #xC7 #x47 #x14 #x08 #x00 #x00 #x00 #x48 #x89 #x47 #x20 #xC3 #x55 #x45 #x31 #xD2
    #xBD #xFC #x0C #x00 #x00 #x53 #x31 #xDB #x48 #x81 #xEC #x90 #x00 #x00 #x00 #x45
    #x31 #xC9 #x45 #x31 #xC0 #x31 #xC9 #x44 #x89 #xC2 #x44 #x89 #xCE #x44 #x89 #xD7
    #xE8 #x3A #xFC #xFF #xFF #xFF #xC8 #x83 #xF8 #xFD #x76 #x0E #x45 #x85 #xC0 #x0F
    #x84 #x93 #x00 #x00 #x00 #xE9 #x81 #x00 #x00 #x00 #xB9 #x08 #x00 #x00 #x00 #x44
    #x89 #xC2 #x44 #x89 #xCE #x44 #x89 #xD7 #xE8 #x12 #xFC #xFF #xFF #xC1 #xE8 #x10
    #x3D #x03 #x0C #x00 #x00 #x74 #x07 #x3D #x80 #x02 #x00 #x00 #x75 #x35 #xB9 #x04
    #x00 #x00 #x00 #x44 #x89 #xC2 #x44 #x89 #xCE #x44 #x89 #xD7 #xE8 #xEE #xFB #xFF
    #xFF #x41 #x89 #xC3 #xA8 #x04 #x74 #x1B #x44 #x89 #xC2 #x44 #x89 #xCE #x44 #x89
    #xD7 #xE8 #xD9 #xFB #xFF #xFF #x44 #x89 #xD8 #x89 #xEA #x25 #xFB #xFF #x00 #x00
    #xEF #xFF #xC3 #x45 #x85 #xC0 #x75 #x23 #x31 #xD2 #xB9 #x0C #x00 #x00 #x00 #x44
    #x89 #xCE #x44 #x89 #xD7 #xE8 #xB5 #xFB #xFF #xFF #x0F #xBA #xE0 #x17 #x73 #x18
    #x41 #xB8 #x01 #x00 #x00 #x00 #xE9 #x5A #xFF #xFF #xFF #x41 #xFF #xC0 #x41 #x83
    #xF8 #x08 #x0F #x85 #x4D #xFF #xFF #xFF #x41 #xFF #xC1 #x41 #x83 #xF9 #x20 #x0F
    #x85 #x3D #xFF #xFF #xFF #x41 #xFF #xC2 #x41 #x81 #xFA #x00 #x01 #x00 #x00 #x0F
    #x85 #x2A #xFF #xFF #xFF #x31 #xC0 #x89 #x1C #x25 #x1C #xD2 #x01 #x00 #x89 #x04
    #x25 #x18 #xD2 #x01 #x00 #x0F #x31 #x48 #xC1 #xE2 #x20 #x89 #xC0 #x48 #x89 #xD1
    #x48 #x09 #xC1 #x0F #x31 #x48 #xC1 #xE2 #x20 #x89 #xC0 #x48 #x09 #xC2 #x48 #x29
    #xCA #x48 #x81 #xFA #xFF #x2C #x31 #x01 #x76 #xE9 #xE8 #xD6 #xFC #xFF #xFF #x85
    #xC0 #x0F #x84 #x8E #x00 #x00 #x00 #x48 #x8D #x6C #x24 #x30 #xBA #x01 #x00 #x00
    #x00 #xBE #x08 #x00 #x00 #x00 #x48 #x89 #xEF #xE8 #xFA #xFC #xFF #xFF #xBA #x20
    #xD2 #x01 #x00 #x48 #x8D #xBC #x24 #x10 #x2E #xFE #xFF #x89 #x04 #x25 #x18 #xD2
    #x01 #x00 #x89 #xC3 #x8D #x34 #x40 #x31 #xC0 #x31 #xC9 #x39 #xF0 #x73 #x03 #x8B
    #x0C #x17 #xFF #xC0 #x89 #x0A #x48 #x83 #xC2 #x04 #x83 #xF8 #x18 #x75 #xEA #x85
    #xDB #x74 #x42 #x48 #x8D #x7C #x24 #x08 #xE8 #xE9 #xFD #xFF #xFF #x48 #x8D #x35
    #x56 #x09 #x00 #x00 #xE8 #xE0 #xFB #xFF #xFF #xBA #x08 #x00 #x00 #x00 #x89 #xDE
    #xE8 #x02 #xFC #xFF #xFF #x48 #x8D #x35 #x47 #x09 #x00 #x00 #xE8 #xC8 #xFB #xFF
    #xFF #xB8 #x08 #x00 #x00 #x00 #x48 #x89 #xEE #x39 #xC3 #x0F #x46 #xC3 #x89 #xC2
    #xE8 #x21 #xFD #xFF #xFF #x48 #x81 #xC4 #x90 #x00 #x00 #x00 #x5B #x5D #xC3 #x41
    #x57 #x41 #x56 #x41 #x55 #x41 #x54 #x55 #x53 #x48 #x89 #xFB #x48 #x81 #xEC #x10
    #x01 #x00 #x00 #x48 #x8D #x44 #x24 #x28 #x48 #x89 #xC7 #x48 #x89 #x04 #x24 #xE8
    #x82 #xFD #xFF #xFF #x48 #x8B #x74 #x24 #x28 #x48 #x85 #xF6 #x74 #x3A #x8B #x7C
    #x24 #x30 #x44 #x8B #x54 #x24 #x38 #xB9 #x1C #x00 #x00 #x00 #x44 #x8B #x4C #x24
    #x34 #x48 #x6B #xD7 #x1C #x44 #x39 #xD1 #x73 #x1E #x4C #x8D #x04 #x96 #x31 #xC0
    #x44 #x39 #xC8 #x73 #x0C #x45 #x31 #xDB #x45 #x89 #x1C #x80 #x48 #xFF #xC0 #xEB
    #xEF #xFF #xC1 #x48 #x01 #xFA #xEB #xDD #x41 #x0F #x20 #xD7 #x41 #x0F #x20 #xDE
    #x41 #x0F #x20 #xC5 #x0F #x20 #xE0 #x48 #x8B #x3C #x24 #x48 #x8D #x35 #xE3 #x08
    #x00 #x00 #x48 #x89 #x44 #x24 #x08 #xC7 #x44 #x24 #x4C #x00 #xFF #xFF #x00 #xE8
    #x15 #xFB #xFF #xFF #x4C #x8B #x63 #x78 #x48 #x8B #x3C #x24 #xB9 #x10 #x00 #x00
    #x00 #x48 #x8D #x35 #x09 #x09 #x00 #x00 #xC7 #x44 #x24 #x4C #xFF #xFF #xFF #x00
    #x4C #x89 #xE2 #xE8 #x54 #xFB #xFF #xFF #x48 #x8B #x53 #x70 #x48 #x8B #x3C #x24
    #xB9 #x10 #x00 #x00 #x00 #x48 #x8D #x35 #xEA #x08 #x00 #x00 #xE8 #x3B #xFB #xFF
    #xFF #x48 #x8B #x93 #x80 #x00 #x00 #x00 #x48 #x8B #x3C #x24 #xB9 #x04 #x00 #x00
    #x00 #x48 #x8D #x35 #xD5 #x08 #x00 #x00 #xE8 #x1F #xFB #xFF #xFF #x48 #x8B #x93
    #x88 #x00 #x00 #x00 #x48 #x8B #x3C #x24 #xB9 #x08 #x00 #x00 #x00 #x48 #x8D #x35
    #xBD #x08 #x00 #x00 #xE8 #x03 #xFB #xFF #xFF #x48 #x8B #xAB #x90 #x00 #x00 #x00
    #x48 #x8B #x3C #x24 #xB9 #x10 #x00 #x00 #x00 #x48 #x8D #x35 #xA9 #x08 #x00 #x00
    #x48 #x89 #xEA #xE8 #xE4 #xFA #xFF #xFF #x48 #x8B #x93 #x98 #x00 #x00 #x00 #x48
    #x8B #x3C #x24 #xB9 #x04 #x00 #x00 #x00 #x48 #x8D #x35 #x8F #x08 #x00 #x00 #xE8
    #xC8 #xFA #xFF #xFF #x48 #x8B #x3C #x24 #xB9 #x10 #x00 #x00 #x00 #x48 #x8D #x35
    #x7E #x08 #x00 #x00 #xE8 #x69 #xF9 #xFF #xFF #x48 #x8B #x3C #x24 #x4C #x89 #xFA
    #xE8 #xA7 #xFA #xFF #xFF #x48 #x8B #x3C #x24 #x4C #x89 #xF2 #xB9 #x08 #x00 #x00
    #x00 #x48 #x8D #x35 #x5F #x08 #x00 #x00 #xE8 #x8F #xFA #xFF #xFF #x48 #x8B #x3C
    #x24 #x4C #x89 #xEA #xB9 #x08 #x00 #x00 #x00 #x48 #x8D #x35 #x4C #x08 #x00 #x00
    #xE8 #x77 #xFA #xFF #xFF #x48 #x8B #x54 #x24 #x08 #x48 #x8B #x3C #x24 #xB9 #x08
    #x00 #x00 #x00 #x48 #x8D #x35 #x37 #x08 #x00 #x00 #xE8 #x5D #xFA #xFF #xFF #x48
    #x8B #x3C #x24 #xB9 #x10 #x00 #x00 #x00 #x48 #x8D #x35 #x27 #x08 #x00 #x00 #xE8
    #xFE #xF8 #xFF #xFF #x48 #x8B #x53 #x10 #x48 #x8B #x3C #x24 #xE8 #x3B #xFA #xFF
    #xFF #x48 #x8B #x53 #x08 #x48 #x8B #x3C #x24 #xB9 #x10 #x00 #x00 #x00 #x48 #x8D
    #x35 #x06 #x08 #x00 #x00 #xE8 #x22 #xFA #xFF #xFF #x48 #x8B #x53 #x20 #x48 #x8B
    #x3C #x24 #xB9 #x10 #x00 #x00 #x00 #x48 #x8D #x35 #xF2 #x07 #x00 #x00 #xE8 #x09
    #xFA #xFF #xFF #x48 #x8B #x53 #x28 #x48 #x8B #x3C #x24 #xB9 #x10 #x00 #x00 #x00
    #x48 #x8D #x35 #xDE #x07 #x00 #x00 #xE8 #xF0 #xF9 #xFF #xFF #x48 #x8B #x3C #x24
    #xB9 #x10 #x00 #x00 #x00 #x48 #x8D #x35 #xCE #x07 #x00 #x00 #xE8 #x91 #xF8 #xFF
    #xFF #x48 #x8B #x53 #x18 #x48 #x8B #x3C #x24 #xE8 #xCE #xF9 #xFF #xFF #x48 #x8B
    #x53 #x30 #x48 #x8B #x3C #x24 #xB9 #x10 #x00 #x00 #x00 #x48 #x8D #x35 #xAD #x07
    #x00 #x00 #xE8 #xB5 #xF9 #xFF #xFF #x48 #x8B #x53 #x38 #x48 #x8B #x3C #x24 #xB9
    #x10 #x00 #x00 #x00 #x48 #x8D #x35 #x99 #x07 #x00 #x00 #xE8 #x9C #xF9 #xFF #xFF
    #x48 #x8B #x53 #x40 #x48 #x8B #x3C #x24 #xB9 #x10 #x00 #x00 #x00 #x48 #x8D #x35
    #x85 #x07 #x00 #x00 #xE8 #x83 #xF9 #xFF #xFF #x48 #x8B #x3C #x24 #xB9 #x10 #x00
    #x00 #x00 #x48 #x8D #x35 #x75 #x07 #x00 #x00 #xE8 #x24 #xF8 #xFF #xFF #x48 #x8B
    #x53 #x48 #x48 #x8B #x3C #x24 #xE8 #x61 #xF9 #xFF #xFF #x48 #x8B #x53 #x50 #x48
    #x8B #x3C #x24 #xB9 #x10 #x00 #x00 #x00 #x48 #x8D #x35 #x54 #x07 #x00 #x00 #xE8
    #x48 #xF9 #xFF #xFF #x48 #x8B #x53 #x58 #x48 #x8B #x3C #x24 #xB9 #x10 #x00 #x00
    #x00 #x48 #x8D #x35 #x40 #x07 #x00 #x00 #xE8 #x2F #xF9 #xFF #xFF #x48 #x8B #x53
    #x60 #x48 #x8B #x3C #x24 #xB9 #x10 #x00 #x00 #x00 #x48 #x8D #x35 #x2C #x07 #x00
    #x00 #xE8 #x16 #xF9 #xFF #xFF #x48 #x8B #x3C #x24 #x48 #x8D #x35 #x21 #x07 #x00
    #x00 #xE8 #xBC #xF7 #xFF #xFF #x48 #x8B #x3C #x24 #xE8 #x9A #xF8 #xFF #xFF #x49
    #x8D #x94 #x24 #x00 #xF0 #xFF #xFF #xB9 #xFF #xDF #xFF #xFF #x48 #x39 #xD1 #x72
    #x4B #x4D #x8D #x6C #x24 #xE0 #x49 #x8D #x5C #x24 #x20 #x4D #x89 #xEC #x44 #x89
    #xE0 #x44 #x29 #xE8 #x83 #xF8 #x20 #x75 #x09 #x48 #x8B #x3C #x24 #xE8 #x80 #xF7
    #xFF #xFF #x48 #x8B #x3C #x24 #xBE #x20 #x00 #x00 #x00 #x49 #xFF #xC4 #xE8 #x83
    #xF7 #xFF #xFF #x41 #x0F #xB6 #x74 #x24 #xFF #x48 #x8B #x3C #x24 #xBA #x02 #x00
    #x00 #x00 #xE8 #x70 #xF8 #xFF #xFF #x49 #x39 #xDC #x75 #xC2 #x48 #x8B #x3C #x24
    #x48 #x8D #x35 #xBE #x06 #x00 #x00 #xE8 #x46 #xF7 #xFF #xFF #x48 #x8B #x3C #x24
    #xE8 #x24 #xF8 #xFF #xFF #x48 #x8D #x85 #x00 #xF0 #xFF #xFF #xBA #xFF #xDF #xFF
    #xFF #x48 #x39 #xC2 #x72 #x49 #x31 #xDB #x41 #xBC #x06 #x00 #x00 #x00 #x48 #x8B
    #x3C #x24 #xBE #x20 #x00 #x00 #x00 #xFF #xC3 #x48 #x83 #xC5 #x08 #xE8 #x24 #xF7
    #xFF #xFF #x48 #x8B #x75 #xF8 #x48 #x8B #x3C #x24 #xBA #x10 #x00 #x00 #x00 #xE8
    #x13 #xF8 #xFF #xFF #x83 #xFB #x18 #x74 #x16 #x89 #xD8 #x31 #xD2 #x41 #xF7 #xF4
    #x85 #xD2 #x75 #xCA #x48 #x8B #x3C #x24 #xE8 #xE5 #xF6 #xFF #xFF #xEB #xBF #x48
    #x8B #x3C #x24 #x48 #x8D #x35 #x53 #x06 #x00 #x00 #xE8 #xD3 #xF6 #xFF #xFF #x48
    #x8B #x3C #x24 #xE8 #xB1 #xF7 #xFF #xFF #x8B #x34 #x25 #x1C #xD2 #x01 #x00 #x48
    #x8B #x3C #x24 #xBA #x02 #x00 #x00 #x00 #xE8 #xCA #xF7 #xFF #xFF #x48 #x8B #x3C
    #x24 #x48 #x8D #x35 #x2D #x06 #x00 #x00 #xE8 #x8C #xF7 #xFF #xFF #x48 #x8B #x3C
    #x24 #xBA #x08 #x00 #x00 #x00 #x8B #x34 #x25 #x18 #xD2 #x01 #x00 #xE8 #xA5 #xF7
    #xFF #xFF #x48 #x8B #x3C #x24 #xE8 #x87 #xF6 #xFF #xFF #x8B #x04 #x25 #x18 #xD2
    #x01 #x00 #x85 #xC0 #x74 #x44 #xB8 #x20 #xD2 #x01 #x00 #x48 #x8D #x94 #x24 #x30
    #x2E #xFE #xFF #x8B #x08 #x89 #x0C #x02 #x48 #x83 #xC0 #x04 #x48 #x3D #x80 #xD2
    #x01 #x00 #x75 #xEF #x8B #x04 #x25 #x18 #xD2 #x01 #x00 #xBA #x08 #x00 #x00 #x00
    #x83 #xF8 #x07 #x77 #x07 #x8B #x14 #x25 #x18 #xD2 #x01 #x00 #x48 #x8B #x3C #x24
    #x48 #x8D #x74 #x24 #x50 #xE8 #x8C #xF8 #xFF #xFF #xE8 #xA6 #xF7 #xFF #xFF #x85
    #xC0 #x74 #x59 #x48 #x8D #x6C #x24 #x50 #x31 #xD2 #xBE #x10 #x00 #x00 #x00 #x48
    #x89 #xEF #xE8 #xD1 #xF7 #xFF #xFF #x48 #x8B #x3C #x24 #x48 #x8D #x35 #xA5 #x05
    #x00 #x00 #x89 #xC3 #xE8 #xF0 #xF6 #xFF #xFF #x48 #x8B #x3C #x24 #x89 #xDE #xBA
    #x08 #x00 #x00 #x00 #xE8 #x0E #xF7 #xFF #xFF #x48 #x8B #x3C #x24 #x48 #x89 #xEE
    #xE8 #xED #xF5 #xFF #xFF #xB8 #x10 #x00 #x00 #x00 #x48 #x8B #x3C #x24 #x39 #xC3
    #x0F #x46 #xC3 #x89 #xC2 #xE8 #x2C #xF8 #xFF #xFF #xEB #x10 #x48 #x8B #x3C #x24
    #x48 #x8D #x35 #x6C #x05 #x00 #x00 #xE8 #xAD #xF6 #xFF #xFF #x48 #x8B #x3C #x24
    #x48 #x8D #x35 #x79 #x05 #x00 #x00 #x31 #xDB #xBD #x00 #xF0 #x06 #x00 #xE8 #x96
    #xF6 #xFF #xFF #x48 #x8B #x3C #x24 #xBE #x20 #x00 #x00 #x00 #xFF #xC3 #x48 #x83
    #xC5 #x08 #xE8 #xAF #xF5 #xFF #xFF #x48 #x8B #x75 #xF8 #x48 #x8B #x3C #x24 #xBA
    #x0A #x00 #x00 #x00 #xE8 #x9E #xF6 #xFF #xFF #x83 #xFB #x0B #x74 #x10 #x83 #xFB
    #x06 #x75 #xD0 #x48 #x8B #x3C #x24 #xE8 #x76 #xF5 #xFF #xFF #xEB #xC5 #x48 #x8B
    #x3C #x24 #xB9 #x04 #x00 #x00 #x00 #x48 #x8D #x35 #x2E #x05 #x00 #x00 #xE8 #x5F
    #xF5 #xFF #xFF #x8B #x14 #x25 #xC0 #xB0 #x01 #x00 #x48 #x8B #x3C #x24 #xE8 #x99
    #xF6 #xFF #xFF #x48 #x8B #x3C #x24 #x48 #x8B #x14 #x25 #x18 #x00 #x07 #x00 #xB9
    #x10 #x00 #x00 #x00 #x48 #x8D #x35 #x0C #x05 #x00 #x00 #xE8 #x7C #xF6 #xFF #xFF
    #x48 #x8B #x3C #x24 #x48 #x8B #x04 #x25 #x00 #x00 #x07 #x00 #xB9 #x08 #x00 #x00
    #x00 #x4C #x8B #x34 #x25 #x08 #x00 #x07 #x00 #x48 #x8D #x35 #xEF #x04 #x00 #x00
    #x48 #x89 #xC2 #x48 #x89 #x44 #x24 #x08 #xE8 #x4F #xF6 #xFF #xFF #x48 #x8B #x3C
    #x24 #x4C #x89 #xF2 #xB9 #x04 #x00 #x00 #x00 #x48 #x8D #x35 #xD4 #x04 #x00 #x00
    #xE8 #x37 #xF6 #xFF #xFF #x48 #x8B #x3C #x24 #xE8 #xE4 #xF4 #xFF #xFF #x49 #x8D
    #x46 #xD8 #x48 #x3D #xD7 #x00 #x00 #x00 #x0F #x87 #x2B #x01 #x00 #x00 #x48 #x81
    #x7C #x24 #x08 #xFF #xFF #x00 #x00 #x0F #x87 #x1C #x01 #x00 #x00 #x31 #xC0 #xBE
    #x63 #x00 #x00 #x00 #x31 #xED #x45 #x31 #xE4 #x31 #xDB #x4A #x8D #x0C #x30 #x48
    #x89 #x4C #x24 #x18 #x48 #x39 #x4C #x24 #x08 #x72 #x23 #x44 #x8B #xA8 #x20 #x00
    #x07 #x00 #x4C #x8B #xB8 #x28 #x00 #x07 #x00 #x48 #x8B #x80 #x38 #x00 #x07 #x00
    #x48 #xC1 #xE0 #x0C #x4C #x01 #xF8 #x48 #x89 #x44 #x24 #x10 #xEB #x10 #x31 #xC0
    #x41 #xBD #x62 #x00 #x00 #x00 #x45 #x31 #xFF #x48 #x89 #x44 #x24 #x10 #x44 #x39
    #xEE #x75 #x1D #x4C #x39 #xFD #x75 #x18 #x41 #x89 #xF5 #x4D #x89 #xE7 #x48 #x8B
    #x44 #x24 #x18 #x48 #x8B #x6C #x24 #x10 #x44 #x89 #xEE #x4D #x89 #xFC #xEB #x9B
    #x83 #xFE #x61 #x0F #x87 #x8D #x00 #x00 #x00 #x83 #xFE #x07 #x75 #x0E #x48 #x89
    #xE8 #x4C #x29 #xE0 #x48 #x3D #xFF #xFF #xFF #x00 #x76 #x7A #x85 #xDB #x74 #x18
    #xBF #x05 #x00 #x00 #x00 #x89 #xD8 #x31 #xD2 #xF7 #xF7 #x85 #xD2 #x75 #x09 #x48
    #x8B #x3C #x24 #xE8 #x1A #xF4 #xFF #xFF #x48 #x8B #x3C #x24 #xBA #x01 #x00 #x00
    #x00 #xFF #xC3 #xE8 #x1F #xF5 #xFF #xFF #x48 #x8B #x3C #x24 #xBE #x3A #x00 #x00
    #x00 #xE8 #x10 #xF4 #xFF #xFF #x48 #x8B #x3C #x24 #xBA #x09 #x00 #x00 #x00 #x4C
    #x89 #xE6 #xE8 #x00 #xF5 #xFF #xFF #x48 #x8B #x3C #x24 #xBE #x2D #x00 #x00 #x00
    #xE8 #xF1 #xF3 #xFF #xFF #x48 #x8B #x3C #x24 #xBA #x09 #x00 #x00 #x00 #x48 #x89
    #xEE #xE8 #xE1 #xF4 #xFF #xFF #x48 #x8B #x3C #x24 #x48 #x8D #x35 #x00 #x03 #x00
    #x00 #xE8 #xA3 #xF4 #xFF #xFF #x41 #x83 #xFD #x62 #x0F #x85 #x4E #xFF #xFF #xFF
    #x48 #x8B #x3C #x24 #xE8 #xA9 #xF3 #xFF #xFF #x45 #x31 #xED #x45 #x31 #xF6 #x44
    #x89 #x6C #x24 #x10 #x45 #x31 #xE4 #x44 #x89 #x64 #x24 #x08 #x31 #xED #x8B #x74
    #x24 #x08 #x8B #x7C #x24 #x10 #x31 #xC9 #x89 #xEA #x89 #x6C #x24 #x18 #xE8 #x5C
    #xF3 #xFF #xFF #x89 #xC3 #x8D #x40 #xFF #x83 #xF8 #xFD #x76 #x0E #x48 #x85 #xED
    #x0F #x84 #x6B #x01 #x00 #x00 #xE9 #x59 #x01 #x00 #x00 #x8B #x54 #x24 #x18 #x8B
    #x74 #x24 #x08 #xB9 #x08 #x00 #x00 #x00 #x8B #x7C #x24 #x10 #xE8 #x2E #xF3 #xFF
    #xFF #xC1 #xE8 #x10 #x41 #x89 #xC7 #x45 #x85 #xF6 #x74 #x19 #xB9 #x05 #x00 #x00
    #x00 #x44 #x89 #xF0 #x31 #xD2 #xF7 #xF1 #x85 #xD2 #x75 #x09 #x48 #x8B #x3C #x24
    #xE8 #x2D #xF3 #xFF #xFF #x48 #x8B #x3C #x24 #xBA #x02 #x00 #x00 #x00 #x4C #x89
    #xEE #x41 #xFF #xC6 #xE8 #x2E #xF4 #xFF #xFF #x48 #x8B #x3C #x24 #xBE #x2E #x00
    #x00 #x00 #xE8 #x1F #xF3 #xFF #xFF #x48 #x8B #x3C #x24 #xBA #x02 #x00 #x00 #x00
    #x4C #x89 #xE6 #xE8 #x0F #xF4 #xFF #xFF #x48 #x8B #x3C #x24 #xBE #x2E #x00 #x00
    #x00 #xE8 #x00 #xF3 #xFF #xFF #x48 #x8B #x3C #x24 #xBA #x01 #x00 #x00 #x00 #x48
    #x89 #xEE #xE8 #xF0 #xF3 #xFF #xFF #x48 #x8B #x3C #x24 #xBE #x20 #x00 #x00 #x00
    #xE8 #xE1 #xF2 #xFF #xFF #x48 #x8B #x3C #x24 #x0F #xB7 #xF3 #xBA #x04 #x00 #x00
    #x00 #xC1 #xEB #x10 #xE8 #xCE #xF3 #xFF #xFF #x48 #x8B #x3C #x24 #xBE #x3A #x00
    #x00 #x00 #xE8 #xBF #xF2 #xFF #xFF #x48 #x8B #x3C #x24 #xBA #x04 #x00 #x00 #x00
    #x89 #xDE #xE8 #xB0 #xF3 #xFF #xFF #x48 #x8B #x3C #x24 #xBE #x20 #x00 #x00 #x00
    #xE8 #xA1 #xF2 #xFF #xFF #x48 #x8B #x3C #x24 #xBA #x04 #x00 #x00 #x00 #x44 #x89
    #xFE #xE8 #x91 #xF3 #xFF #xFF #x48 #x8B #x3C #x24 #xBE #x20 #x00 #x00 #x00 #xE8
    #x82 #xF2 #xFF #xFF #x8B #x54 #x24 #x18 #x8B #x74 #x24 #x08 #xB9 #x04 #x00 #x00
    #x00 #x8B #x7C #x24 #x10 #xE8 #x35 #xF2 #xFF #xFF #x48 #x8B #x3C #x24 #xBA #x04
    #x00 #x00 #x00 #x0F #xB7 #xF0 #xE8 #x5C #xF3 #xFF #xFF #x48 #x8B #x3C #x24 #x48
    #x8D #x35 #x7B #x01 #x00 #x00 #xE8 #x1E #xF3 #xFF #xFF #x48 #x85 #xED #x75 #x24
    #x8B #x74 #x24 #x08 #x8B #x7C #x24 #x10 #x31 #xD2 #xB9 #x0C #x00 #x00 #x00 #xE8
    #xFB #xF1 #xFF #xFF #x0F #xBA #xE0 #x17 #x73 #x17 #xBD #x01 #x00 #x00 #x00 #xE9
    #x7A #xFE #xFF #xFF #x48 #xFF #xC5 #x48 #x83 #xFD #x08 #x0F #x85 #x6D #xFE #xFF
    #xFF #x49 #xFF #xC4 #x49 #x83 #xFC #x20 #x0F #x85 #x59 #xFE #xFF #xFF #x49 #xFF
    #xC5 #x49 #x81 #xFD #x00 #x01 #x00 #x00 #x0F #x85 #x41 #xFE #xFF #xFF #x48 #x8B
    #x3C #x24 #x48 #x8D #x35 #xC1 #x01 #x00 #x00 #xE8 #xD4 #xF1 #xFF #xFF #x48 #x8B
    #x3C #x24 #xE8 #xB2 #xF2 #xFF #xFF #x48 #x81 #xC4 #x10 #x01 #x00 #x00 #x5B #x5D
    #x41 #x5C #x41 #x5D #x41 #x5E #x41 #x5F #xC3 #x30 #x31 #x32 #x33 #x34 #x35 #x36
    #x37 #x38 #x39 #x61 #x62 #x63 #x64 #x65 #x66 #x00 #x6B #x65 #x72 #x6E #x65 #x6C
    #x3A #x20 #x00 #x20 #x77 #x6F #x72 #x64 #x73 #x20 #x77 #x72 #x69 #x74 #x74 #x65
    #x6E #x20 #x6F #x76 #x65 #x72 #x20 #x61 #x66 #x74 #x65 #x72 #x20 #x74 #x68 #x65
    #x20 #x63 #x6F #x70 #x79 #x20 #x28 #x61 #x74 #x3A #x66 #x6F #x75 #x6E #x64 #x2F
    #x77 #x61 #x6E #x74 #x65 #x64 #x29 #x2C #x20 #x70 #x75 #x74 #x20 #x72 #x69 #x67
    #x68 #x74 #x3A #x0A #x00 #x4D #x4F #x44 #x55 #x53 #x3A #x20 #x61 #x20 #x66 #x61
    #x75 #x6C #x74 #x20 #x77 #x69 #x74 #x68 #x20 #x6E #x6F #x20 #x68 #x61 #x6E #x64
    #x6C #x65 #x72 #x20 #x28 #x65 #x72 #x72 #x6F #x72 #x20 #x69 #x73 #x20 #x73 #x74
    #x61 #x6C #x65 #x20 #x66 #x6F #x72 #x20 #x61 #x6E #x20 #x69 #x6C #x6C #x65 #x67
    #x61 #x6C #x20 #x69 #x6E #x73 #x74 #x72 #x75 #x63 #x74 #x69 #x6F #x6E #x29 #x0A
    #x00 #x72 #x69 #x70 #x20 #x00 #x65 #x72 #x72 #x6F #x72 #x20 #x00 #x63 #x73 #x20
    #x00 #x72 #x66 #x6C #x61 #x67 #x73 #x20 #x00 #x72 #x73 #x70 #x20 #x00 #x73 #x73
    #x20 #x00 #x63 #x72 #x32 #x20 #x00 #x63 #x72 #x33 #x20 #x00 #x63 #x72 #x30 #x20
    #x00 #x63 #x72 #x34 #x20 #x00 #x72 #x62 #x78 #x20 #x00 #x72 #x64 #x78 #x20 #x00
    #x72 #x73 #x69 #x20 #x00 #x72 #x64 #x69 #x20 #x00 #x72 #x62 #x70 #x20 #x00 #x72
    #x38 #x20 #x20 #x00 #x72 #x39 #x20 #x20 #x00 #x72 #x31 #x30 #x20 #x00 #x72 #x31
    #x31 #x20 #x00 #x72 #x31 #x32 #x20 #x00 #x72 #x31 #x33 #x20 #x00 #x72 #x31 #x34
    #x20 #x00 #x63 #x6F #x64 #x65 #x20 #x66 #x72 #x6F #x6D #x20 #x72 #x69 #x70 #x2D
    #x33 #x32 #x3A #x0A #x00 #x73 #x74 #x61 #x63 #x6B #x3A #x0A #x00 #x71 #x75 #x69
    #x65 #x74 #x65 #x64 #x00 #x20 #x64 #x61 #x6D #x61 #x67 #x65 #x20 #x61 #x74 #x20
    #x65 #x6E #x74 #x72 #x79 #x20 #x00 #x64 #x61 #x6D #x61 #x67 #x65 #x20 #x6E #x6F
    #x77 #x20 #x00 #x6E #x6F #x20 #x6B #x65 #x72 #x6E #x65 #x6C #x20 #x73 #x6F #x75
    #x72 #x63 #x65 #x20 #x74 #x6F #x20 #x63 #x6F #x6D #x70 #x61 #x72 #x65 #x0A #x00
    #x68 #x65 #x61 #x70 #x20 #x62 #x6C #x6F #x63 #x6B #x3A #x00 #x65 #x62 #x73 #x20
    #x74 #x72 #x69 #x65 #x73 #x20 #x00 #x73 #x74 #x61 #x74 #x75 #x73 #x20 #x00 #x6D
    #x61 #x70 #x20 #x00 #x64 #x65 #x73 #x63 #x20 #x00 #x74 #x68 #x61 #x74 #x20 #x69
    #x73 #x20 #x61 #x6C #x6C #x3B #x20 #x70 #x6F #x77 #x65 #x72 #x20 #x6F #x66 #x66
    #x20 #x77 #x69 #x74 #x68 #x20 #x74 #x68 #x65 #x20 #x62 #x75 #x74 #x74 #x6F #x6E
    #x0A #x00 #x66 #x2E #x0F #x1F #x84 #x00 #x00 #x00 #x00 #x00 #x66 #x2E #x0F #x1F
    #x84 #x00 #x00 #x00 #x00 #x00 #x66 #x2E #x0F #x1F #x84 #x00 #x00 #x00 #x00 #x00
    #x00 #x00 #x00 #x00 #x00 #x00 #x00 #x00 #x18 #x3C #x3C #x18 #x18 #x00 #x18 #x00
    #x6C #x6C #x6C #x00 #x00 #x00 #x00 #x00 #x6C #x6C #xFE #x6C #xFE #x6C #x6C #x00
    #x18 #x3E #x60 #x3C #x06 #x7C #x18 #x00 #x00 #xC6 #xCC #x18 #x30 #x66 #xC6 #x00
    #x38 #x6C #x38 #x76 #xDC #xCC #x76 #x00 #x18 #x18 #x30 #x00 #x00 #x00 #x00 #x00
    #x0C #x18 #x30 #x30 #x30 #x18 #x0C #x00 #x30 #x18 #x0C #x0C #x0C #x18 #x30 #x00
    #x00 #x66 #x3C #xFF #x3C #x66 #x00 #x00 #x00 #x18 #x18 #x7E #x18 #x18 #x00 #x00
    #x00 #x00 #x00 #x00 #x00 #x18 #x18 #x30 #x00 #x00 #x00 #x7E #x00 #x00 #x00 #x00
    #x00 #x00 #x00 #x00 #x00 #x18 #x18 #x00 #x06 #x0C #x18 #x30 #x60 #xC0 #x80 #x00
    #x3C #x66 #x6E #x76 #x66 #x66 #x3C #x00 #x18 #x38 #x18 #x18 #x18 #x18 #x7E #x00
    #x3C #x66 #x06 #x1C #x30 #x60 #x7E #x00 #x3C #x66 #x06 #x1C #x06 #x66 #x3C #x00
    #x0C #x1C #x3C #x6C #xFE #x0C #x0C #x00 #x7E #x60 #x7C #x06 #x06 #x66 #x3C #x00
    #x1C #x30 #x60 #x7C #x66 #x66 #x3C #x00 #x7E #x06 #x0C #x18 #x30 #x30 #x30 #x00
    #x3C #x66 #x66 #x3C #x66 #x66 #x3C #x00 #x3C #x66 #x66 #x3E #x06 #x0C #x38 #x00
    #x00 #x00 #x18 #x00 #x00 #x18 #x00 #x00 #x00 #x00 #x18 #x00 #x00 #x18 #x18 #x30
    #x0C #x18 #x30 #x60 #x30 #x18 #x0C #x00 #x00 #x00 #x7E #x00 #x7E #x00 #x00 #x00
    #x30 #x18 #x0C #x06 #x0C #x18 #x30 #x00 #x3C #x66 #x06 #x0C #x18 #x00 #x18 #x00
    #x3C #x66 #x6E #x6A #x6E #x60 #x3C #x00 #x18 #x3C #x66 #x66 #x7E #x66 #x66 #x00
    #x7C #x66 #x66 #x7C #x66 #x66 #x7C #x00 #x3C #x66 #x60 #x60 #x60 #x66 #x3C #x00
    #x78 #x6C #x66 #x66 #x66 #x6C #x78 #x00 #x7E #x60 #x60 #x78 #x60 #x60 #x7E #x00
    #x7E #x60 #x60 #x78 #x60 #x60 #x60 #x00 #x3C #x66 #x60 #x6E #x66 #x66 #x3E #x00
    #x66 #x66 #x66 #x7E #x66 #x66 #x66 #x00 #x7E #x18 #x18 #x18 #x18 #x18 #x7E #x00
    #x06 #x06 #x06 #x06 #x06 #x66 #x3C #x00 #x66 #x6C #x78 #x70 #x78 #x6C #x66 #x00
    #x60 #x60 #x60 #x60 #x60 #x60 #x7E #x00 #xC6 #xEE #xFE #xD6 #xC6 #xC6 #xC6 #x00
    #xC6 #xE6 #xF6 #xDE #xCE #xC6 #xC6 #x00 #x3C #x66 #x66 #x66 #x66 #x66 #x3C #x00
    #x7C #x66 #x66 #x7C #x60 #x60 #x60 #x00 #x3C #x66 #x66 #x66 #x6A #x6C #x36 #x00
    #x7C #x66 #x66 #x7C #x6C #x66 #x66 #x00 #x3C #x66 #x60 #x3C #x06 #x66 #x3C #x00
    #x7E #x18 #x18 #x18 #x18 #x18 #x18 #x00 #x66 #x66 #x66 #x66 #x66 #x66 #x3C #x00
    #x66 #x66 #x66 #x66 #x66 #x3C #x18 #x00 #xC6 #xC6 #xC6 #xD6 #xFE #xEE #xC6 #x00
    #x66 #x66 #x3C #x18 #x3C #x66 #x66 #x00 #x66 #x66 #x66 #x3C #x18 #x18 #x18 #x00
    #x7E #x06 #x0C #x18 #x30 #x60 #x7E #x00 #x3C #x30 #x30 #x30 #x30 #x30 #x3C #x00
    #xC0 #x60 #x30 #x18 #x0C #x06 #x02 #x00 #x3C #x0C #x0C #x0C #x0C #x0C #x3C #x00
    #x10 #x38 #x6C #xC6 #x00 #x00 #x00 #x00 #x00 #x00 #x00 #x00 #x00 #x00 #x00 #xFE
    #x30 #x18 #x0C #x00 #x00 #x00 #x00 #x00 #x00 #x00 #x3C #x06 #x3E #x66 #x3E #x00
    #x60 #x60 #x7C #x66 #x66 #x66 #x7C #x00 #x00 #x00 #x3C #x66 #x60 #x66 #x3C #x00
    #x06 #x06 #x3E #x66 #x66 #x66 #x3E #x00 #x00 #x00 #x3C #x66 #x7E #x60 #x3C #x00
    #x1C #x30 #x7C #x30 #x30 #x30 #x30 #x00 #x00 #x00 #x3E #x66 #x66 #x3E #x06 #x3C
    #x60 #x60 #x7C #x66 #x66 #x66 #x66 #x00 #x18 #x00 #x38 #x18 #x18 #x18 #x3C #x00
    #x06 #x00 #x0E #x06 #x06 #x66 #x66 #x3C #x60 #x60 #x66 #x6C #x78 #x6C #x66 #x00
    #x38 #x18 #x18 #x18 #x18 #x18 #x3C #x00 #x00 #x00 #xCC #xFE #xD6 #xC6 #xC6 #x00
    #x00 #x00 #x7C #x66 #x66 #x66 #x66 #x00 #x00 #x00 #x3C #x66 #x66 #x66 #x3C #x00
    #x00 #x00 #x7C #x66 #x66 #x7C #x60 #x60 #x00 #x00 #x3E #x66 #x66 #x3E #x06 #x06
    #x00 #x00 #x7C #x66 #x60 #x60 #x60 #x00 #x00 #x00 #x3E #x60 #x3C #x06 #x7C #x00
    #x30 #x30 #x7C #x30 #x30 #x30 #x1C #x00 #x00 #x00 #x66 #x66 #x66 #x66 #x3E #x00
    #x00 #x00 #x66 #x66 #x66 #x3C #x18 #x00 #x00 #x00 #xC6 #xC6 #xD6 #xFE #x6C #x00
    #x00 #x00 #x66 #x3C #x18 #x3C #x66 #x00 #x00 #x00 #x66 #x66 #x66 #x3E #x06 #x3C
    #x00 #x00 #x7E #x0C #x18 #x30 #x7E #x00 #x0E #x18 #x18 #x70 #x18 #x18 #x0E #x00
    #x18 #x18 #x18 #x18 #x18 #x18 #x18 #x00 #x70 #x18 #x18 #x0E #x18 #x18 #x70 #x00
    #x76 #xDC #x00 #x00 #x00 #x00 #x00 #x00))
(defun emit-x64-early (buf)
  (let ((n (length *x64-early-code*)))
    (mvm-emit-byte buf #xE9) (mvm-emit-u32 buf n)                         ; jmp over it
    (dotimes (i n) (mvm-emit-byte buf (aref *x64-early-code* i)))
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x8D) (mvm-emit-byte buf #x05) ; lea rax, [rip - n - 7]: it
    (mvm-emit-u32 buf (logand #xFFFFFFFF (- (+ n 7))))
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x8D) (mvm-emit-byte buf #x48) (mvm-emit-byte buf 8) ; lea rcx, [rax+8]
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x0C) (mvm-emit-byte buf #x25)
    (mvm-emit-u32 buf (+ +x64-early-words+ #x10))                         ; mov [words+10], rcx: PANIC
    (mvm-emit-byte buf #xFF) (mvm-emit-byte buf #xD0)))                   ; call rax
;;; WHAT KIND OF FAULT, after the recovery ISR's fixed bytes (its byte 358, where its byte 50
;;; jumps; every offset before it is as it was -- vessel's thread layer knows bytes 90..96).
;;; It leaves the pending fault at [0x10000CB0] as the hosted stubs do, so a HANDLER-CASE gets a
;;; MEMORY-FAULT-ERROR or an ILLEGAL-INSTRUCTION-ERROR and not whatever condition was last made.
;;;   358 mov qword [0x10000D20], 0 ; 370 cmp dword [0x10000CB0], 4 ; 378 je +11
;;;   380 mov dword [0x10000CB0], 11 ; 391 jmp 62
;;;   396 (#UD enters here) mov dword [0x10000CB0], 4 ; 407 jmp 4
(defconstant +x64-fault-ud-entry+ 396)
(defparameter *x64-fault-tail*
  #(#x48 #xC7 #x04 #x25 #x20 #x0D #x00 #x10 #x00 #x00 #x00 #x00
    #x83 #x3C #x25 #xB0 #x0C #x00 #x10 #x04
    #x74 #x0B
    #xC7 #x04 #x25 #xB0 #x0C #x00 #x10 #x0B #x00 #x00 #x00
    #xE9 #xB2 #xFE #xFF #xFF
    #xC7 #x04 #x25 #xB0 #x0C #x00 #x10 #x04 #x00 #x00 #x00
    #xE9 #x68 #xFE #xFF #xFF))

;;; The end of the recovery ISR (its byte 346): mov rax, [rsp-8] (the error code) ; jmp [words+10]
(defparameter *x64-panic-jump*
  #(#x48 #x8B #x44 #x24 #xF8 #xFF #x24 #x25 #x10 #xD2 #x01 #x00))

(defun emit-x64-interrupt-setup (buf)
  "Set up PIC remap, PIT timer (~100Hz), and minimal IDT for HLT-based io-delay.
   After this, STI + HLT will sleep until the next PIT timer tick (~10ms)."
  (dotimes (i (length *x64-quiet-firmware-code*))
    (mvm-emit-byte buf (aref *x64-quiet-firmware-code* i)))
  ;; === Remap PIC: master IRQ 0x20-0x27, slave IRQ 0x28-0x2F ===
  ;; ICW1: init + ICW4 needed
  (emit-x64-out buf #x20 #x11)   ; master ICW1
  (emit-x64-out buf #xA0 #x11)   ; slave ICW1
  ;; ICW2: vector offset
  (emit-x64-out buf #x21 #x20)   ; master: IRQ0 → INT 0x20
  (emit-x64-out buf #xA1 #x28)   ; slave: IRQ8 → INT 0x28
  ;; ICW3: master/slave wiring
  (emit-x64-out buf #x21 #x04)   ; master: slave on IRQ2
  (emit-x64-out buf #xA1 #x02)   ; slave: cascade identity
  ;; ICW4: 8086 mode
  (emit-x64-out buf #x21 #x01)
  (emit-x64-out buf #xA1 #x01)
  ;; Mask all IRQs except IRQ0 (timer)
  (emit-x64-out buf #x21 #xFE)   ; master: unmask IRQ0 only
  (emit-x64-out buf #xA1 #xFF)   ; slave: mask all

  ;; === Program PIT channel 0 for ~1000Hz (divisor = 1193 = 0x04A9) ===
  ;; Mode 2 (rate generator), binary, channel 0, lo/hi byte
  (emit-x64-out buf #x43 #x34)   ; command: channel 0, lobyte/hibyte, mode 2
  (emit-x64-out buf #x40 #xA9)   ; divisor low byte (1193 & 0xFF = 0xA9)
  (emit-x64-out buf #x40 #x04)   ; divisor high byte (1193 >> 8 = 0x04)

  ;; === Build minimal 64-bit IDT at +x64-idt-addr+ ===
  ;; We only need entry 0x20 (PIT timer IRQ). All others can be absent/zero.
  ;; IDT entry format (16 bytes):
  ;;   [offset_lo:16][selector:16][IST:3][zero:5][type:4][zero:1][DPL:2][P:1][offset_mid:16]
  ;;   [offset_hi:32][reserved:32]
  ;; ISR is placed 2KB into the IDT page (after the IDT entries themselves).
  (let* ((idt-base +x64-idt-addr+)
         (isr-addr (+ idt-base #x800))
         (entry-offset (* #x20 16))  ; entry 0x20 = byte offset 512
         (entry-addr (+ idt-base entry-offset))
         (offset-lo (logand isr-addr #xFFFF))
         (offset-mid (logand (ash isr-addr -16) #xFFFF))
         (offset-hi (logand (ash isr-addr -32) #xFFFFFFFF))
         (selector #x10)              ; 64-bit code segment
         (type-attr #x8E))            ; P=1, DPL=0, interrupt gate (0xE)

    ;; Zero IDT area (entries 0x00-0x2F = 48 entries × 16 bytes = 768 bytes)
    ;; Use REP STOSQ: rcx = count, rdi = addr, rax = value
    ;; mov rdi, idt-base
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF)
    (mvm-emit-u32 buf idt-base) (mvm-emit-u32 buf 0)
    ;; xor rax, rax
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x31) (mvm-emit-byte buf #xC0)
    ;; mov rcx, 96 (768/8 qwords)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xB9)
    (mvm-emit-u32 buf 96) (mvm-emit-u32 buf 0)
    ;; rep stosq
    (mvm-emit-byte buf #xF3) (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xAB)

    ;; Write IDT entry 0x20 (PIT timer) at idt-base + 0x200
    ;; mov rdi, entry_addr
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF)
    (mvm-emit-u32 buf entry-addr) (mvm-emit-u32 buf 0)
    ;; Word 0: [offset_lo:16 | selector:16] = (selector << 16) | offset_lo
    ;; mov eax, imm32
    (mvm-emit-byte buf #xB8)
    (mvm-emit-u32 buf (logior offset-lo (ash selector 16)))
    ;; mov [rdi], eax
    (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x07)
    ;; Word 1: [IST=0 | type_attr | offset_mid]
    ;; mov eax, imm32
    (mvm-emit-byte buf #xB8)
    (mvm-emit-u32 buf (logior (ash type-attr 8) (ash offset-mid 16)))
    ;; mov [rdi+4], eax
    (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x04)
    ;; Word 2: offset_hi (0 for addresses < 4GB)
    ;; mov dword [rdi+8], offset_hi
    (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x08)
    (mvm-emit-u32 buf offset-hi)
    ;; Word 3: reserved = 0
    ;; mov dword [rdi+12], 0
    (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x0C)
    (mvm-emit-u32 buf 0)

    ;; === Write ISR at 0x4F0800 ===
    ;; Minimal timer ISR: push rax, send EOI to PIC, pop rax, iretq
    ;; mov rdi, isr_addr
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF)
    (mvm-emit-u32 buf isr-addr) (mvm-emit-u32 buf 0)
    ;; ISR code (11 bytes):
    ;;   50           push rax
    ;;   B0 20        mov al, 0x20
    ;;   E6 20        out 0x20, al    (EOI to master PIC)
    ;;   58           pop rax
    ;;   48 CF        iretq
    ;; mov byte [rdi+0], 0x50 (push rax)
    (mvm-emit-byte buf #xC6) (mvm-emit-byte buf #x07) (mvm-emit-byte buf #x50)
    ;; mov byte [rdi+1], 0xB0 (mov al, imm8)
    (mvm-emit-byte buf #xC6) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x01)
    (mvm-emit-byte buf #xB0)
    ;; mov byte [rdi+2], 0x20 (imm8 = 0x20 = EOI)
    (mvm-emit-byte buf #xC6) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x02)
    (mvm-emit-byte buf #x20)
    ;; mov byte [rdi+3], 0xE6 (out imm8, al)
    (mvm-emit-byte buf #xC6) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x03)
    (mvm-emit-byte buf #xE6)
    ;; mov byte [rdi+4], 0x20 (port 0x20)
    (mvm-emit-byte buf #xC6) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x04)
    (mvm-emit-byte buf #x20)
    ;; mov byte [rdi+5], 0x58 (pop rax)
    (mvm-emit-byte buf #xC6) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x05)
    (mvm-emit-byte buf #x58)
    ;; mov byte [rdi+6], 0x48 (REX.W prefix for iretq)
    (mvm-emit-byte buf #xC6) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x06)
    (mvm-emit-byte buf #x48)
    ;; mov byte [rdi+7], 0xCF (iretq)
    (mvm-emit-byte buf #xC6) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x07)
    (mvm-emit-byte buf #xCF)

    ;; ============================================================
    ;; Deadline-aware PIT ISR at +x64-idt-addr+ +0xA00.  Mirrors AArch64 entry-5:
    ;; on every IRQ tick, decrement the counter at 0x10000C70.  When
    ;; the counter is 0, do nothing (no deadline armed).  When it
    ;; transitions 1→0, check slot 0x10000180 (handler-case armed by
    ;; setjmp) and longjmp to its saved RIP with RAX = T sentinel.
    ;;
    ;; Critical design choice: we use STI + JMP rather than IRETQ.
    ;; IRETQ in 64-bit mode pops 5 quadwords (RIP, CS, RFLAGS, RSP,
    ;; SS) unconditionally — even at CPL=0.  Constructing a faithful
    ;; 5-quad frame inside an asynchronous ISR is fiddly.  Instead:
    ;; mov rsp, saved_rsp; mov rbp, saved_rbp; mov eax, T_sentinel;
    ;; sti; jmp saved_rip.  This skips the segment-restore phase of
    ;; IRETQ but in 64-bit kernel mode CS/SS values are not used for
    ;; addressing anyway (only descriptor-cache flags matter).
    ;;
    ;; Deadline-aware PIT ISR at +x64-idt-addr+ +0xA00.  Decrements counter at
    ;; 0x10000C70; on 1→0 transition, longjmp via slot 0x10000180.
    ;;
    ;; CRITICAL fix #1: pit_normal IRETQ path injects IF=1 into the
    ;; saved IRETQ-frame RFLAGS via `or [rsp+16], 0x200`.  CPU clears
    ;; IF on IRQ entry through an interrupt gate; without the OR, the
    ;; first tick re-restores IF=0 and the timer never fires again.
    ;;
    ;; CRITICAL fix #2: the deadline-hit path INLINES the handler-stack
    ;; pop (mirrors the 150-byte #PF handler at +x64-idt-addr+ +0x820): reads frame
    ;; [0x10000408 + (depth-1)*24] into slot 0x10000180/188/190, or
    ;; zeros slot 180 if depth==0.  Without this, depth grows unbounded
    ;; across timer-longjmps — each SETJMP pushes but only CLEAR-HANDLER
    ;; and explicit LONGJMP normally pop.  The IRQ-deadline longjmp
    ;; otherwise leaves a stale push that fakes nested-handler-case
    ;; state, so the next OUTER CLEAR-HANDLER restores a stale slot
    ;; 180 and the next FORMAT-spam test infinitely re-enters the same
    ;; failed handler.  AArch64 entry-5 calls BL pop_helper for the
    ;; same reason (boot-aarch64.lisp lines 375-381).
    ;; 2026-07-09 32-BYTE-FRAME UPDATE (mirrors the #PF handler fix below):
    ;; stride 24 -> 32, restore RBX from the target frame ([rcx+24]), copy
    ;; and zero-fill the 4th (RBX) quad in the inline pop.  See the long
    ;; comment on sg-bytes.
    ;; 2026-07-09 HANDLER-STACK HARDENING (mirrors emit-handler-helpers'
    ;; bare-metal balanced-cap + in-transition flag, translate-x64.lisp):
    ;;   (a) DEFER-ON-TRANSITION: if the in-transition flag [0x10000D28]
    ;;       is set (SETJMP arm / CLEAR-HANDLER pop / LONGJMP restore is
    ;;       mid-flight), do NOT longjmp through half-written state —
    ;;       re-arm the counter to 1 (retry next tick) and IRETQ.  The
    ;;       check sits right after the 1->0 decrement, while RAX (=0)
    ;;       and RCX (=0x10000C70) are still scratch: probing the flag
    ;;       later would clobber the saved-RSP already loaded into RAX.
    ;;   (b) ZERO LIVE-OVERFLOW [0x10000D20] before the inline pop: this
    ;;       longjmp unwinds past ALL capped (strictly inner) setjmp
    ;;       frames, whose CLEAR-HANDLER absorbs must be discarded.
    ;;   (c) SELF-RE-ARM: on a deadline hit the ISR re-arms the counter
    ;;       to 2000 BEFORE acting.  The old one-shot design left
    ;;       C70=0 whenever the recovery landed anywhere that didn't
    ;;       re-arm (e.g. an inner handler-case's clause, or a recovery
    ;;       cascade) — a subsequent spin then had NO watchdog and the
    ;;       run wedged forever (observed at ceiling/divide, T:13333/
    ;;       13444, C70=0 depth=0).  Explicit disarms (C70=0 at
    ;;       fork-file exit) still win.
    ;;   (d) DEADLINE RESCUE: when the deadline hits with NO armed
    ;;       handler ([0x10000180]==0 — the drained-stack state) but the
    ;;       per-file rescue frame [0x10000D68] is armed with budget
    ;;       [0x10000D90] > 0, jump into the #PF handler's rescue block
    ;;       (+0x820+192) to wedge the file and continue, instead of
    ;;       expiring silently (which left post-drain SPINS unrecoverable
    ;;       — only post-drain FAULTS reached the rescue).  Outside
    ;;       fork-file (D68=0) the expiry stays silent as designed.
    ;;   (f) SAFEPOINT LONGJMP (2026-07-10): when a handler IS armed, the
    ;;       ISR no longer longjmps ITSELF — it sets the deadline-pending
    ;;       flag [0x10000D30] and IRETQs.  The YIELD safepoint at every
    ;;       compiled loop back-edge (translate-x64.lisp, op-yield)
    ;;       consumes the flag and longjmps at a consistent instruction
    ;;       boundary.  The ISR-side longjmp interrupted slow tests
    ;;       mid-intern/mid-alloc, abandoning half-written global tables
    ;;       — observed as 0xCC.. garbage in the intern table with every
    ;;       symbol lookup #PF-ing (CR2=0x76CCCCCCCC) and the run wedging
    ;;       in the acosh/asin/gcd band.  Linux never had this class: its
    ;;       harness kills hung forks (alarm), never async-longjmps.
    ;; NOTE: moved +0x900 → +0xA00 (2026-07-09): the #PF/#GP recovery
    ;; handler at +0x820 grew to 349 bytes (no-handler rescue block) and
    ;; would have overlapped +0x900.  Region +0xA00..+0x2000 is free.
    (let ((deadline-isr-addr (+ idt-base #xA00))
          (deadline-bytes
           #(;; entry + EOI
             #x50                                       ; 0: push rax
             #x51                                       ; 1: push rcx
             #x52                                       ; 2: push rdx
             #xB0 #x20                                  ; 3: mov al, 0x20
             #xE6 #x20                                  ; 5: out 0x20, al
             ;; load counter address
             #x48 #xB9 #x70 #x0C #x00 #x10 #x00 #x00 #x00 #x00  ; 7: mov rcx, 0x10000C70
             #x48 #x8B #x01                             ; 17: mov rax, [rcx]
             #x48 #x85 #xC0                             ; 20: test rax, rax
             ;; jz NEAR pit_normal (target byte 158; delta from PC=29 = 129 = 0x81)
             #x0F #x84 #x81 #x00 #x00 #x00              ; 23: jz pit_normal
             ;; COUNTER CLAMP (header point (e)): a recovery cascade can
             ;; wild-write the counter (observed 0x171CD29D — a heap
             ;; pointer — at the T:13245 wedge), leaving the watchdog
             ;; armed-but-never-expiring.  Legitimate arms are <= ~4000
             ;; raw; anything above 65536 is garbage — reset to 2001 so
             ;; the deadline fires shortly and recovery proceeds.
             #x48 #x3D #x00 #x00 #x01 #x00              ; 29: cmp rax, 0x10000
             #x72 #x0C                                  ; 35: jb no_clamp(49) rel8=12
             #x48 #xC7 #x01 #xD1 #x07 #x00 #x00         ; 37: mov qword [rcx], 2001
             ;; jmp NEAR pit_normal (delta from PC=49 = 109 = 0x6D)
             #xE9 #x6D #x00 #x00 #x00                   ; 44: jmp pit_normal
             ;; no_clamp (byte 49):
             #x48 #xFF #xC8                             ; 49: dec rax
             #x48 #x89 #x01                             ; 52: mov [rcx], rax
             ;; jnz NEAR pit_normal (delta from PC=61 = 97 = 0x61)
             #x0F #x85 #x61 #x00 #x00 #x00              ; 55: jnz pit_normal
             ;; Deadline hit — defer if handler machinery is mid-transition:
             #x48 #x8B #x04 #x25 #x28 #x0D #x00 #x10    ; 61: mov rax, [0x10000D28]
             #x48 #x85 #xC0                             ; 69: test rax, rax
             ;; jz SHORT no_defer (target 94; delta from PC=74 = 20 = 0x14)
             #x74 #x14                                  ; 72: jz no_defer
             #x48 #xC7 #x01 #x01 #x00 #x00 #x00         ; 74: mov qword [rcx], 1 (re-arm, retry next tick)
             #x48 #xFF #x04 #x25 #x18 #x0D #x00 #x10    ; 81: inc qword [0x10000D18] (defer diag count)
             ;; jmp NEAR pit_normal (delta from PC=94 = 64 = 0x40)
             #xE9 #x40 #x00 #x00 #x00                   ; 89: jmp pit_normal
             ;; no_defer (byte 94): SELF-RE-ARM (header point (c)) — rcx
             ;; still = 0x10000C70 here.
             #x48 #xC7 #x01 #xD0 #x07 #x00 #x00         ; 94: mov qword [rcx], 2000
             ;; Armed handler?
             #x48 #x8B #x04 #x25 #x80 #x01 #x00 #x10    ; 101: mov rax, [0x10000180]
             #x48 #x85 #xC0                             ; 109: test rax, rax
             ;; jz SHORT deadline_rescue (target 127; delta from PC=114 = 13 = 0x0D)
             #x74 #x0D                                  ; 112: jz deadline_rescue
             ;; SAFEPOINT REQUEST (header point (f)): INCREMENT the pending
             ;; count; the YIELD check at every loop back-edge consumes it
             ;; and longjmps at a consistent point (two-tier: corpus-region
             ;; yields consume immediately, runtime-region yields only at
             ;; count>=3 — see emit-yield-longjmp-stub).  NO ISR-side
             ;; longjmp when a handler is armed.
             #x48 #xFF #x04 #x25 #x30 #x0D #x00 #x10    ; 114: inc qword [0x10000D30]
             ;; jmp NEAR pit_normal (delta from PC=127 = 31 = 0x1F)
             #xE9 #x1F #x00 #x00 #x00                   ; 122: jmp pit_normal
             ;; deadline_rescue (byte 127) — header point (d): drained
             ;; stack at deadline expiry.  If the per-file rescue frame is
             ;; armed with budget, jump into the #PF handler's rescue
             ;; block at +0x820+192 (rel32 = 0x8E0 - (0xA00+158) = -446);
             ;; else fall to pit_normal (silent expiry as designed).
             #x48 #x8B #x04 #x25 #x68 #x0D #x00 #x10    ; 127: mov rax, [0x10000D68]
             #x48 #x85 #xC0                             ; 135: test rax, rax
             #x74 #x12                                  ; 138: jz pit_normal(158) rel8=18
             #x48 #x8B #x0C #x25 #x90 #x0D #x00 #x10    ; 140: mov rcx, [0x10000D90]
             #x48 #x85 #xC9                             ; 148: test rcx, rcx
             #x74 #x05                                  ; 151: jz pit_normal(158) rel8=5
             #xE9 #x42 #xFE #xFF #xFF                   ; 153: jmp pf_rescue (rel32 -446)
             ;; pit_normal (byte 158):
             #x5A                                       ; 158: pop rdx
             #x59                                       ; 159: pop rcx
             #x58                                       ; 160: pop rax
             #x48 #x81 #x4C #x24 #x10 #x00 #x02 #x00 #x00  ; 161: or qword [rsp+16], 0x200
             #x48 #xCF                                  ; 170: iretq
             )))
      ;; Write the ISR bytes at +x64-idt-addr+ +0xA00.
      (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF)
      (mvm-emit-u32 buf deadline-isr-addr) (mvm-emit-u32 buf 0)
      (dotimes (i (length deadline-bytes))
        (cond
          ((< i 128)
           (mvm-emit-byte buf #xC6)
           (mvm-emit-byte buf #x47)
           (mvm-emit-byte buf i)
           (mvm-emit-byte buf (aref deadline-bytes i)))
          (t
           (mvm-emit-byte buf #xC6)
           (mvm-emit-byte buf #x87)
           (mvm-emit-u32  buf i)
           (mvm-emit-byte buf (aref deadline-bytes i)))))
      ;; Repatch IDT entry 0x20 (PIT timer) to point at +x64-idt-addr+ +0xA00.
      (let* ((eaddr (+ idt-base (* #x20 16)))
             (off-lo (logand deadline-isr-addr #xFFFF))
             (off-mid (logand (ash deadline-isr-addr -16) #xFFFF))
             (off-hi (logand (ash deadline-isr-addr -32) #xFFFFFFFF)))
        (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF)
        (mvm-emit-u32 buf eaddr) (mvm-emit-u32 buf 0)
        (mvm-emit-byte buf #xB8)
        (mvm-emit-u32 buf (logior off-lo (ash selector 16)))
        (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x07)
        (mvm-emit-byte buf #xB8)
        (mvm-emit-u32 buf (logior (ash type-attr 8) (ash off-mid 16)))
        (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x04)
        (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x08)
        (mvm-emit-u32 buf off-hi)
        (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x0C)
        (mvm-emit-u32 buf 0)))

    ;; ============================================================
    ;; Exception-recovery handler for #GP (13) and #PF (14).
    ;; Mirrors AArch64 sync-exception entry-4: if a handler-case is
    ;; armed (slot 0x10000180 != 0), restore SP/RBP/RIP from
    ;; 0x10000180/188/190 and IRETQ with RAX = T (#xDEAD1009).  If not
    ;; armed, HLT loop.  Clears slot 0x10000180 before IRETQ so a
    ;; subsequent fault without a re-armed handler-case takes the
    ;; halt path instead of resuming on stale state.
    ;;
    ;; Handler bytes at +x64-idt-addr+ +0x820 (58 bytes):
    ;;   48 83 C4 08              add rsp, 8   (pop CPU-pushed error code)
    ;;   48 B9 ...........        mov rcx, 0x10000180
    ;;   48 8B 01                 mov rax, [rcx]            ; saved RSP
    ;;   48 85 C0                 test rax, rax
    ;;   74 21                    jz halt (+33)
    ;;   48 8B 69 08              mov rbp, [rcx+8]          ; saved RBP
    ;;   48 8B 51 10              mov rdx, [rcx+16]         ; saved RIP -> rdx
    ;;   48 C7 01 00 00 00 00     mov qword [rcx], 0        ; clear slot 180
    ;;   48 89 C4                 mov rsp, rax              ; switch to saved stack
    ;;   68 02 02 00 00           push 0x202                ; RFLAGS (IF set)
    ;;   6A 10                    push 0x10                 ; CS = kernel selector
    ;;   52                       push rdx                  ; RIP
    ;;   B8 09 10 AD DE           mov eax, 0xDEAD1009       ; T sentinel
    ;;   48 CF                    iretq
    ;;   F4                       hlt                       ; halt:
    ;;   EB FD                    jmp halt
    (let* ((sigsegv-isr-addr (+ idt-base #x820))
           (sg-bytes
            ;; 150-byte handler with INLINE per-fork handler-stack pop:
            ;; before iretq, walks the depth counter at 0x10000400 and
            ;; copies frame[depth-1] back into slot 0x10000180/188/190
            ;; (or zero-fills if depth==0).  Subsequent faults during
            ;; the recovered handler-clause body then see the OUTER
            ;; handler-case instead of "no handler", which previously
            ;; caused a clean halt after 2-3 nested faults.
            ;; Epilogue at byte 129 onwards uses STI+JMP instead of
            ;; pushing 3 quads + IRETQ.  IRETQ in 64-bit mode pops 5
            ;; quadwords unconditionally (RIP, CS, RFLAGS, RSP, SS),
            ;; but the original handler only pushed 3 — IRETQ then
            ;; popped RSP and SS from undefined memory above the
            ;; saved-stack region, corrupting state on resume.  With
            ;; STI+JMP, we use the RSP we just set (mov rsp, rax) and
            ;; jump directly to the saved RIP (in RDX) with IF=1.
            ;; Layout shifts: halt now at byte 140 (was 147), so the
            ;; "no handler armed" jz at byte 20-21 targets 0x76 (was
            ;; 0x7D).
            ;; 2026-07-09 32-BYTE-FRAME UPDATE: the handler-stack frames grew
            ;; from 24 to 32 bytes (RSP/RBP/IP/RBX — see emit-handler-helpers
            ;; in translate-x64.lisp, commit b45987b) but this hand-coded
            ;; inline pop still used stride 24 and never touched the RBX
            ;; slot.  Every recovery then repopulated slot 0x10000180 from
            ;; MISALIGNED frame offsets — an RBX slot holding NIL landed in
            ;; the RSP slot, and the NEXT longjmp switched to RSP=0xDEAD0001
            ;; (the bare-metal ANSI nunion cascade / halt-at-13621 class).
            ;; Now: restore RBX from the target frame ([rcx+24], mirroring
            ;; TRAP #x0511), pop with stride 32 incl. the 4th quad, and
            ;; zero-fill all four slots.
            ;; 2026-07-09 HANDLER-STACK HARDENING: this is a longjmp path,
            ;; so it zeroes the live-overflow word [0x10000D20] (12 bytes
            ;; inserted at old offset 38) before the inline pop — the
            ;; longjmp unwinds past ALL capped (strictly inner) setjmp
            ;; frames whose CLEAR-HANDLER absorbs must be discarded (see
            ;; emit-handler-helpers, translate-x64.lisp).  Byte offsets:
            ;; 2026-07-09 NO-HANDLER RESCUE: when NO handler-case is armed
            ;; ([0x10000180]==0 — the drained-stack end state), the old code
            ;; HALTED the machine, killing the whole sequential ANSI run.
            ;; Now it first checks the per-file rescue frame the runner's
            ;; fork-file arms at #x10000D68..D80 (a copy of fork-file's own
            ;; handler-case setjmp frame): if armed AND the rescue budget
            ;; [0x10000D90] is non-zero, reset the handler-stack state
            ;; (depth/overflow/flag/[188..198]) and longjmp there — the
            ;; file is recorded as a FILE-WEDGE and the run continues,
            ;; which is exactly Linux's dead-fork + parent-continues
            ;; behavior.  The rescue is MULTI-SHOT with a per-file budget
            ;; (fork-file arms ~50): the corrupted-condition class (e.g.
            ;; the gcd/dpb band's test 13621) faults AGAIN in the landing
            ;; dispatch/clause, so a one-shot died before printing the
            ;; wedge; the budget lets it bounce until the clause completes
            ;; while still guaranteeing termination (budget=0 → halt).
            ;; Also captures the faulting RIP: [0x10000CD8] = every fault.  It was
            ;; [0x10000C30], which is main's SELF slot: a fault some HANDLER-CASE
            ;; caught left a code address there, everything that reads the slot took
            ;; it for a thread's window, and the next collection walked a binding
            ;; stack that was none (a PC, 2026-12-27).  Only images whose first
            ;; thread has started (vessel's own FAULT stub) escaped it.
            ;; (read from the interrupt frame — works for #UD entry at +4
            ;; too since #UD pushes no error code), [0x10000C60] = the RIP
            ;; of the most recent rescue-path fault.
            ;;   0 add rsp,8 | 4 mov rax,[rsp] | 8 mov [C30],rax
            ;;   16 mov rcx,0x10000180 | 26 mov rax,[rcx] | 29 test
            ;;   32 jz(rel32) rescue(192) | 38 mov rbp,[rcx+8]
            ;;   42 mov rdx,[rcx+16] | 46 mov rbx,[rcx+24]
            ;;   50 jmp 358, *X64-FAULT-TAIL* ([0x10000D20]=0, the pending fault) | 62 mov r10,[0x400]
            ;;   70 test | 73 jz zero_fill(146) | 75 dec r10 | 78 mov [0x400],r10
            ;;   86 imul r11,r10,32 | 90 add r11,0x10000408 | 97.. 4-quad copy
            ;;   144 jmp epilogue(181) | 146 zero_fill (4 slots)
            ;;   181 mov rsp,rax | 184 mov eax,T | 189 sti | 190 jmp rdx
            ;;   192 rescue: [C60]=[CD8]; rax=[D68]; jz halt; rcx=[D90];
            ;;     jz halt; dec rcx; [D90]=rcx; rbp=[D70]; rdx=[D78];
            ;;     rbx=[D80]; [400]=0; [D20]=0; [D28]=0;
            ;;     [188]=[190]=[198]=0; jmp epilogue
            ;;   346 halt: hlt; jmp halt
            #(#x48 #x83 #xC4 #x08                       ; 0: add rsp, 8
              #x48 #x8B #x04 #x24                       ; 4: mov rax, [rsp] (faulting RIP)
              #x48 #x89 #x04 #x25 #xD8 #x0C #x00 #x10   ; 8: mov [0x10000CD8], rax
              #x48 #xB9 #x80 #x01 #x00 #x10 #x00 #x00 #x00 #x00 ; 16: mov rcx, 0x10000180
              #x48 #x8B #x01                            ; 26: mov rax, [rcx]
              #x48 #x85 #xC0                            ; 29: test rax, rax
              #x0F #x84 #x9A #x00 #x00 #x00             ; 32: jz rescue(192) rel=154
              #x48 #x8B #x69 #x08                       ; 38: mov rbp, [rcx+8]
              #x48 #x8B #x51 #x10                       ; 42: mov rdx, [rcx+16]
              #x48 #x8B #x59 #x18                       ; 46: mov rbx, [rcx+24]
              #xE9 #x2F #x01 #x00 #x00                  ; 50: jmp 358 (the pending fault, then back to 62)
              #x90 #x90 #x90 #x90 #x90 #x90 #x90        ; 55: nop
              #x4C #x8B #x14 #x25 #x00 #x04 #x00 #x10   ; 62: mov r10, [0x10000400]
              #x4D #x85 #xD2                            ; 70: test r10, r10
              #x74 #x47                                 ; 73: jz zero_fill(146) rel8=71
              #x49 #xFF #xCA                            ; 75: dec r10
              #x4C #x89 #x14 #x25 #x00 #x04 #x00 #x10   ; 78: mov [0x10000400], r10
              #x4D #x6B #xDA #x20                       ; 86: imul r11, r10, 32
              #x49 #x81 #xC3 #x08 #x04 #x00 #x10        ; 90: add r11, 0x10000408
              #x4D #x8B #x13                            ; 97: mov r10, [r11]
              #x4C #x89 #x14 #x25 #x80 #x01 #x00 #x10   ; 100: mov [0x10000180], r10
              #x4D #x8B #x53 #x08                       ; 108: mov r10, [r11+8]
              #x4C #x89 #x14 #x25 #x88 #x01 #x00 #x10   ; 112: mov [0x10000188], r10
              #x4D #x8B #x53 #x10                       ; 120: mov r10, [r11+16]
              #x4C #x89 #x14 #x25 #x90 #x01 #x00 #x10   ; 124: mov [0x10000190], r10
              #x4D #x8B #x53 #x18                       ; 132: mov r10, [r11+24]
              #x4C #x89 #x14 #x25 #x98 #x01 #x00 #x10   ; 136: mov [0x10000198], r10
              #xEB #x23                                 ; 144: jmp epilogue(181) rel8=35
              #x4D #x31 #xD2                            ; 146: zero_fill: xor r10, r10
              #x4C #x89 #x14 #x25 #x80 #x01 #x00 #x10   ; 149: mov [0x10000180], r10
              #x4C #x89 #x14 #x25 #x88 #x01 #x00 #x10   ; 157: mov [0x10000188], r10
              #x4C #x89 #x14 #x25 #x90 #x01 #x00 #x10   ; 165: mov [0x10000190], r10
              #x4C #x89 #x14 #x25 #x98 #x01 #x00 #x10   ; 173: mov [0x10000198], r10
              #x48 #x89 #xC4                            ; 181: epilogue: mov rsp, rax
              #xB8 #x09 #x10 #xAD #xDE                  ; 184: mov eax, 0xDEAD1009
              #xFB                                      ; 189: sti
              #xFF #xE2                                 ; 190: jmp rdx
              ;; rescue (byte 192):
              #x48 #x8B #x04 #x25 #xD8 #x0C #x00 #x10   ; 192: mov rax, [0x10000CD8]
              #x48 #x89 #x04 #x25 #x60 #x0C #x00 #x10   ; 200: mov [0x10000C60], rax
              #x48 #x8B #x04 #x25 #x68 #x0D #x00 #x10   ; 208: mov rax, [0x10000D68]
              #x48 #x85 #xC0                            ; 216: test rax, rax
              #x74 #x7D                                 ; 219: jz halt(346) rel8=125
              #x48 #x8B #x0C #x25 #x90 #x0D #x00 #x10   ; 221: mov rcx, [0x10000D90] (budget)
              #x48 #x85 #xC9                            ; 229: test rcx, rcx
              #x74 #x70                                 ; 232: jz halt(346) rel8=112
              #x48 #xFF #xC9                            ; 234: dec rcx
              #x48 #x89 #x0C #x25 #x90 #x0D #x00 #x10   ; 237: mov [0x10000D90], rcx
              #x48 #x8B #x2C #x25 #x70 #x0D #x00 #x10   ; 245: mov rbp, [0x10000D70]
              #x48 #x8B #x14 #x25 #x78 #x0D #x00 #x10   ; 253: mov rdx, [0x10000D78]
              #x48 #x8B #x1C #x25 #x80 #x0D #x00 #x10   ; 261: mov rbx, [0x10000D80]
              #x48 #xC7 #x04 #x25 #x00 #x04 #x00 #x10 #x00 #x00 #x00 #x00 ; 269: depth=0
              #x48 #xC7 #x04 #x25 #x20 #x0D #x00 #x10 #x00 #x00 #x00 #x00 ; 281: overflow=0
              #x48 #xC7 #x04 #x25 #x28 #x0D #x00 #x10 #x00 #x00 #x00 #x00 ; 293: in-transition=0
              #x48 #xC7 #x04 #x25 #x88 #x01 #x00 #x10 #x00 #x00 #x00 #x00 ; 305: [188]=0
              #x48 #xC7 #x04 #x25 #x90 #x01 #x00 #x10 #x00 #x00 #x00 #x00 ; 317: [190]=0
              #x48 #xC7 #x04 #x25 #x98 #x01 #x00 #x10 #x00 #x00 #x00 #x00 ; 329: [198]=0
              #xE9 #x5B #xFF #xFF #xFF                  ; 341: jmp epilogue(181) rel=-165
              ;; halt (byte 346):
              #xF4
              #xEB #xFD)))
      ;; MODUS_FAULT_SPIN=1 (diagnostic): the no-handler halt above becomes a spin,
      ;; so a host that can only see CPU load tells a CPU FAULT (100%) from a Lisp
      ;; (halt) (0.6%).  Same 3 bytes, so every relative target above is unchanged.
      (when (equal #+sbcl (sb-ext:posix-getenv "MODUS_FAULT_SPIN") #-sbcl nil "1")
        (format t "~&;; x64 fault ISR: no-handler halt SPINS~%")
        (setq sg-bytes (copy-seq sg-bytes))
        (setf (aref sg-bytes 346) #xEB (aref sg-bytes 347) #xFE (aref sg-bytes 348) #x90)
        (setq sg-bytes (concatenate 'vector sg-bytes (make-list 9 :initial-element #x90))))
      (unless (/= (aref sg-bytes 346) #xF4)          ; MODUS_FAULT_SPIN's spin stays a spin
        (setq sg-bytes (concatenate 'vector (subseq sg-bytes 0 346) *x64-panic-jump*)))
      (assert (= (length sg-bytes) 358))
      (setq sg-bytes (concatenate 'vector sg-bytes *x64-fault-tail*))
      (assert (<= (+ #x820 (length sg-bytes)) #xA00))     ; the timer ISR is next
      ;; THE FRAME BASE of the inline pop (byte 90's add r11, imm32: its imm32 is
      ;; bytes 93..96): translate-x64's X64-BARE-HSTACK-BASE, whose rule is decided
      ;; here again because this file is read before the translator's package exists.
      ;; This entry is bare metal by construction, and no SNP guest's: 0x0FD00000.
      (assert (and (= (aref sg-bytes 90) #x49) (= (aref sg-bytes 91) #x81) (= (aref sg-bytes 92) #xC3)))
      (setq sg-bytes (copy-seq sg-bytes))
      (dotimes (k 4) (setf (aref sg-bytes (+ 93 k)) (ldb (byte 8 (* 8 k)) #x0FD00000)))
      ;; mov rdi, sigsegv-isr-addr
      (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF)
      (mvm-emit-u32 buf sigsegv-isr-addr) (mvm-emit-u32 buf 0)
      ;; For each byte i in sg-bytes: mov byte [rdi+i], imm8.
      ;; i<128: disp8 (C6 47 disp8 imm8).
      ;; i>=128: disp32 (C6 87 disp32 imm8) — signed disp8 would wrap negative.
      (dotimes (i (length sg-bytes))
        (cond
          ((< i 128)
           (mvm-emit-byte buf #xC6)
           (mvm-emit-byte buf #x47)
           (mvm-emit-byte buf i)
           (mvm-emit-byte buf (aref sg-bytes i)))
          (t
           (mvm-emit-byte buf #xC6)
           (mvm-emit-byte buf #x87)
           (mvm-emit-u32  buf i)
           (mvm-emit-byte buf (aref sg-bytes i)))))

      ;; Write IDT entries 13 (#GP) and 14 (#PF) pointing at our handler,
      ;; and entry 6 (#UD) at its own few bytes in *X64-FAULT-TAIL*, which go on at
      ;; handler+4 — #UD pushes NO error code, so it skips the leading `add rsp,8`.  Without entry 6, every #UD (e.g.
      ;; SSE-before-OSFXSR historically, or garbage-byte execution) took a
      ;; #UD -> #GP(IDT-miss) double-hop through the recovery path.
      ;; Same encoding pattern as vector 0x20 above.
      ;; MODUS_DF_GATE=1 (diagnostic): gate #DF (vector 8) even with the stack guard
      ;; OFF.  Guard-off gates only 6/13/14, so a double fault -- a fault taken while
      ;; delivering another, e.g. a #PF whose handler faults again -- has NO gate and
      ;; escalates to a TRIPLE fault: the vCPU shuts down, the host sees running=1 at
      ;; ~0.6% CPU, and no probe in the image can ever report it.  With the gate in,
      ;; the #DF reaches the recovery ISR, which (MODUS_FAULT_SPIN=1) spins at 100%.
      (dolist (vec (if (or *x64-stack-guard*
                           (equal #+sbcl (sb-ext:posix-getenv "MODUS_DF_GATE") #-sbcl nil "1"))
                       '(6 8 13 14) '(6 13 14)))
        (let* ((eoff (* vec 16))
               (eaddr (+ idt-base eoff))
               (target (if (= vec 6) (+ sigsegv-isr-addr +x64-fault-ud-entry+) sigsegv-isr-addr))
               ;; THE STACK GUARD: #DF, #GP and #PF run on IST1 (the TSS below), so a fault AT
               ;; the guard -- a stack overflow -- has a stack to be handled on
               (ist (if (and *x64-stack-guard* (member vec '(8 13 14))) 1 0))
               (off-lo (logand target #xFFFF))
               (off-mid (logand (ash target -16) #xFFFF))
               (off-hi (logand (ash target -32) #xFFFFFFFF)))
          ;; mov rdi, eaddr
          (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF)
          (mvm-emit-u32 buf eaddr) (mvm-emit-u32 buf 0)
          ;; Word 0: offset_lo + selector
          (mvm-emit-byte buf #xB8)
          (mvm-emit-u32 buf (logior off-lo (ash selector 16)))
          (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x07)
          ;; Word 1: type_attr + offset_mid
          (mvm-emit-byte buf #xB8)
          (mvm-emit-u32 buf (logior ist (ash type-attr 8) (ash off-mid 16)))
          (mvm-emit-byte buf #x89) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x04)
          ;; Word 2: offset_hi
          (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x08)
          (mvm-emit-u32 buf off-hi)
          ;; Word 3: reserved = 0
          (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x0C)
          (mvm-emit-u32 buf 0))))

    (when *x64-stack-guard* (emit-x64-stack-guard buf))

    ;; === Load IDTR ===
    ;; IDTR format: [limit:16 | base:64] at a scratch location
    ;; Use stack for IDTR descriptor
    ;; lidt [rsp-10] after writing limit+base there
    ;; sub rsp, 16
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x83)
    (mvm-emit-byte buf #xEC) (mvm-emit-byte buf #x10)
    ;; mov word [rsp], limit (48*16-1 = 767)
    (mvm-emit-byte buf #x66) (mvm-emit-byte buf #xC7)
    (mvm-emit-byte buf #x04) (mvm-emit-byte buf #x24)
    (mvm-emit-u16 buf (1- (* 48 16)))
    ;; mov qword [rsp+2], idt-base
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xC7)
    (mvm-emit-byte buf #x44) (mvm-emit-byte buf #x24) (mvm-emit-byte buf #x02)
    (mvm-emit-u32 buf idt-base)
    ;; Also need high 4 bytes of base = 0
    (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x44)
    (mvm-emit-byte buf #x24) (mvm-emit-byte buf #x06)
    (mvm-emit-u32 buf 0)
    ;; lidt [rsp]
    (mvm-emit-byte buf #x0F) (mvm-emit-byte buf #x01)
    (mvm-emit-byte buf #x1C) (mvm-emit-byte buf #x24)
    ;; add rsp, 16  (restore stack)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #x83)
    (mvm-emit-byte buf #xC4) (mvm-emit-byte buf #x10)
    ;; Zero handler-case state + handler-stack depth + deadline counter
    ;; BEFORE enabling interrupts.  On Linux the fork-time BSS is
    ;; zeroed; bare-metal has no such guarantee — leftover memory
    ;; could fake a handler-case armed (slot 180 != 0) or a non-empty
    ;; handler-stack (depth > 0), causing the first IRQ-longjmp or
    ;; CLEAR-HANDLER to read a fictional frame.
    ;; Zero qword [0x10000180]: mov rdi, addr; mov qword [rdi], 0
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF)
    (mvm-emit-u32 buf #x10000180) (mvm-emit-u32 buf 0)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x07)
    (mvm-emit-u32 buf 0)
    ;; Zero qword [0x10000188]: mov qword [rdi+8], 0
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x08)
    (mvm-emit-u32 buf 0)
    ;; Zero qword [0x10000190]: mov qword [rdi+16], 0
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x47) (mvm-emit-byte buf #x10)
    (mvm-emit-u32 buf 0)
    ;; Zero qword [0x10000400] (handler-stack depth)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF)
    (mvm-emit-u32 buf #x10000400) (mvm-emit-u32 buf 0)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x07)
    (mvm-emit-u32 buf 0)
    ;; Zero the handler-stack hardening/diag slots at 0x10000D00..0x10000D78:
    ;;   D00 capped-push count (diag) | D08 max-depth watermark (diag)
    ;;   D10 pop-at-empty count (diag) | D18 deferred-deadline count (diag)
    ;;   D20 live-overflow (balanced cap) | D28 in-transition flag
    ;;   D40..D60 fork-file entry snapshot | D68..D80 no-handler rescue frame
    ;; D68 = 0 is CRITICAL: it's the rescue-armed flag — firmware garbage
    ;; there would send a pre-fork-file no-handler fault to a garbage
    ;; address.  (D80 is only read when D68 is armed, so it can stay.)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF)
    (mvm-emit-u32 buf #x10000D00) (mvm-emit-u32 buf 0)
    (dolist (off '(#x00 #x08 #x10 #x18 #x20 #x28 #x30 #x40 #x48 #x50 #x58 #x60 #x68 #x70 #x78))
      ;; mov qword [rdi+off], 0
      (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x47)
      (mvm-emit-byte buf off)
      (mvm-emit-u32 buf 0))
    ;; Zero qword [0x10000C70] (deadline counter)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xBF)
    (mvm-emit-u32 buf #x10000C70) (mvm-emit-u32 buf 0)
    (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x07)
    (mvm-emit-u32 buf 0)
    ;; STI — enable interrupts so the deadline-aware PIT ISR (+x64-idt-addr+ +0xA00)
    ;; can fire and longjmp out of infinite-loop tests.  In the original
    ;; boot, IRQs stayed disabled and Lisp used (sti-hlt) at idle points
    ;; only.  For ANSI testing the timer must fire throughout each test.
    ;; MODUS_X64_NO_STI=1 (A/B knob): leave IRQs masked for the whole run --
    ;; no PIT tick ever lands on a Lisp stack.  io-delay on the CL image is a
    ;; RAM-read loop and halt is HLT, so nothing needs the timer.
    ;; Hardware randomness for Lisp.
    (emit-x64-rdrand-routine buf)
    (unless (equal (sb-ext:posix-getenv "MODUS_X64_NO_STI") "1")
      (mvm-emit-byte buf #xFB)))   ; sti
  )

;;; RDRAND FOR LISP.  There is no RDRAND primitive in the MVM; instead the boot
;;; writes a 27-byte routine at +X64-RDRAND-ADDR+ and a TAGGED (|3) pointer to it
;;; at +X64-RDRAND-FN-WORD+, the way the SNP stub publishes its VMGEXIT routine,
;;; so Lisp calls it with an ordinary FUNCALL.  The routine returns a fixnum of
;;; 32 random bits, or NIL when RDRAND failed ten times in a row.  The word is
;;; written 0 when CPUID.1:ECX[30] says there is no RDRAND (a Sandy Bridge, or a
;;; hypervisor that hides it: an SNP guest must then refuse to make keys).
(defconstant +x64-rdrand-addr+    #x1D000 "free low RAM above the SNP secrets copy at 0x1C000")
(defconstant +x64-rdrand-fn-word+ #x1D100)
(defparameter *x64-rdrand-routine*
  '(#x51                          ;  0: push rcx
    #xB9 #x0A #x00 #x00 #x00      ;  1: mov ecx,10
    #x0F #xC7 #xF0                ;  6: rdrand eax  (zero-extends into rax)
    #x72 #x0B                     ;  9: jc ok (0x16)
    #xFF #xC9                     ;  B: dec ecx
    #x75 #xF7                     ;  D: jnz 6
    #xB8 #x01 #x00 #xAD #xDE      ;  F: mov eax, NIL
    #x59 #xC3                     ; 14: pop rcx ; ret
    #x48 #xD1 #xE0                ; 16: ok: shl rax,1  (tag as a fixnum)
    #x59 #xC3                     ; 19: pop rcx ; ret
    #x90))                        ; pad to a whole dword
(defun emit-x64-rdrand-routine (buf)
  (flet ((b (&rest xs) (dolist (x xs) (mvm-emit-byte buf x)))
         (store64-imm (addr imm32)                       ; mov qword [addr32], simm32
           (mvm-emit-byte buf #x48) (mvm-emit-byte buf #xC7) (mvm-emit-byte buf #x04)
           (mvm-emit-byte buf #x25) (mvm-emit-u32 buf addr) (mvm-emit-u32 buf imm32)))
    (b #x53 #x51 #x52)                                   ; push rbx rcx rdx
    (store64-imm +x64-rdrand-fn-word+ 0)
    (b #xB8) (mvm-emit-u32 buf 1) (b #x31 #xC9)          ; mov eax,1 ; xor ecx,ecx
    (b #x0F #xA2)                                        ; cpuid
    (b #x0F #xBA #xE1 30)                                ; bt ecx,30
    (let* ((code *x64-rdrand-routine*)
           (n (ceiling (length code) 4))
           (body-len (+ (* n 11) 12)))                   ; n x (mov dword [a],imm32) + pointer store
      (assert (<= body-len 127))
      (b #x73 body-len)                                  ; jnc skip
      (dotimes (i n)                                     ; mov dword [addr+4i], 4 code bytes
        (b #xC7 #x04 #x25) (mvm-emit-u32 buf (+ +x64-rdrand-addr+ (* 4 i)))
        (dotimes (k 4) (b (or (nth (+ (* 4 i) k) code) #x90))))
      (store64-imm +x64-rdrand-fn-word+ (logior +x64-rdrand-addr+ 3)))
    (b #x5A #x59 #x5B)))                                 ; skip: pop rdx rcx rbx

(defun emit-x64-ap-trampoline (buf)
  "Emit AP (Application Processor) startup trampoline for SMP.
   This code runs in real mode at a low physical address,
   transitions through protected mode to long mode,
   then jumps to the AP entry point."
  ;; Real mode → protected mode → long mode → ap-entry
  ;; The trampoline is copied to physical address 0x8000
  ;; AP processors start here after INIT-SIPI-SIPI
  (dotimes (i 512)
    (mvm-emit-byte buf #x90)))  ; Placeholder

;;; ============================================================
;;; x86-64 Platform Initialization
;;; ============================================================

(defun x64-init-serial (port)
  "Generate code to initialize a serial port (COM1 = 0x3F8).
   Returns a list of (port value) pairs for OUT instructions."
  (let ((base port))
    (list
     ;; Disable interrupts
     (cons (+ base 1) #x00)
     ;; Enable DLAB
     (cons (+ base 3) #x80)
     ;; Set baud rate divisor = 1 (115200 baud)
     (cons (+ base 0) #x01)
     (cons (+ base 1) #x00)
     ;; 8N1 (8 bits, no parity, 1 stop bit)
     (cons (+ base 3) #x03)
     ;; Enable FIFO
     (cons (+ base 2) #xC7)
     ;; RTS/DSR set
     (cons (+ base 4) #x0B))))

(defun x64-init-lapic ()
  "Generate LAPIC initialization sequence for the BSP.
   The LAPIC is memory-mapped at 0xFEE00000."
  ;; Spurious interrupt vector: 0xFF, enable LAPIC
  ;; Timer: periodic mode, vector 0x40
  ;; Divide configuration: divide by 16
  '((:lapic-svr   . #xFEE000F0)
    (:lapic-timer  . #xFEE00320)
    (:lapic-divide . #xFEE003E0)
    (:lapic-count  . #xFEE00380)))

;;; ============================================================
;;; x86-64 Interrupt Handling
;;; ============================================================

(defun x64-idt-entry (vector handler-addr ist dpl)
  "Create an IDT entry for the given vector.
   Returns an 16-byte IDT gate descriptor."
  (let ((offset-low (logand handler-addr #xFFFF))
        (offset-mid (logand (ash handler-addr -16) #xFFFF))
        (offset-high (logand (ash handler-addr -32) #xFFFFFFFF))
        (selector #x08)  ; 64-bit code segment
        (type-attr (logior #x8E (ash dpl 5))))  ; Present, interrupt gate
    (list offset-low selector ist type-attr offset-mid offset-high 0)))

;;; ============================================================
;;; x86-64 SMP (Symmetric Multi-Processing)
;;; ============================================================

(defun x64-init-smp-sequence ()
  "Return the SMP initialization sequence for x86-64.
   Uses INIT-SIPI-SIPI protocol:
   1. Send INIT IPI to all APs
   2. Wait 10ms
   3. Send SIPI with trampoline address
   4. Wait 200us
   5. Send SIPI again (some CPUs need two)
   6. APs start executing trampoline"
  '(:init-ipi :wait-10ms :sipi :wait-200us :sipi))

(defun x64-percpu-layout ()
  "Return the per-CPU structure layout for x86-64.
   Accessed via GS segment base."
  '((:self-ptr     0   8)   ; Pointer to this per-CPU struct
    (:reduction     8   8)   ; Reduction counter (tagged fixnum)
    (:cpu-id       16   8)   ; CPU number (tagged fixnum)
    (:current-actor 24  8)   ; Current actor pointer
    (:obj-alloc    40   8)   ; Per-actor object alloc pointer
    (:obj-limit    48   8)   ; Per-actor object alloc limit
    (:idle-stack   56   8))) ; Idle stack top for this CPU

;;; ============================================================
;;; x86-64 Boot Integration
;;; ============================================================

(defun x64-boot-descriptor ()
  "Return the x86-64 boot descriptor for image building"
  (list :arch :x86-64
        :multiboot-header-fn #'emit-x64-multiboot-header
        :boot32-fn #'emit-x64-boot32
        :kernel64-entry-fn #'emit-x64-kernel64-entry
        :ap-trampoline-fn #'emit-x64-ap-trampoline
        :serial-init-fn #'x64-init-serial
        :smp-sequence-fn #'x64-init-smp-sequence
        :percpu-layout-fn #'x64-percpu-layout
        :load-addr +x64-kernel-load-addr+
        :stack-top (x64-effective-stack-top)
        :cons-base +x64-cons-base+
        :general-base +x64-general-base+))
