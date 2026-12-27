;;;; boot-linux-riscv32.lisp — Linux RISC-V 32 (RV32) ELF entry for Modus
;;;;
;;;; The 32-bit sibling of boot-linux-riscv.lisp.  Same syscall ABI (RISC-V uses
;;;; the asm-generic numbering at both widths, so read/write/exit are 63/64/93
;;;; here exactly as on RV64), same register conventions, same translator — the
;;;; differences are ELF CLASS, pointer width, and the stack layout argc/argv
;;;; arrive in.
;;;;
;;;; WHY RV32 AT ALL.  RV64 is what servers and QEMU virt run.  RV32 is what a
;;;; microcontroller runs: GD32VF103, ESP32-C3, CH32V, the SiFive E cores.  The
;;;; whole back end is shared, so the cost of reaching that class of hardware is
;;;; this file plus the width dispatch in translate-riscv.lisp — not a port.
;;;;
;;;; THREE THINGS THAT ARE NOT MERELY "NARROWER" ON RV32, each of which was a
;;;; real bug before it was a comment:
;;;;   1. SLLI's shift-amount field is FIVE bits, not six.  A shamt of 40 (the
;;;;      RV64 mask-to-24-bits distance) sets bit 25, which is funct7 — so it is
;;;;      not a wrong shift, it is a reserved instruction.
;;;;   2. AMOSWAP.D does not exist; funct3 encodes the ACCESS WIDTH.
;;;;   3. An address like #x80000000 is an ordinary RV32 value but is outside
;;;;      signed-32, so RV-EMIT-LI's 64-bit shift-and-add chain would run and
;;;;      build a value the register cannot hold.
;;;; All three are handled in translate-riscv.lisp, keyed off *RISCV-64-BIT*.

(in-package :modus.mvm)

;;; ============================================================
;;; Linux RV32 Constants
;;; ============================================================

(defconstant +linux-riscv32-load-addr+ #x10000
  "ELF load address.  Low, as the 32-bit ports do (boot-linux-arm32.lisp uses
   the same), and above mmap_min_addr (#x10000 by default on Linux).")

(defconstant +linux-riscv32-heap-addr+ #x10000000
  "Heap base — the SAME #x10000000 every other hosted port uses, and that is
   load-bearing rather than tidy: RISCV-SET-LINUX-MODE puts the convention slots
   at #x10000A00, the Cheney metadata block is at #x10000040, and the compiler
   bakes +MV-COUNT-ADDR+ in as a literal.  Moving the heap on this port means
   moving all three, so it does not move.

   It also has to stay below 2^30.  A MEM-REF address travels as a TAGGED
   fixnum, and a 4-byte word gives 30 fixnum bits — the same ceiling that makes
   i386 read its argv out of a staged BSS copy rather than off the live stack
   at #x40800390.  #x10000000 plus this heap tops out at #x18400000, well
   inside it; a heap at #x40000000 would be unaddressable by construction.")

(defconstant +linux-riscv32-heap-size+ #xF800000
  "The LARGEST heap: 248 MB, ending (with the guard) at #x1FC00000 -- just under #x20000000, the
   first address a 30-bit tagged fixnum cannot carry to a MEM-REF.

   The image chooses its size at startup, as hosted arm32, 68k and PowerPC do:
   --dynamic-space-size N[KB|MB|GB] (SBCL's flag, MB when unsuffixed), else half of physical
   RAM (sysinfo(2)), clamped to [+LINUX-RISCV32-HEAP-MIN+, this].  The collector's map stays
   where this size puts it, so its address is still a constant.")
(defconstant +linux-riscv32-heap-min+ #x100000)

;;; ---- Staged argv/envp, below the allocator ----------------------------
;;; qemu-riscv32 puts the initial stack near #x40800000.  A MEM-REF address is a
;;; TAGGED fixnum, and on a 32-bit word that stops at 2^29 - 1, so the Lisp side
;;; cannot read argv off the live stack at all -- the i386 problem exactly.  The
;;; stub therefore copies the whole vector down, in i386's shape: a pointer
;;; array argv[0..n-1], NULL, envp[0..m-1], NULL, and a packed string arena.
(defconstant +linux-riscv32-argv-ptrs+       #x10009000)
(defconstant +linux-riscv32-argv-ptrs-end+   #x1000A000)
(defconstant +linux-riscv32-argv-arena+      #x1000A000)
(defconstant +linux-riscv32-argv-arena-end+  #x1001E000)

(defconstant +linux-riscv32-heap-alloc-start+ #x28000
  "Where the bump allocator starts, as an offset into the heap.  #x28000, above
   the fixed runtime block (#x0000-#x0FFF), the CLI scratch pages (#x1000-#x2FFF),
   the staged argv (#x9000-#x1DFFF) and the handler-frame stack (#x20000-#x25FFF,
   +RV-HOSTED-HSTACK-FRAMES-OFFSET+) -- everything below it is owned by
   something other than the allocator.  (It was #x2000, which was right until
   the CLI needed a staged argv, then #x20000 until the frames moved.)")
(defconstant +linux-riscv32-gc-guard+ #x400000
  "4 MB past the second semispace.  :gc-check tests the alloc pointer against
   the limit WITHOUT knowing the size of the allocation that follows, so a large
   object can overshoot; every other hosted port carries the same guard for the
   same reason (see the i386 B3 defect in CLAUDE.md).")

;;; Syscall numbers are the asm-generic ones, IDENTICAL to RV64.  222 is
;;; __NR3264_mmap, which resolves to sys_mmap2 on a 32-bit kernel: its sixth
;;; argument is an offset in PAGES rather than bytes.  We pass 0, so the two
;;; spellings agree and nothing here depends on which one the kernel picked.
(defconstant +rv32-sys-read+   63)
(defconstant +rv32-sys-write+  64)
(defconstant +rv32-sys-exit+   93)
(defconstant +rv32-sys-mmap+   222)
(defconstant +rv32-sys-sysinfo+ 179)

;;; ============================================================
;;; ELF wrapper
;;; ============================================================

(defun wrap-in-elf32-le-riscv (raw-bytes load-addr &key bss-end)
  "ELF32-LE RV32 executable.  Delegates to WRAP-IN-ELF32-LE-I386 with
   e_machine 243 (EM_RISCV) — the only architecture-specific field in an
   ELF32-LE header — for the same reason WRAP-IN-ELF64-LE-RISCV delegates to the
   AArch64 wrapper: the program-header FIELD ORDER differs between ELF32 and
   ELF64 and one copy of it is enough.

   BSS-END is accepted and normally NIL: this port's entry stub mmaps its heap
   with MAP_FIXED before touching any fixed address, so unlike the 64-bit ports
   it does not lean on a demand-zeroed BSS to cover the metadata block."
  (wrap-in-elf32-le-i386 raw-bytes load-addr :bss-end bss-end :machine 243))

;;; ============================================================
;;; Userspace entry stub
;;; ============================================================

(defun emit-linux-riscv32-choose-heap-size (buf)
  "Leave the heap's size in BYTES in s11.  argc is in s2, argv[0] at sp+4.
   --dynamic-space-size first, else half of sysinfo(2)'s RAM; in KB so nothing overflows,
   clamped, rounded to 128 KB.  Clobbers t0-t4, a0 and a7."
  (let ((labels nil) (fixups nil)
        (kmax (ash +linux-riscv32-heap-size+ -10)) (kmin (ash +linux-riscv32-heap-min+ -10))
        (flag "--dynamic-space-size"))
    (labels ((here (name) (push (cons name (rv-current-offset buf)) labels))
             (br (emit a b name)
               (push (list (rv-current-offset buf) name) fixups)
               (funcall emit buf a b 0))
             (jmp (name) (br #'rv-emit-beq +rv-x0+ +rv-x0+ name))
             (at-least (reg k)                    ; REG = max(REG, K), clobbers t1
               (rv-emit-li buf +rv-t1+ k)
               (rv-emit-bgeu buf reg +rv-t1+ 8)
               (rv-emit-mv buf reg +rv-t1+))
             (at-most (reg k)
               (rv-emit-li buf +rv-t1+ k)
               (rv-emit-bgeu buf +rv-t1+ reg 8)
               (rv-emit-mv buf reg +rv-t1+)))
      (rv-emit-li buf +rv-t0+ 1)                          ; i = 1
      (here :top)
      (br #'rv-emit-bge +rv-t0+ +rv-s2+ :no-flag)
      (rv-emit-slli buf +rv-t1+ +rv-t0+ 2)
      (rv-emit-add buf +rv-t1+ +rv-t1+ +rv-sp+)           ; t1 = sp + 4i
      (rv-emit-lw buf +rv-t2+ +rv-t1+ 4)                  ; argv[i]
      (loop for k from 0 to (length flag)
            do (rv-emit-lbu buf +rv-t3+ +rv-t2+ k)
               (rv-emit-li buf +rv-t4+ (if (< k (length flag)) (char-code (char flag k)) 0))
               (br #'rv-emit-bne +rv-t3+ +rv-t4+ :next))
      (rv-emit-addi buf +rv-t4+ +rv-t0+ 1)
      (br #'rv-emit-bge +rv-t4+ +rv-s2+ :no-flag)
      (rv-emit-lw buf +rv-t2+ +rv-t1+ 8)                  ; argv[i+1]
      (rv-emit-li buf +rv-s11+ 0)
      (here :digits)
      (rv-emit-lbu buf +rv-t3+ +rv-t2+ 0)
      (rv-emit-addi buf +rv-t2+ +rv-t2+ 1)
      (rv-emit-addi buf +rv-t3+ +rv-t3+ -48)
      (rv-emit-li buf +rv-t4+ 10)
      (br #'rv-emit-bgeu +rv-t3+ +rv-t4+ :suffix)
      (rv-emit-li buf +rv-t4+ #x100000)                   ; saturate
      (br #'rv-emit-bgeu +rv-s11+ +rv-t4+ :digits)
      (rv-emit-slli buf +rv-t4+ +rv-s11+ 2)
      (rv-emit-add buf +rv-t4+ +rv-t4+ +rv-s11+)          ; 5n
      (rv-emit-slli buf +rv-t4+ +rv-t4+ 1)
      (rv-emit-add buf +rv-s11+ +rv-t4+ +rv-t3+)          ; 10n + d
      (jmp :digits)
      (here :suffix)
      (rv-emit-addi buf +rv-t3+ +rv-t3+ 48)
      (rv-emit-andi buf +rv-t3+ +rv-t3+ #xDF)             ; upper-case it
      (rv-emit-li buf +rv-t4+ 75)                         ; 'K'
      (br #'rv-emit-beq +rv-t3+ +rv-t4+ :have-kb)
      (at-most +rv-s11+ #x1000)                           ; MB or GB: no overflow below
      (rv-emit-slli buf +rv-s11+ +rv-s11+ 10)             ; MB -> KB
      (rv-emit-li buf +rv-t4+ 71)                         ; 'G'
      (br #'rv-emit-bne +rv-t3+ +rv-t4+ :have-kb)
      (rv-emit-slli buf +rv-s11+ +rv-s11+ 9)              ; at least 1 GB / 2: the largest
      (jmp :have-kb)
      (here :next)
      (rv-emit-addi buf +rv-t0+ +rv-t0+ 1)
      (jmp :top)
      ;; ---- no flag: half of RAM.  Preset totalram huge and mem_unit 1, so a failed sysinfo
      ;;      lands on the largest heap.
      (here :no-flag)
      (rv-emit-addi buf +rv-sp+ +rv-sp+ -128)
      (rv-emit-li buf +rv-t1+ #x7FFFFFFF)
      (rv-emit-sw buf +rv-t1+ +rv-sp+ 16)
      (rv-emit-li buf +rv-t1+ 1)
      (rv-emit-sw buf +rv-t1+ +rv-sp+ 52)
      (rv-emit-mv buf +rv-a0+ +rv-sp+)
      (rv-emit-li buf +rv-a7+ +rv32-sys-sysinfo+)
      (rv-emit-ecall buf)
      (rv-emit-lw buf +rv-s11+ +rv-sp+ 16)                ; totalram
      (rv-emit-lw buf +rv-t2+ +rv-sp+ 52)                 ; mem_unit
      (rv-emit-addi buf +rv-sp+ +rv-sp+ 128)
      (rv-emit-li buf +rv-t3+ 1024)
      (br #'rv-emit-bltu +rv-t2+ +rv-t3+ :small-unit)
      (at-most +rv-s11+ #x40000)                          ; units of 1 KB or more: 256 MB of them
      (rv-emit-srli buf +rv-t2+ +rv-t2+ 10)
      (at-most +rv-t2+ #x400)
      (rv-emit-mul buf +rv-s11+ +rv-s11+ +rv-t2+)
      (jmp :half)
      (here :small-unit)
      (rv-emit-srli buf +rv-s11+ +rv-s11+ 10)
      (rv-emit-mul buf +rv-s11+ +rv-s11+ +rv-t2+)
      (here :half)
      (rv-emit-srli buf +rv-s11+ +rv-s11+ 1)
      ;; ---- clamp, round to 128 KB, KB -> bytes ----
      (here :have-kb)
      (at-least +rv-s11+ kmin)
      (at-most +rv-s11+ kmax)
      (rv-emit-srli buf +rv-s11+ +rv-s11+ 7)
      (rv-emit-slli buf +rv-s11+ +rv-s11+ 17)
      (dolist (f fixups)
        (rv-relocate-branch buf (first f) (cdr (assoc (second f) labels)))))))

(defun emit-linux-riscv32-entry (mbuf)
  "Emit the RV32 Linux userspace entry into MBUF (cross.lisp's mvm-buffer).

   Builds an rv-buffer and appends its bytes, exactly as the RV64 stub does, so
   the instruction encoders are the ones the translator and the arch ladder
   exercise rather than a second hand-written copy.  Every load and store goes
   through RV-EMIT-LOAD-WORD / RV-EMIT-STORE-WORD, which are 4-byte here because
   INSTALL-RISCV32-TRANSLATOR has cleared *RISCV-64-BIT* — emitting an LD in a
   stub for a machine with no LD is the failure this indirection prevents.

   On entry SP points at argc, and argv is the array of WORD-sized pointers
   immediately above it — so argv[1] is at [sp+8] on RV32 where the RV64 stub
   reads [sp+16].  That is the one layout difference between the two stubs."
  (let ((buf (make-rv-buffer)))
    ;; --- argc / argv into callee-saved registers that survive an ecall
    (rv-emit-load-word buf +rv-s2+ +rv-sp+ 0)   ; s2 = argc
    (rv-emit-load-word buf +rv-s3+ +rv-sp+ 8)   ; s3 = argv[1]  (2 words up)
    ;; --- mmap FIRST.  The argc slot below is INSIDE this mapping, and this
    ;;     port asks for NO bss, so writing it before the mmap is not merely
    ;;     fragile here (as it was on RV64, which survived on its 896 MB BSS) —
    ;;     it is an immediate SIGSEGV, which is what the ARM32 port measured.
    ;;     s11 = the heap's size, chosen now; an ecall changes a0 only.
    (emit-linux-riscv32-choose-heap-size buf)
    (flet ((mmap ()                               ; a0 the address, a1 the length
             (rv-emit-li buf +rv-a2+ 3)           ; PROT_READ|PROT_WRITE
             (rv-emit-li buf +rv-a3+ #x32)        ; MAP_PRIVATE|ANONYMOUS|FIXED
             (rv-emit-li buf +rv-a4+ -1)          ; fd
             (rv-emit-li buf +rv-a5+ 0)           ; offset (pages for mmap2; 0)
             (rv-emit-li buf +rv-a7+ +rv32-sys-mmap+)
             (rv-emit-ecall buf)))
      ;; The collector's map, past the LARGEST heap and its guard: the copying one's two bitmaps,
      ;; or the in-place one's kind bytes and mark stack.
      (rv-emit-li buf +rv-a0+ (+ +linux-riscv32-heap-addr+ +linux-riscv32-heap-size+
                                 +linux-riscv32-gc-guard+))
      (cond (*rv-inplace-gc*
             (rv-emit-inplace-stack-bytes buf +rv-a1+ +rv-s11+)
             (rv-emit-srli buf +rv-t0+ +rv-s11+ 4)
             (rv-emit-add buf +rv-a1+ +rv-a1+ +rv-t0+))
            (t (rv-emit-li buf +rv-a1+ (* 2 (rv-hosted-bitmap-bytes +linux-riscv32-heap-size+)))))
      (mmap)
      (rv-emit-li buf +rv-a0+ +linux-riscv32-heap-addr+)
      (rv-emit-li buf +rv-a1+ +linux-riscv32-gc-guard+)
      (rv-emit-add buf +rv-a1+ +rv-a1+ +rv-s11+)
      (mmap))
    ;; s4 = heap base AS RETURNED, so a failed mapping shows up as a wild
    ;; pointer rather than as silent writes to an address nobody mapped.
    (rv-emit-mv buf +rv-s4+ +rv-a0+)
    ;; --- argc where the Lisp side looks for it, inside the fresh mapping
    (rv-emit-li buf +rv-t0+ (+ +linux-riscv32-heap-addr+ #x200))
    (rv-emit-sw buf +rv-s2+ +rv-t0+ 0)
    ;; --- THE NIL PAGE: (car nil) and (cdr nil) are plain loads from
    ;;     #xDEAD0000, so it must be mapped and NIL-filled -- as on RV64
    ;;     (boot-linux-riscv.lisp says why at length).
    (rv-emit-li buf +rv-a0+ #xDEAD0000)
    (rv-emit-li buf +rv-a1+ 4096)
    (rv-emit-li buf +rv-a2+ 3)
    (rv-emit-li buf +rv-a3+ #x32)
    (rv-emit-li buf +rv-a4+ -1)
    (rv-emit-li buf +rv-a5+ 0)
    (rv-emit-li buf +rv-a7+ +rv32-sys-mmap+)
    (rv-emit-ecall buf)
    (rv-emit-li buf +rv-t0+ +nil-value+)
    (rv-emit-mv buf +rv-t1+ +rv-a0+)
    (rv-emit-li buf +rv-t2+ 1024)
    (rv-emit-sw buf +rv-t0+ +rv-t1+ 0)            ; loop: 1024 words of NIL
    (rv-emit-addi buf +rv-t1+ +rv-t1+ 4)
    (rv-emit-addi buf +rv-t2+ +rv-t2+ -1)
    (rv-emit-bne buf +rv-t2+ +rv-x0+ -12)
    ;; --- STAGE argv/envp below 2^29 (see +linux-riscv32-argv-ptrs+).
    ;;     t0 = source slot (sp+4 = argv[0]), t1 = destination slot, t2 = arena,
    ;;     t6 = NULL terminators still to copy (argv's, then envp's).  Each copied
    ;;     string gets its arena address in the pointer array.  Stops early,
    ;;     leaving a terminated array, rather than overrun either region.
    (rv-emit-addi buf +rv-t0+ +rv-sp+ 4)
    (rv-emit-li buf +rv-t1+ +linux-riscv32-argv-ptrs+)
    (rv-emit-li buf +rv-t2+ +linux-riscv32-argv-arena+)
    (rv-emit-addi buf +rv-t6+ +rv-x0+ 2)
    (rv-emit-li buf +rv-s5+ (- +linux-riscv32-argv-ptrs-end+ 8))
    (rv-emit-li buf +rv-s6+ (- +linux-riscv32-argv-arena-end+ 4096))
    (let ((top (rv-current-offset buf)))
      (rv-emit-lw buf +rv-t3+ +rv-t0+ 0)                  ; next source pointer
      (rv-emit-addi buf +rv-t0+ +rv-t0+ 4)
      (let ((to-copy (rv-current-offset buf)))
        (rv-emit-bne buf +rv-t3+ +rv-x0+ 0)               ; -> copy (patched)
        ;; a NULL: copy it, and stop after the second one
        (rv-emit-sw buf +rv-x0+ +rv-t1+ 0)
        (rv-emit-addi buf +rv-t1+ +rv-t1+ 4)
        (rv-emit-addi buf +rv-t6+ +rv-t6+ -1)
        (rv-emit-bne buf +rv-t6+ +rv-x0+ (- top (rv-current-offset buf)))
        (let ((to-done-1 (rv-current-offset buf)))
          (rv-emit-jal buf +rv-x0+ 0)                      ; -> done (patched)
          (rv-patch-branch-here buf to-copy)
          ;; copy: out of room in either region? terminate and stop.
          (let ((to-full-1 (rv-current-offset buf)))
            (rv-emit-bge buf +rv-t1+ +rv-s5+ 0)            ; -> full (patched)
            (let ((to-full-2 (rv-current-offset buf)))
              (rv-emit-bge buf +rv-t2+ +rv-s6+ 0)          ; -> full (patched)
              (rv-emit-sw buf +rv-t2+ +rv-t1+ 0)           ; ptr[k] = arena
              (rv-emit-addi buf +rv-t1+ +rv-t1+ 4)
              (let ((cloop (rv-current-offset buf)))
                (rv-emit-lbu buf +rv-t4+ +rv-t3+ 0)
                (rv-emit-sb buf +rv-t4+ +rv-t2+ 0)
                (rv-emit-addi buf +rv-t3+ +rv-t3+ 1)
                (rv-emit-addi buf +rv-t2+ +rv-t2+ 1)
                (rv-emit-bne buf +rv-t4+ +rv-x0+ (- cloop (rv-current-offset buf))))
              (rv-emit-jal buf +rv-x0+ (- top (rv-current-offset buf)))
              ;; full: two NULLs so both argv and envp read as terminated
              (rv-patch-branch-here buf to-full-1)
              (rv-patch-branch-here buf to-full-2)
              (rv-emit-sw buf +rv-x0+ +rv-t1+ 0)
              (rv-emit-sw buf +rv-x0+ +rv-t1+ 4)
              (rv-patch-jal-here buf to-done-1))))))
    ;; --- MVM allocation registers: s8 = alloc pointer, s9 = limit, s10 = NIL
    (rv-emit-li buf +rv-t0+ +linux-riscv32-heap-alloc-start+)
    (rv-emit-add buf +rv-s8+ +rv-s4+ +rv-t0+)
    ;; From the size in s11: t3 = the first semispace's end (offset), t4 = its bytes, and VL
    ;; below its end by the collector's margin, min(1 MB, a quarter).  IN PLACE there is one
    ;; heap, to its end, and no margin.
    (if *rv-inplace-gc*
        (rv-emit-mv buf +rv-t3+ +rv-s11+)
        (rv-emit-srli buf +rv-t3+ +rv-s11+ 1))
    (rv-emit-sub buf +rv-t4+ +rv-t3+ +rv-t0+)
    (rv-emit-add buf +rv-s9+ +rv-s4+ +rv-t3+)
    (unless *rv-inplace-gc*
      (rv-emit-gc-margin buf +rv-t0+ +rv-t4+ +rv-t1+)
      (rv-emit-sub buf +rv-s9+ +rv-s9+ +rv-t0+))
    ;; VN = NIL = +NIL-VALUE+, not zero — see boot-linux-riscv.lisp.
    (rv-emit-li buf +rv-s10+ +nil-value+)
    ;; --- Cheney metadata, at the heap-relative block this port uses.  RAW
    ;;     addresses, matching what the collector expects.  EIGHT-BYTE FIELDS
    ;;     even here, where a word is four: gc.lisp's accessors (%GC-EPOCH,
    ;;     %GC-FROM-START, ...) address the block at a fixed 8-byte stride on
    ;;     every port, i386 included.  With 4-byte fields %GC-EPOCH read
    ;;     [+0x20] -- never written -- so it was 0 forever, and RV32 looked like
    ;;     it had no collector while collecting 187 times.  High halves stay 0
    ;;     (the mapping is zero-filled).
    (rv-emit-li buf +rv-t1+ (+ +linux-riscv32-heap-addr+ #x40))
    (rv-emit-store-word buf +rv-s8+ +rv-t1+ 0)   ; [+0x00] from_start
    (if *rv-inplace-gc*
        (rv-emit-mv buf +rv-t0+ +rv-s8+)                  ; the same: how "in place" is told
        (rv-emit-add buf +rv-t0+ +rv-s4+ +rv-t3+))        ; NOT VL, which stops a margin short
    (rv-emit-store-word buf +rv-t0+ +rv-t1+ 8)   ; [+0x08] to_start
    (rv-emit-store-word buf +rv-t4+ +rv-t1+ 16)  ; [+0x10] space_size
    (rv-emit-mv buf +rv-t0+ +rv-sp+)
    (rv-emit-store-word buf +rv-t0+ +rv-t1+ 24)  ; [+0x18] stack_base
    (rv-emit-li buf +rv-t0+ 0)
    (rv-emit-store-word buf +rv-t0+ +rv-t1+ 32)  ; [+0x20] gc_count
    (when *rv-inplace-gc* (rv-emit-inplace-init buf +rv-s11+))
    ;; --- fall through to translated native code
    (loop for b across (rv-buffer-to-bytes buf)
          do (mvm-emit-byte mbuf b))))

;;; ============================================================
;;; Boot descriptor
;;; ============================================================

(defun linux-riscv32-boot-descriptor ()
  "Boot descriptor for the hosted RV32 image."
  (list :arch :riscv32
        :entry-fn #'emit-linux-riscv32-entry
        :elf-format :linux-riscv32
        :elf-machine 243
        :elf-class 32
        :load-addr +linux-riscv32-load-addr+
        :heap-base +linux-riscv32-heap-addr+
        :cons-base +linux-riscv32-heap-addr+
        :endianness :little))
