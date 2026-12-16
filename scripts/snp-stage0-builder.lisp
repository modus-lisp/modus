;;;; snp-stage0-builder.lisp -- the attested builder as the blob scripts/snp-stage0.lisp runs: the
;;;; ENTRY SHIM, a flat 64-bit program at #x1000000 that does for the builder's kernel what the
;;;; UEFI stub (boot/boot-uefi-x64.lisp EMIT-UEFI-ENTRY-STUB + boot/boot-uefi-snp.lisp) does after
;;;; ExitBootServices, with stage 0's hand-off in place of the firmware (docs/snp-stage0.md,
;;;; "The builder under stage 0").
;;;;
;;;; THE BLOB (scripts/snp-stage0-blob.py assembles it; stage 0 hashes all of it, so the launch
;;;; measurement covers every byte):
;;;;   +0        this shim, zero-padded to PAD
;;;;   +PAD      the builder's kernel: the bytes the UEFI builder image (mvm/build-uefi-builder.lisp)
;;;;             copies to #x100000 -- taken out of builder.efi unchanged, K bytes
;;;;   +PAD+K    the input archive (scripts/make-builder-input.py), to the end of the blob
;;;; So one build of the builder serves both paths: under OVMF the same kernel is reached through
;;;; the UEFI stub and the archive through the UKI's .inputs section.
;;;;
;;;; WHAT THE SHIM DOES, in order (every step under SNP; the plain-machine path skips the
;;;; page-state changes and PVALIDATEs and does the rest, so it runs under plain KVM/TCG too):
;;;;   1. its own stack; the hand-off copied into its variables; sizes checked
;;;;   2. RAM: every 4 KB page of [0, #xA0000) and [#x100000, END) that stage 0 did not
;;;;      already validate is made PRIVATE (GHCB MSR protocol) and PVALIDATEd, then zeroed --
;;;;      except stage 0's shared region (later) and the builder's (made shared instead)
;;;;   3. the builder's page tables at #x10000 (the UEFI stub's layout: PML4, PDPT, 4 PDs, 2 MB
;;;;      pages, the C-bit on every entry but the shared regions'), CR3; SSE on (CR0/CR4)
;;;;   4. boot-x64's GDT at #x600 (#x10 = 64-bit code), CS reloaded; the IDT at #x18000 with the
;;;;      builder's own #VC handler (boot-uefi-snp ASSEMBLE-VC-HANDLER, the same bytes) on
;;;;      vector 29, and this shim's fault stubs on the others until the jump
;;;;   5. SNP: the builder's 2 MB shared region made SHARED, its GHCB registered and used from
;;;;      then on; stage 0's shared region made private again (it lies under the kernel)
;;;;   6. the words the UEFI stub leaves for the kernel: the SNP status block (#x1A000), the
;;;;      VMGEXIT routine, the secrets page copied to #x1C000, no framebuffer, a memory map at
;;;;      #x70000 (the RAM this shim gave the image, as one conventional range), the loader
;;;;      record at #x1B0C0.. (inputs copied, their size)
;;;;   7. PCI: no firmware assigned the virtio devices' BARs, so this does, on bus 0
;;;;   8. a 100-byte tail copied to #x1E000 moves the kernel to #x100000 and the archive to its
;;;;      slot (both overlap the blob), sets the registers the UEFI stub sets, and jumps
;;;; Any failure prints a line and, under SNP, asks the host to end the guest (GHCB TERMINATE,
;;;; reason set #xB, the code) -- stage 0's convention with its own reason set.
;;;;
;;;; Forms as scripts/snp-stage0-forms.lisp reads them (MODUS.ASM's encoders), assembled and
;;;; cross-checked against GNU as and llvm-mc by scripts/snp-stage0.sh --builder-shim.

(defpackage #:snp-stage0-builder (:use #:cl) (:export #:program))
(in-package #:snp-stage0-builder)

(defun layout (plist key)
  (multiple-value-bind (ind val) (get-properties plist (list key))
    (unless ind (error "snp-stage0-builder: the layout has no ~S" key))
    val))

(defun vc-handler-bytes (shared-base)
  "The builder's #VC handler, exactly as its UEFI stub installs it: boot-uefi-snp's assembler
   with the builder's shared region."
  (let ((modus.mvm::*snp-shared-base* shared-base)
        (modus.mvm::*x64-snp-mode* :snp))
    (coerce (modus.mvm::assemble-vc-handler :snp) 'list)))

(defun exc (v) (intern (format nil "EXC-~D" v) '#:snp-stage0-builder))

(defun program (layout kernel-size &key (pad #x10000))
  "LAYOUT: the plist mvm/build-uefi-builder.lisp writes next to the image (OUT.layout).
   KERNEL-SIZE: the kernel's bytes in the blob (scripts/snp-stage0-blob.py, out of builder.efi).
   PAD: where the kernel starts in the blob; this program must fit below it."
  (let* ((sb (layout layout :snp-shared-base))
         (handler (vc-handler-bytes sb)))
    (unless (= (layout layout :snp-shared-size) #x200000) (error "shared region is not 2 MB"))
    (unless (zerop (logand sb #x1FFFFF)) (error "shared region not 2 MB aligned"))
    `((equ pad ,pad)
      (equ ksize ,kernel-size)
      (equ kload ,(layout layout :kernel-load))
      (equ core ,(layout layout :core-addr))
      (equ core-cap ,(layout layout :inputs-cap))
      (equ ram-end ,(layout layout :ram-end))
      (equ heap-end ,(layout layout :heap-end))
      (equ stack-top ,(layout layout :stack-top))
      (equ nil-word #xDEAD0001)
      (equ alloc-start #x10000000)
      (equ pt ,(layout layout :page-tables))        ; PML4 +0, PDPT +#x1000, PDs +#x2000..+#x5FFF
      (equ gdt #x600)
      (equ gdtr #x620)
      (equ idt ,(layout layout :idt))
      (equ idtr ,(layout layout :idtr))
      (equ vc-addr ,(layout layout :vc-handler))
      (equ vmgexit-addr ,(layout layout :vmgexit-routine))
      (equ st ,(layout layout :snp-status))         ; boot-uefi-snp +SNP-STATUS-BASE+
      (equ secrets-copy ,(layout layout :secrets-copy))
      (equ fb-info #x1B000)                         ; boot-uefi-x64 +FB-INFO-BASE+ .. +FB-VALID-ADDR+
      (equ fb-valid #x1B020)
      (equ rec #x1B0C0)                             ; the UEFI stub's loader record words
      (equ memmap ,(layout layout :memmap))
      (equ tail-addr #x1E000)
      (equ sbase ,sb)                               ; the builder's shared region
      (equ ghcb (+ sbase #x1FF000))                 ; its GHCB: the last page (SNP-GHCB-ADDR)
      (equ pci-mem-base #xC0000000)                 ; where this shim puts memory BARs
      (equ pci-io-base #xC000)
      (equ msr-ghcb #xC0010130)
      (equ ghcb-rax #x1F8)
      (equ ghcb-exit-code #x390)
      (equ ghcb-exit-info1 #x398)
      (equ ghcb-exit-info2 #x3A0)
      (equ ghcb-valid #x3F0)
      (equ ghcb-version #xFFA)
      (equ ghcb-usage #xFFC)
      (code64)
      entry
      (cld)
      (lea rsp (mem rip shim-stack-top))
      (mov-rr rbx rdi)
      (alu-mi cmp 32 (mem rbx 0) #x30677473)        ; "stg0"
      (jcc ne fail-handoff)
      (alu-mi cmp 32 (mem rbx 4) 1)
      (jcc ne fail-handoff)
      ;; the hand-off into our variables: it lives in stage 0's work area, under the kernel
      (lea rdi (mem rip ho))
      (mov-rr rsi rbx)
      (mov-ri ecx 144)
      (rep-movsb)
      (load rax (mem nil (+ ho 8)))                 ; SEV_STATUS: 0, or 7 under SNP
      (alu-rr test rax rax)
      (jcc z snp-known)
      (test-ri eax 4)                               ; SEV, but not SNP: not ours to run
      (jcc z fail-handoff)
      (store-imm 64 (mem nil snp) 1)
      (load rax (mem nil (+ ho 24)))                ; stage 0's GHCB: ours until we have one
      (store (mem nil ghcb-cur) rax)
      snp-known
      (alu-mi cmp 64 (mem nil (+ ho 48)) entry)     ; we run where stage 0 put the blob
      (jcc ne fail-handoff)
      (lea rsi (mem rip msg-hello))
      (call puts)
      (load rax (mem nil (+ ho 8)))
      (call puthex64)
      (lea rsi (mem rip msg-blob))
      (call puts)
      (load rax (mem nil (+ ho 56)))
      (call puthex64)
      (lea rsi (mem rip msg-kernel))
      (call puts)
      (mov-ri eax ksize)
      (call puthex64)
      ;; the archive: whatever follows the kernel
      (load rax (mem nil (+ ho 56)))
      (alu sub rax (+ pad ksize))
      (jcc b fail-size)
      (alu cmp rax core-cap)
      (jcc a fail-size)
      (store (mem nil isize) rax)
      (lea rsi (mem rip msg-inputs))
      (call puts)
      (load rax (mem nil isize))
      (call puthex64)
      (lea rsi (mem rip msg-crlf))
      (call puts)
      (alu-mi cmp 64 (mem nil isize) 512)
      (jcc b fail-size)

      ;; ---------------------------------------------------------------- 2. RAM
      ;; the ranges not to touch: [lo, hi) pairs, zero-terminated
      (lea rdi (mem rip skips))
      (load rax (mem nil (+ ho 32)))                ; stage 0's shared region
      (call skip-add-sized-40)
      (load rax (mem nil (+ ho 72)))                ; its work area (pre-validated)
      (load rcx (mem nil (+ ho 80)))
      (call skip-add)
      (load rax (mem nil (+ ho 88)))                ; the CPUID page
      (mov-ri ecx #x1000)
      (call skip-add)
      (load rax (mem nil (+ ho 96)))                ; the secrets page
      (mov-ri ecx #x1000)
      (call skip-add)
      (load rax (mem nil (+ ho 48)))                ; the blob: validated (SNP) and in use
      (load rcx (mem nil (+ ho 56)))
      (alu add rcx #xFFF)
      (alu and rcx -4096)
      (load rdx (mem nil (+ ho 64)))                ; stage 0's validated end, if further
      (alu-rr test rdx rdx)                         ; (0 without SNP)
      (jcc z skip-blob)
      (alu-rr sub rdx rax)
      (alu-rr cmp rdx rcx)
      (jcc be skip-blob)
      (mov-rr rcx rdx)
      skip-blob
      (call skip-add)
      (mov-ri eax sbase)                            ; the builder's shared region: made shared
      (mov-ri ecx #x200000)
      (call skip-add)
      (store-imm 64 (mem rdi 0) 0)
      (store-imm 64 (mem rdi 8) 0)
      (lea rsi (mem rip msg-ram))
      (call puts)
      (alu-rr xor r12d r12d)
      (mov-ri r13d #xA0000)
      (call take-ram)
      (mov-ri r12d #x100000)
      (mov-ri r13d ram-end)
      (call take-ram)
      (load rax (mem nil pages))
      (call puthex64)
      (lea rsi (mem rip msg-pages))
      (call puts)

      ;; ---------------------------------------------------------------- 3. page tables, SSE
      (mov-ri edi pt)
      (alu-rr xor eax eax)
      (mov-ri ecx ,(* 6 512))
      (rep-stosq)
      (load rbx (mem nil (+ ho 16)))                ; the C-bit mask (0 without SNP)
      (mov-ri eax (+ pt #x1003))
      (alu-rr or rax rbx)
      (store (mem nil pt) rax)
      ,@(loop for i below 4
              append `((mov-ri eax (+ pt #x2003 ,(* i #x1000)))
                       (alu-rr or rax rbx)
                       (store (mem nil (+ pt #x1000 ,(* i 8))) rax)))
      (mov-ri edi (+ pt #x2000))
      (alu-rr xor edx edx)
      pd-loop
      (mov-rr rax rdx)
      (alu or rax #x83)
      (load rcx (mem nil (+ ho 32)))                ; stage 0's shared region: C=0 until we
      (alu-rr cmp rdx rcx)                          ; have our own GHCB
      (jcc e pd-shared)
      (alu-rm cmp rdx (mem nil sbase-var))
      (jcc e pd-shared)
      (alu-rr or rax rbx)
      pd-shared
      (store (mem rdi 0) rax)
      (alu add rdi 8)
      (alu add rdx #x200000)
      (mov-ri rcx #x100000000)
      (alu-rr cmp rdx rcx)
      (jcc b pd-loop)
      (mov-ri eax pt)
      (alu-rr or rax rbx)
      (mov-cr cr3 rax)
      (mov-rc rax cr0)                              ; SSE: MP on, EM and TS off
      (alu and eax -13)
      (alu or eax 2)
      (mov-cr cr0 rax)
      (mov-rc rax cr4)                              ; OSFXSR | OSXMMEXCPT
      (alu or eax #x600)
      (mov-cr cr4 rax)

      ;; ---------------------------------------------------------------- 4. GDT, IDT
      (store-imm 64 (mem nil gdt) 0)
      (mov-ri rax #x00CF9A000000FFFF)               ; #x08 32-bit code (boot-x64's layout)
      (store (mem nil (+ gdt 8)) rax)
      (mov-ri rax #x00AF9A000000FFFF)               ; #x10 64-bit code: the kernel's selector
      (store (mem nil (+ gdt 16)) rax)
      (store-imm 16 (mem nil gdtr) 23)
      (store-imm 64 (mem nil (+ gdtr 2)) gdt)
      (lgdt (mem nil gdtr))
      (mov-ri eax #x10)
      (push rax)
      (lea rax (mem rip cs-reloaded))
      (push rax)
      (lretq)
      cs-reloaded
      (alu-rr xor eax eax)
      (sreg ds eax)
      (sreg es eax)
      (sreg ss eax)
      (sreg fs eax)
      (sreg gs eax)
      ;; the builder's #VC handler where its stub puts it, the IDT: our fault stubs, vector 29
      (lea rsi (mem rip vc-handler))
      (mov-ri edi vc-addr)
      (mov-ri ecx ,(length handler))
      (rep-movsb)
      (mov-ri edi idt)
      (alu-rr xor eax eax)
      (mov-ri ecx 64)
      (rep-stosq)
      (mov-ri edi idt)
      (lea rsi (mem rip exc-table))
      (alu-rr xor ecx ecx)
      idt-loop
      (load rax (mem rsi 0 rcx 8))
      (alu cmp ecx 29)
      (jcc ne idt-gate)
      (mov-ri eax vc-addr)
      idt-gate
      (call set-gate)
      (alu add rdi 16)
      (unary inc ecx)
      (alu cmp ecx 32)
      (jcc b idt-loop)
      (store-imm 16 (mem nil idtr) 511)
      (store-imm 64 (mem nil (+ idtr 2)) idt)
      (lidt (mem nil idtr))

      ;; ---------------------------------------------------------------- 5. SNP: our GHCB
      (alu-mi cmp 64 (mem nil snp) 0)
      (jcc e no-snp-switch)
      (mov-ri r12d sbase)
      shared-loop
      (mov-rr eax r12d)
      (alu or eax #x14)                             ; PSC request: this page, shared
      (mov-ri edx (ash 2 20))
      (call ghcb-msr)
      (call check-psc)
      (alu add r12d #x1000)
      (alu cmp r12d (+ sbase #x200000))
      (jcc b shared-loop)
      (mov-ri eax (logior ghcb #x12))               ; register its GHCB
      (alu-rr xor edx edx)
      (call ghcb-msr)
      (alu cmp eax (logior ghcb #x13))
      (jcc ne fail-snp)
      (alu-rr test edx edx)
      (jcc nz fail-snp)
      (mov-ri edi ghcb)
      (alu-rr xor eax eax)
      (mov-ri ecx 512)
      (rep-stosq)
      (store-imm 64 (mem nil ghcb-cur) ghcb)        ; port I/O through it from here
      (mov-ri eax ghcb)
      (alu-rr xor edx edx)
      (mov-ri ecx msr-ghcb)
      (wrmsr)
      ;; stage 0's shared region back to private: it lies under the kernel
      (load r12 (mem nil (+ ho 32)))
      (mov-rr r13 r12)
      (alu add r13 #x200000)
      s0-psc-loop
      (mov-rr eax r12d)
      (alu or eax #x14)
      (mov-ri edx (ash 1 20))                       ; operation 1: private
      (call ghcb-msr)
      (call check-psc)
      (alu add r12 #x1000)
      (alu-rr cmp r12 r13)
      (jcc b s0-psc-loop)
      (load rax (mem nil (+ ho 32)))                ; its PD entry with the C-bit now
      (mov-rr rcx rax)
      (shift shr rcx 21)
      (alu or rax #x83)
      (alu-rm or rax (mem nil (+ ho 16)))
      (store (mem nil (+ pt #x2000) rcx 8) rax)
      (mov-rc rax cr3)
      (mov-cr cr3 rax)
      (load r12 (mem nil (+ ho 32)))
      s0-pval-loop
      (mov-rr rax r12)
      (alu-rr xor ecx ecx)
      (mov-ri edx 1)
      (pvalidate)
      (jcc c fail-pval)
      (alu-rr test eax eax)
      (jcc nz fail-pval)
      (mov-rr rdi r12)
      (alu-rr xor eax eax)
      (mov-ri ecx 512)
      (rep-stosq)
      (alu add r12 #x1000)
      (alu-rr cmp r12 r13)
      (jcc b s0-pval-loop)
      (lea rsi (mem rip msg-ghcb))
      (call puts)
      no-snp-switch

      ;; ---------------------------------------------------------------- 6. the stub's words
      ;; the SNP status block (boot-uefi-snp EMIT-SNP-DETECT, EMIT-SNP-POST-CR3)
      (mov-ri edi st)
      (alu-rr xor eax eax)
      (mov-ri ecx 9)
      (rep-stosq)
      (load rax (mem nil snp))
      (store (mem nil st) eax)                      ; +0  active
      (load rax (mem nil (+ ho 16)))
      (store (mem nil (+ st 8)) rax)                ; +8  C-bit mask
      (alu-rr test rax rax)
      (jcc z cbit-pos-done)
      (mov-ri ecx 1)
      cbit-pos-loop
      (shift shr rax 1)
      (jcc z cbit-pos-found)
      (unary inc ecx)
      (jmp cbit-pos-loop)
      cbit-pos-found
      (store (mem nil (+ st #x10)) ecx)             ; +10 C-bit position
      cbit-pos-done
      ,@(let ((code '(#xF3 #x0F #x01 #xD9 #xB8 #x01 #x00 #xAD #xDE #xC3 #x90 #x90)))
          (loop for i from 0 below (length code) by 4
                collect `(store-imm 32 (mem nil (+ vmgexit-addr ,i))
                                    ,(logior (nth i code) (ash (nth (+ i 1) code) 8)
                                             (ash (nth (+ i 2) code) 16) (ash (nth (+ i 3) code) 24)))))
      (store-imm 64 (mem nil (+ st #x30)) (logior vmgexit-addr 3))
      (store-imm 64 (mem nil (+ st #x38)) ghcb)
      (store-imm 64 (mem nil (+ st #x40)) sbase)
      ;; the secrets page, copied out from under the kernel (EMIT-SNP-SAVE-SECRETS)
      (alu-mi cmp 64 (mem nil snp) 0)
      (jcc e secrets-done)
      (load rsi (mem nil (+ ho 96)))
      (mov-ri edi secrets-copy)
      (mov-ri ecx 512)
      (rep-movsq)
      (store-imm 64 (mem nil (+ st #x28)) secrets-copy)
      secrets-done
      ;; no framebuffer
      (mov-ri edi fb-info)
      (alu-rr xor eax eax)
      (mov-ri ecx 5)
      (rep-stosq)
      ;; the memory map the image checks its layout against: the RAM we validated and zeroed,
      ;; as UEFI memory descriptors (48 bytes: type, start, virtual, pages, attributes)
      (mov-ri edi memmap)
      (alu-rr xor eax eax)
      (mov-ri ecx ,(/ (+ 32 96) 8))
      (rep-stosq)
      (store-imm 64 (mem nil memmap) 96)            ; bytes
      (store-imm 64 (mem nil (+ memmap 8)) 48)      ; descriptor size
      (store-imm 64 (mem nil (+ memmap #x10)) 1)    ; version
      (store-imm 32 (mem nil (+ memmap #x20)) 7)    ; conventional
      (store-imm 64 (mem nil (+ memmap #x38)) ,(/ #xA0000 4096))
      (store-imm 32 (mem nil (+ memmap #x50)) 7)
      (store-imm 64 (mem nil (+ memmap #x58)) #x100000)
      (store-imm 64 (mem nil (+ memmap #x68)) ,(/ (- (layout layout :ram-end) #x100000) 4096))
      ;; the loader record (EMIT-UEFI-INPUTS-FROM-IMAGE): step 10 = copied, the size
      (mov-ri edi rec)
      (alu-rr xor eax eax)
      (mov-ri ecx 8)
      (rep-stosq)
      (store-imm 32 (mem nil (+ rec #x20)) 10)
      (load rax (mem nil isize))
      (store (mem nil (+ rec #x30)) rax)

      ;; ---------------------------------------------------------------- 7. PCI
      (call pci-assign)

      ;; ---------------------------------------------------------------- 8. the tail
      ;; the IDT as the UEFI stub leaves it: vector 29 only (our fault stubs are about to go)
      (mov-ri edi idt)
      (alu-rr xor eax eax)
      (mov-ri ecx ,(* 29 2))
      (rep-stosq)
      (mov-ri edi (+ idt ,(* 30 16)))
      (mov-ri ecx 4)
      (rep-stosq)
      (lea rsi (mem rip msg-jump))
      (call puts)
      (lea rsi (mem rip tail))
      (mov-ri edi tail-addr)
      (mov-ri ecx (- tail-end tail))
      (rep-movsb)
      (mov-ri esi (+ entry pad))                    ; the kernel in the blob
      (mov-ri edi kload)
      (mov-ri ecx ksize)
      (mov-ri r8d (+ entry pad ksize))              ; the archive in the blob
      (mov-ri r9d core)
      (load r10 (mem nil isize))
      (mov-ri eax tail-addr)
      (jmp-reg rax)

      ;; Position-independent: it runs at TAIL-ADDR, below everything it moves.  Both moves
      ;; overlap their source: the kernel goes down (a forward copy is safe), the archive
      ;; forward when it goes down and backward when it goes up.
      tail
      (cld)
      (rep-movsb)
      (mov-rr rsi r8)
      (mov-rr rdi r9)
      (mov-rr rcx r10)
      (alu-rr cmp r8 r9)
      (jcc ae tail-forward)
      (lea rsi (mem r8 -1 r10 1))
      (lea rdi (mem r9 -1 r10 1))
      (std)
      tail-forward
      (rep-movsb)
      (cld)
      (mov-ri r15d nil-word)                        ; the UEFI stub's registers at the jump
      (mov-ri r12d alloc-start)
      (mov-ri r14d heap-end)
      (mov-ri esp stack-top)
      (mov-rr rbp rsp)
      (mov-ri eax kload)
      (jmp-reg rax)
      tail-end

      ;; ---------------------------------------------------------------- RAM
      ;; take-ram: every page of [R12, R13) not in SKIPS: under SNP made private and
      ;; PVALIDATEd (a page already valid is refused, as stage 0 refuses one), then zeroed.
      take-ram
      (alu-rr cmp r12 r13)
      (jcc ae take-done)
      (lea rsi (mem rip skips))
      take-skip
      (load rax (mem rsi 8))
      (alu-rr test rax rax)
      (jcc z take-page)
      (alu-rm cmp r12 (mem rsi 0))
      (jcc b take-next-skip)
      (alu-rr cmp r12 rax)
      (jcc b take-step)                             ; inside a skip range
      take-next-skip
      (alu add rsi 16)
      (jmp take-skip)
      take-page
      (alu-mi cmp 64 (mem nil snp) 0)
      (jcc e take-zero)
      (mov-rr eax r12d)
      (alu or eax #x14)
      (mov-ri edx (ash 1 20))                       ; private
      (call ghcb-msr)
      (call check-psc)
      (mov-rr rax r12)
      (alu-rr xor ecx ecx)
      (mov-ri edx 1)
      (pvalidate)
      (jcc c fail-pval)
      (alu-rr test eax eax)
      (jcc nz fail-pval)
      take-zero
      (mov-rr rdi r12)
      (alu-rr xor eax eax)
      (mov-ri ecx 512)
      (rep-stosq)
      (unary-m inc 64 (mem nil pages))
      take-step
      (alu add r12 #x1000)
      (jmp take-ram)
      take-done
      (ret)

      skip-add-sized-40                             ; RAX base, the size at hand-off +40
      (load rcx (mem nil (+ ho 40)))
      skip-add                                      ; [RAX, RAX+RCX) at RDI, RDI += 16
      (store (mem rdi 0) rax)
      (alu-rr add rax rcx)
      (store (mem rdi 8) rax)
      (alu add rdi 16)
      (ret)

      ;; ---------------------------------------------------------------- the GHCB MSR protocol
      ghcb-msr                                      ; EDX:EAX out, the answer in EDX:EAX
      (mov-ri ecx msr-ghcb)
      (wrmsr)
      (vmgexit)
      (mov-ri ecx msr-ghcb)
      (rdmsr)
      (ret)
      check-psc                                     ; a PSC response: #x015, error 0
      (mov-rr ecx eax)
      (alu and ecx #xFFF)
      (alu cmp ecx #x15)
      (jcc ne fail-psc)
      (alu-rr test edx edx)
      (jcc nz fail-psc)
      ;; the GHCB MSR held our GHCB's GPA for the GHCB-page exits; put it back
      (load rax (mem nil ghcb-cur))
      (alu-rr test rax rax)
      (jcc z check-psc-done)
      (alu-rr xor edx edx)
      (mov-ri ecx msr-ghcb)
      (wrmsr)
      check-psc-done
      (ret)

      ;; ---------------------------------------------------------------- PCI, bus 0
      ;; Every function-0 device of vendor 1AF4 (virtio) gets its BARs: memory BARs from
      ;; PCI-MEM-BASE (a 64-bit BAR below 4 GB, high half 0), I/O BARs from PCI-IO-BASE, each
      ;; aligned to its size.  Decoding stays off: the driver turns it on (virtio-net-probe).
      pci-assign
      (alu-rr xor r12d r12d)                        ; device
      pci-dev
      (mov-rr eax r12d)
      (shift shl eax 11)
      (alu or eax #x80000000)
      (mov-rr r13d eax)                             ; config address of register 0
      (call pci-read)
      (mov-rr ebx eax)
      (alu and ebx #xFFFF)
      (alu cmp ebx #x1AF4)
      (jcc ne pci-next-dev)
      (lea rsi (mem rip msg-pci))
      (call puts)
      (mov-rr eax r12d)
      (call puthex8)
      (lea rsi (mem rip msg-pci-id))
      (call puts)
      (mov-rr eax r13d)
      (call pci-read)
      (call puthex32)
      (mov-ri r14d #x10)                            ; BAR register
      pci-bar
      (mov-rr eax r13d)
      (alu-rr or eax r14d)
      (mov-ri ebx #xFFFFFFFF)
      (call pci-write)
      (mov-rr eax r13d)
      (alu-rr or eax r14d)
      (call pci-read)
      (alu-rr test eax eax)
      (jcc z pci-next-bar)
      (mov-rr r15d eax)                             ; what it answered
      (test-ri eax 1)
      (jcc nz pci-io-bar)
      (alu and eax -16)                             ; memory: size = ~(v & ~15) + 1
      (unary not eax)
      (unary inc eax)
      (mov-rr ecx eax)
      (load rbx (mem nil pci-mem-next))
      (call align-up)
      (mov-rr rdx rbx)
      (alu-rr add rdx rcx)
      (store (mem nil pci-mem-next) rdx)
      (call pci-show)
      (mov-rr eax r13d)
      (alu-rr or eax r14d)
      (call pci-write)
      (mov-rr eax r15d)
      (alu and eax 6)
      (alu cmp eax 4)                               ; 64-bit: the high half 0, and skip it
      (jcc ne pci-next-bar)
      (alu add r14d 4)
      (mov-rr eax r13d)
      (alu-rr or eax r14d)
      (alu-rr xor ebx ebx)
      (call pci-write)
      (jmp pci-next-bar)
      pci-io-bar
      (alu and eax -4)                              ; I/O: size = (~(v & ~3) + 1) & #xFFFF
      (unary not eax)
      (unary inc eax)
      (alu and eax #xFFFF)
      (mov-rr ecx eax)
      (load rbx (mem nil pci-io-next))
      (call align-up)
      (mov-rr rdx rbx)
      (alu-rr add rdx rcx)
      (store (mem nil pci-io-next) rdx)
      (call pci-show)
      (mov-rr eax r13d)
      (alu-rr or eax r14d)
      (call pci-write)
      pci-next-bar
      (alu add r14d 4)
      (alu cmp r14d #x28)
      (jcc b pci-bar)
      (lea rsi (mem rip msg-crlf))
      (call puts)
      pci-next-dev
      (unary inc r12d)
      (alu cmp r12d 32)
      (jcc b pci-dev)
      (ret)
      align-up                                      ; RBX up to a multiple of RCX (a power of 2)
      (lea rbx (mem rbx -1 rcx 1))
      (mov-rr rdx rcx)
      (unary neg rdx)
      (alu-rr and rbx rdx)
      (ret)
      pci-show                                      ; " BARn=<RBX>"; keeps RBX RCX
      (push rcx)
      (lea rsi (mem rip msg-bar))
      (call puts)
      (mov-rr eax r14d)
      (alu sub eax #x10)
      (shift shr eax 2)
      (call puthex8)
      (mov-ri eax #x3D)
      (call putc)
      (mov-rr eax ebx)
      (call puthex32)
      (pop rcx)
      (ret)
      pci-read                                      ; EAX config address -> EAX
      (mov-ri edx #xCF8)
      (mov-ri ecx 4)
      (call io-out)
      (mov-ri edx #xCFC)
      (mov-ri ecx 4)
      (jmp io-in)
      pci-write                                     ; EAX config address <- EBX
      (mov-ri edx #xCF8)
      (mov-ri ecx 4)
      (call io-out)
      (mov-rr eax ebx)
      (mov-ri edx #xCFC)
      (mov-ri ecx 4)
      (jmp io-out)

      ;; ---------------------------------------------------------------- port I/O
      ;; io-out: EAX to port DX, ECX bytes.  io-in: port DX, ECX bytes -> EAX.  Without SNP the
      ;; instruction; under SNP the GHCB IOIO exit on GHCB-CUR (stage 0's, then ours).
      ;; Clobber RAX RCX RDX.
      io-out
      (alu-mi cmp 64 (mem nil ghcb-cur) 0)
      (jcc ne io-ghcb-out)
      (alu cmp ecx 1)
      (jcc ne io-out16)
      (out 8)
      (ret)
      io-out16
      (alu cmp ecx 2)
      (jcc ne io-out32)
      (out 16)
      (ret)
      io-out32
      (out 32)
      (ret)
      io-in
      (alu-mi cmp 64 (mem nil ghcb-cur) 0)
      (jcc ne io-ghcb-in)
      (alu cmp ecx 1)
      (jcc ne io-in16)
      (alu-rr xor eax eax)
      (in 8)
      (ret)
      io-in16
      (alu cmp ecx 2)
      (jcc ne io-in32)
      (alu-rr xor eax eax)
      (in 16)
      (ret)
      io-in32
      (in 32)
      (ret)
      io-ghcb-out
      (push rbx)
      (shift shl edx 16)                            ; SW_EXITINFO1: port, size, OUT
      (shift shl ecx 4)
      (alu-rr or edx ecx)
      (jmp io-ghcb)
      io-ghcb-in
      (push rbx)
      (shift shl edx 16)                            ; ... IN (type bit 0)
      (shift shl ecx 4)
      (alu-rr or edx ecx)
      (alu or edx 1)
      io-ghcb
      (load rbx (mem nil ghcb-cur))
      (store-imm 64 (mem rbx ghcb-valid) 0)
      (store-imm 64 (mem rbx (+ ghcb-valid 8)) 0)
      (store (mem rbx ghcb-rax) rax)
      (store (mem rbx ghcb-exit-info1) rdx)
      (store-imm 64 (mem rbx ghcb-exit-code) #x7B)  ; IOIO
      (store-imm 64 (mem rbx ghcb-exit-info2) 0)
      (store-imm 8 (mem rbx (+ ghcb-valid 7)) #x80) ; rax valid (#x1F8/8 = 63)
      (store-imm 8 (mem rbx (+ ghcb-valid 14)) #x1C) ; exit code, info1, info2 (114..116)
      (store-imm 16 (mem rbx ghcb-version) 2)
      (store-imm 32 (mem rbx ghcb-usage) 0)
      (mov-rr rax rbx)
      (alu-rr xor edx edx)
      (mov-ri ecx msr-ghcb)
      (wrmsr)
      (vmgexit)
      (load rax (mem rbx ghcb-exit-info1))          ; 0: done
      (alu-rr test eax eax)
      (jcc nz io-fail)
      (load rax (mem rbx ghcb-rax))                 ; IN's value
      (pop rbx)
      (ret)
      io-fail                                       ; cannot print any more: end the guest
      (store-imm 64 (mem nil ghcb-cur) 0)
      (mov-ri bl 9)
      (jmp halt-term)

      ;; ---------------------------------------------------------------- output
      putc                                          ; AL to COM1; keeps all but RAX
      (push rcx)
      (push rdx)
      (movzx eax al)
      (mov-ri edx #x3F8)
      (mov-ri ecx 1)
      (call io-out)
      (pop rdx)
      (pop rcx)
      (ret)
      puts                                          ; the NUL-terminated string at RSI
      (movzx eax (mem rsi 0))
      (alu-rr test eax eax)
      (jcc z puts-done)
      (call putc)
      (unary inc rsi)
      (jmp puts)
      puts-done
      (ret)
      puthex64
      (push rbx)
      (push rcx)
      (mov-rr rbx rax)
      (mov-ri ecx 16)
      ph-loop
      (shift rol rbx 4)
      (mov-rr eax ebx)
      (call putdigit)
      (unary dec ecx)
      (jcc nz ph-loop)
      (pop rcx)
      (pop rbx)
      (ret)
      puthex32
      (push rbx)
      (push rcx)
      (mov-rr ebx eax)
      (shift shl rbx 32)
      (mov-ri ecx 8)
      (jmp ph-loop)
      puthex8
      (push rax)
      (shift shr eax 4)
      (call putdigit)
      (pop rax)
      (call putdigit)
      (ret)
      putdigit
      (push rdx)
      (alu and eax 15)
      (lea rdx (mem rip hexdigits))
      (movzx eax (mem rdx 0 rax 1))
      (call putc)
      (pop rdx)
      (ret)

      ;; ---------------------------------------------------------------- failures
      fail-handoff  (lea rsi (mem rip msg-handoff)) (mov-ri bl 1) (jmp halt)
      fail-size     (lea rsi (mem rip msg-size)) (mov-ri bl 2) (jmp halt)
      fail-snp      (lea rsi (mem rip msg-snp)) (mov-ri bl 6) (jmp halt)
      fail-psc      (lea rsi (mem rip msg-psc)) (mov-ri bl 7) (jmp halt)
      fail-pval     (lea rsi (mem rip msg-pval)) (mov-ri bl 8) (jmp halt)
      halt
      (push rbx)
      (call puts)
      (lea rsi (mem rip msg-code))
      (call puts)
      (pop rbx)
      (push rbx)
      (movzx eax bl)
      (call puthex8)
      (lea rsi (mem rip msg-crlf))
      (call puts)
      (pop rbx)
      halt-term
      (alu-mi cmp 64 (mem nil snp) 0)
      (jcc e halt-loop)
      (movzx eax bl)
      (shift shl eax 16)
      (alu or eax #xB100)                           ; [23:16] code, set #xB, TERMINATE
      (alu-rr xor edx edx)
      (mov-ri ecx msr-ghcb)
      (wrmsr)
      (vmgexit)
      halt-loop
      (cli)
      (hlt)
      (jmp halt-loop)
      ;; a CPU exception before the jump: AL the vector; the two words on top of the stack
      ;; (RIP, or the error code and then RIP)
      fault
      (mov-rr bl al)
      (lea rsi (mem rip msg-fault))
      (call puts)
      (movzx eax bl)
      (call puthex8)
      (lea rsi (mem rip msg-fault-at))
      (call puts)
      (load rax (mem rsp 0))
      (call puthex64)
      (mov-ri eax #x20)
      (call putc)
      (load rax (mem rsp 8))
      (call puthex64)
      (lea rsi (mem rip msg-crlf))
      (call puts)
      (mov-ri bl #x10)
      (jmp halt-term)
      ,@(loop for v below 32 append `(,(exc v) (mov-ri al ,v) (jmp fault)))
      set-gate                                      ; IDT entry at RDI -> RAX, selector #x10
      (push rdx)
      (mov-rr rdx rax)
      (store (mem rdi 0) eax)                       ; offset 15:0 and (overwritten) 31:16
      (store-imm 16 (mem rdi 2) #x10)
      (store-imm 16 (mem rdi 4) #x8E00)             ; present, DPL 0, interrupt gate
      (shift shr rdx 16)
      (store (mem rdi 6) edx)                       ; offset 31:16, and 63:48 ignored here
      (shift shr rdx 16)
      (store (mem rdi 8) edx)                       ; offset 63:32
      (store-imm 32 (mem rdi 12) 0)
      (pop rdx)
      (ret)

      ;; ---------------------------------------------------------------- data
      (data)
      (align 8)
      exc-table
      ,@(loop for v below 32 collect `(dq ,(exc v)))
      vc-handler
      (db ,@handler)
      hexdigits (db "0123456789abcdef")
      msg-hello     (db "stage0-builder: SEV_STATUS " 0)
      msg-blob      (db " blob " 0)
      msg-kernel    (db " kernel " 0)
      msg-inputs    (db " inputs " 0)
      msg-ram       (db "stage0-builder: RAM: " 0)
      msg-pages     (db " pages taken" 13 10 0)
      msg-ghcb      (db "stage0-builder: the builder's GHCB is registered; stage 0's shared region is private" 13 10 0)
      msg-pci       (db "stage0-builder: PCI 00:" 0)
      msg-pci-id    (db ".0 " 0)
      msg-bar       (db " BAR" 0)
      msg-jump      (db "stage0-builder: kernel to #x100000, inputs to their slot, jump" 13 10 0)
      msg-handoff   (db "stage0-builder: HALT: not stage 0's hand-off" 0)
      msg-size      (db "stage0-builder: HALT: the blob's sizes do not fit the layout" 0)
      msg-snp       (db "stage0-builder: HALT: GHCB registration refused" 0)
      msg-psc       (db "stage0-builder: HALT: page state change refused" 0)
      msg-pval      (db "stage0-builder: HALT: PVALIDATE failed" 0)
      msg-fault     (db "stage0-builder: HALT: exception " 0)
      msg-fault-at  (db " stack " 0)
      msg-code      (db " -- code " 0)
      msg-crlf      (db 13 10 0)
      (align 8)
      snp (dq 0)                                    ; 1 under SNP
      ghcb-cur (dq 0)                               ; the GHCB port I/O goes through, or 0
      isize (dq 0)
      pages (dq 0)
      sbase-var (dq sbase)
      pci-mem-next (dq pci-mem-base)
      pci-io-next (dq pci-io-base)
      ho (space 144)                                ; the hand-off, copied
      skips (space ,(* 16 8))
      (align 16)
      (space #x4000)
      shim-stack-top)))
