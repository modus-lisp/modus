;;;; snp-stage0-builder.lisp -- the attested builder as the blob scripts/snp-stage0.lisp runs: the
;;;; ENTRY SHIM, a flat 64-bit program at #x1000000 that does for the builder's kernel what the
;;;; UEFI stub (boot/boot-uefi-x64.lisp EMIT-UEFI-ENTRY-STUB) does after ExitBootServices, and
;;;; the SEV-SNP setup (boot/snp-x64.lisp) the stub did for the OVMF route through a0e9422f,
;;;; with stage 0's hand-off in place of the firmware (docs/snp-stage0.md, "The builder under
;;;; stage 0").
;;;;
;;;; THE BLOB (scripts/snp-stage0-blob.py assembles it; stage 0 hashes all of it, so the launch
;;;; measurement covers every byte):
;;;;   +0        this shim, zero-padded to PAD
;;;;   +PAD      the builder's kernel: the bytes the UEFI builder image (mvm/build-uefi-builder.lisp)
;;;;             copies to #x100000 -- taken out of builder.efi unchanged, to the blob's end
;;;; No inputs: the kernel reads its input archive from fw_cfg itself and runs nothing of it until
;;;; its SHA-256 is the HOST_DATA of the guest's own report (lib/bare-build-host.lisp), so one
;;;; blob, one ROM and one launch measurement serve every release.
;;;;
;;;; WHAT THE SHIM DOES, in order (every step under SNP; the plain-machine path skips the
;;;; page-state changes and PVALIDATEs and does the rest, so it runs under plain KVM/TCG too):
;;;;   1. its own stack; the hand-off copied into its variables; sizes checked
;;;;   2. RAM: every 4 KB page of [0, #xA0000) and [#x100000, END) that stage 0 did not
;;;;      already validate is made PRIVATE (GHCB MSR protocol) and PVALIDATEd, then zeroed --
;;;;      except stage 0's shared region (later) and the builder's (made shared instead)
;;;;   3. the builder's page tables at #x10000 (the UEFI stub's layout: PML4, PDPT, 4 PDs, 2 MB
;;;;      pages, the C-bit on every entry but the shared regions'), CR3; SSE on (CR0/CR4)
;;;;   4. a GDT at #x600 (#x10 = 64-bit code, #x18 = the TSS at #x700), CS reloaded; the RESIDENT
;;;;      BLOCK copied to #x19000 and the IDT at #x18000, all 256 gates into it, on a stack of
;;;;      their own (IST1): from the LIDT to the end of the guest any exception or interrupt stops it.
;;;;      Before the LGDT stage 0's IDT does (it halts, and wipes nothing).  BETWEEN THE TWO there is
;;;;      no usable gate, since stage 0's name a code selector the new GDT has not got: an exception
;;;;      there is a triple fault, and the CPU shuts down
;;;;   5. SNP: the builder's 2 MB shared region and its results region made SHARED, its GHCB
;;;;      registered and used from then on; stage 0's shared region made private again (it lies
;;;;      under the kernel)
;;;;   6. the words the kernel reads: the SNP status block (#x1A000), the secrets page copied to
;;;;      #x1C000 and the CPUID page to #x1E000, no framebuffer, a memory map at #x70000 (the RAM
;;;;      this shim gave the image, in the UEFI stub's shape), the loader record at #x1B0C0..
;;;;      (zero: nothing was loaded)
;;;;   7. a short tail copied to #x20000 moves the kernel to #x100000 (it overlaps the blob),
;;;;      zeroes what is left of the blob, sets the registers the UEFI stub sets, and jumps
;;;; No device is programmed: the builder's I/O is fw_cfg and COM1, and its results leave through
;;;; the shared results region (lib/bare-build-host.lisp).
;;;;
;;;; THE RESIDENT BLOCK (one page, position-independent, used in place by this shim and from its copy
;;;; by the kernel) is everything of the guest that talks to the hypervisor or meets an exception:
;;;;   EXC-0 .. EXC-255  the gates' targets, all to STOP: zero the keys (our copy of the secrets page
;;;;                     and the crypto block's pages), the registers and [1 MB, WIPE-END), say which
;;;;                     vector, ask the host to end the guest, HLT for good.  WIPE-END is the end of
;;;;                     RAM from this shim's last step on and 0 before it (not all of RAM is ours to
;;;;                     touch yet), so an exception in the shim zeroes the pages named and no more;
;;;;                     the rest of low RAM never holds a key.  It never returns, whatever the vector or the #VC exit code:
;;;;                     the hypervisor can inject any of them at any instruction, so none of them
;;;;                     says anything about the instruction it interrupted.  An exception inside
;;;;                     STOP goes straight to the TERMINATE request and the HLT loop
;;;;   IO-INFO           one port access, EDX = SW_EXITINFO1: the GHCB's IOIO exit under SNP, IN/OUT
;;;;                     on a plain machine.  LISP-IO is the same for Lisp (tagged arguments)
;;;;   LISP-VMGEXIT      VMGEXIT with the GHCB the caller filled (vessel net/snp-attest.lisp)
;;;;   LISP-WIPE         zeroes XMM0-15, the scratch registers and the dead stack
;;;; THE CRYPTO BLOCK, the next one, is everything that touches a PSP key; Lisp never does:
;;;;   LISP-GCM          seal or open the message page under VMPCK0 (scripts/snp-gcm-forms.lisp:
;;;;                     AES-NI and PCLMULQDQ, constant time, its work area wiped)
;;;;   LISP-PATTERNS     one key's four 16-byte patterns into the scan's page: its halves, H as AES
;;;;                     gives it, H byte-reversed as GHASH holds it
;;;;   LISP-SCAN         look for the patterns in a range of memory, and zero what is found if told to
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

(defun exc (v) (intern (format nil "EXC-~D" v) '#:snp-stage0-builder))

(defun program (layout kernel-size &key (pad #x10000))
  "LAYOUT: the plist mvm/build-uefi-builder.lisp writes next to the image (OUT.layout).
   KERNEL-SIZE: the kernel's bytes in the blob (scripts/snp-stage0-blob.py, out of builder.efi).
   PAD: where the kernel starts in the blob; this program must fit below it."
  (let* ((sb (layout layout :snp-shared-base))
         (rb (layout layout :results-base))
         (re (+ rb (layout layout :results-size))))
    (unless (= (layout layout :snp-shared-size) #x200000) (error "shared region is not 2 MB"))
    (unless (zerop (logand (logior sb rb re) #x1FFFFF)) (error "a shared region is not 2 MB aligned"))
    (unless (= re (layout layout :ram-end)) (error "the results region is not the end of RAM"))
    `((equ pad ,pad)
      (equ ksize ,kernel-size)
      (equ kload ,(layout layout :kernel-load))
      (equ ram-end ,(layout layout :ram-end))
      (equ heap-end ,(layout layout :heap-end))
      (equ stack-top ,(layout layout :stack-top))
      (equ nil-word #xDEAD0001)
      (equ alloc-start #x10000000)
      (equ pt ,(layout layout :page-tables))        ; PML4 +0, PDPT +#x1000, PDs +#x2000..+#x5FFF
      (equ gdt #x600)
      (equ gdtr #x630)
      (equ idtr #x640)
      (equ tss #x700)
      (equ idt ,(layout layout :idt))
      (equ resident ,(layout layout :resident))
      (equ stop-stack (+ ,(layout layout :stop-stack-page) #x1000))
      (equ st ,(layout layout :snp-status))         ; snp-x64 +SNP-STATUS-BASE+
      (equ secrets-copy ,(layout layout :secrets-copy))
      (equ cpuid-copy ,(layout layout :cpuid-copy))
      (equ gcm-code ,(layout layout :gcm-code))
      (equ gcm-work ,(layout layout :gcm-work))
      (equ msg-page (+ gcm-work #x1000))
      (equ pat-page (+ gcm-work #x2000))
      (equ vmpck0 (+ secrets-copy #x20))
      (equ results ,rb)
      (equ results-end ,re)
      (equ fb-info #x1B000)                         ; boot-uefi-x64 +FB-INFO-BASE+ .. +FB-VALID-ADDR+
      (equ fb-valid #x1B020)
      (equ rec #x1B0C0)                             ; the UEFI stub's loader record words
      (equ memmap ,(layout layout :memmap))
      (equ tail-addr #x20000)
      (equ sbase ,sb)                               ; the builder's shared region
      (equ ghcb (+ sbase #x1FF000))                 ; its GHCB: the last page (SNP-GHCB-ADDR)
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
      (store (mem rip ghcb-cur) rax)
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
      (lea rsi (mem rip msg-crlf))
      (call puts)
      ;; the blob is this shim and the kernel, and nothing else: no inputs are in it
      (load rax (mem nil (+ ho 56)))
      (alu cmp rax (+ pad ksize))
      (jcc ne fail-size)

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
      (mov-ri r13d results)                         ; the results region, from there on: made shared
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
      (load rcx (mem nil (+ ho 32)))                ; stage 0's shared region: C=0 until we
      (alu-rr cmp rdx rcx)                          ; have our own GHCB
      (jcc e pd-shared)
      (alu cmp rdx sbase)
      (jcc e pd-shared)
      (mov-ri eax results)
      (alu-rr cmp rdx rax)
      (jcc b pd-private)
      (mov-ri eax results-end)
      (alu-rr cmp rdx rax)
      (jcc b pd-shared)
      pd-private
      (mov-rr rax rdx)
      (alu or rax #x83)
      (alu-rr or rax rbx)
      (jmp pd-store)
      pd-shared
      (mov-rr rax rdx)
      (alu or rax #x83)
      pd-store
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
      (mov-ri rax ,(logior 103 (ash #x700 16) (ash #x89 40)))   ; #x18 the TSS: base #x700, limit 103
      (store (mem nil (+ gdt 24)) rax)
      (store-imm 64 (mem nil (+ gdt 32)) 0)
      (mov-ri edi tss)
      (alu-rr xor eax eax)
      (mov-ri ecx 13)
      (rep-stosq)
      (store-imm 64 (mem nil (+ tss #x24)) stop-stack)          ; IST1
      (store-imm 16 (mem nil (+ tss #x66)) 104)                 ; no I/O bitmap
      (store-imm 16 (mem nil gdtr) 39)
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
      (mov-ri eax #x18)
      (ltr-ax)
      ;; the resident block at its address, and the IDT: every gate into the block's copy
      (lea rsi (mem rip resident-start))
      (mov-ri edi resident)
      (mov-ri ecx (- resident-end resident-start))
      (rep-movsb)
      (lea rsi (mem rip crypto-start))
      (mov-ri edi gcm-code)
      (mov-ri ecx (- crypto-end crypto-start))
      (rep-movsb)
      (mov-ri edi idt)
      (mov-ri eax resident)                         ; EXC-0; the stubs are of one size
      (mov-ri r8d (- exc-1 exc-0))
      (mov-ri ecx 256)
      idt-loop
      (call set-gate)
      (alu-rr add eax r8d)
      (alu add rdi 16)
      (unary dec ecx)
      (jcc nz idt-loop)
      (store-imm 16 (mem nil idtr) 4095)
      (store-imm 64 (mem nil (+ idtr 2)) idt)
      (lidt (mem nil idtr))

      ;; ---------------------------------------------------------------- 5. SNP: our GHCB
      (alu-mi cmp 64 (mem nil snp) 0)
      (jcc e no-snp-switch)
      (mov-ri r12d sbase)
      (mov-ri r13d (+ sbase #x200000))
      (call make-shared)
      (mov-ri r12d results)
      (mov-ri r13d results-end)
      (call make-shared)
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
      (mov-ri eax ghcb)
      (store (mem rip ghcb-cur) rax)                ; port I/O through it from here
      (store (mem nil (+ resident (- ghcb-cur resident-start))) rax)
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
      ;; the SNP status block (snp-x64 +SNP-STATUS-BASE+; the words the kernel reads)
      (mov-ri edi st)
      (alu-rr xor eax eax)
      (mov-ri ecx 19)
      (rep-stosq)
      (load rax (mem nil snp))
      (store (mem nil st) eax)                      ; +0  active
      ;; +30, +48, +50: the block's routines for Lisp, as function words (address | 3)
      (store-imm 64 (mem nil (+ st #x30)) (+ resident (- lisp-vmgexit resident-start) 3))
      (store-imm 64 (mem nil (+ st #x48)) (+ resident (- lisp-io resident-start) 3))
      (store-imm 64 (mem nil (+ st #x50)) (+ resident (- lisp-wipe resident-start) 3))
      (store-imm 64 (mem nil (+ st #x70)) (+ gcm-code (- lisp-gcm crypto-start) 3))
      (store-imm 64 (mem nil (+ st #x78)) (+ gcm-code (- lisp-patterns crypto-start) 3))
      (store-imm 64 (mem nil (+ st #x80)) (+ gcm-code (- lisp-scan crypto-start) 3))
      (store-imm 64 (mem nil (+ st #x88)) msg-page)
      (store-imm 64 (mem nil (+ st #x90)) pat-page)
      (store-imm 64 (mem nil (+ st #x38)) ghcb)
      (store-imm 64 (mem nil (+ st #x40)) sbase)
      (mov-ri eax results)                          ; +58, +60: the results region
      (store (mem nil (+ st #x58)) rax)
      (mov-ri eax (- results-end results))
      (store (mem nil (+ st #x60)) rax)
      ;; the secrets page, copied out from under the kernel: +28
      (alu-mi cmp 64 (mem nil snp) 0)
      (jcc e secrets-done)
      (load rsi (mem nil (+ ho 96)))
      (mov-ri edi secrets-copy)
      (mov-ri ecx 512)
      (rep-movsq)
      (store-imm 64 (mem nil (+ st #x28)) secrets-copy)
      ;; ... and the CPUID page (the host's; the PSP checked the entries in it): +68
      (load rsi (mem nil (+ ho 88)))
      (mov-ri edi cpuid-copy)
      (mov-ri ecx 512)
      (rep-movsq)
      (store-imm 64 (mem nil (+ st #x68)) cpuid-copy)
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
      (store-imm 64 (mem nil (+ memmap #x68)) ,(/ (- rb #x100000) 4096))
      ;; the UEFI stub's loader record: all zero, nothing was loaded
      (mov-ri edi rec)
      (alu-rr xor eax eax)
      (mov-ri ecx 8)
      (rep-stosq)

      ;; ---------------------------------------------------------------- 7. the tail
      (lea rsi (mem rip msg-jump))
      (call puts)
      (lea rsi (mem rip tail))
      (mov-ri edi tail-addr)
      (mov-ri ecx (- tail-end tail))
      (rep-movsb)
      ;; all of RAM is ours and validated now: STOP may zero it, from 1 MB up
      (mov-ri eax ram-end)
      (store (mem nil (+ resident (- wipe-end resident-start))) rax)
      (mov-ri esi (+ entry pad))                    ; the kernel in the blob
      (mov-ri edi kload)
      (mov-ri ecx ksize)
      (mov-ri eax tail-addr)
      (jmp-reg rax)

      ;; Position-independent: it runs at TAIL-ADDR, below everything it moves.  The kernel's
      ;; new place overlaps its old one below it (a forward copy is safe); what the blob leaves
      ;; behind above the kernel's end is zeroed, like the rest of RAM.
      tail
      (cld)
      (rep-movsb)
      (alu-rr xor eax eax)
      (mov-ri ecx (- (+ entry pad) kload))
      (rep-stosb)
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
      (load rax (mem rip ghcb-cur))
      (alu-rr test rax rax)
      (jcc z check-psc-done)
      (alu-rr xor edx edx)
      (mov-ri ecx msr-ghcb)
      (wrmsr)
      check-psc-done
      (ret)

      make-shared                                   ; every page of [R12, R13): PSC to shared
      (mov-rr eax r12d)
      (alu or eax #x14)
      (mov-ri edx (ash 2 20))
      (call ghcb-msr)
      (call check-psc)
      (alu add r12 #x1000)
      (alu-rr cmp r12 r13)
      (jcc b make-shared)
      (ret)

      ;; ================================================================ the resident block
      ;; position-independent: (mem rip ...) and relative calls inside it, absolute addresses out
      (align 4096)
      resident-start
      ,@(loop for v below 256 append `(,(exc v) (mov-ri al ,v) (jmp stop)))   ; 7 bytes each
      ;; STOP: AL the vector.  On IST1; the frame (an error code first, or not) is on top of it.
      stop
      (cli)
      (cld)
      (movzx r12d al)
      (load r13 (mem rsp 0))
      (load r14 (mem rsp 8))
      (mov-rc r15 cr2)
      (load rcx (mem rip stopping))
      (unary-m inc 64 (mem rip stopping))
      (alu-rr test rcx rcx)
      (jcc nz stop-now)                             ; an exception inside STOP
      (mov-ri edi secrets-copy)                     ; the keys first
      (alu-rr xor eax eax)
      (mov-ri ecx 512)
      (rep-stosq)
      (mov-ri edi gcm-work)
      (mov-ri ecx ,(* 3 512))
      (rep-stosq)
      (call wipe-registers)
      (alu-rr xor ebx ebx)
      (alu-rr xor ebp ebp)
      (load rcx (mem rip wipe-end))                 ; then [1 MB, WIPE-END), once it is set
      (alu-rr test rcx rcx)
      (jcc z stop-say)
      (mov-ri edi #x100000)
      (alu-rr sub rcx rdi)
      (shift shr rcx 3)
      (alu-rr xor eax eax)
      (rep-stosq)
      stop-say
      (lea rsi (mem rip msg-stop))
      (call puts)
      (mov-rr eax r12d)
      (call puthex8)
      (lea rsi (mem rip msg-stop-at))
      (call puts)
      (mov-rr rax r13)
      (call puthex64)
      (mov-ri eax #x20)
      (call putc)
      (mov-rr rax r14)
      (call puthex64)
      (lea rsi (mem rip msg-stop-cr2))
      (call puts)
      (mov-rr rax r15)
      (call puthex64)
      (lea rsi (mem rip msg-stopped))
      (call puts)
      (load rax (mem rip wipe-end))
      (call puthex64)
      (lea rsi (mem rip msg-zeroed))
      (call puts)
      stop-now
      (mov-ri bl #x10)
      halt-term                                     ; BL the code: the TERMINATE request, then HLT
      (load rcx (mem rip ghcb-cur))
      (alu-rr test rcx rcx)
      (jcc z halt-loop)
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

      ;; io-info: one port access.  EDX = SW_EXITINFO1 (port << 16 | bytes << 4 | 1 for IN), EAX the
      ;; value for OUT; IN's value in EAX.  Under SNP the GHCB's IOIO exit on GHCB-CUR (stage 0's
      ;; GHCB, then ours); without it the instruction.  Clobbers RAX RCX RDX.
      io-info
      (load rcx (mem rip ghcb-cur))
      (alu-rr test rcx rcx)
      (jcc nz io-ghcb)
      (mov-rr ecx edx)
      (shift shr edx 16)
      (test-ri ecx 1)
      (jcc nz io-in)
      (test-ri ecx #x10)
      (jcc nz io-out8)
      (test-ri ecx #x20)
      (jcc nz io-out16)
      (out 32)
      (ret)
      io-out16
      (out 16)
      (ret)
      io-out8
      (out 8)
      (ret)
      io-in
      (alu-rr xor eax eax)
      (test-ri ecx #x10)
      (jcc nz io-in8)
      (test-ri ecx #x20)
      (jcc nz io-in16)
      (in 32)
      (ret)
      io-in16
      (in 16)
      (ret)
      io-in8
      (in 8)
      (ret)
      io-ghcb
      (push rbx)
      (load rbx (mem rip ghcb-cur))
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
      (mov-ri bl 9)
      (jmp halt-term)

      ;; For Lisp, by FUNCALL of the status block's words: arguments tagged fixnums in RSI, RDI, the
      ;; answer in RAX.  LISP-IO: (info value) -> IN's value (some 32 bits after an OUT).
      (align 16)
      lisp-io
      (push rcx)
      (push rdx)
      (mov-rr rdx rsi)
      (shift sar rdx 1)
      (mov-rr rax rdi)
      (shift sar rax 1)
      (call io-info)
      (mov-rr eax eax)                              ; 32 bits: a fixnum whatever the host wrote
      (shift shl rax 1)
      (pop rdx)
      (pop rcx)
      (ret)
      (align 16)
      lisp-vmgexit                                  ; the GHCB MSR holds our GHCB since IO-INFO
      (vmgexit)
      (mov-ri eax nil-word)
      (ret)
      (align 16)
      lisp-wipe                                     ; a call's scratch registers, and the dead stack
      (mov-ri edi (- stack-top #x2000000))          ; (the stack's 32 MB; RSP is in it)
      (mov-rr rcx rsp)
      (alu-rr sub rcx rdi)
      (shift shr rcx 3)
      (alu-rr xor eax eax)
      (cld)
      (rep-stosq)
      (call wipe-registers)
      (mov-ri eax nil-word)
      (ret)
      wipe-registers                                ; keeps RBX RBP RSP R12-R15 (Lisp's own)
      ,@(loop for i below 16 for x = (intern (format nil "XMM~D" i)) collect `(pxor ,x ,x))
      ,@(loop for r in '(eax ecx edx esi edi r8d r9d r10d r11d) collect `(alu-rr xor ,r ,r))
      (ret)

      ;; output
      putc                                          ; AL to COM1; keeps all but RAX
      (push rcx)
      (push rdx)
      (movzx eax al)
      (mov-ri edx #x3F80010)
      (call io-info)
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
      (align 8)
      ghcb-cur (dq 0)                               ; the GHCB port I/O goes through, or 0: no SNP
      stopping (dq 0)                               ; STOP has begun
      wipe-end (dq 0)                               ; the end of the RAM STOP zeroes, once it is ours
      hexdigits (db "0123456789abcdef")
      msg-stop     (db 13 10 "GUEST-STOPPED: exception " 0)
      msg-stop-at  (db " stack " 0)
      msg-stop-cr2 (db " cr2 " 0)
      msg-stopped  (db "; keys, and RAM from 1 MB up to " 0)
      msg-zeroed   (db " zeroed" 13 10 0)
      resident-end
      (code64)

      ;; ================================================================ the crypto block
      ;; position-independent like the resident block; its data pages are absolute
      (align 4096)
      crypto-start
      ;; For Lisp, tagged arguments in RSI, RDI; they clobber what any call may.
      ;; LISP-GCM (op): 0 seals the message page under VMPCK0, 1 opens it -> 1, or 0 if refused
      lisp-gcm
      (mov-rr rdi rsi)
      (shift sar rdi 1)
      (mov-ri esi msg-page)
      (mov-ri edx vmpck0)
      (call gcm)
      (shift shl rax 1)
      (ret)
      ;; LISP-PATTERNS (key slot): key KEY's four patterns at pattern SLOT -> 4, or 0 for no key.
      ;; For slot 0 also H and its reverse in the message page: the scan's control for H.
      (align 16)
      lisp-patterns
      (push rbx)
      (push r12)
      (mov-rr rdx rsi)                              ; tagged: KEY * 2
      (shift shl rdx 4)
      (alu add rdx vmpck0)
      (mov-rr r12 rdi)                              ; tagged: SLOT * 2
      (mov-rr rbx r12)
      (shift shl rbx 3)
      (alu add rbx pat-page)
      (load rax (mem rdx 0))
      (alu-rm or rax (mem rdx 8))
      (alu-rm or rax (mem rdx 16))
      (alu-rm or rax (mem rdx 24))
      (jcc z pat-none)
      (movdqu xmm0 (mem rdx 0))
      (movdqu (mem rbx 0) xmm0)
      (movdqu xmm0 (mem rdx 16))
      (movdqu (mem rbx 16) xmm0)
      (lea rsi (mem rbx 32))
      (call gcm-h)
      (load rax (mem rbx 32))
      (load rcx (mem rbx 40))
      (bswap rax)
      (bswap rcx)
      (store (mem rbx 48) rcx)
      (store (mem rbx 56) rax)
      (alu-rr test r12 r12)
      (jcc nz pat-some)
      (movdqu xmm0 (mem rbx 32))
      (movdqu (mem nil msg-page) xmm0)
      (movdqu xmm0 (mem rbx 48))
      (movdqu (mem nil (+ msg-page 64)) xmm0)
      pat-some
      (pxor xmm0 xmm0)
      (mov-ri eax 8)
      (jmp pat-out)
      pat-none
      (alu-rr xor eax eax)
      pat-out
      (alu-rr xor ecx ecx)
      (alu-rr xor edx edx)
      (pop r12)
      (pop rbx)
      (ret)
      ;; LISP-SCAN (lo hi): every 4-aligned place in [LO, HI) against the patterns.  In the scan's
      ;; page: +0 the patterns, 16 bytes each; +#x100 a u32 count for each; +#x140 u32 hits listed,
      ;; +#x144 u32 patterns in use, +#x148 u32 1 to zero what is found; +#x150 the first 16 hits, u64
      ;; address and u64 pattern number
      (align 16)
      lisp-scan
      (mov-rr r8 rsi)
      (shift sar r8 1)
      (mov-rr r9 rdi)
      (shift sar r9 1)
      (alu sub r9 16)
      (load r10d (mem nil (+ pat-page #x144)))
      scan-loop
      (alu-rr cmp r8 r9)
      (jcc a scan-done)
      (load eax (mem r8 0))
      (mov-ri edi pat-page)
      (alu-rr xor ecx ecx)
      scan-pat
      (alu-rm cmp eax (mem rdi 0))
      (jcc e scan-maybe)
      scan-next
      (alu add rdi 16)
      (unary inc ecx)
      (alu-rr cmp ecx r10d)
      (jcc b scan-pat)
      (alu add r8 4)
      (jmp scan-loop)
      scan-maybe
      (load rdx (mem r8 4))
      (alu-rm cmp rdx (mem rdi 4))
      (jcc ne scan-next)
      (load edx (mem r8 12))
      (alu-rm cmp edx (mem rdi 12))
      (jcc ne scan-next)
      (unary-m inc 32 (mem nil (+ pat-page #x100) rcx 4))
      (load edx (mem nil (+ pat-page #x140)))
      (alu cmp edx 16)
      (jcc ae scan-listed)
      (unary-m inc 32 (mem nil (+ pat-page #x140)))
      (shift shl edx 4)
      (store (mem rdx (+ pat-page #x150)) r8)
      (store (mem rdx (+ pat-page #x158)) rcx)
      scan-listed
      (alu-mi cmp 32 (mem nil (+ pat-page #x148)) 0)
      (jcc e scan-next)
      (store-imm 64 (mem r8 0) 0)
      (store-imm 64 (mem r8 8) 0)
      (jmp scan-next)
      scan-done
      (alu-rr xor eax eax)
      (alu-rr xor edx edx)
      (ret)
      ,@(snp-gcm-forms:forms)
      crypto-end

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
      (jmp halt-term)
      set-gate                                      ; IDT entry at RDI -> RAX, selector #x10
      (push rdx)
      (mov-rr rdx rax)
      (store (mem rdi 0) eax)                       ; offset 15:0 and (overwritten) 31:16
      (store-imm 16 (mem rdi 2) #x10)
      (store-imm 16 (mem rdi 4) #x8E01)             ; present, DPL 0, interrupt gate, IST1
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
      msg-hello     (db "stage0-builder: SEV_STATUS " 0)
      msg-blob      (db " blob " 0)
      msg-kernel    (db " kernel " 0)
      msg-ram       (db "stage0-builder: RAM: " 0)
      msg-pages     (db " pages taken" 13 10 0)
      msg-ghcb      (db "stage0-builder: the builder's GHCB is registered; stage 0's shared region is private" 13 10 0)
      msg-jump      (db "stage0-builder: kernel to #x100000, jump" 13 10 0)
      msg-handoff   (db "stage0-builder: HALT: not stage 0's hand-off" 0)
      msg-size      (db "stage0-builder: HALT: the blob's sizes do not fit the layout" 0)
      msg-snp       (db "stage0-builder: HALT: GHCB registration refused" 0)
      msg-psc       (db "stage0-builder: HALT: page state change refused" 0)
      msg-pval      (db "stage0-builder: HALT: PVALIDATE failed" 0)
      msg-code      (db " -- code " 0)
      msg-crlf      (db 13 10 0)
      (align 8)
      snp (dq 0)                                    ; 1 under SNP
      pages (dq 0)
      ho (space 144)                                ; the hand-off, copied
      skips (space ,(* 16 8))
      (align 16)
      (space #x4000)
      shim-stack-top)))
