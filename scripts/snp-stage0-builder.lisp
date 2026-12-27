;;;; snp-stage0-builder.lisp -- the attested builder as the blob stage 0 (stage0/) runs: the ENTRY SHIM, a flat
;;;; 64-bit program at #x1000000 that makes the machine the builder's kernel expects, and the code that stays
;;;; with the kernel.  docs/snp-stage0.md, "The builder under stage 0".
;;;;
;;;; THE BLOB (scripts/snp-stage0-blob.py joins it; stage 0 hashes all of it, so the launch
;;;; measurement covers every byte):
;;;;   +0        this program, zero-padded to PAD
;;;;   +PAD      the builder's kernel: the bytes the UEFI builder image (mvm/build-uefi-builder.lisp)
;;;;             copies to #x100000 -- taken out of builder.efi unchanged, to the blob's end
;;;; No inputs: the kernel reads its input archive from fw_cfg itself and runs nothing of it until
;;;; its SHA-256 is the HOST_DATA of the guest's own report (lib/bare-build-host.lisp), so one
;;;; blob, one ROM and one launch measurement serve every release.
;;;;
;;;; WHAT IT IS HANDED.  Proved of stage 0 (proof/stage0/lean/Stage0/Statement.lean, AtBlob): the CPU comes to the
;;;; first byte of this very blob, in validated memory that is the guest's alone; the low 4 GB are mapped onto
;;;; themselves, private but for the 2 MB at #x600000; there is no interrupt gate; and RDI points at a struct whose field
;;;; +16 is the C-bit's mask.  That mask is all that is read of it: every other field is a constant of stage 0's, and is
;;;; one here too.
;;;; Not in the theorem, and so not needed to be true for more than going on: which other pages are valid.  Stage 0's
;;;; source says its 72 KB at #x800000 (its tables, the CPUID page, the secrets page) and the blob's last page to a
;;;; multiple of 64 KB.  If it were otherwise a PVALIDATE below would refuse, or an access fault.  What is past the
;;;; blob's end there is the host's bytes.  Nothing is assumed of the stack, the flags, the segment registers or SSE:
;;;; the first instructions see to those that matter.
;;;; There is one machine to run on: an SEV-SNP guest.  Stage 0 starts nothing else.
;;;;
;;;; WHAT IT DOES
;;;;   0. a stack of its own, in the blob's padding; interrupts off; SSE on
;;;;   1. low RAM, [0, 640 KB): each page made private, PVALIDATEd and zeroed; then LOW-IMAGE, below, copied to
;;;;      it in one piece: the interrupt table, the resident block, the kernel's words with the GDT and the TSS,
;;;;      the last step's code, the crypto block
;;;;   2. the builder's two shared regions given to the host, and its GHCB registered
;;;;   3. the secrets page and the CPUID page copied to low RAM, and the secrets page itself zeroed: from here on
;;;;      the PSP's keys are in one place
;;;;   4. page tables like stage 0's, with the builder's shared regions in place of its own; the GDT, the TSS and
;;;;      the interrupt table.  FROM HERE ON any exception or interrupt stops the guest, in STOP.  Before, the
;;;;      table is stage 0's empty one, and the CPU shuts down
;;;;   5. all other RAM up to the results region made private, PVALIDATEd and zeroed, stage 0's shared pages
;;;;      among it
;;;;   6. TAIL, in low RAM: the kernel moved to #x100000 (it overlaps the blob), what is left of the blob zeroed,
;;;;      the registers the kernel starts with, and the jump
;;;; A page already valid, a page the host will not change, or a GHCB it will not have: the guest ends, with a
;;;; code (GHCB TERMINATE, reason set #xB) and no words.
;;;;
;;;; THE RESIDENT BLOCK (one page) is everything of the guest that talks to the hypervisor or meets an exception:
;;;;   EXC-0 .. EXC-255  the gates' targets, all to STOP: zero the keys (our copy of the secrets page and
;;;;                     the message page), the registers and [1 MB, WIPE-END), say which
;;;;                     vector, ask the host to end the guest, HLT for good.  WIPE-END is the end of
;;;;                     RAM from this shim's last step on and 0 before it (not all of RAM is ours to
;;;;                     touch yet, and there is no key in it).  It never returns, whatever the vector or the
;;;;                     #VC exit code: the hypervisor can inject any of them at any instruction, so none of
;;;;                     them says anything about the instruction it interrupted.  An event inside STOP begins
;;;;                     it again, but only for the keys and the registers, a few dozen instructions, and then the
;;;;                     TERMINATE request and the HLT loop; the ninth goes there at once
;;;;   IO-INFO           one port access, EDX = SW_EXITINFO1: the GHCB's IOIO exit.  LISP-IO is the same for
;;;;                     Lisp (tagged arguments)
;;;;   LISP-VMGEXIT      VMGEXIT with the GHCB the caller filled (vessel kernel/net/snp-ghcb.lisp)
;;;;   LISP-WIPE         zeroes XMM0-15, the scratch registers and the dead stack
;;;; THE CRYPTO BLOCK, one page too, is everything that touches a PSP key; Lisp never does:
;;;;   LISP-GCM          seal or open the message page under VMPCK0 (scripts/snp-gcm-forms.lisp: constant
;;;;                     time, and no round key, H or keystream outside the XMM registers)
;;;;   LISP-ERASE        the end of the keys: count each one in all private RAM, zero it, count again
;;;;
;;;; Forms as scripts/snp-asm.lisp reads them (MODUS.ASM's encoders), assembled and cross-checked against GNU
;;;; as and llvm-mc by scripts/snp-asm.sh --builder-shim.

(defpackage #:snp-stage0-builder (:use #:cl) (:export #:program))
(in-package #:snp-stage0-builder)

(defun layout (plist key)
  (multiple-value-bind (ind val) (get-properties plist (list key))
    (unless ind (error "snp-stage0-builder: the layout has no ~S" key))
    val))

(defun exc (v) (intern (format nil "EXC-~D" v) '#:snp-stage0-builder))

(defun low (label)
  "Where LABEL, in LOW-IMAGE, is once that is copied."
  `(+ idt (- ,label low-image)))

(defun gate (v resident)
  "The interrupt table's entry for vector V: an interrupt gate, selector #x10, on IST1's stack, to EXC-V."
  (let ((at (+ resident (* 7 v))))        ; a stub is 7 bytes
    `(dq ,(logior (ldb (byte 16 0) at) (ash #x10 16) (ash #x8E01 32) (ash (ldb (byte 16 16) at) 48)) 0)))

(defun program (layout kernel-size &key (pad #x10000))
  "LAYOUT: the plist mvm/build-uefi-builder.lisp writes next to the image (OUT.layout).
   KERNEL-SIZE: the kernel's bytes in the blob (scripts/snp-stage0-blob.py, out of builder.efi).
   PAD: where the kernel starts in the blob; this program must fit below it."
  (let* ((shared (layout layout :snp-shared-base))
         (results (layout layout :results-base))
         (end (layout layout :ram-end))
         (idt (layout layout :idt))
         (kernel (layout layout :kernel-load))
         (memmap (layout layout :memmap))
         (secrets (layout layout :secrets-copy))
         (gdt (+ memmap #x100))
         (tss (+ memmap #x140))
         (blob #x1000000)
         (valid (logandc2 (+ blob pad kernel-size #xFFFF) #xFFFF))) ; the end of what stage 0 validated
    (unless (= (layout layout :snp-shared-size) #x200000) (error "the shared region is not 2 MB"))
    (unless (zerop (logand (logior shared results end) #x1FFFFF)) (error "a shared region is not 2 MB aligned"))
    (unless (= (+ results (layout layout :results-size)) end) (error "the results region is not the end of RAM"))
    (unless (< #x812000 (+ kernel kernel-size)) (error "the kernel does not cover stage 0's pages"))
    (unless (< valid shared) (error "the blob runs into the shared region"))
    `((equ ram-end ,end)
      (equ stack-top ,(layout layout :stack-top))
      (equ nil-word #xDEAD0001)
      (equ pt ,(layout layout :page-tables))        ; PML4 +0, PDPT +#x1000, PDs +#x2000..+#x5FFF
      (equ idt ,idt)
      (equ secrets ,secrets)
      (equ cpuid-copy ,(layout layout :cpuid-copy))
      (equ msg-page ,(layout layout :message-page))
      (equ shared ,shared)
      (equ results ,results)
      (equ ghcb (+ shared #x1FF000))                ; the shared region's last page (SNP-GHCB-ADDR)
      (equ msr-ghcb #xC0010130)
      entry
      (mov-ri esp ,(+ blob pad))                    ; the zeros between this program and the kernel
      (cli)
      (cld)
      (load r15 (mem rdi 16))                       ; the C-bit
      (mov-rc rax cr0)                              ; SSE: MP on, EM and TS off
      (alu and eax -13)
      (alu or eax 2)
      (mov-cr cr0 rax)
      (mov-rc rax cr4)                              ; OSFXSR | OSXMMEXCPT
      (alu or eax #x600)
      (mov-cr cr4 rax)

      ;; 1. low RAM
      (alu-rr xor r12d r12d)
      (mov-ri r13d #xA0000)
      (call take)
      (mov-ri esi low-image)
      (mov-ri edi idt)
      (mov-ri ecx (- low-end low-image))
      (rep-movsb)

      ;; 2. what the host is to share, and the GHCB
      (mov-ri r12d shared)
      (mov-ri r13d (+ shared #x200000))
      (call share)
      (mov-ri r12d results)
      (mov-ri r13d ram-end)
      (call share)
      (mov-ri eax (logior ghcb #x12))
      (alu-rr xor edx edx)
      (call ghcb-msr)
      (mov-ri bl 6)
      (alu cmp eax (logior ghcb #x13))
      (jcc ne terminate)
      (alu-rr test edx edx)
      (jcc nz terminate)

      ;; 3. the PSP's two pages
      (mov-ri esi #x811000)
      (mov-ri edi secrets)
      (mov-ri ecx 512)
      (rep-movsq)
      (mov-ri edi #x811000)
      (alu-rr xor eax eax)
      (mov-ri ecx 512)
      (rep-stosq)
      (mov-ri esi #x810000)
      (mov-ri edi cpuid-copy)
      (mov-ri ecx 512)
      (rep-movsq)

      ;; 4. page tables, in RAM that is zero.  Accessed and dirty bits are set, so the CPU has none to write
      (mov-ri eax (+ pt #x1023))
      (alu-rr or rax r15)
      (store (mem nil pt) rax)
      ,@(loop for i below 4
              append `((mov-ri eax (+ pt #x2023 ,(* i #x1000)))
                       (alu-rr or rax r15)
                       (store (mem nil (+ pt #x1000 ,(* i 8))) rax)))
      (mov-ri edi (+ pt #x2000))
      (mov-ri eax #xE3)
      (alu-rr or rax r15)
      (mov-ri ecx 2048)
      map
      (store (mem rdi 0) rax)
      (alu add rdi 8)
      (alu add rax #x200000)
      (unary dec ecx)
      (jcc nz map)
      ;; the shared regions: the C-bit is all there is in an entry's high half
      (store-imm 32 (mem nil (+ pt #x2004 ,(ash shared -18))) 0)
      (mov-ri edi (+ pt #x2004 ,(ash results -18)))
      (mov-ri ecx ,(ash (- end results) -21))
      map-results
      (store-imm 32 (mem rdi 0) 0)
      (alu add rdi 8)
      (unary dec ecx)
      (jcc nz map-results)
      (mov-ri eax pt)
      (alu-rr or rax r15)
      (mov-cr cr3 rax)
      ;; the selectors in use are stage 0's, #x10 for the code and #x18 for the data; #x20 is the TSS
      (lgdt (mem nil ,(low 'gdt-pointer)))
      (mov-ri eax #x20)
      (ltr-ax)
      (lidt (mem nil ,(low 'idt-pointer)))

      ;; 5. the rest of RAM
      ,@(loop for (lo hi) in `((,kernel #x800000) (#x812000 ,blob) (,valid ,shared) (,(+ shared #x200000) ,results))
              append `((mov-ri r12d ,lo) (mov-ri r13d ,hi) (call take)))
      (lea rsi (mem rip msg-jump))
      (call puts)

      ;; 6. all of RAM is ours and valid now: STOP may zero it, from 1 MB up
      (mov-ri eax ram-end)
      (store (mem nil ,(low 'wipe-end)) rax)
      (mov-ri eax ,(low 'tail))
      (jmp-reg rax)

      ;; take: every page of [R12, R13), at least one: private, PVALIDATEd (one already valid is refused), zeroed
      take
      (mov-ri edx (ash 1 20))
      (call page-state)
      (mov-rr rax r12)
      (alu-rr xor ecx ecx)
      (mov-ri edx 1)
      (mov-ri bl 8)
      (pvalidate)
      (jcc c terminate)
      (alu-rr test eax eax)
      (jcc nz terminate)
      ;; CVE-2024-36331: lines the host left in the cache for this page may still go to memory over ours.  AMD's remedy,
      ;; and Linux's (sev_evict_cache): read the page's first and last byte, before anything is written there
      (movzx eax (mem r12 0))
      (movzx eax (mem r12 4095))
      (mov-rr rdi r12)
      (alu-rr xor eax eax)
      (mov-ri ecx 512)
      (rep-stosq)
      (alu add r12 #x1000)
      (alu-rr cmp r12 r13)
      (jcc b take)
      (ret)
      ;; share: every page of [R12, R13) shared
      share
      (mov-ri edx (ash 2 20))
      (call page-state)
      (alu add r12 #x1000)
      (alu-rr cmp r12 r13)
      (jcc b share)
      (ret)
      page-state                                    ; the page at R12 to EDX's state
      (mov-rr eax r12d)
      (alu or eax #x14)
      (call ghcb-msr)
      (mov-ri bl 7)
      (alu and eax #xFFF)
      (alu cmp eax #x15)
      (jcc ne terminate)
      (alu-rr test edx edx)
      (jcc nz terminate)
      (ret)
      ghcb-msr                                      ; EDX:EAX to the host, and its answer
      (mov-ri ecx msr-ghcb)
      (wrmsr)
      (vmgexit)
      (rdmsr)
      (ret)
      msg-jump (db "stage0-builder: kernel to #x100000, jump" 13 10 0)

      ;; ================================================================ LOW-IMAGE, copied to IDT
      ;; it runs there: (mem rip ...) and relative calls inside it, absolute addresses out
      (align 4096)
      low-image
      ,@(loop for v below 256 collect (gate v (layout layout :resident)))

      ;; ---------------------------------------------------------------- the resident block
      (org low-image ,(- (layout layout :resident) idt))
      resident-start
      ,@(loop for v below 256 append `(,(exc v) (mov-ri al ,v) (jmp stop)))
      ;; STOP: AL the vector.  On IST1; the frame (an error code first, or not) is on top of it.
      stop
      (cli)
      (cld)
      (movzx r12d al)
      (load r13 (mem rsp 0))
      (load r14 (mem rsp 8))
      (mov-rc r15 cr2)
      (unary-m inc 64 (mem rip stopping))
      (load rcx (mem rip stopping))
      (alu cmp rcx 8)
      (jcc a stop-now)                              ; the host may send events for ever: not for ever here
      (call wipe-registers)
      ,@(loop for i below 8 collect `(movdqu (mem nil (+ secrets #x20 ,(* 16 i))) xmm0))
      (load rcx (mem rip stopping))
      (alu cmp rcx 1)
      (jcc ne stop-now)                             ; an event inside STOP: the keys are gone now, and that is all
      (alu-rr xor eax eax)
      (mov-ri edi secrets)
      (mov-ri ecx 512)
      (rep-stosq)
      (mov-ri edi msg-page)
      (mov-ri ecx 512)
      (rep-stosq)
      (alu-rr xor ebx ebx)
      (alu-rr xor ebp ebp)
      (load rcx (mem rip wipe-end))                 ; then [1 MB, WIPE-END), once it is set
      (alu-rr test rcx rcx)
      (jcc z stop-say)
      (mov-ri edi #x100000)
      (alu-rr sub rcx rdi)
      (shift shr rcx 3)
      (rep-stosq)
      stop-say
      (lea rsi (mem rip msg-stop))
      (call puts)
      (mov-rr rax r12)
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
      terminate                                     ; BL the code: the TERMINATE request, then HLT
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

      ;; io-info: one port access, the GHCB's IOIO exit.  EDX = SW_EXITINFO1 (port << 16 | bytes << 4 | 1 for IN),
      ;; EAX the value for OUT; IN's value in EAX.  Clobbers RAX RCX RDX BL.
      io-info
      (store-imm 64 (mem nil (+ ghcb #x3F0)) 0)     ; which fields are valid
      (store-imm 64 (mem nil (+ ghcb #x3F8)) 0)
      (store (mem nil (+ ghcb #x1F8)) rax)
      (store-imm 64 (mem nil (+ ghcb #x390)) #x7B)  ; exit code: IOIO
      (store (mem nil (+ ghcb #x398)) rdx)          ; info 1
      (store-imm 64 (mem nil (+ ghcb #x3A0)) 0)     ; info 2
      (store-imm 8 (mem nil (+ ghcb #x3F7)) #x80)   ; valid: RAX,
      (store-imm 8 (mem nil (+ ghcb #x3FE)) #x1C)   ; exit code, info 1, info 2
      (store-imm 16 (mem nil (+ ghcb #xFFA)) 2)     ; protocol version, usage
      (store-imm 32 (mem nil (+ ghcb #xFFC)) 0)
      (call ghcb-exit)
      (load rax (mem nil (+ ghcb #x398)))           ; 0: done
      (mov-ri bl 9)
      (alu-rr test eax eax)
      (jcc nz terminate)                            ; it cannot say so: that takes a port
      (load rax (mem nil (+ ghcb #x1F8)))
      (ret)
      ghcb-exit                                     ; VMGEXIT with the GHCB
      (mov-ri eax ghcb)
      (alu-rr xor edx edx)
      (mov-ri ecx msr-ghcb)
      (wrmsr)
      (vmgexit)
      (ret)

      ;; For Lisp, by FUNCALL of the words below: arguments tagged fixnums in RSI, RDI, the answer in RAX.
      ;; LISP-IO: (info value) -> IN's value (some 32 bits after an OUT).
      (align 16)
      lisp-io
      (push rbx)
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
      (pop rbx)
      (ret)
      (align 16)
      lisp-vmgexit
      (call ghcb-exit)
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

      ;; output, for STOP and this shim: it keeps RSI and R12-R15
      putc                                          ; AL to COM1
      (movzx eax al)
      (mov-ri edx #x3F80010)
      (jmp io-info)
      puts                                          ; the NUL-terminated string at RSI
      (movzx eax (mem rsi 0))
      (alu-rr test eax eax)
      (jcc z puts-done)
      (call putc)
      (unary inc rsi)
      (jmp puts)
      puts-done
      (ret)
      puthex8                                       ; AL (the rest of RAX zero)
      (shift ror rax 8)
      (mov-ri edi 2)
      (jmp puthex)
      puthex64                                      ; RAX
      (mov-ri edi 16)
      puthex                                        ; RAX's top EDI digits
      (mov-rr r8 rax)
      puthex-next
      (shift rol r8 4)
      (mov-rr eax r8d)
      (alu and eax 15)
      (lea rdx (mem rip hexdigits))
      (movzx eax (mem rdx 0 rax 1))
      (call putc)
      (unary dec edi)
      (jcc nz puthex-next)
      (ret)
      (align 8)
      stopping (dq 0)                               ; STOP has begun
      wipe-end (dq 0)                               ; the end of the RAM STOP zeroes, once it is ours
      hexdigits (db "0123456789abcdef")
      msg-stop     (db 13 10 "GUEST-STOPPED: exception " 0)
      msg-stop-at  (db " stack " 0)
      msg-stop-cr2 (db " cr2 " 0)
      msg-stopped  (db "; keys, and RAM from 1 MB up to " 0)
      msg-zeroed   (db " zeroed" 13 10 0)

      ;; ---------------------------------------------------------------- the words the kernel reads
      ;; (boot/snp-x64.lisp +SNP-STATUS-BASE+; a routine is its address | 3, a function to Lisp)
      (org low-image ,(- (layout layout :snp-status) idt))
      (dq 1 0 0 0 0)                                ; +0: this is an SNP guest
      (dq secrets)                                  ; +28
      (dq (+ ,(low 'lisp-vmgexit) 3))               ; +30
      (dq ghcb)                                     ; +38
      (dq shared)                                   ; +40
      (dq (+ ,(low 'lisp-io) 3))                    ; +48
      (dq (+ ,(low 'lisp-wipe) 3))                  ; +50
      (dq results)                                  ; +58
      (dq (- ram-end results))                      ; +60
      (dq cpuid-copy)                               ; +68
      (dq (+ ,(low 'lisp-gcm) 3))                   ; +70
      (dq (+ ,(low 'lisp-erase) 3))                 ; +78
      (dq 0)
      (dq msg-page)                                 ; +88
      ;; the memory map the image checks its layout against: UEFI memory descriptors (48 bytes: type 7, start,
      ;; virtual, pages, attributes), after their total and single size and a version
      (org low-image ,(- memmap idt))
      (dq 96 48 1 0)
      (dq 7 0 0 ,(ash #xA0000 -12) 0 0)
      (dq 7 ,kernel 0 ,(ash (- results kernel) -12) 0 0)
      (org low-image ,(- gdt idt))
      gdt
      (dq 0 0)
      (dq #x00AF9B000000FFFF)                       ; #x10: 64-bit code
      (dq #x00CF93000000FFFF)                       ; #x18: data
      (dq ,(logior 103 (ash tss 16) (ash #x89 40)) 0) ; #x20: the TSS, 104 bytes, below 16 MB
      (org low-image ,(- tss idt))
      (space 36) (dq ,(+ (layout layout :stop-stack-page) #x1000)) ; IST1
      (space 58) (dw 104)                           ; no I/O bitmap
      (align 16)
      gdt-pointer (dw 47) (dq ,gdt)
      (align 16)
      idt-pointer (dw 4095) (dq idt)

      ;; ---------------------------------------------------------------- the last step
      ;; it runs in low RAM, below everything it moves.  The kernel's new place overlaps its old one below it (a
      ;; forward copy is safe); above the kernel's end, all that stage 0 validated of the blob is zeroed
      (org low-image ,(- #x20000 idt))
      tail
      (mov-ri esi ,(+ blob pad))
      (mov-ri edi ,kernel)
      (mov-ri ecx ,kernel-size)
      (rep-movsb)
      (alu-rr xor eax eax)
      (mov-ri ecx ,(- valid kernel kernel-size))
      (rep-stosb)
      (mov-ri r15d nil-word)                        ; the UEFI stub's registers at the jump
      (mov-ri r12d #x10000000)                      ; where Lisp allocates
      (mov-ri r14d ,(layout layout :heap-end))
      (mov-ri esp stack-top)
      (mov-rr rbp rsp)
      (mov-ri eax ,kernel)
      (jmp-reg rax)

      ;; ---------------------------------------------------------------- the crypto block
      (org low-image ,(- (layout layout :gcm-code) idt))
      crypto-start
      ;; For Lisp, tagged arguments; they clobber what any call may.
      ;; LISP-GCM (op): 0 seals the message page under VMPCK0, 1 opens it -> 1, or 0 if refused
      lisp-gcm
      (mov-rr rdi rsi)
      (shift sar rdi 1)
      (mov-ri esi msg-page)
      (mov-ri edx (+ secrets #x20))
      (call gcm)
      (shift shl rax 1)
      (ret)
      ;; LISP-ERASE (): for each VMPCK that is not zero: count it in RAM, zero it in the secrets page, count
      ;; again.  The counts go to the message page, 32 bytes a key: u32 1 for a key; then before and after,
      ;; three u32 each: its first half, its second, its H (as AES gives it, reversed, and H*x: one count)
      (align 16)
      lisp-erase
      (push rbx)
      (push r12)
      (mov-ri r12d (+ secrets #x20))
      (mov-ri ebx msg-page)
      erase-key
      (movdqu xmm0 (mem r12 0))
      (movdqu xmm1 (mem r12 16))
      (ptest xmm0 xmm0)
      (jcc nz erase-this)
      (ptest xmm1 xmm1)
      (jcc z erase-next)
      erase-this
      (store-imm 32 (mem rbx 0) 1)
      (mov-rr rdx r12)
      (call gcm-key)
      (call count)
      (store (mem rbx 4) r8d)
      (store (mem rbx 8) r9d)
      (store (mem rbx 12) r10d)
      (pxor xmm0 xmm0)
      (movdqu (mem r12 0) xmm0)
      (movdqu (mem r12 16) xmm0)
      (call count)
      (store (mem rbx 16) r8d)
      (store (mem rbx 20) r9d)
      (store (mem rbx 24) r10d)
      erase-next
      (alu add r12 32)
      (alu add rbx 32)
      (alu cmp r12d (+ secrets #xA0))
      (jcc b erase-key)
      (call gcm-wipe)
      (alu-rr xor eax eax)
      (pop r12)
      (pop rbx)
      (ret)
      ;; count: how often the key in the registers is in RAM -> R8D, R9D, R10D, at the places of COUNT-RANGES.  The
      ;; patterns are in no memory.  A comparison gives one bit, whether all 128 are equal, and decides no branch:
      ;; anything less, "byte 3 is equal", would be the key's bytes, one by one, to a host that watches the registers'
      ;; save area
      count
      (alu-rr xor r8d r8d)
      (alu-rr xor r9d r9d)
      (alu-rr xor r10d r10d)
      (alu-rr xor eax eax)
      (lea rsi (mem rip count-ranges))
      count-range
      (load rdi (mem rsi 0))
      (load rcx (mem rsi 8))
      (load rdx (mem rsi 16))
      (alu add rsi 24)
      (alu-rr test rcx rcx)
      (jcc z count-done)
      count-place
      (movdqu xmm0 (mem rdi 0))
      ,@(loop for (pattern sum) in '((xmm8 r8d) (xmm9 r9d) (xmm7 r10d) (xmm6 r10d) (xmm10 r10d))
              append `((movdqa xmm1 ,pattern)
                       (pxor xmm1 xmm0)
                       (ptest xmm1 xmm1)
                       (sete al)
                       (alu-rr add ,sum eax)))
      (alu-rr add rdi rdx)
      (alu-rr cmp rdi rcx)
      (jcc b count-place)
      (jmp count-range)
      count-done
      (ret)
      ;; all private RAM: each range's first place, the first past its last, and the step.  Every 4-aligned place, but of
      ;; the secrets page every 16-aligned one: between those a register would have one word of a key, and zeros
      (align 16)
      count-ranges
      ,@(loop for (lo hi step) in `((0 ,(- secrets 12) 4) (,secrets ,(+ secrets 4096) 16) (,(+ secrets 4096) ,(- #xA0000 12) 4)
                                    (,kernel ,(- shared 12) 4) (,(+ shared #x200000) ,(- results 12) 4))
              collect `(dq ,lo ,hi ,step))
      (dq 0 0 0)
      ,@(snp-gcm-forms:forms)
      crypto-end
      (align 4096)
      low-end)))
