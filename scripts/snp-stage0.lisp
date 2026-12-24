;;;; snp-stage0.lisp -- our own SEV-SNP launch firmware: the whole measured launch payload.
;;;;
;;;; A 64 KB ROM that QEMU loads with -bios at the top of the first 4 GB.  The PSP measures all of
;;;; it.  It runs from the reset vector, reaches long mode, and under SEV-SNP does the guest's own
;;;; early work (page-state changes, PVALIDATE, the GHCB); then it reads ONE blob through QEMU's
;;;; fw_cfg into private memory, hashes the private copy (SHA-256), and either halts or jumps to
;;;; it.  The expected hash is in the ROM (EXPECTED-HASH, offset #xFF00), so the launch
;;;; measurement commits to exactly one blob.  The design, the hand-off struct and what a verifier
;;;; checks: docs/snp-stage0.md.
;;;;
;;;; THE RELEASE ROM RUNS NOWHERE BUT IN AN SEV-SNP GUEST.  SEV_STATUS (MSR C001_0131, which the
;;;; hypervisor cannot intercept) must read exactly 7, SEV + SEV-ES + SNP; any other value, or a #GP
;;;; on the read, halts before a page table is built.  There is no "no SEV" to fall back to, because a
;;;; host could bring it about: it can inject that #GP, and nothing the guest can look at says
;;;; otherwise.  (The CPUID page does not: the HOST supplies it, the PSP only checks its entries, and
;;;; a page with COUNT 0 passes.)  Without the C-bit in the page tables the guest's data, stack and
;;;; descriptor tables would be memory the host reads and writes.
;;;;
;;;; The ROMs that run on a plain machine are TEST ROMs, built only when asked for
;;;; (snp-stage0.sh --test-plain / --test-simulated-snp): other code, other bytes, another
;;;; measurement, and a tag at #xFF20 that says so, which the release scripts refuse
;;;; (snp-stage0-blob.py release-rom).  The plain one halts if SEV_STATUS is anything but 0.
;;;;
;;;; Written as forms for scripts/snp-stage0-forms.lisp, destination first; a bare symbol is a
;;;; label.  64-bit code is assembled by MODUS.ASM (mvm/x64-asm.lisp, mvm/x64-asm-host.lisp),
;;;; 32-bit code by translate-i386.lisp's I386-EMIT-*, and the 16-bit code is literal bytes.
;;;; scripts/snp-stage0.sh builds it and checks that GNU as and llvm-mc assemble the generated
;;;; GNU-as source to the same 65536 bytes.
;;;;
;;;; Host input this code reads: the fw_cfg file directory (to find opt/modus/blob and its size)
;;;; and the blob's bytes, both only through the bounce page and both before the hash check --
;;;; and the GHCB responses.  Nothing else from the host decides what runs.

(defpackage #:snp-stage0 (:use #:cl) (:export #:program))
(in-package #:snp-stage0)

(defun guid (s)
  "The 16 bytes of GUID S as it is stored (first three fields little-endian) as DB forms."
  (let ((h (remove #\- s)))
    (flet ((field (start len) (parse-integer h :start start :end (+ start len) :radix 16)))
      `((dd ,(field 0 8)) (dw ,(field 8 4) ,(field 12 4))
        (db ,@(loop for i from 16 below 32 by 2 collect (field i 2)))))))

(defvar *sim* nil
  "Test builds only: simulate SNP on a plain machine (see SIM-VMGEXIT).")
(defvar *plain* nil
  "Test builds only: run on a plain machine, without any of the SNP steps.")

;; The few places that talk to the hypervisor or the PSP, so a simulating test build can
;; replace exactly these and nothing else.
(defun wr-ghcb-msr () (if *sim* '((store (mem nil sim-msr) eax) (store (mem nil (+ sim-msr 4)) edx))
                          '((mov-ri ecx msr-ghcb) (wrmsr))))
(defun rd-ghcb-msr () (if *sim* '((load eax (mem nil sim-msr)) (load edx (mem nil (+ sim-msr 4))))
                          '((mov-ri ecx msr-ghcb) (rdmsr))))
(defun vmgexit* () (if *sim* '((call sim-vmgexit)) '((vmgexit))))
(defun pvalidate* () (if *sim* '((call sim-pvalidate)) '((pvalidate))))

(defun program (expected-hash &key (status-msr #xC0010131) simulate-snp plain no-cbit)
  "The ROM's forms; EXPECTED-HASH is the blob's SHA-256 as 32 octets.  With no key given, the
   release ROM.  The keys are for test builds only: PLAIN, no SNP at all; SIMULATE-SNP, the SNP path on
   a plain machine, the hypervisor and PVALIDATE simulated (test/snp/stage0-boot.sh); STATUS-MSR
   (with PLAIN), another MSR number, to make the read fault on a CPU that knows SEV_STATUS;
   NO-CBIT, no C-bit in the page tables (:ALL) or in the entry of stage 0's own work area (:WORK), to
   see an SNP guest end there."
  (assert (= (length expected-hash) 32))
  (assert (not (and plain simulate-snp)))
  (assert (or plain (= status-msr #xC0010131)))
  (let ((*sim* simulate-snp) (*plain* plain))
  `(
    ;; ------------------------------------------------------------------ memory map (GPAs)
    (equ rom-size #x10000)
    (equ work #x800000)              ; 64 KB, pre-validated by the PSP (SNP_SEC_MEM): measured zeros
    (equ pml4 work)                  ;   +0      the page tables: PML4, PDPT, 4 PDs (4 GB, 2 MB pages)
    (equ pdpt (+ work #x1000))
    (equ pd (+ work #x2000))
    (equ handoff (+ work #x6000))    ;   +6000   the hand-off struct (docs/snp-stage0.md)
    (equ vars (+ work #x7000))       ;   +7000   our variables
    (equ stack-top (+ work #x10000)) ;   +8000.. the stack
    (equ cpuid-page #x810000)        ; the CPUID page (the host's, its entries PSP-checked), and
    (equ secrets-page #x811000)      ; the secrets page: both launched validated
    (equ shared #x600000)            ; ONE 2 MB page mapped without the C-bit:
    (equ ghcb shared)                ;   +0      the GHCB
    (equ dma (+ shared #x1000))      ;   +1000   the fw_cfg DMA access struct
    (equ bounce (+ shared #x100000)) ;   +100000 fw_cfg bounce buffer, 1 MB
    (equ chunk #x100000)
    (equ blob-base #x1000000)        ; the blob: copied here (private), hashed here, run here
    (equ blob-cap #x6000000)         ; at most 96 MB
    ;; our variables
    (equ sev-status vars)            ; MSR C001_0131 as read (0 without SEV)
    (equ cbit-mask (+ vars 8))       ; 1 << C-bit, or 0
    (equ ghcb-ready (+ vars 16))     ; 1 once the GHCB is registered: I/O goes through it
    (equ blob-size (+ vars 24))
    (equ validated-end (+ vars 32))  ; end of the blob pages we PVALIDATEd (0 without SNP)
    (equ sha-ptr (+ vars 40))
    (equ sha-rem (+ vars 48))
    (equ sha-len (+ vars 56))
    (equ cbit-check (+ vars #x300))  ; the C-bit check's random 8 bytes
    (equ state (+ vars 64))          ; SHA-256 state, 8 words
    (equ digest (+ vars 96))         ; the blob's hash, 32 bytes big-endian
    (equ w (+ vars 128))             ; the message schedule, 64 words
    (equ pad (+ vars 384))           ; the last one or two blocks
    ;; MSRs, the GHCB (struct ghcb, Linux arch/x86/include/asm/svm.h) and its MSR protocol (GHCB spec 56421)
    (equ msr-sev-status ,status-msr)
    (equ msr-ghcb #xC0010130)
    (equ msr-efer #xC0000080)
    (equ ghcb-rax #x1F8)
    (equ ghcb-exit-code #x390)
    (equ ghcb-exit-info1 #x398)
    (equ ghcb-exit-info2 #x3A0)
    (equ ghcb-valid #x3F0)
    (equ ghcb-version #xFFA)
    (equ ghcb-usage #xFFC)
    (equ blob-name-len 15)           ; "opt/modus/blob" and its NUL

    ;; ================================================================== 64-bit code
    (code64)
    rom-start
    start64
    (mov-ri eax #x10)
    (sreg ds eax)
    (sreg es eax)
    (sreg ss eax)
    ;; THE C-BIT CHECK, before anything else is read or written with paging on: ESI and EDI hold the
    ;; random 8 bytes that 32-bit code stored at CBIT-CHECK with paging off, when every access of an
    ;; SNP guest is private.  Read back through the page tables they must be the same.  If the C-bit
    ;; were missing or in the wrong place this would read the host's memory, or ciphertext, and the
    ;; host cannot know the 8 bytes.  (Linux: sev_verify_cbit.)  Registers only until it has passed.
    (alu-rm cmp esi (mem nil cbit-check))
    (jcc ne fail-cbit)
    (alu-rm cmp edi (mem nil (+ cbit-check 4)))
    (jcc ne fail-cbit)
    (mov-ri esp stack-top)                ; (zero-extends into RSP)
    (lidt (mem rip idtr64))
    ,@(unless *plain* '((call snp-setup)))
    (lea rsi (mem rip msg-start))
    (call puts)
    (load rax (mem nil sev-status))
    (call puthex64)
    (lea rsi (mem rip msg-crlf))
    (call puts)
    (lea rsi (mem rip msg-expect))
    (call puts)
    (lea rsi (mem rip expected-hash))
    (call puthex32)
    (lea rsi (mem rip msg-crlf))
    (call puts)

    ;; ---- find opt/modus/blob in the fw_cfg file directory (item #x19)
    (mov-ri edi (logior (ash #x19 16) #x0A)) ; select #x19, read
    (mov-ri esi 4)
    (call fwcfg-dma)
    (load eax (mem nil bounce))
    (bswap eax)                           ; the count, big-endian
    (alu cmp eax 4096)
    (jcc a fail-dir)
    (mov-rr r12d eax)
    (mov-rr esi eax)
    (shift shl esi 6)                     ; 64 bytes an entry
    (jcc z fail-noblob)
    (mov-ri edi 2)                        ; read on
    (call fwcfg-dma)
    (mov-ri ebx bounce)
    dir-loop
    (alu-rr test r12d r12d)
    (jcc z fail-noblob)
    (lea rsi (mem rbx 8))                 ; the entry's name
    (lea rdi (mem rip blob-name))
    (mov-ri ecx blob-name-len)
    (repe-cmpsb)
    (jcc e dir-found)
    (alu add ebx 64)
    (unary dec r12d)
    (jmp dir-loop)
    dir-found
    (load eax (mem rbx 0))                ; size, big-endian
    (bswap eax)
    (mov-rr r12d eax)
    (load eax (mem rbx 4))                ; selector, big-endian 16 bits
    (bswap eax)
    (shift shr eax 16)
    (mov-rr r13d eax)
    (alu-rr test r12d r12d)
    (jcc z fail-noblob)
    (alu cmp r12d blob-cap)
    (jcc a fail-big)
    (store (mem nil blob-size) r12)
    ,@(unless *plain* '((call validate-blob)))   ; make the destination pages private and valid

    ;; ---- copy it into private memory, 1 MB at a time through the bounce buffer
    (mov-rr r14d r13d)
    (shift shl r14d 16)
    (alu or r14d #x0A)                    ; the first read selects the item
    (mov-ri r13d blob-base)
    read-loop
    (mov-rr r15d r12d)
    (alu cmp r15d chunk)
    (jcc be read-n)
    (mov-ri r15d chunk)
    read-n
    (mov-rr edi r14d)
    (mov-rr esi r15d)
    (call fwcfg-dma)
    (mov-ri r14d 2)                       ; then read on from where it stopped
    (mov-ri esi bounce)
    (mov-rr rdi r13)
    (mov-rr ecx r15d)
    (rep-movsb)
    (alu-rr add r13 r15)
    (alu-rr sub r12 r15)
    (jcc nz read-loop)

    ;; ---- hash the private copy and compare
    (mov-ri esi blob-base)
    (load rcx (mem nil blob-size))
    (call sha256)
    (mov-ri esi state)
    (mov-ri edi digest)
    (mov-ri ecx 8)
    be-loop
    (load eax (mem rsi 0))
    (bswap eax)
    (store (mem rdi 0) eax)
    (alu add rsi 4)
    (alu add rdi 4)
    (unary dec ecx)
    (jcc nz be-loop)
    (lea rsi (mem rip msg-blob))
    (call puts)
    (mov-ri esi digest)
    (call puthex32)
    (lea rsi (mem rip msg-crlf))
    (call puts)
    (mov-ri esi digest)
    (lea rdi (mem rip expected-hash))
    (mov-ri ecx 32)
    (repe-cmpsb)
    (jcc ne fail-mismatch)

    ;; ---- equal: fill in the hand-off struct and jump to the blob
    (mov-ri edi handoff)
    (alu-rr xor eax eax)
    (mov-ri ecx 1024)
    (rep-stosd)
    (store-imm 32 (mem nil handoff) #x30677473) ; "stg0"
    (store-imm 32 (mem nil (+ handoff 4)) 1) ; version
    (load rax (mem nil sev-status))
    (store (mem nil (+ handoff 8)) rax)
    (load rax (mem nil cbit-mask))
    (store (mem nil (+ handoff 16)) rax)
    ,(if (or *plain* *sim*) '(alu-rr xor eax eax) '(mov-ri eax ghcb)) ; (a test: no hypervisor to call)
    (store (mem nil (+ handoff 24)) rax)  ; the GHCB's GPA, or 0
    (store-imm 64 (mem nil (+ handoff 32)) shared)
    (store-imm 64 (mem nil (+ handoff 40)) #x200000)
    (store-imm 64 (mem nil (+ handoff 48)) blob-base)
    (load rax (mem nil blob-size))
    (store (mem nil (+ handoff 56)) rax)
    (load rax (mem nil validated-end))
    (store (mem nil (+ handoff 64)) rax)
    (store-imm 64 (mem nil (+ handoff 72)) work)
    (store-imm 64 (mem nil (+ handoff 80)) #x10000)
    (store-imm 64 (mem nil (+ handoff 88)) cpuid-page)
    (store-imm 64 (mem nil (+ handoff 96)) secrets-page)
    (store-imm 64 (mem nil (+ handoff 104)) pml4)
    (mov-ri esi digest)
    (mov-ri edi (+ handoff 112))
    (mov-ri ecx 32)
    (rep-movsb)
    ,@(when *sim* '((call sim-report)))
    (lea rsi (mem rip msg-match))
    (call puts)
    (mov-ri edi handoff)
    (mov-ri eax blob-base)
    (jmp-reg rax)

    fail-dir      (lea rsi (mem rip msg-dir)) (mov-ri bl 1) (jmp halt)
    fail-noblob   (lea rsi (mem rip msg-noblob)) (mov-ri bl 2) (jmp halt)
    fail-big      (lea rsi (mem rip msg-big)) (mov-ri bl 3) (jmp halt)
    fail-mismatch (lea rsi (mem rip msg-mismatch)) (mov-ri bl 4) (jmp halt)
    fail-dma      (lea rsi (mem rip msg-dma)) (mov-ri bl 5) (jmp halt)
    fail-snp      (lea rsi (mem rip msg-snp)) (mov-ri bl 6) (jmp halt)
    fail-psc      (lea rsi (mem rip msg-psc)) (mov-ri bl 7) (jmp halt)
    fail-pval     (lea rsi (mem rip msg-pval)) (mov-ri bl 8) (jmp halt)
    fail-cbit     (mov-ri bl 10) (jmp halt-term)      ; no memory to trust: registers only

    ;; halt: the message at RSI and code BL on the serial port once the GHCB is up, then ask the host
    ;; to end the guest (GHCB MSR protocol, reason set #xA = ours, the code), then halt for good.
    halt
    ,@(unless *plain*
        '((alu-mi cmp 64 (mem nil ghcb-ready) 0)
          (jcc e halt-term)))
    (call puts)
    (lea rsi (mem rip msg-code))
    (call puts)
    (movzx eax bl)
    (call puthex8)
    (lea rsi (mem rip msg-crlf))
    (call puts)
    halt-term
    ,@(unless *plain*
        `((movzx eax bl)
          (shift shl eax 16)
          (alu or eax #xA100)             ; [23:16] code, [15:12] set #xA, [11:0] #x100 TERMINATE
          (alu-rr xor edx edx)
          ,@(wr-ghcb-msr)
          ,@(vmgexit*)))
    halt-loop
    (cli)
    (hlt)
    (jmp halt-loop)

    ;; a CPU exception in 64-bit code: AL = the vector.  It is taken on whatever stack there is (no
    ;; IST), and wipes nothing: stage 0 has not touched the keys in the secrets page, and nothing
    ;; runs after it that could.
    fault64
    (mov-rr bl al)
    (lea rsi (mem rip msg-fault))
    (jmp halt)

    ;; ------------------------------------------------------------------ SNP: the GHCB and the pages
    ;; snp-setup: check the GHCB protocol version, turn the shared 2 MB page SHARED (page-state
    ;; change, MSR protocol: it was never validated, so nothing to rescind), register the GHCB.
    snp-setup
    (mov-ri eax 2)                        ; SEV_INFO request
    (alu-rr xor edx edx)
    (call ghcb-msr)
    (mov-rr ebx eax)
    (alu and ebx #xFFF)
    (alu cmp ebx 1)                       ; SEV_INFO response
    (jcc ne fail-snp)
    (mov-rr ebx edx)
    (shift shr ebx 16)                    ; the highest version the host speaks
    (alu cmp ebx 2)
    (jcc b fail-snp)
    (alu and edx #xFFFF)                  ; the lowest
    (alu cmp edx 2)
    (jcc a fail-snp)
    (mov-ri r12d shared)
    shared-loop
    (mov-rr eax r12d)
    (alu or eax #x14)                     ; PSC request, this page
    (mov-ri edx (ash 2 20))               ; operation 2: shared
    (call ghcb-msr)
    (call check-psc)
    (alu add r12d #x1000)
    (alu cmp r12d (+ shared #x200000))
    (jcc b shared-loop)
    (mov-ri eax (logior ghcb #x12))       ; register the GHCB's GPA
    (alu-rr xor edx edx)
    (call ghcb-msr)
    (alu cmp eax (logior ghcb #x13))
    (jcc ne fail-snp)
    (alu-rr test edx edx)
    (jcc nz fail-snp)
    (mov-ri edi ghcb)
    (alu-rr xor eax eax)
    (mov-ri ecx 1024)
    (rep-stosd)
    (store-imm 64 (mem nil ghcb-ready) 1)
    (ret)

    ;; ghcb-msr: EDX:EAX through the GHCB MSR and VMGEXIT; the answer in EDX:EAX
    ghcb-msr
    ,@(wr-ghcb-msr)
    ,@(vmgexit*)
    ,@(rd-ghcb-msr)
    (ret)

    check-psc                             ; a PSC response: #x015, error 0
    (mov-rr ebx eax)
    (alu and ebx #xFFF)
    (alu cmp ebx #x15)
    (jcc ne fail-psc)
    (alu-rr test edx edx)
    (jcc nz fail-psc)
    (ret)

    ;; validate-blob: every page of [blob-base, blob-base + blob-size rounded up to 4K): PSC to
    ;; private, then PVALIDATE.  A page that was already valid (CF) is refused: we validate each
    ;; page once, so the host has remapped something.
    validate-blob
    (mov-ri r8d blob-base)
    (load r9 (mem nil blob-size))
    (alu add r9 #xFFF)
    (alu and r9 -4096)
    (alu-rr add r9 r8)
    (store (mem nil validated-end) r9)
    vb-loop
    (mov-rr eax r8d)
    (alu or eax #x14)
    (mov-ri edx (ash 1 20))               ; operation 1: private
    (call ghcb-msr)
    (call check-psc)
    (mov-rr rax r8)
    (alu-rr xor ecx ecx)                  ; 4 KB
    (mov-ri edx 1)                        ; validate
    ,@(pvalidate*)
    (jcc c fail-pval)
    (alu-rr test eax eax)
    (jcc nz fail-pval)
    (alu add r8 #x1000)
    (alu-rr cmp r8 r9)
    (jcc b vb-loop)
    (ret)

    ;; ------------------------------------------------------------------ fw_cfg DMA
    ;; fwcfg-dma: control EDI, length ESI, into the bounce buffer.  The access struct is in the
    ;; shared page; writing its address to port #x518 runs the transfer, which QEMU completes
    ;; before the OUT returns.  Anything but control 0 afterwards (error, or no DMA) halts.
    fwcfg-dma
    (mov-ri ebx dma)
    (mov-rr eax edi)
    (bswap eax)
    (store (mem rbx 0) eax)
    (mov-rr eax esi)
    (bswap eax)
    (store (mem rbx 4) eax)
    (mov-ri eax bounce)
    (bswap eax)
    (store-imm 32 (mem rbx 8) 0)          ; address, big-endian: high half 0
    (store (mem rbx 12) eax)
    (mov-ri edx #x514)
    (alu-rr xor eax eax)
    (mov-ri ecx 4)
    (call io-out)
    (mov-ri edx #x518)
    (mov-ri eax dma)
    (bswap eax)
    (mov-ri ecx 4)
    (call io-out)
    (mov-ri ebx dma)
    (load eax (mem rbx 0))
    (alu-rr test eax eax)
    (jcc nz fail-dma)
    (ret)

    ;; ------------------------------------------------------------------ port output
    ;; io-out: EAX to port DX, ECX bytes (1, 2 or 4): the GHCB IOIO exit (test ROMs: OUT).
    ;; Clobbers RAX RCX RDX.
    io-out
    ,@(when (or *plain* *sim*)
        '((alu-mi cmp 64 (mem nil ghcb-ready) 0)
          (jcc ne io-ghcb)
          (alu cmp ecx 1)
          (jcc ne io-not8)
          (out 8)
          (ret)
          io-not8
          (alu cmp ecx 2)
          (jcc ne io-32)
          (out 16)
          (ret)
          io-32
          (out 32)
          (ret)
          io-ghcb))
    (push rbx)
    (mov-ri ebx ghcb)
    (store-imm 64 (mem rbx ghcb-valid) 0)
    (store-imm 64 (mem rbx (+ ghcb-valid 8)) 0)
    (store (mem rbx ghcb-rax) rax)
    (shift shl edx 16)                    ; SW_EXITINFO1: port, size, OUT
    (shift shl ecx 4)                     ; 1/2/4 -> SZ8/SZ16/SZ32 (bits 4..6)
    (alu-rr or edx ecx)
    (store (mem rbx ghcb-exit-info1) rdx)
    (store-imm 64 (mem rbx ghcb-exit-code) #x7B) ; IOIO
    (store-imm 64 (mem rbx ghcb-exit-info2) 0)
    (store-imm 8 (mem rbx (+ ghcb-valid 7)) #x80) ; rax valid (#x1F8/8 = 63)
    (store-imm 8 (mem rbx (+ ghcb-valid 14)) #x1C) ; exit code, info1, info2 (114..116)
    (store-imm 16 (mem rbx ghcb-version) 2)
    (store-imm 32 (mem rbx ghcb-usage) 0)
    (mov-ri eax ghcb)
    (alu-rr xor edx edx)
    ,@(wr-ghcb-msr)
    ,@(vmgexit*)
    (load eax (mem rbx ghcb-exit-info1))  ; 0: done
    (pop rbx)
    (alu-rr test eax eax)
    (jcc nz io-fail)
    (ret)
    io-fail                               ; cannot print: end the guest
    (store-imm 64 (mem nil ghcb-ready) 0)
    (mov-ri bl 9)
    (jmp halt-term)

    ;; putc: AL to COM1.  Keeps every register but RAX.
    putc
    (push rcx)
    (push rdx)
    (movzx eax al)
    (mov-ri edx #x3F8)
    (mov-ri ecx 1)
    (call io-out)
    (pop rdx)
    (pop rcx)
    (ret)

    ;; puts: the NUL-terminated string at RSI.  Clobbers RAX RSI.
    puts
    (movzx eax (mem rsi 0))
    (alu-rr test eax eax)
    (jcc z puts-done)
    (call putc)
    (unary inc rsi)
    (jmp puts)
    puts-done
    (ret)

    ;; puthex64 / puthex8: RAX as 16 / AL as 2 hex digits.  puthex32: the 32 bytes at RSI.
    puthex64
    (push rbx)
    (push rcx)
    (mov-rr rbx rax)
    (mov-ri ecx 16)
    ph64-loop
    (shift rol rbx 4)
    (mov-rr eax ebx)
    (call putdigit)
    (unary dec ecx)
    (jcc nz ph64-loop)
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
    puthex32
    (push rcx)
    (mov-ri ecx 32)
    ph32-loop
    (movzx eax (mem rsi 0))
    (call puthex8)
    (unary inc rsi)
    (unary dec ecx)
    (jcc nz ph32-loop)
    (pop rcx)
    (ret)
    putdigit                              ; the low 4 bits of EAX
    (push rdx)
    (alu and eax 15)
    (lea rdx (mem rip hexdigits))
    (movzx eax (mem rdx 0 rax 1))
    (call putc)
    (pop rdx)
    (ret)

    ;; ------------------------------------------------------------------ SHA-256 (FIPS 180-4)
    ;; sha256: RCX bytes at RSI -> STATE (eight words, host order).  (First written for the
    ;; retired first-stage UEFI loader, scripts/snp-stage1.s, through a0e9422f.)
    sha256
    (store (mem nil sha-ptr) rsi)
    (store (mem nil sha-rem) rcx)
    (store (mem nil sha-len) rcx)
    (lea rsi (mem rip sha-init))
    (mov-ri edi state)
    (mov-ri ecx 32)
    (rep-movsb)
    sha-blocks
    (alu-mi cmp 64 (mem nil sha-rem) 64)
    (jcc b sha-tail)
    (load rsi (mem nil sha-ptr))
    (call compress)
    (alu-mi add 64 (mem nil sha-ptr) 64)
    (alu-mi sub 64 (mem nil sha-rem) 64)
    (jmp sha-blocks)
    sha-tail                              ; the last 1 or 2 blocks
    (mov-ri edi pad)
    (alu-rr xor eax eax)
    (mov-ri ecx 128)
    (rep-stosb)
    (mov-ri edi pad)
    (load rsi (mem nil sha-ptr))
    (load rcx (mem nil sha-rem))
    (rep-movsb)
    (store-imm 8 (mem rdi 0) #x80)
    (mov-ri ebx 64)
    (alu-mi cmp 64 (mem nil sha-rem) 56)
    (jcc b sha-one)
    (mov-ri ebx 128)
    sha-one
    (load rax (mem nil sha-len))
    (shift shl rax 3)                     ; the length in bits, big-endian, at the end
    (bswap rax)
    (mov-ri edi pad)
    (store (mem rdi -8 rbx 1) rax)
    (mov-ri esi pad)
    (call compress)
    (alu-mi cmp 64 (mem nil sha-rem) 56)
    (jcc b sha-done)
    (mov-ri esi (+ pad 64))
    (call compress)
    sha-done
    (ret)

    ;; compress: one 64-byte block at RSI into STATE.  a..h = r8d..r15d.
    compress
    (mov-ri edi w)
    (alu-rr xor ebp ebp)
    sched-copy
    (load eax (mem rsi 0 rbp 4))          ; W[0..15]: the block, big-endian
    (bswap eax)
    (store (mem rdi 0 rbp 4) eax)
    (unary inc ebp)
    (alu cmp ebp 16)
    (jcc b sched-copy)
    sched-expand
    (load eax (mem rdi -60 rbp 4))        ; W[i-15]
    (mov-rr ebx eax)
    (shift ror ebx 7)
    (mov-rr ecx eax)
    (shift ror ecx 18)
    (alu-rr xor ebx ecx)
    (shift shr eax 3)
    (alu-rr xor ebx eax)                  ; s0
    (load eax (mem rdi -8 rbp 4))         ; W[i-2]
    (mov-rr ecx eax)
    (shift ror ecx 17)
    (mov-rr edx eax)
    (shift ror edx 19)
    (alu-rr xor ecx edx)
    (shift shr eax 10)
    (alu-rr xor ecx eax)                  ; s1
    (alu-rr add ebx ecx)
    (alu-rm add ebx (mem rdi -64 rbp 4))  ; W[i-16]
    (alu-rm add ebx (mem rdi -28 rbp 4))  ; W[i-7]
    (store (mem rdi 0 rbp 4) ebx)
    (unary inc ebp)
    (alu cmp ebp 64)
    (jcc b sched-expand)
    (mov-ri eax state)
    (load r8d (mem rax 0))
    (load r9d (mem rax 4))
    (load r10d (mem rax 8))
    (load r11d (mem rax 12))
    (load r12d (mem rax 16))
    (load r13d (mem rax 20))
    (load r14d (mem rax 24))
    (load r15d (mem rax 28))
    (alu-rr xor ebp ebp)
    (lea rdx (mem rip sha-k))
    round
    (mov-rr eax r12d)                     ; S1(e)
    (shift ror eax 6)
    (mov-rr ebx r12d)
    (shift ror ebx 11)
    (alu-rr xor eax ebx)
    (mov-rr ebx r12d)
    (shift ror ebx 25)
    (alu-rr xor eax ebx)
    (mov-rr ebx r12d)                     ; Ch(e,f,g)
    (alu-rr and ebx r13d)
    (mov-rr ecx r12d)
    (unary not ecx)
    (alu-rr and ecx r14d)
    (alu-rr xor ebx ecx)
    (alu-rr add eax ebx)
    (alu-rr add eax r15d)
    (alu-rm add eax (mem rdx 0 rbp 4))
    (alu-rm add eax (mem rdi 0 rbp 4))    ; T1
    (mov-rr ebx r8d)                      ; S0(a)
    (shift ror ebx 2)
    (mov-rr ecx r8d)
    (shift ror ecx 13)
    (alu-rr xor ebx ecx)
    (mov-rr ecx r8d)
    (shift ror ecx 22)
    (alu-rr xor ebx ecx)
    (mov-rr ecx r8d)                      ; Maj(a,b,c)
    (alu-rr and ecx r9d)
    (mov-rr esi r8d)
    (alu-rr and esi r10d)
    (alu-rr xor ecx esi)
    (mov-rr esi r9d)
    (alu-rr and esi r10d)
    (alu-rr xor ecx esi)
    (alu-rr add ebx ecx)                  ; T2
    (mov-rr r15d r14d)                    ; h = g, g = f, f = e, e = d + T1
    (mov-rr r14d r13d)
    (mov-rr r13d r12d)
    (mov-rr r12d r11d)
    (alu-rr add r12d eax)
    (mov-rr r11d r10d)                    ; d = c, c = b, b = a, a = T1 + T2
    (mov-rr r10d r9d)
    (mov-rr r9d r8d)
    (mov-rr r8d eax)
    (alu-rr add r8d ebx)
    (unary inc ebp)
    (alu cmp ebp 64)
    (jcc b round)
    (mov-ri eax state)
    (alu-mr add (mem rax 0) r8d)
    (alu-mr add (mem rax 4) r9d)
    (alu-mr add (mem rax 8) r10d)
    (alu-mr add (mem rax 12) r11d)
    (alu-mr add (mem rax 16) r12d)
    (alu-mr add (mem rax 20) r13d)
    (alu-mr add (mem rax 24) r14d)
    (alu-mr add (mem rax 28) r15d)
    (ret)

    ,@(when *sim* (sim-routines))

    ;; the 64-bit exception stubs: AL = vector
    ,@(loop for v below 32
            append `(,(exc v) (mov-ri al ,v) (jmp fault64)))

    ;; ================================================================== 32-bit code
    (code32)
    start32
    (mov-ri eax #x10)
    (sreg ds eax)
    (sreg es eax)
    (sreg ss eax)
    (mov-ri esp stack-top)
    (lidt (mem nil idtr32))
    (mov-ri ecx msr-sev-status)
    probe-msr
    (rdmsr)                               ; a #GP here halts, as any exception does
    ,@(when *sim* '((mov-ri eax 7) (alu-rr xor edx edx)   ; simulated: SEV, SEV-ES, SNP, and the
                    (store-imm 32 (mem nil cpuid-page) 1)    ; CPUID page an SNP launch has:
                    (store-imm 32 (mem nil (+ cpuid-page 16)) #x8000001F)   ; one entry, C-bit 51
                    (store-imm 32 (mem nil (+ cpuid-page 16 28)) 51)))
    (mov-ri esi sev-status)
    (store (mem esi 0) eax)
    (store (mem esi 4) edx)
    (alu-rr test edx edx)
    (jcc nz halt32)
    ,@(if *plain*
          '((alu-rr test eax eax)         ; the plain test ROM: no SEV, or nothing
            (jcc nz halt32)
            (alu-rr xor ebx ebx))
          `((alu cmp eax 7)               ; SEV, SEV-ES and SNP and nothing else, or nothing
            (jcc ne halt32)
            ;; the C-bit: CPUID 8000_001F EBX[5:0], from the CPUID page.  The host supplies that page
            ;; and the PSP checked the entries in it, not that there are any: 1 to 64, or halt.  A
            ;; wrong bit is caught by the C-bit check below.
            (mov-ri esi cpuid-page)
            (load ecx (mem esi 0))        ; COUNT
            (alu-rr test ecx ecx)
            (jcc z halt32)
            (alu cmp ecx 64)
            (jcc a halt32)
            (alu add esi 16)
            cpuid-scan
            (alu-rr test ecx ecx)
            (jcc z halt32)
            (alu-mi cmp 32 (mem esi 0) #x8000001F)
            (jcc e cpuid-found)
            (alu add esi 48)
            (unary dec ecx)
            (jmp cpuid-scan)
            cpuid-found
            (load ecx (mem esi 28))       ; EBX
            (alu and ecx 63)
            (alu cmp ecx 32)
            (jcc b halt32)
            (alu cmp ecx 51)
            (jcc a halt32)
            (alu sub ecx 32)
            (mov-ri ebx 1)
            (shift shl ebx cl)
            (store (mem nil (+ cbit-mask 4)) ebx)))

    ;; identity map of the first 4 GB in 2 MB pages, C-bit on all but the shared page
    ;; (EBX: the C-bit, in the high word of an entry)
    ,@(when (or *sim* (eq no-cbit :all)) '((alu-rr xor ebx ebx))) ; a test: no C-bit in the tables
    (mov-ri edi pml4)
    (alu-rr xor eax eax)
    (mov-ri ecx (* 6 1024))
    (rep-stosd)
    (store-imm 32 (mem nil pml4) (+ pdpt 3))
    (store (mem nil (+ pml4 4)) ebx)
    ,@(loop for i below 4
            append `((store-imm 32 (mem nil (+ pdpt ,(* 8 i))) (+ pd ,(* 4096 i) 3))
                     (store (mem nil (+ pdpt ,(+ (* 8 i) 4))) ebx)))
    (mov-ri edi pd)
    (mov-ri eax #x83)                     ; present, writable, 2 MB
    (mov-ri ecx 2048)
    pd-loop
    (store (mem edi 0) eax)
    (store (mem edi 4) ebx)
    (alu add eax #x200000)
    (alu add edi 8)
    (unary dec ecx)
    (jcc nz pd-loop)
    (store-imm 32 (mem nil (+ pd (* 8 (ash shared -21)) 4)) 0) ; the shared page: no C-bit
    ,@(when (eq no-cbit :work) '((store-imm 32 (mem nil (+ pd (* 8 (ash work -21)) 4)) 0)))
    ;; the C-bit check's 8 random bytes: in ESI and EDI, and in private memory (paging is still off)
    ,@(if *plain*
          '((mov-ri esi #x5A17C0DE) (mov-ri edi #x1DEA5EED))   ; (QEMU's qemu64 has no RDRAND)
          '(rnd-lo (rdrand esi) (jcc ae rnd-lo)                ; CF clear: none yet, again.  An SNP CPU
            rnd-hi (rdrand edi) (jcc ae rnd-hi)))              ; has it, and no intercept can stop it
    (store (mem nil cbit-check) esi)
    (store (mem nil (+ cbit-check 4)) edi)
    (mov-rc eax cr4)
    (alu or eax #x20)                     ; PAE
    (mov-cr cr4 eax)
    (mov-ri eax pml4)
    (mov-cr cr3 eax)
    (mov-ri ecx msr-efer)
    (rdmsr)
    (alu or eax #x100)                    ; LME
    (wrmsr)
    (mov-rc eax cr0)
    (alu or eax #x80000000)               ; PG
    (mov-cr cr0 eax)
    (ljmp #x18 start64)

    ,@(when *plain*
        ;; the plain test ROM only: a #GP at the SEV_STATUS read is a CPU without the MSR
        '(gp32
          (alu-mi cmp 32 (mem esp 4) probe-msr)
          (jcc ne halt32)
          (alu-mi add 32 (mem esp 4) 2)
          (alu add esp 4)
          (alu-rr xor eax eax)
          (alu-rr xor edx edx)
          (iret)))
    halt32                                ; nothing to print with here
    (cli)
    (hlt)
    (jmp halt32)

    ;; ================================================================== tables and strings
    (data)
    (align 8)
    gdt
    (dq 0)
    (dq #x00CF9B000000FFFF)               ; #x08 code, 32-bit (accessed: the ROM is not written)
    (dq #x00CF93000000FFFF)               ; #x10 data
    (dq #x00AF9B000000FFFF)               ; #x18 code, 64-bit
    gdtr
    (dw 31)
    (dd gdt)
    (align 8)
    idt32
    ,@(loop for v below 32
            collect `(dw (logand ,(if (and *plain* (= v 13)) 'gp32 'halt32) #xFFFF) #x08 #x8E00
                         (ash ,(if (and *plain* (= v 13)) 'gp32 'halt32) -16)))
    idtr32
    (dw ,(1- (* 32 8)))
    (dd idt32)
    (align 16)
    idt64
    ,@(loop for v below 32
            append `((dw (logand ,(exc v) #xFFFF) #x18 #x8E00 (logand (ash ,(exc v) -16) #xFFFF))
                     (dd (ash ,(exc v) -32) 0)))
    idtr64
    (dw ,(1- (* 32 16)))
    (dq idt64)
    (align 4)
    sha-init
    (dd #x6a09e667 #xbb67ae85 #x3c6ef372 #xa54ff53a #x510e527f #x9b05688c #x1f83d9ab #x5be0cd19)
    sha-k
    (dd #x428a2f98 #x71374491 #xb5c0fbcf #xe9b5dba5 #x3956c25b #x59f111f1 #x923f82a4 #xab1c5ed5
        #xd807aa98 #x12835b01 #x243185be #x550c7dc3 #x72be5d74 #x80deb1fe #x9bdc06a7 #xc19bf174
        #xe49b69c1 #xefbe4786 #x0fc19dc6 #x240ca1cc #x2de92c6f #x4a7484aa #x5cb0a9dc #x76f988da
        #x983e5152 #xa831c66d #xb00327c8 #xbf597fc7 #xc6e00bf3 #xd5a79147 #x06ca6351 #x14292967
        #x27b70a85 #x2e1b2138 #x4d2c6dfc #x53380d13 #x650a7354 #x766a0abb #x81c2c92e #x92722c85
        #xa2bfe8a1 #xa81a664b #xc24b8b70 #xc76c51a3 #xd192e819 #xd6990624 #xf40e3585 #x106aa070
        #x19a4c116 #x1e376c08 #x2748774c #x34b0bcb5 #x391c0cb3 #x4ed8aa4a #x5b9cca4f #x682e6ff3
        #x748f82ee #x78a5636f #x84c87814 #x8cc70208 #x90befffa #xa4506ceb #xbef9a3f7 #xc67178f2)
    hexdigits     (db "0123456789abcdef")
    blob-name     (db "opt/modus/blob" 0)
    msg-start     (db "snp-stage0: SEV_STATUS " 0)
    msg-expect    (db "snp-stage0: expect " 0)
    msg-blob      (db "snp-stage0: blob   " 0)
    msg-match     (db "snp-stage0: match, starting the blob" 13 10 0)
    msg-crlf      (db 13 10 0)
    msg-code      (db " -- code " 0)
    msg-dir       (db "snp-stage0: HALT: fw_cfg directory too large" 0)
    msg-noblob    (db "snp-stage0: HALT: no opt/modus/blob" 0)
    msg-big       (db "snp-stage0: HALT: blob larger than 96 MB" 0)
    msg-mismatch  (db "snp-stage0: HALT: hash mismatch" 0)
    msg-dma       (db "snp-stage0: HALT: fw_cfg DMA failed" 0)
    msg-snp       (db "snp-stage0: HALT: GHCB protocol" 0)
    msg-psc       (db "snp-stage0: HALT: page state change refused" 0)
    msg-pval      (db "snp-stage0: HALT: PVALIDATE failed" 0)
    msg-fault     (db "snp-stage0: HALT: CPU exception" 0)

    ;; ================================================================== the fixed tail
    ;; SEV metadata (QEMU target/i386/sev.c, OVMF's ResetVector/Ia16 and Main.asm): what the PSP
    ;; adds to the launch besides this ROM.  Measured, in this order, after the ROM's pages.
    (org #xFE00)
    sev-metadata
    (db "ASEV")
    (dd (- sev-metadata-end sev-metadata))  ; length
    (dd 1)                                ; version
    (dd 3)                                ; descriptors
    (dd work #x10000 1)                   ; SNP_SEC_MEM: pre-validated, measured as zeros
    (dd cpuid-page #x1000 3)              ; CPUID page (its contents are not measured)
    (dd secrets-page #x1000 2)            ; secrets page
    sev-metadata-end

    (org #xFF00)
    expected-hash                         ; the blob's SHA-256: the one per-release input
    (db ,@(coerce expected-hash 'list))
    ;; which ROM this is, for a person and for the release scripts (snp-stage0-blob.py release-rom)
    (db ,(cond (*plain* "snp-stage0 TEST ONLY: no SEV")
               (*sim* "snp-stage0 TEST ONLY: simulated")
               (no-cbit "snp-stage0 TEST ONLY: no C-bit")
               (t "snp-stage0 release"))
        0)

    ;; 16-bit: the reset vector's target.  CS base #xFFFF0000, so offsets in this segment.
    ;; Eleven instructions, as bytes: no assembler in the tree emits 16-bit code.  Each line
    ;; carries its AT&T text, which snp-stage0.sh has GNU as and llvm-mc assemble too.
    (code16)
    (org #xFF40)
    start16
    (lit16 "cli" #xFA)
    (lit16 "lgdtl %cs:(gdtr - __rom)"     ; the GDT pointer, CS-relative (CS base #xFFFF0000)
           #x2E #x66 #x0F #x01 #x16 (u16 (- gdtr rom-start)))
    (lit16 "mov %cr0,%eax" #x0F #x20 #xC0)
    (lit16 "or $1,%eax" #x66 #x83 #xC8 #x01)   ; CR0.PE
    (lit16 "mov %eax,%cr0" #x0F #x22 #xC0)
    (lit16 "ljmpl $0x08,$(0xffff0000 + (start32 - __rom))"   ; to 32-bit code, selector #x08
           #x66 #xEA (u32 start32) (u16 #x08))
    ap-park                               ; an AP (we start none) parks here: the SEV-ES reset block
    (lit16 "cli" #xFA)
    (lit16 "hlt" #xF4)
    (lit16 "jmp ap_park" #xEB #xFC)

    ;; The OVMF GUIDed table, read backwards from 48 bytes before the end.  Each entry is
    ;; data, then its u16 length (data + 18), then its GUID.
    (org ,(- #x10000 48 2 22 22))
    (dd (- rom-size (- sev-metadata rom-start)))  ; metadata: its offset from the end
    (dw 22)
    ,@(guid "dc886566-984a-4798-a75e-5585a7bf67cc")
    (dd ap-park)                          ; SEV-ES reset block: the AP entry
    (dw 22)
    ,@(guid "00f771de-1a7e-4fcb-890e-68c77e2fb44e")
    (dw ,(+ 22 22 18))                    ; the table's length
    ,@(guid "96b582de-1fb2-45f7-baea-a366c55a082d")

    (org #xFFF0)
    reset-vector                          ; CS:IP = F000:FFF0
    (lit16 "jmp start16" #xE9 (u16 (- start16 (+ reset-vector 3))))
    (org #x10000))))

(defun exc (v) (intern (format nil "EXC-~D" v) '#:snp-stage0))

(defun sim-routines ()
  "Test builds only.  SIM-VMGEXIT answers the GHCB MSR protocol requests stage 0 makes (SEV_INFO,
   page-state change, register GPA, terminate) and the IOIO exit through the GHCB page -- that
   one by checking the GHCB's valid bitmap and version and doing the OUT itself -- as a
   hypervisor following the GHCB spec would.  SIM-PVALIDATE checks its arguments and counts.
   SIM-REPORT prints the counts, for the test to compare with what the blob's size implies."
  '((equ sim-msr (+ vars 512))
    (equ sim-shared (+ vars 520))
    (equ sim-private (+ vars 528))
    (equ sim-pval (+ vars 536))
    sim-vmgexit
    (push rbx)
    (push rcx)
    (push rdx)
    (load eax (mem nil sim-msr))
    (load edx (mem nil (+ sim-msr 4)))
    (mov-rr ebx eax)
    (alu and ebx #xFFF)
    (alu cmp ebx 2)
    (jcc e sim-info)
    (alu cmp ebx #x14)
    (jcc e sim-psc)
    (alu cmp ebx #x12)
    (jcc e sim-reg)
    (alu cmp ebx #x100)
    (jcc e sim-term)
    (alu cmp eax ghcb)                    ; the GHCB page protocol
    (jcc ne sim-bad)
    (alu-rr test edx edx)
    (jcc ne sim-bad)
    (mov-ri ebx ghcb)
    (alu-mi cmp 64 (mem rbx ghcb-exit-code) #x7B)
    (jcc ne sim-bad)
    (alu-mi cmp 8 (mem rbx (+ ghcb-valid 7)) #x80)
    (jcc ne sim-bad)
    (alu-mi cmp 8 (mem rbx (+ ghcb-valid 14)) #x1C)
    (jcc ne sim-bad)
    (alu-mi cmp 16 (mem rbx ghcb-version) 2)
    (jcc ne sim-bad)
    (load rdx (mem rbx ghcb-exit-info1))
    (test-ri edx 1)                       ; IN: never asked for
    (jcc nz sim-bad)
    (mov-rr ecx edx)
    (shift shr edx 16)
    (load rax (mem rbx ghcb-rax))
    (test-ri ecx #x10)
    (jcc z sim-io-16)
    (out 8)
    (jmp sim-io-done)
    sim-io-16
    (test-ri ecx #x20)
    (jcc z sim-io-32)
    (out 16)
    (jmp sim-io-done)
    sim-io-32
    (test-ri ecx #x40)
    (jcc z sim-bad)
    (out 32)
    sim-io-done
    (store-imm 64 (mem rbx ghcb-exit-info1) 0)
    (jmp sim-out)
    sim-info                              ; GHCB versions 1..2, C-bit 51
    (mov-ri eax (logior (ash 51 24) 1))
    (mov-ri edx #x00020001)
    (jmp sim-answer)
    sim-psc
    (mov-rr ebx edx)
    (shift shr ebx 20)
    (alu cmp ebx 2)
    (jcc e sim-psc-shared)
    (alu cmp ebx 1)
    (jcc ne sim-bad)
    (unary-m inc 64 (mem nil sim-private))
    (jmp sim-psc-ok)
    sim-psc-shared
    (unary-m inc 64 (mem nil sim-shared))
    sim-psc-ok
    (test-ri eax -4096)                   ; must name a page (GFN) other than 0
    (jcc nz sim-psc-gfn)
    (test-ri edx #xFFFFF)
    (jcc z sim-bad)
    sim-psc-gfn
    (mov-ri eax #x15)
    (alu-rr xor edx edx)
    (jmp sim-answer)
    sim-reg
    (alu and eax -4096)
    (alu or eax #x13)
    sim-answer
    (store (mem nil sim-msr) eax)
    (store (mem nil (+ sim-msr 4)) edx)
    sim-out
    (pop rdx)
    (pop rcx)
    (pop rbx)
    (ret)
    sim-term
    (store-imm 64 (mem nil ghcb-ready) 0) ; plain OUT from here on
    (lea rsi (mem rip msg-sim-term))
    (call puts)
    (load eax (mem nil sim-msr))
    (shift shr eax 16)
    (call puthex8)
    (lea rsi (mem rip msg-crlf))
    (call puts)
    (jmp halt-loop)
    sim-bad
    (store-imm 64 (mem nil ghcb-ready) 0)
    (lea rsi (mem rip msg-sim-bad))
    (call puts)
    (jmp halt-loop)
    sim-pvalidate
    (test-ri eax #xFFF)
    (jcc nz sim-pval-bad)
    (alu-rr test ecx ecx)
    (jcc nz sim-pval-bad)
    (alu cmp edx 1)
    (jcc ne sim-pval-bad)
    (unary-m inc 64 (mem nil sim-pval))
    (alu-rr xor eax eax)                  ; success, CF clear
    (ret)
    sim-pval-bad
    (store-imm 64 (mem nil ghcb-ready) 0)
    (lea rsi (mem rip msg-sim-pval))
    (call puts)
    (jmp halt-loop)
    sim-report
    (lea rsi (mem rip msg-sim-report))
    (call puts)
    (load rax (mem nil sim-shared))
    (call puthex64)
    (lea rsi (mem rip msg-sim-private))
    (call puts)
    (load rax (mem nil sim-private))
    (call puthex64)
    (lea rsi (mem rip msg-sim-pvalidate))
    (call puts)
    (load rax (mem nil sim-pval))
    (call puthex64)
    (lea rsi (mem rip msg-crlf))
    (call puts)
    (ret)
    msg-sim-term (db "sim: the guest asked to terminate, code " 0)
    msg-sim-bad (db "sim: HALT: a GHCB request a hypervisor would refuse" 13 10 0)
    msg-sim-pval (db "sim: HALT: bad PVALIDATE arguments" 13 10 0)
    msg-sim-report (db "sim: PSC shared " 0)
    msg-sim-private (db ", PSC private " 0)
    msg-sim-pvalidate (db ", PVALIDATE " 0)))
