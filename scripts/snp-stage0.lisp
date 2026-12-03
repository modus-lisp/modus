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
;;;; The same ROM runs without SEV: SEV_STATUS (MSR C001_0131) reads 0 (or faults, and the #GP
;;;; handler below says 0), and every SNP-only step -- the C-bit, page-state changes, PVALIDATE,
;;;; the GHCB -- is skipped behind that one test.  So plain QEMU exercises the rest.
;;;;
;;;; Written as forms for scripts/x86-forms.lisp, Intel operand order (destination first); a bare
;;;; symbol is a label.  scripts/snp-stage0.sh assembles it, and checks that GNU as and llvm-mc
;;;; assemble the generated GNU-as source to the same 65536 bytes.
;;;;
;;;; Host input this code reads: the fw_cfg file directory (to find opt/modus/blob and its size)
;;;; and the blob's bytes, both only through the bounce page and both before the hash check --
;;;; and the GHCB responses.  Nothing else from the host decides what runs.

(defpackage #:snp-stage0 (:use #:cl #:x86-forms) (:export #:program))
(in-package #:snp-stage0)

(defun guid (s)
  "The 16 bytes of GUID S as it is stored (first three fields little-endian) as DB forms."
  (let ((h (remove #\- s)))
    (flet ((field (start len) (parse-integer h :start start :end (+ start len) :radix 16)))
      `((dd ,(field 0 8)) (dw ,(field 8 4) ,(field 12 4))
        (db ,@(loop for i from 16 below 32 by 2 collect (field i 2)))))))

(defvar *sim* nil
  "Test builds only: simulate SNP on a plain machine (see SIM-VMGEXIT).")

;; The few places that talk to the hypervisor or the PSP, so a simulating test build can
;; replace exactly these and nothing else.
(defun wr-ghcb-msr () (if *sim* '((mov (:d nil sim-msr) :eax) (mov (:d nil (+ sim-msr 4)) :edx))
                          '((mov :ecx msr-ghcb) (wrmsr))))
(defun rd-ghcb-msr () (if *sim* '((mov :eax (:d nil sim-msr)) (mov :edx (:d nil (+ sim-msr 4))))
                          '((mov :ecx msr-ghcb) (rdmsr))))
(defun vmgexit* () (if *sim* '((call sim-vmgexit)) '((vmgexit))))
(defun pvalidate* () (if *sim* '((call sim-pvalidate)) '((pvalidate))))

(defun program (expected-hash &key (status-msr #xC0010131) simulate-snp)
  "The ROM's forms; EXPECTED-HASH is the blob's SHA-256 as 32 octets.  The keys are for test
   builds only: STATUS-MSR, another MSR number, makes a CPU that knows SEV_STATUS fault there,
   to run the #GP path; SIMULATE-SNP runs the SNP path on a plain machine, the hypervisor and
   PVALIDATE simulated (test/snp/stage0-boot.sh)."
  (assert (= (length expected-hash) 32))
  (let ((*sim* simulate-snp))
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
    (equ cpuid-page #x810000)        ; the SNP CPUID page (PSP-checked), and
    (equ secrets-page #x811000)      ; the secrets page: both placed by the PSP, both validated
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
    (bits 64)
    rom-start
    start64
    (mov :eax #x10)
    (mov :ds :eax)
    (mov :es :eax)
    (mov :ss :eax)
    (mov :rsp stack-top)
    (lidt (:m :rip idtr64))
    (test (:d nil sev-status) 4)          ; SNP?
    (jz banner)
    (call snp-setup)
    banner
    (lea :rsi (:m :rip msg-start))
    (call puts)
    (mov :rax (:q nil sev-status))
    (call puthex64)
    (lea :rsi (:m :rip msg-crlf))
    (call puts)
    (lea :rsi (:m :rip msg-expect))
    (call puts)
    (lea :rsi (:m :rip expected-hash))
    (call puthex32)
    (lea :rsi (:m :rip msg-crlf))
    (call puts)

    ;; ---- find opt/modus/blob in the fw_cfg file directory (item #x19)
    (mov :edi (logior (ash #x19 16) #x0A))  ; select #x19, read
    (mov :esi 4)
    (call fwcfg-dma)
    (mov :eax (:d nil bounce))
    (bswap :eax)                          ; the count, big-endian
    (cmp :eax 4096)
    (ja fail-dir)
    (mov :r12d :eax)
    (mov :esi :eax)
    (shl :esi 6)                          ; 64 bytes an entry
    (jz fail-noblob)
    (mov :edi 2)                          ; read on
    (call fwcfg-dma)
    (mov :ebx bounce)
    dir-loop
    (test :r12d :r12d)
    (jz fail-noblob)
    (lea :rsi (:m :rbx 8))                ; the entry's name
    (lea :rdi (:m :rip blob-name))
    (mov :ecx blob-name-len)
    (repe-cmpsb)
    (je dir-found)
    (add :ebx 64)
    (dec :r12d)
    (jmp dir-loop)
    dir-found
    (mov :eax (:d :rbx 0))                ; size, big-endian
    (bswap :eax)
    (mov :r12d :eax)
    (mov :eax (:d :rbx 4))                ; selector, big-endian 16 bits
    (bswap :eax)
    (shr :eax 16)
    (mov :r13d :eax)
    (test :r12d :r12d)
    (jz fail-noblob)
    (cmp :r12d blob-cap)
    (ja fail-big)
    (mov (:q nil blob-size) :r12)
    (test (:d nil sev-status) 4)
    (jz read-blob)
    (call validate-blob)                  ; SNP: make the destination pages private and valid

    ;; ---- copy it into private memory, 1 MB at a time through the bounce buffer
    read-blob
    (mov :r14d :r13d)
    (shl :r14d 16)
    (or :r14d #x0A)                       ; the first read selects the item
    (mov :r13d blob-base)
    read-loop
    (mov :r15d :r12d)
    (cmp :r15d chunk)
    (jbe read-n)
    (mov :r15d chunk)
    read-n
    (mov :edi :r14d)
    (mov :esi :r15d)
    (call fwcfg-dma)
    (mov :r14d 2)                         ; then read on from where it stopped
    (mov :esi bounce)
    (mov :rdi :r13)
    (mov :ecx :r15d)
    (rep-movsb)
    (add :r13 :r15)
    (sub :r12 :r15)
    (jnz read-loop)

    ;; ---- hash the private copy and compare
    (mov :esi blob-base)
    (mov :rcx (:q nil blob-size))
    (call sha256)
    (mov :esi state)
    (mov :edi digest)
    (mov :ecx 8)
    be-loop
    (mov :eax (:d :rsi 0))
    (bswap :eax)
    (mov (:d :rdi 0) :eax)
    (add :rsi 4)
    (add :rdi 4)
    (dec :ecx)
    (jnz be-loop)
    (lea :rsi (:m :rip msg-blob))
    (call puts)
    (mov :esi digest)
    (call puthex32)
    (lea :rsi (:m :rip msg-crlf))
    (call puts)
    (mov :esi digest)
    (lea :rdi (:m :rip expected-hash))
    (mov :ecx 32)
    (repe-cmpsb)
    (jne fail-mismatch)

    ;; ---- equal: fill in the hand-off struct and jump to the blob
    (mov :edi handoff)
    (xor :eax :eax)
    (mov :ecx 1024)
    (rep-stosd)
    (mov (:d nil handoff) #x30677473)     ; "stg0"
    (mov (:d nil (+ handoff 4)) 1)        ; version
    (mov :rax (:q nil sev-status))
    (mov (:q nil (+ handoff 8)) :rax)
    (mov :rax (:q nil cbit-mask))
    (mov (:q nil (+ handoff 16)) :rax)
    (mov :eax ghcb)
    (cmp (:q nil ghcb-ready) 0)
    (jne have-ghcb)
    (xor :eax :eax)
    have-ghcb
    ,@(when *sim* '((xor :eax :eax)))      ; simulated: the payload has no hypervisor to call
    (mov (:q nil (+ handoff 24)) :rax)    ; the GHCB's GPA, or 0
    (mov (:q nil (+ handoff 32)) shared)
    (mov (:q nil (+ handoff 40)) #x200000)
    (mov (:q nil (+ handoff 48)) blob-base)
    (mov :rax (:q nil blob-size))
    (mov (:q nil (+ handoff 56)) :rax)
    (mov :rax (:q nil validated-end))
    (mov (:q nil (+ handoff 64)) :rax)
    (mov (:q nil (+ handoff 72)) work)
    (mov (:q nil (+ handoff 80)) #x10000)
    (mov (:q nil (+ handoff 88)) cpuid-page)
    (mov (:q nil (+ handoff 96)) secrets-page)
    (mov (:q nil (+ handoff 104)) pml4)
    (mov :esi digest)
    (mov :edi (+ handoff 112))
    (mov :ecx 32)
    (rep-movsb)
    ,@(when *sim* '((call sim-report)))
    (lea :rsi (:m :rip msg-match))
    (call puts)
    (mov :edi handoff)
    (mov :eax blob-base)
    (jmp :rax)

    fail-dir      (lea :rsi (:m :rip msg-dir))      (mov :bl 1) (jmp halt)
    fail-noblob   (lea :rsi (:m :rip msg-noblob))   (mov :bl 2) (jmp halt)
    fail-big      (lea :rsi (:m :rip msg-big))      (mov :bl 3) (jmp halt)
    fail-mismatch (lea :rsi (:m :rip msg-mismatch)) (mov :bl 4) (jmp halt)
    fail-dma      (lea :rsi (:m :rip msg-dma))      (mov :bl 5) (jmp halt)
    fail-snp      (lea :rsi (:m :rip msg-snp))      (mov :bl 6) (jmp halt)
    fail-psc      (lea :rsi (:m :rip msg-psc))      (mov :bl 7) (jmp halt)
    fail-pval     (lea :rsi (:m :rip msg-pval))     (mov :bl 8) (jmp halt)

    ;; halt: the message at RSI and code BL on the serial port when we can print (always without
    ;; SNP; under SNP once the GHCB is up), then under SNP ask the host to end the guest (GHCB MSR
    ;; protocol, reason set #xA = ours, the code), then halt for good.
    halt
    (cmp (:q nil ghcb-ready) 0)
    (jne halt-print)
    (test (:d nil sev-status) 4)
    (jnz halt-term)
    halt-print
    (call puts)
    (lea :rsi (:m :rip msg-code))
    (call puts)
    (movzx :eax :bl)
    (call puthex8)
    (lea :rsi (:m :rip msg-crlf))
    (call puts)
    (test (:d nil sev-status) 4)
    (jz halt-loop)
    halt-term
    (movzx :eax :bl)
    (shl :eax 16)
    (or :eax #xA100)                      ; [23:16] code, [15:12] set #xA, [11:0] #x100 TERMINATE
    (xor :edx :edx)
    ,@(wr-ghcb-msr)
    ,@(vmgexit*)
    halt-loop
    (cli)
    (hlt)
    (jmp halt-loop)

    ;; a CPU exception in 64-bit code: AL = the vector
    fault64
    (mov :bl :al)
    (lea :rsi (:m :rip msg-fault))
    (jmp halt)

    ;; ------------------------------------------------------------------ SNP: the GHCB and the pages
    ;; snp-setup: check the GHCB protocol version, turn the shared 2 MB page SHARED (page-state
    ;; change, MSR protocol: it was never validated, so nothing to rescind), register the GHCB.
    snp-setup
    (mov :eax 2)                          ; SEV_INFO request
    (xor :edx :edx)
    (call ghcb-msr)
    (mov :ebx :eax)
    (and :ebx #xFFF)
    (cmp :ebx 1)                          ; SEV_INFO response
    (jne fail-snp)
    (mov :ebx :edx)
    (shr :ebx 16)                         ; the highest version the host speaks
    (cmp :ebx 2)
    (jb fail-snp)
    (and :edx #xFFFF)                     ; the lowest
    (cmp :edx 2)
    (ja fail-snp)
    (mov :r12d shared)
    shared-loop
    (mov :eax :r12d)
    (or :eax #x14)                        ; PSC request, this page
    (mov :edx (ash 2 20))                 ; operation 2: shared
    (call ghcb-msr)
    (call check-psc)
    (add :r12d #x1000)
    (cmp :r12d (+ shared #x200000))
    (jb shared-loop)
    (mov :eax (logior ghcb #x12))         ; register the GHCB's GPA
    (xor :edx :edx)
    (call ghcb-msr)
    (cmp :eax (logior ghcb #x13))
    (jne fail-snp)
    (test :edx :edx)
    (jnz fail-snp)
    (mov :edi ghcb)
    (xor :eax :eax)
    (mov :ecx 1024)
    (rep-stosd)
    (mov (:q nil ghcb-ready) 1)
    (ret)

    ;; ghcb-msr: EDX:EAX through the GHCB MSR and VMGEXIT; the answer in EDX:EAX
    ghcb-msr
    ,@(wr-ghcb-msr)
    ,@(vmgexit*)
    ,@(rd-ghcb-msr)
    (ret)

    check-psc                             ; a PSC response: #x015, error 0
    (mov :ebx :eax)
    (and :ebx #xFFF)
    (cmp :ebx #x15)
    (jne fail-psc)
    (test :edx :edx)
    (jnz fail-psc)
    (ret)

    ;; validate-blob: every page of [blob-base, blob-base + blob-size rounded up to 4K): PSC to
    ;; private, then PVALIDATE.  A page that was already valid (CF) is refused: we validate each
    ;; page once, so the host has remapped something.
    validate-blob
    (mov :r8d blob-base)
    (mov :r9 (:q nil blob-size))
    (add :r9 #xFFF)
    (and :r9 -4096)
    (add :r9 :r8)
    (mov (:q nil validated-end) :r9)
    vb-loop
    (mov :eax :r8d)
    (or :eax #x14)
    (mov :edx (ash 1 20))                 ; operation 1: private
    (call ghcb-msr)
    (call check-psc)
    (mov :rax :r8)
    (xor :ecx :ecx)                       ; 4 KB
    (mov :edx 1)                          ; validate
    ,@(pvalidate*)
    (jc fail-pval)
    (test :eax :eax)
    (jnz fail-pval)
    (add :r8 #x1000)
    (cmp :r8 :r9)
    (jb vb-loop)
    (ret)

    ;; ------------------------------------------------------------------ fw_cfg DMA
    ;; fwcfg-dma: control EDI, length ESI, into the bounce buffer.  The access struct is in the
    ;; shared page; writing its address to port #x518 runs the transfer, which QEMU completes
    ;; before the OUT returns.  Anything but control 0 afterwards (error, or no DMA) halts.
    fwcfg-dma
    (mov :ebx dma)
    (mov :eax :edi)
    (bswap :eax)
    (mov (:d :rbx 0) :eax)
    (mov :eax :esi)
    (bswap :eax)
    (mov (:d :rbx 4) :eax)
    (mov :eax bounce)
    (bswap :eax)
    (mov (:d :rbx 8) 0)                   ; address, big-endian: high half 0
    (mov (:d :rbx 12) :eax)
    (mov :edx #x514)
    (xor :eax :eax)
    (mov :ecx 4)
    (call io-out)
    (mov :edx #x518)
    (mov :eax dma)
    (bswap :eax)
    (mov :ecx 4)
    (call io-out)
    (mov :ebx dma)
    (mov :eax (:d :rbx 0))
    (test :eax :eax)
    (jnz fail-dma)
    (ret)

    ;; ------------------------------------------------------------------ port output
    ;; io-out: EAX to port DX, ECX bytes (1, 2 or 4).  Plain: OUT.  SNP: the GHCB IOIO exit.
    ;; Clobbers RAX RCX RDX.
    io-out
    (cmp (:q nil ghcb-ready) 0)
    (jne io-ghcb)
    (cmp :ecx 1)
    (jne io-not8)
    (out :dx :al)
    (ret)
    io-not8
    (cmp :ecx 2)
    (jne io-32)
    (out :dx :ax)
    (ret)
    io-32
    (out :dx :eax)
    (ret)
    io-ghcb
    (push :rbx)
    (mov :ebx ghcb)
    (mov (:q :rbx ghcb-valid) 0)
    (mov (:q :rbx (+ ghcb-valid 8)) 0)
    (mov (:q :rbx ghcb-rax) :rax)
    (shl :edx 16)                         ; SW_EXITINFO1: port, size, OUT
    (shl :ecx 4)                          ; 1/2/4 -> SZ8/SZ16/SZ32 (bits 4..6)
    (or :edx :ecx)
    (mov (:q :rbx ghcb-exit-info1) :rdx)
    (mov (:q :rbx ghcb-exit-code) #x7B)   ; IOIO
    (mov (:q :rbx ghcb-exit-info2) 0)
    (mov (:b :rbx (+ ghcb-valid 7)) #x80) ; rax valid (#x1F8/8 = 63)
    (mov (:b :rbx (+ ghcb-valid 14)) #x1C) ; exit code, info1, info2 (114..116)
    (mov (:w :rbx ghcb-version) 2)
    (mov (:d :rbx ghcb-usage) 0)
    (mov :eax ghcb)
    (xor :edx :edx)
    ,@(wr-ghcb-msr)
    ,@(vmgexit*)
    (mov :eax (:d :rbx ghcb-exit-info1))  ; 0: done
    (pop :rbx)
    (test :eax :eax)
    (jnz io-fail)
    (ret)
    io-fail                               ; cannot print: end the guest
    (mov (:q nil ghcb-ready) 0)
    (mov :bl 9)
    (jmp halt-term)

    ;; putc: AL to COM1.  Keeps every register but RAX.
    putc
    (push :rcx)
    (push :rdx)
    (movzx :eax :al)
    (mov :edx #x3F8)
    (mov :ecx 1)
    (call io-out)
    (pop :rdx)
    (pop :rcx)
    (ret)

    ;; puts: the NUL-terminated string at RSI.  Clobbers RAX RSI.
    puts
    (movzx :eax (:b :rsi 0))
    (test :eax :eax)
    (jz puts-done)
    (call putc)
    (inc :rsi)
    (jmp puts)
    puts-done
    (ret)

    ;; puthex64 / puthex8: RAX as 16 / AL as 2 hex digits.  puthex32: the 32 bytes at RSI.
    puthex64
    (push :rbx)
    (push :rcx)
    (mov :rbx :rax)
    (mov :ecx 16)
    ph64-loop
    (rol :rbx 4)
    (mov :eax :ebx)
    (call putdigit)
    (dec :ecx)
    (jnz ph64-loop)
    (pop :rcx)
    (pop :rbx)
    (ret)
    puthex8
    (push :rax)
    (shr :eax 4)
    (call putdigit)
    (pop :rax)
    (call putdigit)
    (ret)
    puthex32
    (push :rcx)
    (mov :ecx 32)
    ph32-loop
    (movzx :eax (:b :rsi 0))
    (call puthex8)
    (inc :rsi)
    (dec :ecx)
    (jnz ph32-loop)
    (pop :rcx)
    (ret)
    putdigit                              ; the low 4 bits of EAX
    (push :rdx)
    (and :eax 15)
    (lea :rdx (:m :rip hexdigits))
    (movzx :eax (:b :rdx 0 :rax 1))
    (call putc)
    (pop :rdx)
    (ret)

    ;; ------------------------------------------------------------------ SHA-256 (FIPS 180-4)
    ;; sha256: RCX bytes at RSI -> STATE (eight words, host order).  scripts/snp-stage1.s's.
    sha256
    (mov (:q nil sha-ptr) :rsi)
    (mov (:q nil sha-rem) :rcx)
    (mov (:q nil sha-len) :rcx)
    (lea :rsi (:m :rip sha-init))
    (mov :edi state)
    (mov :ecx 32)
    (rep-movsb)
    sha-blocks
    (cmp (:q nil sha-rem) 64)
    (jb sha-tail)
    (mov :rsi (:q nil sha-ptr))
    (call compress)
    (add (:q nil sha-ptr) 64)
    (sub (:q nil sha-rem) 64)
    (jmp sha-blocks)
    sha-tail                              ; the last 1 or 2 blocks
    (mov :edi pad)
    (xor :eax :eax)
    (mov :ecx 128)
    (rep-stosb)
    (mov :edi pad)
    (mov :rsi (:q nil sha-ptr))
    (mov :rcx (:q nil sha-rem))
    (rep-movsb)
    (mov (:b :rdi 0) #x80)
    (mov :ebx 64)
    (cmp (:q nil sha-rem) 56)
    (jb sha-one)
    (mov :ebx 128)
    sha-one
    (mov :rax (:q nil sha-len))
    (shl :rax 3)                          ; the length in bits, big-endian, at the end
    (bswap :rax)
    (mov :edi pad)
    (mov (:q :rdi -8 :rbx 1) :rax)
    (mov :esi pad)
    (call compress)
    (cmp (:q nil sha-rem) 56)
    (jb sha-done)
    (mov :esi (+ pad 64))
    (call compress)
    sha-done
    (ret)

    ;; compress: one 64-byte block at RSI into STATE.  a..h = r8d..r15d.
    compress
    (mov :edi w)
    (xor :ebp :ebp)
    sched-copy
    (mov :eax (:d :rsi 0 :rbp 4))         ; W[0..15]: the block, big-endian
    (bswap :eax)
    (mov (:d :rdi 0 :rbp 4) :eax)
    (inc :ebp)
    (cmp :ebp 16)
    (jb sched-copy)
    sched-expand
    (mov :eax (:d :rdi -60 :rbp 4))       ; W[i-15]
    (mov :ebx :eax)
    (ror :ebx 7)
    (mov :ecx :eax)
    (ror :ecx 18)
    (xor :ebx :ecx)
    (shr :eax 3)
    (xor :ebx :eax)                       ; s0
    (mov :eax (:d :rdi -8 :rbp 4))        ; W[i-2]
    (mov :ecx :eax)
    (ror :ecx 17)
    (mov :edx :eax)
    (ror :edx 19)
    (xor :ecx :edx)
    (shr :eax 10)
    (xor :ecx :eax)                       ; s1
    (add :ebx :ecx)
    (add :ebx (:d :rdi -64 :rbp 4))       ; W[i-16]
    (add :ebx (:d :rdi -28 :rbp 4))       ; W[i-7]
    (mov (:d :rdi 0 :rbp 4) :ebx)
    (inc :ebp)
    (cmp :ebp 64)
    (jb sched-expand)
    (mov :eax state)
    (mov :r8d (:d :rax 0))
    (mov :r9d (:d :rax 4))
    (mov :r10d (:d :rax 8))
    (mov :r11d (:d :rax 12))
    (mov :r12d (:d :rax 16))
    (mov :r13d (:d :rax 20))
    (mov :r14d (:d :rax 24))
    (mov :r15d (:d :rax 28))
    (xor :ebp :ebp)
    (lea :rdx (:m :rip sha-k))
    round
    (mov :eax :r12d)                      ; S1(e)
    (ror :eax 6)
    (mov :ebx :r12d)
    (ror :ebx 11)
    (xor :eax :ebx)
    (mov :ebx :r12d)
    (ror :ebx 25)
    (xor :eax :ebx)
    (mov :ebx :r12d)                      ; Ch(e,f,g)
    (and :ebx :r13d)
    (mov :ecx :r12d)
    (not :ecx)
    (and :ecx :r14d)
    (xor :ebx :ecx)
    (add :eax :ebx)
    (add :eax :r15d)
    (add :eax (:d :rdx 0 :rbp 4))
    (add :eax (:d :rdi 0 :rbp 4))         ; T1
    (mov :ebx :r8d)                       ; S0(a)
    (ror :ebx 2)
    (mov :ecx :r8d)
    (ror :ecx 13)
    (xor :ebx :ecx)
    (mov :ecx :r8d)
    (ror :ecx 22)
    (xor :ebx :ecx)
    (mov :ecx :r8d)                       ; Maj(a,b,c)
    (and :ecx :r9d)
    (mov :esi :r8d)
    (and :esi :r10d)
    (xor :ecx :esi)
    (mov :esi :r9d)
    (and :esi :r10d)
    (xor :ecx :esi)
    (add :ebx :ecx)                       ; T2
    (mov :r15d :r14d)                     ; h = g, g = f, f = e, e = d + T1
    (mov :r14d :r13d)
    (mov :r13d :r12d)
    (mov :r12d :r11d)
    (add :r12d :eax)
    (mov :r11d :r10d)                     ; d = c, c = b, b = a, a = T1 + T2
    (mov :r10d :r9d)
    (mov :r9d :r8d)
    (mov :r8d :eax)
    (add :r8d :ebx)
    (inc :ebp)
    (cmp :ebp 64)
    (jb round)
    (mov :eax state)
    (add (:d :rax 0) :r8d)
    (add (:d :rax 4) :r9d)
    (add (:d :rax 8) :r10d)
    (add (:d :rax 12) :r11d)
    (add (:d :rax 16) :r12d)
    (add (:d :rax 20) :r13d)
    (add (:d :rax 24) :r14d)
    (add (:d :rax 28) :r15d)
    (ret)

    ,@(when *sim* (sim-routines))

    ;; the 64-bit exception stubs: AL = vector
    ,@(loop for v below 32
            append `(,(exc v) (mov :al ,v) (jmp fault64)))

    ;; ================================================================== 32-bit code
    (bits 32)
    start32
    (mov :eax #x10)
    (mov :ds :eax)
    (mov :es :eax)
    (mov :ss :eax)
    (mov :esp stack-top)
    (lidt (:m nil idtr32))
    (mov :ecx msr-sev-status)
    probe-msr
    (rdmsr)                               ; no SEV and a CPU that faults: gp32 says 0
    ,@(when *sim* '((mov :eax 7) (xor :edx :edx)   ; simulated: SEV, SEV-ES, SNP, and the
                    (mov (:d nil cpuid-page) 1)        ; CPUID page the PSP would have filled:
                    (mov (:d nil (+ cpuid-page 16)) #x8000001F)   ; one entry, C-bit 51
                    (mov (:d nil (+ cpuid-page 16 28)) 51)))
    (mov (:d nil sev-status) :eax)
    (mov (:d nil (+ sev-status 4)) :edx)
    (xor :ebx :ebx)                       ; EBX: the C-bit, in the high word of an entry
    (test :eax 7)
    (jz page-tables)                      ; no SEV
    (and :eax 7)
    (cmp :eax 7)                          ; SEV, SEV-ES and SNP, or nothing: no other mode
    (jne halt32)
    ;; the C-bit: CPUID 8000_001F EBX[5:0], from the CPUID page (the PSP checked it)
    (mov :esi cpuid-page)
    (mov :ecx (:d :esi 0))                ; the count
    (cmp :ecx 64)
    (ja halt32)
    (add :esi 16)
    cpuid-scan
    (test :ecx :ecx)
    (jz halt32)
    (cmp (:d :esi 0) #x8000001F)
    (je cpuid-found)
    (add :esi 48)
    (dec :ecx)
    (jmp cpuid-scan)
    cpuid-found
    (mov :ecx (:d :esi 28))               ; EBX
    (and :ecx 63)
    (cmp :ecx 32)
    (jb halt32)
    (cmp :ecx 51)
    (ja halt32)
    (sub :ecx 32)
    (mov :ebx 1)
    (shl :ebx :cl)
    (mov (:d nil (+ cbit-mask 4)) :ebx)

    ;; identity map of the first 4 GB in 2 MB pages, C-bit on all but the shared page
    ,@(when *sim* '((xor :ebx :ebx)))      ; simulated: no C-bit in the tables (the CPU has none)
    page-tables
    (mov :edi pml4)
    (xor :eax :eax)
    (mov :ecx (* 6 1024))
    (rep-stosd)
    (mov (:d nil pml4) (+ pdpt 3))
    (mov (:d nil (+ pml4 4)) :ebx)
    ,@(loop for i below 4
            append `((mov (:d nil (+ pdpt ,(* 8 i))) (+ pd ,(* 4096 i) 3))
                     (mov (:d nil (+ pdpt ,(+ (* 8 i) 4))) :ebx)))
    (mov :edi pd)
    (mov :eax #x83)                       ; present, writable, 2 MB
    (mov :ecx 2048)
    pd-loop
    (mov (:d :edi 0) :eax)
    (mov (:d :edi 4) :ebx)
    (add :eax #x200000)
    (add :edi 8)
    (dec :ecx)
    (jnz pd-loop)
    (mov (:d nil (+ pd (* 8 (ash shared -21)) 4)) 0)   ; the shared page: no C-bit
    (mov :eax :cr4)
    (or :eax #x20)                        ; PAE
    (mov :cr4 :eax)
    (mov :eax pml4)
    (mov :cr3 :eax)
    (mov :ecx msr-efer)
    (rdmsr)
    (or :eax #x100)                       ; LME
    (wrmsr)
    (mov :eax :cr0)
    (or :eax #x80000000)                  ; PG
    (mov :cr0 :eax)
    (ljmp #x18 start64)

    ;; #GP in 32-bit code: from the SEV_STATUS read only, which then reads 0
    gp32
    (cmp (:d :esp 4) probe-msr)
    (jne halt32)
    (add (:d :esp 4) 2)
    (add :esp 4)
    (xor :eax :eax)
    (xor :edx :edx)
    (iret)
    halt32                                ; nothing to print with here
    (cli)
    (hlt)
    (jmp halt32)

    ;; ================================================================== tables and strings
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
            collect `(dw (logand ,(if (= v 13) 'gp32 'halt32) #xFFFF) #x08 #x8E00
                         (ash ,(if (= v 13) 'gp32 'halt32) -16)))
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
    (dd cpuid-page #x1000 3)              ; CPUID page
    (dd secrets-page #x1000 2)            ; secrets page
    sev-metadata-end

    (org #xFF00)
    expected-hash                         ; the blob's SHA-256: the one per-release input
    (db ,@(coerce expected-hash 'list))

    ;; 16-bit: the reset vector's target.  CS base #xFFFF0000, so offsets in this segment.
    (bits 16)
    (org #xFF40)
    start16
    (cli)
    (lgdt (:cs (:m nil (- gdtr rom-start))))
    (mov :eax :cr0)
    (or :eax 1)
    (mov :cr0 :eax)
    (ljmp #x08 start32)
    ap-park                               ; an AP (we start none) parks here: the SEV-ES reset block
    (cli)
    (hlt)
    (jmp ap-park)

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
    (jmp start16)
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
    (push :rbx)
    (push :rcx)
    (push :rdx)
    (mov :eax (:d nil sim-msr))
    (mov :edx (:d nil (+ sim-msr 4)))
    (mov :ebx :eax)
    (and :ebx #xFFF)
    (cmp :ebx 2)
    (je sim-info)
    (cmp :ebx #x14)
    (je sim-psc)
    (cmp :ebx #x12)
    (je sim-reg)
    (cmp :ebx #x100)
    (je sim-term)
    (cmp :eax ghcb)                       ; the GHCB page protocol
    (jne sim-bad)
    (test :edx :edx)
    (jne sim-bad)
    (mov :ebx ghcb)
    (cmp (:q :rbx ghcb-exit-code) #x7B)
    (jne sim-bad)
    (cmp (:b :rbx (+ ghcb-valid 7)) #x80)
    (jne sim-bad)
    (cmp (:b :rbx (+ ghcb-valid 14)) #x1C)
    (jne sim-bad)
    (cmp (:w :rbx ghcb-version) 2)
    (jne sim-bad)
    (mov :rdx (:q :rbx ghcb-exit-info1))
    (test :edx 1)                         ; IN: never asked for
    (jnz sim-bad)
    (mov :ecx :edx)
    (shr :edx 16)
    (mov :rax (:q :rbx ghcb-rax))
    (test :ecx #x10)
    (jz sim-io-16)
    (out :dx :al)
    (jmp sim-io-done)
    sim-io-16
    (test :ecx #x20)
    (jz sim-io-32)
    (out :dx :ax)
    (jmp sim-io-done)
    sim-io-32
    (test :ecx #x40)
    (jz sim-bad)
    (out :dx :eax)
    sim-io-done
    (mov (:q :rbx ghcb-exit-info1) 0)
    (jmp sim-out)
    sim-info                              ; GHCB versions 1..2, C-bit 51
    (mov :eax (logior (ash 51 24) 1))
    (mov :edx #x00020001)
    (jmp sim-answer)
    sim-psc
    (mov :ebx :edx)
    (shr :ebx 20)
    (cmp :ebx 2)
    (je sim-psc-shared)
    (cmp :ebx 1)
    (jne sim-bad)
    (inc (:q nil sim-private))
    (jmp sim-psc-ok)
    sim-psc-shared
    (inc (:q nil sim-shared))
    sim-psc-ok
    (test :eax -4096)                     ; must name a page (GFN) other than 0
    (jnz sim-psc-gfn)
    (test :edx #xFFFFF)
    (jz sim-bad)
    sim-psc-gfn
    (mov :eax #x15)
    (xor :edx :edx)
    (jmp sim-answer)
    sim-reg
    (and :eax -4096)
    (or :eax #x13)
    sim-answer
    (mov (:d nil sim-msr) :eax)
    (mov (:d nil (+ sim-msr 4)) :edx)
    sim-out
    (pop :rdx)
    (pop :rcx)
    (pop :rbx)
    (ret)
    sim-term
    (mov (:q nil ghcb-ready) 0)           ; plain OUT from here on
    (lea :rsi (:m :rip msg-sim-term))
    (call puts)
    (mov :eax (:d nil sim-msr))
    (shr :eax 16)
    (call puthex8)
    (lea :rsi (:m :rip msg-crlf))
    (call puts)
    (jmp halt-loop)
    sim-bad
    (mov (:q nil ghcb-ready) 0)
    (lea :rsi (:m :rip msg-sim-bad))
    (call puts)
    (jmp halt-loop)
    sim-pvalidate
    (test :eax #xFFF)
    (jnz sim-pval-bad)
    (test :ecx :ecx)
    (jnz sim-pval-bad)
    (cmp :edx 1)
    (jne sim-pval-bad)
    (inc (:q nil sim-pval))
    (xor :eax :eax)                       ; success, CF clear
    (ret)
    sim-pval-bad
    (mov (:q nil ghcb-ready) 0)
    (lea :rsi (:m :rip msg-sim-pval))
    (call puts)
    (jmp halt-loop)
    sim-report
    (lea :rsi (:m :rip msg-sim-report))
    (call puts)
    (mov :rax (:q nil sim-shared))
    (call puthex64)
    (lea :rsi (:m :rip msg-sim-private))
    (call puts)
    (mov :rax (:q nil sim-private))
    (call puthex64)
    (lea :rsi (:m :rip msg-sim-pvalidate))
    (call puts)
    (mov :rax (:q nil sim-pval))
    (call puthex64)
    (lea :rsi (:m :rip msg-crlf))
    (call puts)
    (ret)
    msg-sim-term (db "sim: the guest asked to terminate, code " 0)
    msg-sim-bad (db "sim: HALT: a GHCB request a hypervisor would refuse" 13 10 0)
    msg-sim-pval (db "sim: HALT: bad PVALIDATE arguments" 13 10 0)
    msg-sim-report (db "sim: PSC shared " 0)
    msg-sim-private (db ", PSC private " 0)
    msg-sim-pvalidate (db ", PVALIDATE " 0)))
