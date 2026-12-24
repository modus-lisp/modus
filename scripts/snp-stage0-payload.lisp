;;;; snp-stage0-payload.lisp -- the test blob for snp-stage0: flat 64-bit code run at #x1000000
;;;; with RDI = the hand-off struct (docs/snp-stage0.md).  It prints what it was handed, runs an
;;;; AES-256-GCM known-answer test, and under SNP asks the PSP for an attestation report and
;;;; prints it; then it stops: on plain QEMU through isa-debug-exit (port #xF4, so the test
;;;; harness sees exit status 33), under SNP with the GHCB MSR protocol's termination request.
;;;;
;;;; Port output goes through the GHCB when the hand-off names one (SNP), else OUT -- the same
;;;; rule stage 0 follows, written again here because a payload is on its own once it runs.
;;;; Forms as scripts/snp-stage0-forms.lisp reads them (MODUS.ASM's encoders).
;;;;
;;;; THE ATTESTATION REQUEST (the message format is crypto/snp-guest.lisp's, which this follows
;;;; field for field):
;;;;   * VMPCK0 is the 32 bytes at secrets page + #x20; the sequence counter is the u32 at
;;;;     secrets + #xA0 (os_area.msg_seqno_0, where Linux keeps it): request seqno = counter+1,
;;;;     the PSP answers with seqno+1, and the counter is advanced by 2 afterwards.
;;;;   * the request page (shared region + #x2000) holds the 96-byte header in clear -- bytes
;;;;     #x30..#x5F are the AAD -- and MSG_REPORT_REQ (user_data[64], vmpl 0, 28 zeros)
;;;;     encrypted under VMPCK0 with AES-256-GCM, IV = seqno (u64 LE) then 4 zero bytes; the
;;;;     tag goes in the first 16 bytes of the header.
;;;;   * SNP_GUEST_REQUEST is the GHCB exit #x80000011 with exit_info_1 / exit_info_2 the GPAs
;;;;     of the request and response pages (shared region + #x3000); exit_info_2 comes back 0.
;;;;   * the response page is COPIED into private memory first; its seqno, type (6) and size
;;;;     are checked there, the tag is recomputed over the private copy and compared, and only
;;;;     then is the plaintext (status u32, size u32, 24 reserved, the 1184-byte report) used.
;;;;
;;;; The cipher is scripts/snp-gcm-forms.lisp, the same forms the attested builder's shim has: AES-NI,
;;;; PCLMULQDQ, nothing that depends on the key.  The known-answer test (a vector from Python's
;;;; `cryptography', with a partial last block) seals and opens it, and must refuse it with one bit
;;;; of the ciphertext, of the AAD or of the tag changed, on every machine with AES-NI: plain QEMU
;;;; checks the cipher code before an SNP host ever sees it.  test/snp/gcm-test.py is the long test.

(defpackage #:snp-stage0-payload (:use #:cl) (:export #:program))
(in-package #:snp-stage0-payload)

(defparameter *kat-pt* "The quick brown fox jumps over a dog.")
(defparameter *kat-ct*
  '(#xE3 #xD7 #x14 #x45 #xE3 #x33 #x0B #x09 #x7E #xBB #x89 #x59 #xB1 #xE2 #xF2 #xEA #x5F #x2B
    #xE1 #xEE #xA3 #x5E #x79 #x95 #xA9 #x0E #x1C #xE6 #x5B #x39 #x25 #x03 #x09 #x69 #xDF #x5A #x7C))
(defparameter *kat-tag*
  '(#xF0 #xE3 #x0D #xB0 #xB4 #x89 #x05 #xD9 #x88 #xFB #x9E #x78 #x5E #x68 #x7D #xC8))
(defparameter *user-data* "modus snp-stage0 payload: attestation report request")

(defun say (label) `((lea rsi (mem rip ,label)) (call puts)))

(defun gcm-kat (op)
  `((mov-ri edi ,op) (lea rsi (mem rip msg-buf)) (lea rdx (mem rip kat-key)) (call gcm)))
(defun seal-kat () (gcm-kat 0))
(defun open-kat () (gcm-kat 1))

(defun program ()
  `((equ msr-ghcb #xC0010130)
    (equ req-off #x2000)                  ; in the shared region
    (equ resp-off #x3000)
    (equ gcm-work gcm-area)               ; scripts/snp-gcm-forms.lisp's
    (code64)
    entry
    (mov-rr rbx rdi)                      ; the hand-off, kept in RBX throughout
    (alu-mi cmp 32 (mem rbx 0) #x30677473)   ; "stg0"
    (jcc ne stop)
    ,@(say 'msg-hello)
    ,@(say 'msg-sev)
    (load rax (mem rbx 8))
    (call puthex64)
    ,@(say 'msg-cbit)
    (load rax (mem rbx 16))
    (call puthex64)
    ,@(say 'msg-size)
    (load rax (mem rbx 56))
    (call puthex64)
    ,@(say 'msg-hash)
    (lea rsi (mem rbx 112))
    (mov-ri ecx 32)
    (call puthex-bytes)
    ,@(say 'msg-crlf)
    ;; SSE: CR4.OSFXSR | OSXMMEXCPT
    (mov-rc rax cr4)
    (alu or rax #x600)
    (mov-cr cr4 rax)
    ;; AES-NI: assumed under SNP (CPUID is a #VC there, and every SNP CPU has it); asked
    ;; for otherwise
    (alu-mi cmp 64 (mem rbx 24) 0)
    (jcc ne have-aes)
    (push rbx)
    (mov-ri eax 1)
    (cpuid)
    (pop rbx)
    (test-ri ecx #x2000000)
    (jcc nz have-aes)
    ,@(say 'msg-no-aes)
    (jmp finish)
    have-aes
    (call kat)
    (alu-mi cmp 64 (mem rbx 24) 0)
    (jcc e finish)
    (call attest)
    finish
    ,@(say 'msg-done)
    stop
    (alu-mi cmp 64 (mem rbx 24) 0)        ; SNP: ask the host to end the guest
    (jcc ne stop-snp)
    (mov-ri edx #xF4)                     ; plain: isa-debug-exit, status (#x10 << 1) | 1
    (mov-ri eax #x10)
    (out 32)
    (jmp park)
    stop-snp
    (mov-ri eax #xB100)                   ; TERMINATE, reason set #xB, code 0
    (alu-rr xor edx edx)
    (mov-ri ecx msr-ghcb)
    (wrmsr)
    (vmgexit)
    park
    (cli)
    (hlt)
    (jmp park)

    ;; ---------------------------------------------------------------- known answer
    kat
    (call kat-page)
    ,@(seal-kat)
    (alu cmp eax 1)
    (jcc ne kat-bad)
    (lea rsi (mem rip msg-buf))
    (lea rdi (mem rip kat-tag))
    (mov-ri ecx 16)
    (repe-cmpsb)
    (jcc ne kat-bad)
    (lea rsi (mem rip msg-buf))
    (alu add rsi #x60)
    (lea rdi (mem rip kat-ct))
    (mov-ri ecx ,(length *kat-pt*))
    (repe-cmpsb)
    (jcc ne kat-bad)
    ,@(open-kat)
    (alu cmp eax 1)
    (jcc ne kat-bad)
    (lea rsi (mem rip msg-buf))
    (alu add rsi #x60)
    (lea rdi (mem rip kat-pt))
    (mov-ri ecx ,(length *kat-pt*))
    (repe-cmpsb)
    (jcc ne kat-bad)
    ;; one bit of the ciphertext, the AAD or the tag changed: refused
    ,@(loop for at in '(#x60 #x5F 3)
            append `((call kat-page)
                     ,@(seal-kat)
                     (lea rsi (mem rip msg-buf))
                     (alu-mi xor 8 (mem rsi ,at) 1)
                     ,@(open-kat)
                     (alu-rr test eax eax)
                     (jcc nz kat-bad)))
    ,@(say 'msg-kat-ok)
    (ret)
    kat-page                              ; the vector's message in MSG-BUF, in clear
    (lea rdi (mem rip msg-buf))
    (load rax (mem rip kat-seq))
    (store (mem rdi #x20) rax)
    (alu add rdi #x30)
    (lea rsi (mem rip kat-aad))
    (mov-ri ecx ,(+ 48 (length *kat-pt*)))   ; the AAD and the text, side by side in both
    (rep-movsb)
    (ret)
    kat-bad
    ,@(say 'msg-kat-bad)
    (pop rax)                             ; not back to the caller: stop
    (jmp stop)

    ;; ---------------------------------------------------------------- the report
    attest
    (push r12)
    (push r13)
    (push r14)
    (push r15)
    (load r12 (mem rbx 96))               ; the secrets page
    (load eax (mem r12 #xA0))             ; msg_seqno_0
    (unary inc rax)
    (store (mem rip g-seq) rax)
    ,@(say 'msg-seq)
    (load rax (mem rip g-seq))
    (call puthex64)
    ,@(say 'msg-crlf)
    (load r13 (mem rbx 32))
    (mov-rr r14 r13)
    (alu add r13 req-off)
    (alu add r14 resp-off)
    (lea r15 (mem rip msg-buf))           ; the request, sealed here, then copied to its page
    (mov-rr rdi r15)
    (mov-ri ecx 4096)
    (alu-rr xor eax eax)
    (rep-stosb)
    (load rax (mem rip g-seq))
    (store (mem r15 #x20) rax)            ; msg_seqno
    (store-imm 8 (mem r15 #x30) 1)        ; AES-256-GCM
    (store-imm 8 (mem r15 #x31) 1)        ; header version
    (store-imm 16 (mem r15 #x32) 96)      ; header size
    (store-imm 8 (mem r15 #x34) 5)        ; MSG_REPORT_REQ
    (store-imm 8 (mem r15 #x35) 1)        ; message version
    (store-imm 16 (mem r15 #x36) 96)      ; message size
    (lea rsi (mem rip req-pt))
    (lea rdi (mem r15 #x60))
    (mov-ri ecx 96)
    (rep-movsb)
    (alu-rr xor edi edi)
    (mov-rr rsi r15)
    (lea rdx (mem r12 #x20))              ; VMPCK0
    (call gcm)
    (mov-rr rsi r15)
    (mov-rr rdi r13)
    (mov-ri ecx 4096)
    (rep-movsb)
    (mov-rr rdi r14)                      ; the response page
    (mov-ri ecx 4096)
    (alu-rr xor eax eax)
    (rep-stosb)
    ;; SNP_GUEST_REQUEST through the GHCB
    (load rdi (mem rbx 24))
    (store-imm 64 (mem rdi #x3F0) 0)      ; valid bitmap
    (store-imm 64 (mem rdi #x3F8) 0)
    (store-imm 32 (mem rdi #x390) #x80000011)   ; sw_exit_code
    (store-imm 32 (mem rdi #x394) 0)
    (store (mem rdi #x398) r13)           ; sw_exit_info_1: request GPA
    (store (mem rdi #x3A0) r14)           ; sw_exit_info_2: response GPA
    (store-imm 8 (mem rdi #x3FE) #x1C)    ; valid: #x390, #x398, #x3A0
    (store-imm 16 (mem rdi #xFFA) 2)      ; protocol version
    (store-imm 32 (mem rdi #xFFC) 0)      ; usage
    (mov-rr eax edi)
    (alu-rr xor edx edx)
    (mov-ri ecx msr-ghcb)
    (wrmsr)
    (vmgexit)
    ,@(say 'msg-exit)
    (load rdi (mem rbx 24))
    (load rax (mem rdi #x3A0))
    (push rax)
    (call puthex64)
    ,@(say 'msg-crlf)
    (pop rax)
    (alu-rr test rax rax)
    (jcc nz att-fail)
    ;; the response, into private memory before anything reads it
    (mov-rr rsi r14)
    (lea rdi (mem rip msg-buf))
    (mov-ri ecx 4096)
    (rep-movsb)
    (lea r15 (mem rip msg-buf))
    (load rax (mem r15 #x20))             ; seqno must be the request's + 1
    (load rcx (mem rip g-seq))
    (unary inc rcx)
    (alu-rr cmp rax rcx)
    (jcc ne att-bad-msg)
    (store (mem rip g-seq) rcx)
    (movzx eax (mem r15 #x34))            ; MSG_REPORT_RSP
    (alu cmp eax 6)
    (jcc ne att-bad-msg)
    (mov-ri edi 1)
    (mov-rr rsi r15)
    (lea rdx (mem r12 #x20))
    (call gcm)
    (alu-rr test eax eax)                 ; the size, or the tag
    (jcc z att-bad-tag)
    (alu-mi add 32 (mem r12 #xA0) 2)      ; the counter, as Linux leaves it
    ,@(say 'msg-status)
    (alu add r15 #x60)
    (load eax (mem r15 0))
    (call puthex64)
    ,@(say 'msg-rsize)
    (load eax (mem r15 4))
    (call puthex64)
    ,@(say 'msg-crlf)
    (alu-mi cmp 32 (mem r15 0) 0)
    (jcc ne att-done)
    (alu-mi cmp 32 (mem r15 4) 1184)
    (jcc ne att-done)
    ;; the report: 37 lines of 32 bytes, then its two fields worth reading by eye
    (lea r13 (mem r15 32))
    (mov-ri r14d 37)
    rep-line
    ,@(say 'msg-report)
    (mov-rr rsi r13)
    (mov-ri ecx 32)
    (call puthex-bytes)
    ,@(say 'msg-crlf)
    (alu add r13 32)
    (unary dec r14d)
    (jcc nz rep-line)
    ,@(say 'msg-rdata)
    (lea rsi (mem r15 ,(+ 32 #x50)))
    (mov-ri ecx 64)
    (call puthex-bytes)
    ,@(say 'msg-meas)
    (lea rsi (mem r15 ,(+ 32 #x90)))
    (mov-ri ecx 48)
    (call puthex-bytes)
    ,@(say 'msg-crlf)
    (jmp att-done)
    att-bad-msg
    ,@(say 'msg-bad-msg)
    (jmp att-done)
    att-bad-tag
    ,@(say 'msg-bad-tag)
    (jmp att-done)
    att-fail
    ,@(say 'msg-fail)
    att-done
    (pop r15)
    (pop r14)
    (pop r13)
    (pop r12)
    (ret)

    ,@(snp-gcm-forms:forms)

    ;; ---------------------------------------------------------------- output
    ;; putc: AL to COM1; keeps every register but RAX
    putc
    (push rcx)
    (push rdx)
    (push rdi)
    (movzx eax al)
    (load rdi (mem rbx 24))               ; the GHCB, or 0
    (alu-rr test rdi rdi)
    (jcc nz putc-ghcb)
    (mov-ri edx #x3F8)
    (out 8)
    (jmp putc-done)
    putc-ghcb
    (store-imm 64 (mem rdi #x3F0) 0)      ; valid bitmap
    (store-imm 64 (mem rdi #x3F8) 0)
    (store (mem rdi #x1F8) rax)           ; rax
    (store-imm 64 (mem rdi #x398) ,(logior (ash #x3F8 16) #x10))   ; port, 8 bits, OUT
    (store-imm 64 (mem rdi #x390) #x7B)   ; IOIO
    (store-imm 64 (mem rdi #x3A0) 0)
    (store-imm 8 (mem rdi #x3F7) #x80)
    (store-imm 8 (mem rdi #x3FE) #x1C)
    (store-imm 16 (mem rdi #xFFA) 2)
    (store-imm 32 (mem rdi #xFFC) 0)
    (mov-rr eax edi)
    (alu-rr xor edx edx)
    (mov-ri ecx msr-ghcb)
    (wrmsr)
    (vmgexit)
    putc-done
    (pop rdi)
    (pop rdx)
    (pop rcx)
    (ret)

    puts
    (movzx eax (mem rsi 0))
    (alu-rr test eax eax)
    (jcc z puts-done)
    (call putc)
    (unary inc rsi)
    (jmp puts)
    puts-done
    (ret)

    puthex64
    (push rcx)
    (push rdx)
    (mov-rr rdx rax)
    (mov-ri ecx 16)
    ph-loop
    (shift rol rdx 4)
    (mov-rr eax edx)
    (call putdigit)
    (unary dec ecx)
    (jcc nz ph-loop)
    (pop rdx)
    (pop rcx)
    (ret)

    ;; puthex-bytes: the ECX bytes at RSI, in hex
    puthex-bytes
    (movzx eax (mem rsi 0))
    (push rax)
    (shift shr eax 4)
    (call putdigit)
    (pop rax)
    (call putdigit)
    (unary inc rsi)
    (unary dec ecx)
    (jcc nz puthex-bytes)
    (ret)

    putdigit
    (push rdx)
    (alu and eax 15)
    (lea rdx (mem rip hexdigits))
    (movzx eax (mem rdx 0 rax 1))
    (call putc)
    (pop rdx)
    (ret)

    (data)
    hexdigits (db "0123456789abcdef")
    msg-hello (db "payload: running at 0x1000000" 13 10 0)
    msg-sev   (db "payload: SEV_STATUS " 0)
    msg-cbit  (db ", C-bit mask " 0)
    msg-size  (db 13 10 "payload: blob size " 0)
    msg-hash  (db 13 10 "payload: hash " 0)
    msg-crlf  (db 13 10 0)
    msg-no-aes (db "payload: no AES-NI, AES-GCM not run" 13 10 0)
    msg-kat-ok (db "payload: AES-256-GCM known answer: ok" 13 10 0)
    msg-kat-bad (db "payload: AES-256-GCM known answer: FAIL" 13 10 0)
    msg-seq   (db "payload: report request, seqno " 0)
    msg-exit  (db "payload: SNP_GUEST_REQUEST exit_info_2 " 0)
    msg-status (db "payload: response authenticated, status " 0)
    msg-rsize (db ", report size " 0)
    msg-report (db "report: " 0)
    msg-rdata (db "payload: report_data " 0)
    msg-meas  (db 13 10 "payload: measurement " 0)
    msg-bad-msg (db "payload: response: wrong seqno, type or size" 13 10 0)
    msg-bad-tag (db "payload: response: tag does not match" 13 10 0)
    msg-fail  (db "payload: SNP_GUEST_REQUEST failed" 13 10 0)
    msg-done  (db "payload: done" 13 10 0)
    kat-key   (db ,@(loop for i below 32 collect i))
    kat-aad   (db ,@(loop for i from #x40 below #x70
                          collect (case i (#x46 (length *kat-pt*)) (#x47 0) (t i))))   ; +6: the size
    kat-pt    (db ,*kat-pt*)
    kat-ct    (db ,@*kat-ct*)
    kat-tag   (db ,@*kat-tag*)
    ;; MSG_REPORT_REQ: user_data[64] (bound into the report as REPORT_DATA), vmpl 0, 28 zeros
    req-pt    (db ,*user-data*)
    (space ,(- 96 (length *user-data*)))
    (align 8)
    kat-seq   (dq #x0102030405060708)
    g-seq (dq 0)
    (align 16)
    gcm-area  (space 512)
    msg-buf   (space 4096)))
