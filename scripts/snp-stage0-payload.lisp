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
;;;; AES-256 runs on AES-NI (key expansion with AESKEYGENASSIST, rounds with AESENC); GHASH is a
;;;; bit-serial GF(2^128) multiply in general registers (the GCM spec's algorithm 1) -- a few
;;;; hundred blocks in all, so PCLMULQDQ's speed would buy nothing and its reduction would be
;;;; one more thing to get wrong.  The known-answer test (a vector from Python's
;;;; `cryptography', with a partial last block) runs both directions first, on every machine
;;;; with AES-NI: plain QEMU checks the cipher code before an SNP host ever sees it.

(defpackage #:snp-stage0-payload (:use #:cl) (:export #:program))
(in-package #:snp-stage0-payload)

(defparameter *kat-pt* "The quick brown fox jumps over a dog.")
(defparameter *kat-ct*
  '(#xE3 #xD7 #x14 #x45 #xE3 #x33 #x0B #x09 #x7E #xBB #x89 #x59 #xB1 #xE2 #xF2 #xEA #x5F #x2B
    #xE1 #xEE #xA3 #x5E #x79 #x95 #xA9 #x0E #x1C #xE6 #x5B #x39 #x25 #x03 #x09 #x69 #xDF #x5A #x7C))
(defparameter *kat-tag*
  '(#x35 #x4C #x64 #xF5 #x19 #x4C #x32 #x88 #x97 #xD1 #xE1 #xD9 #xDA #xBD #x2E #x7A))
(defparameter *user-data* "modus snp-stage0 payload: attestation report request")

(defun say (label) `((lea rsi (mem rip ,label)) (call puts)))

(defun program ()
  `((equ msr-ghcb #xC0010130)
    (equ req-off #x2000)                  ; in the shared region
    (equ resp-off #x3000)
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
    (lea rsi (mem rip kat-key))
    (call aes-expand)
    (load rax (mem rip kat-seq))
    (store (mem rip g-seq) rax)
    (mov-ri eax ,(length *kat-pt*))
    (store (mem rip g-len) rax)
    (lea rax (mem rip kat-aad))
    (store (mem rip g-aad) rax)
    ;; encrypt: plaintext -> kat-out, GHASH over the output
    (lea rax (mem rip kat-pt))
    (store (mem rip g-src) rax)
    (lea rax (mem rip kat-out))
    (store (mem rip g-dst) rax)
    (store (mem rip g-ct) rax)
    (call gcm)
    (lea rsi (mem rip kat-out))
    (lea rdi (mem rip kat-ct))
    (mov-ri ecx ,(length *kat-pt*))
    (repe-cmpsb)
    (jcc ne kat-bad)
    (lea rsi (mem rip g-tag))
    (lea rdi (mem rip kat-tag))
    (mov-ri ecx 16)
    (repe-cmpsb)
    (jcc ne kat-bad)
    ;; decrypt: ciphertext -> kat-out, GHASH over the input
    (lea rax (mem rip kat-ct))
    (store (mem rip g-src) rax)
    (store (mem rip g-ct) rax)
    (lea rax (mem rip kat-out))
    (store (mem rip g-dst) rax)
    (call gcm)
    (lea rsi (mem rip kat-out))
    (lea rdi (mem rip kat-pt))
    (mov-ri ecx ,(length *kat-pt*))
    (repe-cmpsb)
    (jcc ne kat-bad)
    (lea rsi (mem rip g-tag))
    (lea rdi (mem rip kat-tag))
    (mov-ri ecx 16)
    (repe-cmpsb)
    (jcc ne kat-bad)
    ,@(say 'msg-kat-ok)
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
    (lea rsi (mem r12 #x20))              ; VMPCK0
    (call aes-expand)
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
    (mov-rr rdi r13)                      ; the request page
    (mov-ri ecx 4096)
    (alu-rr xor eax eax)
    (rep-stosb)
    (load rax (mem rip g-seq))
    (store (mem r13 #x20) rax)            ; msg_seqno
    (store-imm 8 (mem r13 #x30) 1)        ; AES-256-GCM
    (store-imm 8 (mem r13 #x31) 1)        ; header version
    (store-imm 16 (mem r13 #x32) 96)      ; header size
    (store-imm 8 (mem r13 #x34) 5)        ; MSG_REPORT_REQ
    (store-imm 8 (mem r13 #x35) 1)        ; message version
    (store-imm 16 (mem r13 #x36) 96)      ; message size
    (lea rax (mem rip req-pt))
    (store (mem rip g-src) rax)
    (lea rax (mem r13 #x60))
    (store (mem rip g-dst) rax)
    (store (mem rip g-ct) rax)
    (mov-ri eax 96)
    (store (mem rip g-len) rax)
    (lea rax (mem r13 #x30))
    (store (mem rip g-aad) rax)
    (call gcm)
    (lea rsi (mem rip g-tag))
    (mov-rr rdi r13)
    (mov-ri ecx 16)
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
    (lea rdi (mem rip resp-buf))
    (mov-ri ecx 4096)
    (rep-movsb)
    (lea r15 (mem rip resp-buf))
    (load rax (mem r15 #x20))             ; seqno must be the request's + 1
    (load rcx (mem rip g-seq))
    (unary inc rcx)
    (alu-rr cmp rax rcx)
    (jcc ne att-bad-msg)
    (store (mem rip g-seq) rcx)
    (movzx eax (mem r15 #x34))            ; MSG_REPORT_RSP
    (alu cmp eax 6)
    (jcc ne att-bad-msg)
    (load eax (mem r15 #x34))
    (shift shr eax 16)                    ; msg_sz
    (alu cmp eax 4000)
    (jcc a att-bad-msg)
    (store (mem rip g-len) rax)
    (lea rax (mem r15 #x60))
    (store (mem rip g-src) rax)
    (store (mem rip g-ct) rax)
    (lea rax (mem rip resp-pt))
    (store (mem rip g-dst) rax)
    (lea rax (mem r15 #x30))
    (store (mem rip g-aad) rax)
    (call gcm)
    (lea rsi (mem rip g-tag))
    (mov-rr rdi r15)
    (mov-ri ecx 16)
    (repe-cmpsb)
    (jcc ne att-bad-tag)
    (alu-mi add 32 (mem r12 #xA0) 2)      ; the counter, as Linux leaves it
    ,@(say 'msg-status)
    (lea r15 (mem rip resp-pt))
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

    ;; ---------------------------------------------------------------- AES-256 (AES-NI)
    ;; aes-expand: RSI = the 32-byte key -> the 15 round keys at rk
    aes-expand
    (movdqu xmm1 (mem rsi 0))
    (movdqu xmm3 (mem rsi 16))
    (lea rdi (mem rip rk))
    (movdqu (mem rdi 0) xmm1)
    (movdqu (mem rdi 16) xmm3)
    ,@(loop for i from 1 to 7
            for rcon in '(1 2 4 8 #x10 #x20 #x40)
            append `((aeskeygenassist xmm2 xmm3 ,rcon)
                     (call exp-a)
                     (movdqu (mem rdi ,(* 32 i)) xmm1)
                     ,@(when (< i 7)
                         `((aeskeygenassist xmm2 xmm1 0)
                           (call exp-b)
                           (movdqu (mem rdi ,(+ 16 (* 32 i))) xmm3)))))
    (ret)
    exp-a                                 ; even round key: xmm1 from xmm1 and SubWord/RotWord
    (pshufd xmm2 xmm2 #xFF)
    (movdqa xmm4 xmm1)
    (pslldq xmm4 4)
    (pxor xmm1 xmm4)
    (pslldq xmm4 4)
    (pxor xmm1 xmm4)
    (pslldq xmm4 4)
    (pxor xmm1 xmm4)
    (pxor xmm1 xmm2)
    (ret)
    exp-b                                 ; odd round key: xmm3 from xmm3 and SubWord
    (pshufd xmm2 xmm2 #xAA)
    (movdqa xmm4 xmm3)
    (pslldq xmm4 4)
    (pxor xmm3 xmm4)
    (pslldq xmm4 4)
    (pxor xmm3 xmm4)
    (pslldq xmm4 4)
    (pxor xmm3 xmm4)
    (pxor xmm3 xmm2)
    (ret)

    ;; aes-block: the 16 bytes at RSI encrypted to RDI; clobbers RAX, XMM0
    aes-block
    (movdqu xmm0 (mem rsi 0))
    (lea rax (mem rip rk))
    (pxor xmm0 (mem rax 0))
    ,@(loop for i from 1 to 13 collect `(aesenc xmm0 (mem rax ,(* 16 i))))
    (aesenclast xmm0 (mem rax 224))
    (movdqu (mem rdi 0) xmm0)
    (ret)

    ;; ---------------------------------------------------------------- GHASH
    ;; ghash-block: Y = (Y xor the 16 bytes at RSI) * H.  Y and H are kept as two big-endian
    ;; 64-bit halves (bit 0 of the block = bit 63 of the high half).  Keeps RSI, RBX, R12-R15.
    ghash-block
    (load rax (mem rsi 0))
    (bswap rax)
    (alu-mr xor (mem rip y-hi) rax)
    (load rax (mem rsi 8))
    (bswap rax)
    (alu-mr xor (mem rip y-lo) rax)
    (push r12)
    (alu-rr xor r8 r8)                    ; Z
    (alu-rr xor r9 r9)
    (load r10 (mem rip h-hi))             ; V
    (load r11 (mem rip h-lo))
    (mov-ri r12 #xE100000000000000)       ; R
    (load rdx (mem rip y-hi))
    (call gf-word)
    (load rdx (mem rip y-lo))
    (call gf-word)
    (store (mem rip y-hi) r8)
    (store (mem rip y-lo) r9)
    (pop r12)
    (ret)
    gf-word                               ; the 64 bits of RDX, most significant first
    (mov-ri ecx 64)
    gw-loop
    (alu-rr test rdx rdx)
    (jcc ns gw-skip)
    (alu-rr xor r8 r10)                   ; bit set: Z ^= V
    (alu-rr xor r9 r11)
    gw-skip
    (mov-rr rax r11)                      ; V = V >> 1, ^ R if a bit fell off
    (alu and eax 1)
    (unary neg rax)
    (alu-rr and rax r12)
    (mov-rr rdi r10)
    (shift shl rdi 63)
    (shift shr r11 1)
    (alu-rr or r11 rdi)
    (shift shr r10 1)
    (alu-rr xor r10 rax)
    (shift shl rdx 1)
    (unary dec ecx)
    (jcc nz gw-loop)
    (ret)

    ;; ghash-buf: GHASH the R14 bytes at RSI, the last block zero-padded
    ghash-buf
    (alu cmp r14 16)
    (jcc b gb-tail)
    (call ghash-block)
    (alu add rsi 16)
    (alu sub r14 16)
    (jmp ghash-buf)
    gb-tail
    (alu-rr test r14 r14)
    (jcc z gb-done)
    (lea rdi (mem rip blk))
    (store-imm 64 (mem rdi 0) 0)
    (store-imm 64 (mem rdi 8) 0)
    (mov-rr rcx r14)
    (rep-movsb)
    (lea rsi (mem rip blk))
    (call ghash-block)
    gb-done
    (ret)

    ;; ---------------------------------------------------------------- AES-256-GCM
    ;; gcm: g-len bytes from g-src to g-dst in counter mode (from counter 2), GHASH over the
    ;; 48 bytes of AAD at g-aad and the g-len bytes of ciphertext at g-ct (g-dst to encrypt,
    ;; g-src to decrypt); the tag to g-tag.  IV = g-seq (u64 LE) then 4 zero bytes; the round
    ;; keys must be in rk.  Keeps RBX and R12-R15.
    gcm
    (push r12)
    (push r13)
    (push r14)
    (push r15)
    (lea rdi (mem rip blk))               ; H = E(K, 0)
    (store-imm 64 (mem rdi 0) 0)
    (store-imm 64 (mem rdi 8) 0)
    (lea rsi (mem rip blk))
    (lea rdi (mem rip ks))
    (call aes-block)
    (load rax (mem rip ks))
    (bswap rax)
    (store (mem rip h-hi) rax)
    (lea rsi (mem rip ks))
    (load rax (mem rsi 8))
    (bswap rax)
    (store (mem rip h-lo) rax)
    (lea rdi (mem rip y-hi))              ; Y = 0
    (store-imm 64 (mem rdi 0) 0)
    (store-imm 64 (mem rdi 8) 0)
    (lea rdi (mem rip cb))                ; the counter block: IV, then the counter
    (load rax (mem rip g-seq))
    (store (mem rdi 0) rax)
    (store-imm 32 (mem rdi 8) 0)
    (load r12 (mem rip g-src))
    (load r13 (mem rip g-dst))
    (load r14 (mem rip g-len))
    (mov-ri r15d 2)
    ctr-loop
    (alu-rr test r14 r14)
    (jcc z ctr-done)
    (mov-rr eax r15d)
    (bswap eax)
    (lea rdi (mem rip cb))
    (store (mem rdi 12) eax)
    (lea rsi (mem rip cb))
    (lea rdi (mem rip ks))
    (call aes-block)
    (mov-ri ecx 16)
    (alu cmp r14 16)
    (jcc ae ctr-full)
    (mov-rr ecx r14d)
    ctr-full
    (lea rsi (mem rip ks))
    (alu-rr xor edx edx)
    ctr-byte
    (movzx eax (mem r12 0 rdx 1))
    (alu-rm xor al (mem rsi 0 rdx 1))
    (store (mem r13 0 rdx 1) al)
    (unary inc edx)
    (alu-rr cmp edx ecx)
    (jcc ne ctr-byte)
    (alu-rr add r12 rcx)
    (alu-rr add r13 rcx)
    (alu-rr sub r14 rcx)
    (unary inc r15d)
    (jmp ctr-loop)
    ctr-done
    (load rsi (mem rip g-aad))
    (mov-ri r14d 48)
    (call ghash-buf)
    (load rsi (mem rip g-ct))
    (load r14 (mem rip g-len))
    (call ghash-buf)
    (lea rdi (mem rip blk))               ; len(A) || len(C), in bits, big-endian
    (mov-ri eax ,(* 48 8))
    (bswap rax)
    (store (mem rdi 0) rax)
    (load rax (mem rip g-len))
    (shift shl rax 3)
    (bswap rax)
    (store (mem rdi 8) rax)
    (lea rsi (mem rip blk))
    (call ghash-block)
    (lea rdi (mem rip cb))                ; tag = E(K, J0) ^ Y
    (store-imm 32 (mem rdi 12) #x01000000)
    (lea rsi (mem rip cb))
    (lea rdi (mem rip g-tag))
    (call aes-block)
    (lea rdi (mem rip g-tag))
    (load rax (mem rip y-hi))
    (bswap rax)
    (alu-mr xor (mem rdi 0) rax)
    (load rax (mem rip y-lo))
    (bswap rax)
    (alu-mr xor (mem rdi 8) rax)
    (pop r15)
    (pop r14)
    (pop r13)
    (pop r12)
    (ret)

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
    kat-aad   (db ,@(loop for i from #x40 below #x70 collect i))
    kat-pt    (db ,*kat-pt*)
    kat-ct    (db ,@*kat-ct*)
    kat-tag   (db ,@*kat-tag*)
    kat-out   (space 48)
    ;; MSG_REPORT_REQ: user_data[64] (bound into the report as REPORT_DATA), vmpl 0, 28 zeros
    req-pt    (db ,*user-data*)
    (space ,(- 96 (length *user-data*)))
    (align 8)
    kat-seq   (dq #x0102030405060708)
    g-seq (dq 0) g-src (dq 0) g-dst (dq 0) g-ct (dq 0) g-len (dq 0) g-aad (dq 0)
    h-hi (dq 0) h-lo (dq 0)
    y-hi (dq 0) y-lo (dq 0)
    (align 16)
    rk        (space 240)                 ; AESENC's memory operand: 16-byte aligned
    cb        (space 16)
    ks        (space 16)
    blk       (space 16)
    g-tag     (space 16)
    resp-pt   (space 4096)
    resp-buf  (space 4096)))
