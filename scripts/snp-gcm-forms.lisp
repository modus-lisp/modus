;;;; snp-gcm-forms.lisp -- AES-256-GCM over one SNP guest message, in place, in constant time, with every
;;;; secret in XMM registers.
;;;;
;;;; The one cipher that touches a VMPCK: the attested builder's requests to the PSP
;;;; (scripts/snp-stage0-builder.lisp) and the test payload's (scripts/snp-stage0-payload.lisp) both
;;;; assemble these forms (scripts/snp-asm.lisp).
;;;;
;;;; NOTHING SECRET IS STORED.  The key is read from where the PSP put it.  The round keys are made as each
;;;; block needs them, two at a time, and never kept; H, the keystream, the running hash and the tag that
;;;; is expected are only ever in XMM registers, and no general register holds any of them.  The only
;;;; stores are the message's own bytes (ciphertext when sealing, the text when opening), the tag when
;;;; sealing, return addresses, and the length block, which is public.  All sixteen registers are zeroed
;;;; before it returns.
;;;;
;;;; AND NO REGISTER HOLDS A SMALL PIECE OF ONE.  At every exit the CPU writes the registers, XMM ones too, to
;;;; memory the host can read encrypted, at fixed places: a host that single-steps can tell when a register has a
;;;; value it had before.  That says nothing of 128 random bits, and everything of a register that can have few
;;;; values.  So what is compared is compared whole (PXOR, PTEST), and the key schedule never has one 32-bit word of
;;;; a round key by itself: 64 bits are the least that any register here takes of the key, but for the hash's first
;;;; block (GCM-DOT).  test/snp/builder-machine-test.py steps through it with many keys and looks.
;;;;
;;;; CONSTANT TIME: AES on AES-NI, GHASH on PCLMULQDQ.  No address, branch or count depends on the key, on
;;;; H or on the text; what branches is the message's size and, when opening, the one bit "the tag is right".
;;;;
;;;; Every message here is a whole number of 16-byte blocks (the PSP's report request is 96 bytes, its answer
;;;; 1216, the authenticated header 48), so there is no code for part of one: another size is refused.
;;;;
;;;; GCM   RDI = 0 to seal, 1 to open; RSI = the message page (crypto/snp-guest.lisp's layout: tag at
;;;;       +0, sequence number u64 at +#x20, 48 bytes of AAD at +#x30 with the payload's size, u16, at
;;;;       +#x36, payload at +#x60); RDX = the 32-byte key.  Sealing encrypts the payload in place and
;;;;       writes the tag; opening checks the tag first and decrypts in place only if it is right.
;;;;       -> EAX 1, or 0: a size over 4000 or not a multiple of 16, a wrong tag.  The IV is the sequence
;;;;       number and four zero bytes.  Keeps RBX RBP RSP R12-R15.
;;;; GCM-KEY   RDX = the key -> the registers below.  The key scan calls it too.
;;;;
;;;;   XMM0      a block, on its way through     XMM10  H*x, as GCM-DOT takes it
;;;;   XMM1-5    scratch                         XMM11  Y, the running hash
;;;;   XMM6      H, its bytes reversed           XMM12  the byte-reversing mask
;;;;   XMM7      H, as AES gives it              XMM13  the field's polynomial
;;;;   XMM8, 9   the key's halves                XMM14  the counter block, its bytes reversed
;;;;                                             XMM15  1
;;;;
;;;; GHASH works on byte-reversed blocks, as RFC 8452 (appendix A) puts it: GCM-DOT(a, b) is a*b*x^-128
;;;; in the field of x^128 + x^127 + x^126 + x^121 + 1, and hashing with DOT and H*x gives GHASH's result,
;;;; reversed.  H*x itself is DOT(H, x^129), and x^129 is the constant GCM-X129.

(defpackage #:snp-gcm-forms (:use #:cl) (:export #:forms))
(in-package #:snp-gcm-forms)

(defun forms ()
  `(gcm
    (push rbx)
    (push r12)
    (push r13)
    (mov-rr r12 rsi)
    (mov-rr r13 rdi)
    (load ebx (mem r12 #x34))
    (shift shr ebx 16)                     ; the payload's size
    (alu cmp ebx 4000)
    (jcc a gcm-refuse)
    (test-ri ebx 15)
    (jcc nz gcm-refuse)
    (shift shr ebx 4)                      ; in blocks
    (call gcm-key)
    (movq xmm14 (mem r12 #x20))            ; the IV and a counter of 0
    (pshufb xmm14 xmm12)
    (paddd xmm14 xmm15)                    ; 1: the tag's
    (alu-rr test r13 r13)
    (jcc nz gcm-open)
    (call gcm-crypt)
    (call gcm-tag)
    (movdqu (mem r12 0) xmm0)
    (jmp gcm-good)
    gcm-open
    (call gcm-tag)
    (movdqu xmm1 (mem r12 0))
    (pxor xmm0 xmm1)
    (ptest xmm0 xmm0)
    (jcc nz gcm-refuse)
    (call gcm-crypt)
    gcm-good
    (mov-ri eax 1)
    (jmp gcm-out)
    gcm-refuse
    (alu-rr xor eax eax)
    gcm-out
    (call gcm-wipe)
    (pop r13)
    (pop r12)
    (pop rbx)
    (ret)

    gcm-wipe
    ,@(loop for i below 16 for x = (intern (format nil "XMM~D" i)) collect `(pxor ,x ,x))
    (ret)

    gcm-key
    (movdqu xmm8 (mem rdx 0))
    (movdqu xmm9 (mem rdx 16))
    (movdqu xmm12 (mem rip gcm-reverse))
    (movdqu xmm13 (mem rip gcm-poly))
    (movdqu xmm15 (mem rip gcm-one))
    (pxor xmm0 xmm0)
    (call gcm-aes)
    (movdqa xmm7 xmm0)
    (pshufb xmm0 xmm12)
    (movdqa xmm6 xmm0)
    (movdqu xmm10 (mem rip gcm-x129))
    (call gcm-dot)
    (movdqa xmm10 xmm0)
    (ret)

    ;; gcm-crypt: the EBX blocks at R12 + #x60, in place, with the counters after XMM14's.  Keeps XMM14
    gcm-crypt
    (movdqa xmm11 xmm14)
    (lea rsi (mem r12 #x60))
    (mov-rr ecx ebx)
    gcm-crypt-next
    (alu-rr test ecx ecx)
    (jcc z gcm-crypt-done)
    (paddd xmm11 xmm15)
    (movdqa xmm0 xmm11)
    (pshufb xmm0 xmm12)
    (call gcm-aes)
    (movdqu xmm1 (mem rsi 0))
    (pxor xmm0 xmm1)
    (movdqu (mem rsi 0) xmm0)
    (alu add rsi 16)
    (unary dec ecx)
    (jmp gcm-crypt-next)
    gcm-crypt-done
    (ret)

    ;; gcm-tag: the tag, in XMM0: the hash of the AAD, the EBX blocks after it and the length block, and
    ;; the first counter's block of keystream
    gcm-tag
    (pxor xmm11 xmm11)
    (lea rsi (mem r12 #x30))
    (lea rcx (mem rbx 3))
    gcm-tag-next
    (movdqu xmm0 (mem rsi 0))
    (pshufb xmm0 xmm12)
    (pxor xmm0 xmm11)
    (call gcm-dot)
    (movdqa xmm11 xmm0)
    (alu add rsi 16)
    (unary dec ecx)
    (jcc nz gcm-tag-next)
    (mov-ri eax ,(* 48 8))                 ; both lengths, in bits: already reversed
    (push rax)
    (mov-rr eax ebx)
    (shift shl eax 7)
    (push rax)
    (movdqu xmm0 (mem rsp 0))
    (pop rax)
    (pop rax)
    (pxor xmm0 xmm11)
    (call gcm-dot)
    (pshufb xmm0 xmm12)
    (movdqa xmm11 xmm0)
    (movdqa xmm0 xmm14)
    (pshufb xmm0 xmm12)
    (call gcm-aes)
    (pxor xmm0 xmm11)
    (ret)

    ;; gcm-aes: the block in XMM0, encrypted.  The round keys go by in XMM1 (even) and XMM3 (odd); uses XMM2, 4
    gcm-aes
    (movdqa xmm1 xmm8)
    (movdqa xmm3 xmm9)
    (pxor xmm0 xmm1)
    (aesenc xmm0 xmm3)
    ,@(loop for rcon in '(1 2 4 8 #x10 #x20)
            append `((aeskeygenassist xmm2 xmm3 ,rcon)
                     (call gcm-even)
                     (aesenc xmm0 xmm1)
                     (aeskeygenassist xmm2 xmm1 0)
                     (call gcm-odd)
                     (aesenc xmm0 xmm3)))
    (aeskeygenassist xmm2 xmm3 #x40)
    (call gcm-even)
    (aesenclast xmm0 xmm1)
    (ret)
    ;; the next round key from X, the one before the last, and T, the assist's last word (the even ones') or the one
    ;; before it (the odd ones'): each word is all of X's up to it, and T.  T goes into X's first word, and the shifts
    ;; carry it on.  It never stands alone: X ^ (T,a,b,c), then ^ (0,a,b,c), with a, b, c the assist's other words
    ,@(loop for (name x which) in '((gcm-even xmm1 nil) (gcm-odd xmm3 #xB4))
            append `(,name
                     ,@(when which `((pshufd xmm2 xmm2 ,which)))
                     (pshufd xmm4 xmm2 #x93)
                     (pslldq xmm2 4)
                     (pxor ,x xmm4)
                     (pxor ,x xmm2)
                     (movdqa xmm4 ,x)
                     (pslldq xmm4 4)
                     (pxor ,x xmm4)
                     (movdqa xmm4 ,x)
                     (pslldq xmm4 8)
                     (pxor ,x xmm4)
                     (ret)))

    ;; gcm-dot: XMM0 = DOT(XMM0, XMM10).  The product's four parts; the low one folded by 64 bits, with the middle
    ;; folded again, and the high one.  What a fold makes of its input's low half depends on 64 bits, and those of the
    ;; low product on fewer if the other factor's low bits are zeros: 51 or more for the hash's first block, which is
    ;; fixed (lib/bare-build-host.lisp refuses another header before it opens a message); the later ones are masked by
    ;; the hash so far
    gcm-dot
    (movdqa xmm1 xmm0) (pclmulqdq xmm1 xmm10 #x00)
    (movdqa xmm2 xmm0) (pclmulqdq xmm2 xmm10 #x01)
    (movdqa xmm3 xmm0) (pclmulqdq xmm3 xmm10 #x10)
    (pclmulqdq xmm0 xmm10 #x11)
    (pxor xmm3 xmm2)
    ,@(loop for x in '(xmm3 nil)
            append `((movdqa xmm2 xmm1) (pclmulqdq xmm2 xmm13 #x10)
                     (pshufd xmm1 xmm1 #x4E) (pxor xmm1 xmm2)
                     ,@(when x `((pxor xmm1 ,x)))))
    (pxor xmm0 xmm1)
    (ret)

    (align 16)
    gcm-reverse (dq #x08090A0B0C0D0E0F #x0001020304050607)
    gcm-poly    (dq 1 #xC200000000000000)
    gcm-x129    (dq 3 #x4600000000000000)
    gcm-one     (dq 1 0)))
