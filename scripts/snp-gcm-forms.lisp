;;;; snp-gcm-forms.lisp -- AES-256-GCM over one SNP guest message, in place, in constant time.
;;;;
;;;; The one cipher that touches a VMPCK: the attested builder's requests to the PSP
;;;; (scripts/snp-stage0-builder.lisp) and the stage-0 test payload's
;;;; (scripts/snp-stage0-payload.lisp) both assemble these forms (scripts/snp-stage0-forms.lisp).
;;;;
;;;; CONSTANT TIME: AES on AES-NI, the key schedule with AESKEYGENASSIST; GHASH on PCLMULQDQ with the
;;;; reduction in shifts and XORs.  No table is indexed, and no branch taken, by a value that depends
;;;; on the key, on H, or on the text; what branches is the message's length and, when opening, the
;;;; one bit "the tag is right".  (Not addressed: what a host sees of the ciphertext of guest memory,
;;;; docs/attested-release.md.)  Everything secret is in the work area and the registers, and both
;;;; are zeroed before it returns.
;;;;
;;;; GCM   RDI = 0 to seal, 1 to open; RSI = the message page (crypto/snp-guest.lisp's layout: tag at
;;;;       +0, sequence number u64 at +#x20, 48 bytes of AAD at +#x30 with the payload's size, u16, at
;;;;       +#x36, payload at +#x60); RDX = the 32-byte key.  Sealing encrypts the payload in place and
;;;;       writes the tag; opening checks the tag first and decrypts in place only if it is right.
;;;;       -> EAX 1, or 0: a size over 4000, a wrong tag.  The IV is the sequence number and four
;;;;       zero bytes.
;;;; GCM-H RSI = where to, RDX = the key: H, 16 bytes, for the key scan.
;;;; Both keep RBX RBP RSP R12-R15.  GCM-WORK, an EQU of the program's, is 512 private bytes.

(defpackage #:snp-gcm-forms (:use #:cl) (:export #:forms))
(in-package #:snp-gcm-forms)

(defun forms ()
  (append
   '((equ gw-rk gcm-work)                 ; the 15 round keys
     (equ gw-h (+ gcm-work 256))          ; H and Y: the block's second and first 8 bytes as
     (equ gw-y (+ gcm-work 272))          ;   big-endian numbers, low one first
     (equ gw-ks (+ gcm-work 288))
     (equ gw-cb (+ gcm-work 304))
     (equ gw-blk (+ gcm-work 320))
     (equ gw-prod (+ gcm-work 336))       ; 48 bytes: the carry-less product's pieces
     gcm
     (push rbx)
     (push r12)
     (push r13)
     (push r14)
     (push r15)
     (mov-rr r15 rdi)
     (mov-rr r12 rsi)
     (load ebx (mem r12 #x34))
     (shift shr ebx 16)                   ; the payload's size
     (alu-rr xor r13d r13d)               ; the answer
     (alu cmp ebx 4000)
     (jcc a gcm-out)
     (call gcm-key)
     (load rax (mem r12 #x20))            ; the counter block: the IV, then the counter
     (store (mem nil gw-cb) rax)
     (store-imm 64 (mem nil (+ gw-cb 8)) 0)
     (alu-rr test r15 r15)
     (jcc nz gcm-open)
     (call gcm-ctr)
     (call gcm-tag)
     (load rax (mem nil gw-ks))
     (store (mem r12 0) rax)
     (load rax (mem nil (+ gw-ks 8)))
     (store (mem r12 8) rax)
     (jmp gcm-good)
     gcm-open
     (call gcm-tag)
     (load rax (mem nil gw-ks))
     (alu-rm xor rax (mem r12 0))
     (load rcx (mem nil (+ gw-ks 8)))
     (alu-rm xor rcx (mem r12 8))
     (alu-rr or rax rcx)
     (jcc nz gcm-out)
     (call gcm-ctr)
     gcm-good
     (mov-ri r13d 1)
     gcm-out
     (call gcm-wipe)
     (mov-rr eax r13d)
     (pop r15)
     (pop r14)
     (pop r13)
     (pop r12)
     (pop rbx)
     (ret)
     gcm-h
     (push r12)
     (mov-rr r12 rsi)
     (call gcm-key)
     (movdqu xmm0 (mem nil gw-ks))
     (movdqu (mem r12 0) xmm0)
     (call gcm-wipe)
     (pop r12)
     (ret)
     gcm-wipe
     (mov-ri edi gcm-work)
     (alu-rr xor eax eax)
     (mov-ri ecx 64)
     (rep-stosq)
     (pxor xmm0 xmm0) (pxor xmm1 xmm1) (pxor xmm2 xmm2) (pxor xmm3 xmm3) (pxor xmm4 xmm4) (pxor xmm5 xmm5)
     (alu-rr xor edx edx) (alu-rr xor esi esi)
     (alu-rr xor r8d r8d) (alu-rr xor r9d r9d) (alu-rr xor r10d r10d) (alu-rr xor r11d r11d)
     (ret)

     ;; gcm-key: RDX = the key -> the round keys, H = E(K, 0) in GW-KS and GW-H, Y = 0
     gcm-key
     (movdqu xmm1 (mem rdx 0))
     (movdqu xmm3 (mem rdx 16))
     (mov-ri edi gw-rk)
     (movdqu (mem rdi 0) xmm1)
     (movdqu (mem rdi 16) xmm3))
   (loop for i from 1 to 7
         for rcon in '(1 2 4 8 #x10 #x20 #x40)
         append `((aeskeygenassist xmm2 xmm3 ,rcon)
                  (pshufd xmm2 xmm2 #xFF)
                  (call gcm-exp-a)
                  (movdqu (mem rdi ,(* 32 i)) xmm1)
                  ,@(when (< i 7)
                      `((aeskeygenassist xmm2 xmm1 0)
                        (pshufd xmm2 xmm2 #xAA)
                        (call gcm-exp-b)
                        (movdqu (mem rdi ,(+ 16 (* 32 i))) xmm3)))))
   '((store-imm 64 (mem nil gw-blk) 0)
     (store-imm 64 (mem nil (+ gw-blk 8)) 0)
     (mov-ri esi gw-blk)
     (call gcm-aes)
     (load rax (mem nil gw-ks))
     (bswap rax)
     (store (mem nil (+ gw-h 8)) rax)
     (load rax (mem nil (+ gw-ks 8)))
     (bswap rax)
     (store (mem nil gw-h) rax)
     (store-imm 64 (mem nil gw-y) 0)
     (store-imm 64 (mem nil (+ gw-y 8)) 0)
     (ret))
   (loop for (name x) in '((gcm-exp-a xmm1) (gcm-exp-b xmm3))   ; X ^= X<<32 ^ X<<64 ^ X<<96 ^ XMM2
         append `(,name
                  (movdqa xmm4 ,x)
                  (pslldq xmm4 4) (pxor ,x xmm4)
                  (pslldq xmm4 4) (pxor ,x xmm4)
                  (pslldq xmm4 4) (pxor ,x xmm4)
                  (pxor ,x xmm2)
                  (ret)))
   `(;; gcm-aes: the block at RSI encrypted to GW-KS.  Clobbers RAX, XMM0, XMM2.
     gcm-aes
     (movdqu xmm0 (mem rsi 0))
     (mov-ri eax gw-rk)
     (movdqu xmm2 (mem rax 0))
     (pxor xmm0 xmm2)
     ,@(loop for i from 1 to 13 append `((movdqu xmm2 (mem rax ,(* 16 i))) (aesenc xmm0 xmm2)))
     (movdqu xmm2 (mem rax 224))
     (aesenclast xmm0 xmm2)
     (movdqu (mem nil gw-ks) xmm0)
     (ret)

     ;; gcm-ctr: the EBX bytes at R12 + #x60, in place, from counter 2
     gcm-ctr
     (lea r8 (mem r12 #x60))
     (mov-rr r9d ebx)
     (mov-ri r10d 2)
     gcm-ctr-loop
     (alu-rr test r9d r9d)
     (jcc z gcm-ctr-done)
     (mov-rr eax r10d)
     (bswap eax)
     (store (mem nil (+ gw-cb 12)) eax)
     (mov-ri esi gw-cb)
     (call gcm-aes)
     (mov-ri ecx 16)
     (alu cmp r9d 16)
     (jcc ae gcm-ctr-full)
     (mov-rr ecx r9d)
     gcm-ctr-full
     (mov-ri esi gw-ks)
     (alu-rr xor edx edx)
     gcm-ctr-byte
     (movzx eax (mem rsi 0 rdx 1))
     (alu-mr xor (mem r8 0 rdx 1) al)
     (unary inc edx)
     (alu-rr cmp edx ecx)
     (jcc ne gcm-ctr-byte)
     (alu-rr add r8 rcx)
     (alu-rr sub r9d ecx)
     (unary inc r10d)
     (jmp gcm-ctr-loop)
     gcm-ctr-done
     (ret)

     ;; gcm-tag: the tag over the AAD and the EBX bytes of ciphertext, in GW-KS
     gcm-tag
     (lea rsi (mem r12 #x30))
     (mov-ri r14d 48)
     (call gcm-ghash)
     (lea rsi (mem r12 #x60))
     (mov-rr r14d ebx)
     (call gcm-ghash)
     (mov-ri eax ,(* 48 8))               ; len(A), len(C), in bits, big-endian
     (bswap rax)
     (store (mem nil gw-blk) rax)
     (mov-rr eax ebx)
     (shift shl rax 3)
     (bswap rax)
     (store (mem nil (+ gw-blk 8)) rax)
     (mov-ri esi gw-blk)
     (call gcm-mult)
     (store-imm 32 (mem nil (+ gw-cb 12)) #x01000000)   ; E(K, J0) ^ Y
     (mov-ri esi gw-cb)
     (call gcm-aes)
     (load rax (mem nil (+ gw-y 8)))
     (bswap rax)
     (alu-mr xor (mem nil gw-ks) rax)
     (load rax (mem nil gw-y))
     (bswap rax)
     (alu-mr xor (mem nil (+ gw-ks 8)) rax)
     (ret)
     ;; gcm-ghash: the R14 bytes at RSI, the last block zero-padded
     gcm-ghash
     (alu cmp r14 16)
     (jcc b gcm-ghash-tail)
     (call gcm-mult)
     (alu add rsi 16)
     (alu sub r14 16)
     (jmp gcm-ghash)
     gcm-ghash-tail
     (alu-rr test r14 r14)
     (jcc z gcm-ghash-done)
     (store-imm 64 (mem nil gw-blk) 0)
     (store-imm 64 (mem nil (+ gw-blk 8)) 0)
     (mov-ri edi gw-blk)
     (mov-rr rcx r14)
     (rep-movsb)
     (mov-ri esi gw-blk)
     (call gcm-mult)
     gcm-ghash-done
     (ret)

     ;; gcm-mult: Y = (Y ^ the block at RSI) * H.  The four 64 x 64 products, then V3..V0 = R11..R8
     ;; shifted left by one (the operands are bit-reflected) and reduced modulo x^128 + x^7 + x^2 +
     ;; x + 1, a word at a time.  Keeps RSI.
     gcm-mult
     (load rax (mem rsi 0))
     (bswap rax)
     (alu-mr xor (mem nil (+ gw-y 8)) rax)
     (load rax (mem rsi 8))
     (bswap rax)
     (alu-mr xor (mem nil gw-y) rax)
     (movdqu xmm0 (mem nil gw-y))
     (movdqu xmm1 (mem nil gw-h))
     (movdqa xmm2 xmm0) (pclmulqdq xmm2 xmm1 #x00)
     (movdqa xmm3 xmm0) (pclmulqdq xmm3 xmm1 #x11)
     (movdqa xmm4 xmm0) (pclmulqdq xmm4 xmm1 #x01)
     (movdqa xmm5 xmm0) (pclmulqdq xmm5 xmm1 #x10)
     (pxor xmm4 xmm5)
     (movdqu (mem nil gw-prod) xmm2)
     (movdqu (mem nil (+ gw-prod 16)) xmm3)
     (movdqu (mem nil (+ gw-prod 32)) xmm4)
     (load r8 (mem nil gw-prod))
     (load r9 (mem nil (+ gw-prod 8)))
     (load r10 (mem nil (+ gw-prod 16)))
     (load r11 (mem nil (+ gw-prod 24)))
     (alu-rm xor r9 (mem nil (+ gw-prod 32)))
     (alu-rm xor r10 (mem nil (+ gw-prod 40)))
     ,@(loop for (hi lo) in '((r11 r10) (r10 r9) (r9 r8))
             append `((shift shl ,hi 1) (mov-rr rax ,lo) (shift shr rax 63) (alu-rr or ,hi rax)))
     (shift shl r8 1)
     ,@(loop for (v up down) in '((r8 r10 r9) (r9 r11 r10))
             append `((alu-rr xor ,up ,v)
                      ,@(loop for n in '(1 2 7)
                              append `((mov-rr rax ,v) (shift shr rax ,n) (alu-rr xor ,up rax)))
                      ,@(loop for n in '(63 62 57)
                              append `((mov-rr rax ,v) (shift shl rax ,n) (alu-rr xor ,down rax)))))
     (store (mem nil gw-y) r10)
     (store (mem nil (+ gw-y 8)) r11)
     (ret))))
