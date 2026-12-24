;;;; asm-host.lisp -- a battery for the encoders added for host-built boot code:
;;;; mvm/x64-asm-host.lisp (MODUS.ASM) and the host-only tail of mvm/translate-i386.lisp.
;;;; Every form is assembled by those encoders and by GNU as and llvm-mc from the AT&T text
;;;; scripts/snp-stage0-forms.lisp prints; `scripts/snp-stage0.sh --battery OUT' fails unless
;;;; all three agree.  The edge cases are the ones ModR/M gets wrong: RSP/R12 bases (SIB),
;;;; RBP/R13 bases with no displacement (disp8 0), extended registers (REX.R/X/B), byte
;;;; registers that need a REX (SIL), absolute and RIP-relative operands, 8/16/32/64 sizes.

(defpackage #:asm-host-test (:use #:cl) (:export #:program))
(in-package #:asm-host-test)

(defun program ()
  `((code64)
    start
    ,@(loop for base in '(rax rsp rbp r12 r13 r15)
            append `((load ecx (mem ,base 0)) (load rcx (mem ,base 8)) (load r9 (mem ,base #x1234))
                     (store (mem ,base -8) r10d) (store (mem ,base 0) sil) (store (mem ,base 0) al)))
    (load eax (mem rsi 0 rbx 4)) (load r8d (mem r13 -4 r14 8)) (load eax (mem nil #x807000))
    (load rax (mem nil #x807000 rcx 8)) (store (mem nil #x807008) r11)
    (lea rsi (mem rip start)) (lea r10 (mem rbx 12 rcx 2)) (lidt (mem rip start))
    (store-imm 8 (mem rdi 7) #x80) (store-imm 16 (mem r12 #xFFA) 2) (store-imm 32 (mem nil #x807000) 7)
    ,@(loop for o in '(add or and sub xor cmp)
            append `((alu ,o eax 1) (alu ,o eax #x1234) (alu ,o r12d #x12345) (alu ,o rbx -5)
                     (alu ,o rax #x7FFFFFFF) (alu ,o r9 100) (alu ,o al #x40) (alu ,o bl #x40)
                     (alu-rm ,o eax (mem rdi 4 rbp 4)) (alu-rm ,o r15 (mem rsp 16))
                     (alu-mr ,o (mem r13 0) r8d) (alu-mr ,o (mem nil #x807000) rdx)
                     (alu-mi ,o 32 (mem rax 4) 3) (alu-mi ,o 64 (mem nil #x807000) #x1000)
                     (alu-mi ,o 8 (mem r12 1) #x7F) (alu-mi ,o 16 (mem rbx 2) #x1234)))
    (test-ri eax 7) (test-ri ecx #x10) (test-ri r10 -4096) (test-ri edx #xFFFFF)
    (unary-m inc 64 (mem nil #x807000)) (unary-m dec 32 (mem rbx 4)) (unary-m not 8 (mem r12 0))
    (test-mi 32 (mem nil #x807000) 4) (test-mi 8 (mem rsi 1) 1) (test-mi 64 (mem r9 0) #x100)
    ,@(loop for o in '(rol ror shl shr sar)
            append `((shift ,o eax 1) (shift ,o rdx 4) (shift ,o r11d 31) (shift ,o rbx cl) (shift ,o r8 cl)))
    ,@(loop for o in '(inc dec not neg) append `((unary ,o eax) (unary ,o r9) (unary ,o rsi)))
    (movzx eax al) (movzx eax sil) (movzx r10d (mem rsi 0)) (movzx eax (mem rdx 0 rax 1))
    (mov-rr bl al) (mov-rr r9b cl) (bswap eax) (bswap r12d) (bswap rax) (bswap r15)
    (sreg ds eax) (sreg ss eax) (sreg es ebx)
    (out 8) (out 16) (out 32) (rdmsr) (wrmsr) (cli) (hlt) (iretq) (rep-movsb) (rep-stosb)
    (rep-stosd) (repe-cmpsb) (vmgexit) (pvalidate) (cpuid)
    (in 8) (in 16) (in 32) (lgdt (mem nil #x620)) (lgdt (mem rip start)) (ltr-ax) (lretq) (cld) (std)
    (rep-movsq) (rep-stosq)
    (mov-rc rax cr4) (mov-rc r9 cr0) (mov-cr cr4 rax) (mov-cr cr3 r12) (mov-rc rsi cr2)
    ;; SSE / AES-NI: low and high XMM registers on both sides, memory operands with
    ;; extended bases and indexes, RSP/R13 bases
    ,@(loop for (d s) in '((xmm0 xmm1) (xmm8 xmm2) (xmm3 xmm15) (xmm12 xmm9))
            append `((movdqa ,d ,s) (pxor ,d ,s) (aesenc ,d ,s) (aesenclast ,d ,s)
                     (pshufd ,d ,s #xFF) (aeskeygenassist ,d ,s #x40) (pclmulqdq ,d ,s #x11)
                     (pslldq ,d 4)))
    ,@(loop for m in '((mem rsi 0) (mem r8 16) (mem rsp 32) (mem r13 0) (mem rax 224 r11 8)
                      (mem nil #x807000))
            append `((movdqu xmm0 ,m) (movdqu xmm10 ,m) (movdqu ,m xmm7) (movdqu ,m xmm14)
                     (pxor xmm2 ,m) (aesenc xmm11 ,m) (aesenclast xmm1 ,m) (pshufd xmm9 ,m #x1B)
                     (aeskeygenassist xmm4 ,m 1)))
    (movdqu xmm5 (mem rip start)) (pxor xmm13 (mem rip start2))
    start2 (dq 0)

    (code32)
    s32
    (sreg ds eax) (sreg ss ecx) (lidt (mem nil #x8000)) (rdmsr) (wrmsr) (rdrand esi) (rdrand edi) (rdrand eax) (rep-stosd) (iret)
    (mov-rc eax cr0) (mov-rc ebx cr4) (mov-cr cr3 eax) (mov-cr cr0 edx)
    (alu-mi cmp 32 (mem esp 4) #x12345678) (alu-mi add 32 (mem esp 4) 2) (alu-mi cmp 32 (mem esi 0) -3)
    (alu-mi or 32 (mem ebp 0) #x100)
    ,@(loop for r in '(eax ecx edx ebx esp ebp esi edi) collect `(unary dec ,r))
    (ljmp #x18 #x12345678)
    (jmp s32)))
