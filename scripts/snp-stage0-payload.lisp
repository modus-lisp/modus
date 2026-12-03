;;;; snp-stage0-payload.lisp -- the test blob for snp-stage0: flat 64-bit code run at #x1000000
;;;; with RDI = the hand-off struct (docs/snp-stage0.md).  It prints what it was handed and stops:
;;;; on plain QEMU through isa-debug-exit (port #xF4, so the test harness sees exit status 33),
;;;; under SNP with the GHCB MSR protocol's termination request after printing.
;;;;
;;;; Port output goes through the GHCB when the hand-off names one (SNP), else OUT -- the same
;;;; rule stage 0 follows, written again here because a payload is on its own once it runs.
;;;; Forms as scripts/snp-stage0-forms.lisp reads them (MODUS.ASM's encoders).

(defpackage #:snp-stage0-payload (:use #:cl) (:export #:program))
(in-package #:snp-stage0-payload)

(defun program ()
  `((equ msr-ghcb #xC0010130)
    (code64)
    entry
    (mov-rr rbx rdi)                      ; the hand-off, kept in RBX throughout
    (alu-mi cmp 32 (mem rbx 0) #x30677473)   ; "stg0"
    (jcc ne stop)
    (lea rsi (mem rip msg-hello))
    (call puts)
    (lea rsi (mem rip msg-sev))
    (call puts)
    (load rax (mem rbx 8))
    (call puthex64)
    (lea rsi (mem rip msg-cbit))
    (call puts)
    (load rax (mem rbx 16))
    (call puthex64)
    (lea rsi (mem rip msg-size))
    (call puts)
    (load rax (mem rbx 56))
    (call puthex64)
    (lea rsi (mem rip msg-hash))
    (call puts)
    (lea rsi (mem rbx 112))
    (mov-ri ecx 32)
    hash-loop
    (movzx eax (mem rsi 0))
    (push rax)
    (shift shr eax 4)
    (call putdigit)
    (pop rax)
    (call putdigit)
    (unary inc rsi)
    (unary dec ecx)
    (jcc nz hash-loop)
    (lea rsi (mem rip msg-done))
    (call puts)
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
    msg-done  (db 13 10 "payload: done" 13 10 0)))
