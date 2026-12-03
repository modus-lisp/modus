;;;; snp-stage0-payload.lisp -- the test blob for snp-stage0: flat 64-bit code run at #x1000000
;;;; with RDI = the hand-off struct (docs/snp-stage0.md).  It prints what it was handed and stops:
;;;; on plain QEMU through isa-debug-exit (port #xF4, so the test harness sees exit status 33),
;;;; under SNP with the GHCB MSR protocol's termination request after printing.
;;;;
;;;; Port output goes through the GHCB when the hand-off names one (SNP), else OUT -- the same
;;;; rule stage 0 follows, written again here because a payload is on its own once it runs.

(defpackage #:snp-stage0-payload (:use #:cl #:x86-forms) (:export #:program))
(in-package #:snp-stage0-payload)

(defun program ()
  `((equ msr-ghcb #xC0010130)
    (bits 64)
    entry
    (mov :rbx :rdi)                       ; the hand-off, kept in RBX throughout
    (cmp (:d :rbx 0) #x30677473)          ; "stg0"
    (jne stop)
    (lea :rsi (:m :rip msg-hello))
    (call puts)
    (lea :rsi (:m :rip msg-sev))
    (call puts)
    (mov :rax (:q :rbx 8))
    (call puthex64)
    (lea :rsi (:m :rip msg-cbit))
    (call puts)
    (mov :rax (:q :rbx 16))
    (call puthex64)
    (lea :rsi (:m :rip msg-size))
    (call puts)
    (mov :rax (:q :rbx 56))
    (call puthex64)
    (lea :rsi (:m :rip msg-hash))
    (call puts)
    (lea :rsi (:m :rbx 112))
    (mov :ecx 32)
    hash-loop
    (movzx :eax (:b :rsi 0))
    (push :rax)
    (shr :eax 4)
    (call putdigit)
    (pop :rax)
    (call putdigit)
    (inc :rsi)
    (dec :ecx)
    (jnz hash-loop)
    (lea :rsi (:m :rip msg-done))
    (call puts)
    stop
    (cmp (:q :rbx 24) 0)                  ; SNP: ask the host to end the guest
    (jne stop-snp)
    (mov :edx #xF4)                       ; plain: isa-debug-exit, status (#x10 << 1) | 1
    (mov :eax #x10)
    (out :dx :eax)
    (jmp park)
    stop-snp
    (mov :eax #xB100)                     ; TERMINATE, reason set #xB, code 0
    (xor :edx :edx)
    (mov :ecx msr-ghcb)
    (wrmsr)
    (vmgexit)
    park
    (cli)
    (hlt)
    (jmp park)

    ;; putc: AL to COM1; keeps every register but RAX
    putc
    (push :rcx)
    (push :rdx)
    (push :rdi)
    (movzx :eax :al)
    (mov :rdi (:q :rbx 24))               ; the GHCB, or 0
    (test :rdi :rdi)
    (jnz putc-ghcb)
    (mov :edx #x3F8)
    (out :dx :al)
    (jmp putc-done)
    putc-ghcb
    (mov (:q :rdi #x3F0) 0)               ; valid bitmap
    (mov (:q :rdi #x3F8) 0)
    (mov (:q :rdi #x1F8) :rax)            ; rax
    (mov (:q :rdi #x398) (logior (ash #x3F8 16) #x10))   ; port, 8 bits, OUT
    (mov (:q :rdi #x390) #x7B)            ; IOIO
    (mov (:q :rdi #x3A0) 0)
    (mov (:b :rdi #x3F7) #x80)
    (mov (:b :rdi #x3FE) #x1C)
    (mov (:w :rdi #xFFA) 2)
    (mov (:d :rdi #xFFC) 0)
    (mov :eax :edi)
    (xor :edx :edx)
    (mov :ecx msr-ghcb)
    (wrmsr)
    (vmgexit)
    putc-done
    (pop :rdi)
    (pop :rdx)
    (pop :rcx)
    (ret)

    puts
    (movzx :eax (:b :rsi 0))
    (test :eax :eax)
    (jz puts-done)
    (call putc)
    (inc :rsi)
    (jmp puts)
    puts-done
    (ret)

    puthex64
    (push :rcx)
    (push :rdx)
    (mov :rdx :rax)
    (mov :ecx 16)
    ph-loop
    (rol :rdx 4)
    (mov :eax :edx)
    (call putdigit)
    (dec :ecx)
    (jnz ph-loop)
    (pop :rdx)
    (pop :rcx)
    (ret)

    putdigit
    (push :rdx)
    (and :eax 15)
    (lea :rdx (:m :rip hexdigits))
    (movzx :eax (:b :rdx 0 :rax 1))
    (call putc)
    (pop :rdx)
    (ret)

    hexdigits (db "0123456789abcdef")
    msg-hello (db "payload: running at 0x1000000" 13 10 0)
    msg-sev   (db "payload: SEV_STATUS " 0)
    msg-cbit  (db ", C-bit mask " 0)
    msg-size  (db 13 10 "payload: blob size " 0)
    msg-hash  (db 13 10 "payload: hash " 0)
    msg-done  (db 13 10 "payload: done" 13 10 0)))
