# SIGPROF handler for x64-prof.lisp (hosted x86-64 Linux modus).
#
# Entered by the kernel with rdi = signal, rsi = siginfo, rdx = ucontext
# (SA_SIGINFO).  The kernel restores every register from the ucontext on
# rt_sigreturn, so all of them are free here.  Appends one record with one
# write(2), little-endian u64 words:
#
#     [tid] [n] [rip] [ret 1] ... [ret n-1]
#
# rip is the interrupted PC; the returns come from walking the RBP chain (every
# compiled function opens push rbp / mov rbp,rsp).  Every read of the
# interrupted thread's memory is a process_vm_readv on our own pid, so a frame
# pointer that lies ends the walk with an error code, never a fault in a
# signal handler.
#
# Rebuild: tools/x64-prof/make-handler.sh prints the hex and the two offsets
# x64-prof.lisp needs (the fd placeholder 0x7EADBEEF, the restorer).
        .intel_syntax noprefix
        .text
        .globl handler
handler:
        sub     rsp, 1120               # [0]tid [8]n [16..1040)addrs [1040]pair [1072]liov [1088]riov
        mov     r12, rdx                # ucontext
        mov     eax, 186                # gettid
        syscall
        mov     [rsp], rax
        mov     eax, 39                 # getpid
        syscall
        mov     r15, rax
        mov     r13, [r12+0x78]         # RBP
        mov     r14, [r12+0xA0]         # RSP
        mov     rax, [r12+0xA8]         # RIP
        mov     [rsp+16], rax
        mov     ebx, 1
walk:
        cmp     ebx, 127
        jae     done
        test    r13, 7
        jnz     done
        cmp     r13, r14
        jb      done
        mov     rax, r13
        sub     rax, r14
        cmp     rax, 0x10000000         # within 256 MB of RSP
        ja      done
        lea     rax, [rsp+1040]
        mov     [rsp+1072], rax
        mov     qword ptr [rsp+1080], 16
        mov     [rsp+1088], r13
        mov     qword ptr [rsp+1096], 16
        mov     rdi, r15
        lea     rsi, [rsp+1072]
        mov     edx, 1
        lea     r10, [rsp+1088]
        mov     r8d, 1
        xor     r9d, r9d
        mov     eax, 310                # process_vm_readv
        syscall
        cmp     rax, 16
        jne     done
        mov     rax, [rsp+1048]         # return address
        cmp     rax, 4096
        jb      done
        mov     [rsp+16+rbx*8], rax
        inc     ebx
        mov     rax, [rsp+1040]         # caller's frame pointer
        cmp     rax, r13
        jbe     done                    # must climb
        mov     r13, rax
        jmp     walk
done:
        mov     [rsp+8], rbx
        mov     edi, 0x7EADBEEF         # the profile's fd, patched in at PROF-START
        mov     rsi, rsp
        lea     rdx, [16+rbx*8]
        mov     eax, 1                  # write
        syscall
        add     rsp, 1120
        ret
        .globl restorer
restorer:
        mov     eax, 15                 # rt_sigreturn
        syscall
