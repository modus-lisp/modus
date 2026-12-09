// SIGPROF handler for prof.lisp on hosted AArch64 Linux modus (and an image
// hosted inside an Android app, where libsigchain calls it as a C function).
//
// Entered with x0 = signal, x1 = siginfo, x2 = ucontext (SA_SIGINFO), x30 =
// the return to the restorer (or to libsigchain).  Uses only x0-x15, which
// AAPCS64 lets a callee clobber: under libsigchain this is an ordinary call,
// and its caller expects x19-x28 back.  x18 is never touched (Android's shadow
// call stack).  Appends one record with one write(2), little-endian u64
// words:
//
//     [tid] [n] [pc] [lr] [ret 1] ... [ret n-2]
//
// pc and lr are the interrupted thread's; lr names the caller of a function
// stopped before its prologue stored the frame record (prof.py decides when to
// use it).  The returns come from walking the frame-record chain: every
// translated function stores [x29] = its caller's x29, [x29+8] = its return
// address (translate-aarch64.lisp, A64-FRAME-RECORDS-P).  Every read of the
// interrupted thread's memory is a process_vm_readv on our own pid, so a frame
// pointer that lies ends the walk with an error code, never a fault in a
// signal handler.
//
// ucontext offsets (kernel arm64): uc_mcontext at 176 = fault_address, then
// regs[31] at 184 (x29 at 416, x30 at 424), sp at 432, pc at 440.
//
// Rebuild: tools/prof/make-handler.sh aarch64 prints the hex and the two
// offsets prof.lisp needs (the fd placeholder 0x7EADBEEF, the restorer).
        .text
        .globl handler
handler:
        sub     sp, sp, #1088           // [0]tid [8]n [16..1040)addrs [1040]pair [1056]liov [1072]riov
        mov     x9, x2                  // ucontext
        mov     x8, #178                // gettid
        svc     #0
        str     x0, [sp]
        mov     x8, #172                // getpid
        svc     #0
        mov     x10, x0
        ldr     x11, [x9, #416]         // x29
        ldr     x12, [x9, #432]         // sp
        ldr     x0, [x9, #440]          // pc
        str     x0, [sp, #16]
        ldr     x0, [x9, #424]          // lr
        str     x0, [sp, #24]
        mov     x13, #2
walk:
        cmp     x13, #127
        b.hs    done
        tst     x11, #7
        b.ne    done
        cmp     x11, x12
        b.lo    done
        sub     x14, x11, x12
        mov     x15, #0x10000000        // within 256 MB of SP
        cmp     x14, x15
        b.hi    done
        add     x14, sp, #1040
        str     x14, [sp, #1056]        // local iov: the pair
        mov     x14, #16
        str     x14, [sp, #1064]
        str     x11, [sp, #1072]        // remote iov: the frame record
        str     x14, [sp, #1080]
        mov     x0, x10
        add     x1, sp, #1056
        mov     x2, #1
        add     x3, sp, #1072
        mov     x4, #1
        mov     x5, #0
        mov     x8, #270                // process_vm_readv
        svc     #0
        cmp     x0, #16
        b.ne    done
        ldr     x14, [sp, #1048]        // return address
        cmp     x14, #4096
        b.lo    done
        add     x15, sp, #16
        str     x14, [x15, x13, lsl #3]
        add     x13, x13, #1
        ldr     x14, [sp, #1040]        // caller's frame pointer
        cmp     x14, x11
        b.ls    done                    // must climb
        mov     x11, x14
        b       walk
done:
        str     x13, [sp, #8]
        ldr     w0, fd                  // the profile's fd, patched in at PROF-START
        mov     x1, sp
        lsl     x2, x13, #3
        add     x2, x2, #16
        mov     x8, #64                 // write
        svc     #0
        add     sp, sp, #1088
        ret
        .globl restorer
restorer:
        mov     x8, #139                // rt_sigreturn
        svc     #0
fd:
        .word   0x7EADBEEF
