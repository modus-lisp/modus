// Doubles through an AArch64 CPU: stdin is pairs (a, b) of 8-byte words, stdout for each pair the 11 words
// a+b a-b a*b a/b, NZCV of a?b, a to an integer, |a|, the integer a as a double, the root of a,
// a to a single, a's low half, a single, to a double.
// aarch64-linux-gnu-as fprun.s -o fprun.o; aarch64-linux-gnu-ld fprun.o -o fprun
        .globl _start
_start: mov x19, #0                     // bytes of the block read so far
1:      mov x0, #0
        ldr x1, =ibuf
        add x1, x1, x19
        mov x2, #65536
        sub x2, x2, x19
        cbz x2, 2f
        mov x8, #63
        svc #0
        cmp x0, #0
        ble 2f
        add x19, x19, x0
        b 1b
2:      cbz x19, 9f
        ldr x20, =ibuf
        ldr x21, =obuf
        add x22, x20, x19
3:      cmp x20, x22
        bhs 4f
        ldp x3, x4, [x20], #16
        fmov d0, x3
        fmov d1, x4
        fadd d2, d0, d1
        str d2, [x21], #8
        fsub d2, d0, d1
        str d2, [x21], #8
        fmul d2, d0, d1
        str d2, [x21], #8
        fdiv d2, d0, d1
        str d2, [x21], #8
        fcmp d0, d1
        mrs x5, nzcv
        lsr x5, x5, #28
        fcvtzs x6, d0
        stp x5, x6, [x21], #16
        fabs d2, d0
        scvtf d3, x3
        stp d2, d3, [x21], #16
        fsqrt d2, d0
        str d2, [x21], #8
        fcvt s2, d0
        fcvt d3, s0
        stp d2, d3, [x21], #16
        b 3b
4:      ldr x1, =obuf
        sub x23, x21, x1
5:      mov x0, #1
        mov x2, x23
        mov x8, #64
        svc #0
        cmp x0, #0
        ble 8f
        add x1, x1, x0
        subs x23, x23, x0
        bne 5b
        b _start
8:      mov x0, #1
        mov x8, #93
        svc #0
9:      mov x0, #0
        mov x8, #93
        svc #0
        .bss
        .balign 16
ibuf:   .skip 65536
obuf:   .skip 360448
