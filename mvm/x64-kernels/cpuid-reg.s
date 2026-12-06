# KERNEL kind 6: CPUID and the register VAL names -- 0 eax, 1 ebx, 2 ecx, 3 edx -- zero-extended in
# rax (MACHINE-VERSION's brand string: leaves #x80000002-4).  The leaf is I, or #x80000000 + K for
# I = #x10000 + K (i386's 31-bit fixnums cannot carry #x80000002; i386-kernels/cpuid-reg.s reads I
# the same way).  I and VAL arrive tagged; r8 and r9 are the KERNEL arm's saved registers, rbx is
# saved here.
	push %rbx
	sar $1,%rax
	sar $1,%rdx
	test $0x10000,%eax
	jz 1f
	and $0xFFFF,%eax
	or $0x80000000,%eax
1:
	mov %rdx,%r8
	xor %ecx,%ecx
	cpuid
	mov %eax,%r9d
	cmp $1,%r8
	cmove %ebx,%r9d
	cmp $2,%r8
	cmove %ecx,%r9d
	cmp $3,%r8
	cmove %edx,%r9d
	mov %r9d,%eax
	pop %rbx
