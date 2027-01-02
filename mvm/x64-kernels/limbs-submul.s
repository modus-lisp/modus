# KERNEL kind 9: OUT[K..K+N) -= V[OFF..OFF+N) * D; the carry is what is still to subtract.
# In: rsi = V, rax = OFF | K<<20 | N<<40 (tagged), rdx = the limb D (tagged), rcx = OUT.
# A limb L (62 bits) is the word 2L; 2L * 2D is 4LD, whose high word is the product's high
# limb and whose low word is 4 times the low one: sums of such words carry at 2^64 as limbs do
# at 2^62.  Out: rax = the carry limb.  (mvm/native-bignum-x64.lisp)
	sar $1,%rax
	mov %eax,%r8d
	and $0xFFFFF,%r8d
	lea 7(%rsi,%r8,8),%rsi
	mov %rax,%r8
	shr $20,%r8
	and $0xFFFFF,%r8d
	lea 7(%rcx,%r8,8),%rdi
	shr $40,%rax
	mov %rax,%rcx
	mov %rdx,%r9
	xor %r10d,%r10d
	test %rcx,%rcx
	jz 2f
1:	mov (%rsi),%rax
	mul %r9
	add %r10,%rax
	adc $0,%rdx
	mov (%rdi),%r8
	add %r8,%r8
	sub %rax,%r8
	adc $0,%rdx
	shr $1,%r8
	mov %r8,(%rdi)
	add $8,%rsi
	add $8,%rdi
	lea 0(,%rdx,4),%r10
	dec %rcx
	jnz 1b
2:	mov %r10,%rax
	shr $2,%rax
