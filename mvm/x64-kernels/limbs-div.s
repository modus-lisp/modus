# KERNEL kind 10: OUT[K..K+N) := V[OFF..OFF+N) / D, from the top limb down.
# In: rsi = V, rax = OFF | K<<20 | N<<40 (tagged), rdx = the limb D (tagged), rcx = OUT.
# A limb L (62 bits) is the word 2L; 2L * 2D is 4LD, whose high word is the product's high
# limb and whose low word is 4 times the low one: sums of such words carry at 2^64 as limbs do
# at 2^62.  Out: rax = the remainder.  (mvm/native-bignum-x64.lisp)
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
	lea -8(%rsi,%rcx,8),%rsi
	lea -8(%rdi,%rcx,8),%rdi
	shr $1,%r9
1:	mov (%rsi),%rax
	shr $1,%rax
	mov %r10,%rdx
	shr $2,%rdx
	shl $62,%r10
	or %r10,%rax
	div %r9
	add %rax,%rax
	mov %rax,(%rdi)
	mov %rdx,%r10
	sub $8,%rsi
	sub $8,%rdi
	dec %rcx
	jnz 1b
2:	mov %r10,%rax
