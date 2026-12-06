# i386 KERNEL kind 6 (translate-i386.lisp *I386-KERNEL-CPUID-REG*; as --32, objcopy -O binary):
# CPUID, 16 bits of the register VAL names -- 0 eax, 1 ebx, 2 ecx, 3 edx; 4-7 the same registers'
# high halves (a 31-bit fixnum cannot hold 32) -- or 0 on a CPU without CPUID (a 386, an early 486:
# the EFLAGS ID bit does not toggle).  The leaf is I, or #x80000000 + K for I = #x10000 + K.  No
# CMOV (a P6 instruction).  On entry ECX = I and EDX = VAL, untagged; the result comes back in ECX,
# tagged (written into PUSHAD's saved ECX), every other register as it was.
	pushal
	mov %ecx,%ebx
	mov %edx,%edi
	test $0x10000,%ebx
	jz 0f
	and $0xFFFF,%ebx
	or $0x80000000,%ebx
0:	pushfl
	pop %eax
	mov %eax,%ecx
	xor $0x200000,%eax
	push %eax
	popfl
	pushfl
	pop %eax
	push %ecx
	popfl
	xor %ecx,%eax
	test $0x200000,%eax
	jz 8f
	mov %ebx,%eax
	xor %ecx,%ecx
	cpuid
	mov %edi,%esi
	and $3,%esi
	cmp $1,%esi
	jne 1f
	mov %ebx,%eax
1:	cmp $2,%esi
	jne 2f
	mov %ecx,%eax
2:	cmp $3,%esi
	jne 3f
	mov %edx,%eax
3:	test $4,%edi
	jz 4f
	shr $16,%eax
4:	and $0xFFFF,%eax
	jmp 9f
8:	xor %eax,%eax
9:	mov %eax,24(%esp)
	popal
	shl $1,%ecx
