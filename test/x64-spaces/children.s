# children.s -- programs for ring 3, one per section; space.py assembles each
	.intel_syntax noprefix
.macro child name
	.section .\name, "ax"
.endm
	child hello          # two syscalls; the second carries the first's answer and proves
	mov edi, 7           # that the other registers came back
	mov rbx, 0x1122334455667788
	mov eax, 42
	syscall
	lea rsi, [rax+rbx]
	mov eax, 43
	syscall
	child wild           # the kernel's own memory
	mov rax, 0x10000180
	mov [rax], rax
	child high           # the entry area: mapped, but not for ring 3
	mov rax, 0xFFFFFF8000002000
	mov rax, [rax]
	child priv
	cli
	child spin
1:	inc rcx
	jmp 1b
	child loop           # as many syscalls as wanted
1:	syscall
	jmp 1b
	child xmm            # xmm3 lives across a syscall
	mov rax, 0x0123456789abcdef
	movq xmm3, rax
	syscall
	movq rdi, xmm3
	syscall
	child stack          # writes its stack, then its code (read-only)
	push 5
	pop rdi
	syscall
	lea rax, [rip]
	mov [rax], eax
