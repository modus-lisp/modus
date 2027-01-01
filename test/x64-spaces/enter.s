# x64-spaces/enter.s -- the native half of net/x64-spaces.lisp: run a context in ring 3 on
# page tables of its own until it makes a syscall, faults or is interrupted.
#
# One area S of 5 pages, at VH (PML4 slot 511, supervisor only) in the kernel's tables AND
# in every space's: it runs there, the one address both have.  Lisp writes it through its
# identity address.
#   S+0x0000 this code     S+0x1000 256 vector stubs of 16 bytes (the Lisp side writes them)
#   S+0x2000 data          S+0x3000 the IDT used while in a space      S+0x4000 a context
#
# A CONTEXT is a page; its trap frame ends at its top T (T = TSS.RSP0, so the CPU pushes
# into it), with the FXSAVE image at its start:
#   T-8 SS -16 RSP -24 RFLAGS -32 CS -40 RIP -48 error -56 vector (256 = syscall)
#   -64 rax rcx rdx rbx rbp rsi rdi r8 .. r15 (-176)   -184 FS base  -192 GS base  -200 CR2
# One core: D_* is global.  No IST for NMI / #DF / #MC yet.
	.intel_syntax noprefix
	.text
	.equ D,       0x2000
	.equ D_KRSP,  D+0
	.equ D_KCR3,  D+8
	.equ D_UCR3,  D+16           # in: the space's PML4
	.equ D_CTX,   D+24           # in: the context page, by its VH address
	.equ D_KFS,   D+32
	.equ D_KGS,   D+40
	.equ D_URSP,  D+48
	.equ D_KIDTR, D+64           # 10 bytes
	.equ D_UIDTR, D+80           # in
	.equ D_GDTR,  D+96           # in
	.equ D_LSTAR, D+112          # INIT: VH + (sysentry - S)
	.equ D_FCTX,  D+120          # in: FORK's context page, identity
	.equ D_PORT,  D+0x5F0        # in: port, u16; +2 a byte; +3 true to write it, else out
	.equ D_TAB,   D+0x600        # in: (to from bytes) ..., to = 0 ends it, from = 0 zeroes
	.equ D_RSP0,  D+0x200+4      # TSS.RSP0
	.equ D_KFX,   D+0x400        # the kernel's FXSAVE image

S:
# S+0x000 ENTER: (%jit-call VH).  Every register comes back as it was but RAX = 0.
	.org 0x000
enter:
	pushfq
	cli
	push rax; push rcx; push rdx; push rbx; push rbp; push rsi; push rdi
	push r8; push r9; push r10; push r11; push r12; push r13; push r14; push r15
	fxsave [rip+S+D_KFX]
	mov ecx, 0xC0000100
	rdmsr
	mov [rip+S+D_KFS], eax
	mov [rip+S+D_KFS+4], edx
	inc ecx
	rdmsr
	mov [rip+S+D_KGS], eax
	mov [rip+S+D_KGS+4], edx
	sidt [rip+S+D_KIDTR]
	mov rax, cr3
	mov [rip+S+D_KCR3], rax
	mov [rip+S+D_KRSP], rsp
	mov rbx, [rip+S+D_CTX]
	lea rax, [rbx+0x1000]
	mov [rip+S+D_RSP0], rax
	lidt [rip+S+D_UIDTR]
	mov rax, [rip+S+D_UCR3]
	mov cr3, rax
	mov ecx, 0xC0000100
	mov eax, [rbx+0x1000-184]
	mov edx, [rbx+0x1000-180]
	wrmsr
	inc ecx
	mov eax, [rbx+0x1000-192]
	mov edx, [rbx+0x1000-188]
	wrmsr
	fxrstor [rbx]
	lea rsp, [rbx+0x1000-176]
	pop r15; pop r14; pop r13; pop r12; pop r11; pop r10; pop r9; pop r8
	pop rdi; pop rsi; pop rbp; pop rbx; pop rdx; pop rcx; pop rax
	add rsp, 16
	iretq

# the SYSCALL instruction lands here: RCX = RIP, R11 = RFLAGS, IF clear (FMASK)
	.org 0x100
sysentry:
	mov [rip+S+D_URSP], rsp
	mov rsp, [rip+S+D_RSP0]
	push 0x2B
	push [rip+S+D_URSP]
	push r11
	push 0x33
	push rcx
	push 0
	push 256
	jmp leave_space

# every vector stub jumps here with an error code and its vector pushed
	.org 0x140
leave_space:
	push rax; push rcx; push rdx; push rbx; push rbp; push rsi; push rdi
	push r8; push r9; push r10; push r11; push r12; push r13; push r14; push r15
	cld
	mov ecx, 0xC0000100
	rdmsr
	push rdx                    # (makes room; both halves rewritten)
	mov [rsp], eax
	mov [rsp+4], edx
	inc ecx
	rdmsr
	push rdx
	mov [rsp], eax
	mov [rsp+4], edx
	mov rax, cr2
	push rax
	mov rbx, [rip+S+D_CTX]
	fxsave [rbx]
	mov r13, [rbx+0x1000-56]    # the vector
	mov rax, [rip+S+D_KCR3]
	mov cr3, rax
	lidt [rip+S+D_KIDTR]
	mov ecx, 0xC0000100
	mov eax, [rip+S+D_KFS]
	mov edx, [rip+S+D_KFS+4]
	wrmsr
	inc ecx
	mov eax, [rip+S+D_KGS]
	mov edx, [rip+S+D_KGS+4]
	wrmsr
	xor eax, eax
	mov ss, eax
	mov rsp, [rip+S+D_KRSP]
	fxrstor [rip+S+D_KFX]
	# An interrupt belongs to the kernel: run its own handler (EOI and all) as if it had
	# come here.
	lea eax, [r13-32]
	cmp eax, 224
	jae 2f
	mov eax, r13d
	shl eax, 4
	lea ecx, [rax+15]
	cmp cx, [rip+S+D_KIDTR]
	ja 2f
	add rax, [rip+S+D_KIDTR+2]
	test byte ptr [rax+5], 0x80
	jz 2f
	movzx ecx, word ptr [rax]
	movzx edx, word ptr [rax+6]
	shl edx, 16
	or ecx, edx
	mov edx, [rax+8]
	shl rdx, 32
	or rcx, rdx
	mov rdx, rsp
	push 0                      # SS
	push rdx                    # RSP
	pushfq
	push 0x10                   # CS
	lea rax, [rip+2f]
	push rax
	jmp rcx
2:	pop r15; pop r14; pop r13; pop r12; pop r11; pop r10; pop r9; pop r8
	pop rdi; pop rsi; pop rbp; pop rbx; pop rdx; pop rcx; pop rax
	popfq
	mov eax, 0
	ret

# S+0x300 COPY: the table at D_TAB.
	.org 0x300
copy:
	push rcx; push rsi; push rdi; push rdx
	lea rdx, [rip+S+D_TAB]
1:	mov rdi, [rdx]
	test rdi, rdi
	jz 3f
	mov rsi, [rdx+8]
	mov rcx, [rdx+16]
	shr rcx, 3
	add rdx, 24
	test rsi, rsi
	jz 2f
	rep movsq
	jmp 1b
2:	xor eax, eax
	rep stosq
	jmp 1b
3:	pop rdx; pop rdi; pop rsi; pop rcx
	mov eax, 0
	ret

# S+0x340 INIT, once the tables map VH: the GDT with user segments and the TSS, the
# syscall MSRs.  CS stays 0x10, which every gate of the kernel's IDT names.
	.org 0x340
init:
	pushfq
	cli
	push rcx; push rdx
	movabs rcx, 0xFFFFFF8000000000   # VH
	lea rdx, [rip+S]
	sub rcx, rdx
	lea rax, [rip+sysentry]
	add rax, rcx
	mov [rip+S+D_LSTAR], rax
	lgdt [rip+S+D_GDTR]
	xor eax, eax
	mov ss, eax
	mov eax, 0x40
	ltr ax
	mov ecx, 0xC0000080         # EFER: SCE, NXE
	rdmsr
	or eax, 0x801
	wrmsr
	mov ecx, 0xC0000081         # STAR: kernel 0x10, user 0x20 (SS 0x2B, CS 0x33)
	xor eax, eax
	mov edx, 0x00230010
	wrmsr
	inc ecx                     # LSTAR
	mov eax, [rip+S+D_LSTAR]
	mov edx, [rip+S+D_LSTAR+4]
	wrmsr
	mov ecx, 0xC0000084         # FMASK: AC NT DF IF TF
	mov eax, 0x44700
	xor edx, edx
	wrmsr
	pop rdx; pop rcx
	popfq
	mov eax, 0
	ret

# S+0x3F0 SP: the stack pointer, a fixnum.
	.org 0x3F0
	lea rax, [rsp+8]
	add rax, rax
	ret

# S+0x400 FORK: every register into the context page D_FCTX, then COPY, with nothing able to
# run between the two.  Returns 0; the context, once entered, returns 2 (the fixnum 1).
	.org 0x400
fork:
	pushfq
	cli
	mov rax, [rip+S+D_FCTX]
	fxsave [rax]
	add rax, 0x1000
	mov qword ptr [rax-8], 0x2B
	mov qword ptr [rax-24], 0x202
	mov qword ptr [rax-32], 0x33
	mov qword ptr [rax-64], 2
	mov [rax-72], rcx;  mov [rax-80], rdx;  mov [rax-88], rbx;  mov [rax-96], rbp
	mov [rax-104], rsi; mov [rax-112], rdi; mov [rax-120], r8;  mov [rax-128], r9
	mov [rax-136], r10; mov [rax-144], r11; mov [rax-152], r12; mov [rax-160], r13
	mov [rax-168], r14; mov [rax-176], r15
	push rcx; push rdx; push rbx
	mov rbx, rax
	mov rax, [rsp+32]            # the return address, above RBX RDX RCX RFLAGS
	mov [rbx-40], rax
	lea rax, [rsp+40]
	mov [rbx-16], rax
	mov ecx, 0xC0000100
	rdmsr
	mov [rbx-184], eax
	mov [rbx-180], edx
	inc ecx
	rdmsr
	mov [rbx-192], eax
	mov [rbx-188], edx
	pop rbx; pop rdx; pop rcx
	call copy
	popfq
	mov eax, 0
	ret

# PORT: one byte from or to an I/O port (IO-IN-BYTE is for code built into the image)
	.org 0x500
port:
	push rdx; push rax
	movzx edx, word ptr [rip+S+D_PORT]
	cmp byte ptr [rip+S+D_PORT+3], 0
	jne 1f
	in al, dx
	mov [rip+S+D_PORT+2], al
	jmp 2f
1:	mov al, [rip+S+D_PORT+2]
	out dx, al
2:	pop rax; pop rdx
	mov eax, 0
	ret

# REST: until the next interrupt
	.org 0x540
rest:
	pushfq
	sti
	hlt
	popfq
	mov eax, 0
	ret

# BLOCK: 16-bit words between a port and memory (identity): the table's first entry is
# (address words port), its second (write-p)
	.org 0x580
block:
	push rdx; push rcx; push rsi; push rdi
	cld
	mov rcx, [rip+S+D_TAB+8]
	mov rdx, [rip+S+D_TAB+16]
	cmp dword ptr [rip+S+D_TAB+24], 0
	jne 1f
	mov rdi, [rip+S+D_TAB]
	rep insw
	jmp 2f
1:	mov rsi, [rip+S+D_TAB]
	rep outsw
2:	pop rdi; pop rsi; pop rcx; pop rdx
	mov eax, 0
	ret

# PORT32: the port in D_PORT, the value in D_PORT+8; +3 true to write it, else read
	.org 0x600
port32:
	push rdx; push rax
	movzx edx, word ptr [rip+S+D_PORT]
	mov eax, [rip+S+D_PORT+8]
	cmp byte ptr [rip+S+D_PORT+3], 0
	jne 1f
	in eax, dx
	mov [rip+S+D_PORT+8], eax
	jmp 2f
1:	out dx, eax
2:	pop rax; pop rdx
	mov eax, 0
	ret
