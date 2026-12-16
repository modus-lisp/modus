.intel_syntax noprefix
.text
start:
  push rbx
# the 8259s masked (the code after this sets them up from the start)
  mov al, 0xFF
  out 0x21, al
  out 0xA1, al
# HPET: legacy replacement and the counter off
  mov edi, 0xFED00000
  mov eax, [rdi]
  inc eax
  cmp eax, 1
  jbe ioapic
  and dword ptr [rdi+0x10], -4
ioapic:
# IOAPIC: every pin masked but an unmasked ExtINT one (the 8259 wired through it: r8d = 1)
  xor r8d, r8d
  mov esi, 0xFEC00000
  mov dword ptr [rsi], 1
  mov ecx, [rsi+0x10]
  shr ecx, 16
  movzx ecx, cl
  cmp ecx, 0xFF
  je lapic
pin:
  lea edi, [rcx*2+0x10]
  mov [rsi], edi
  mov eax, [rsi+0x10]
  bt eax, 16
  jc next
  mov edx, eax
  and edx, 0x700
  cmp edx, 0x700
  je ext
  bts eax, 16
  mov [rsi+0x10], eax
  jmp next
ext:
  mov r8d, 1
next:
  dec ecx
  jns pin
lapic:
# the local APIC: r9d = 1 at [rbx], 2 = x2APIC (MSRs)
  mov ecx, 0x1B
  rdmsr
  bt eax, 11
  jnc done
  xor r9d, r9d
  bt eax, 10
  adc r9d, 1
  shl rdx, 32
  mov ebx, eax
  and ebx, -4096
  or rbx, rdx
  lea rsi, [rip+table]
each:
  mov ecx, [rsi]
  add rsi, 4
  movzx eax, cx
  shr ecx, 16
  jz drain
  cmp eax, 0x700
  jne put
  test r8d, r8d
  jnz each
put:
  call write
  jmp each
table:
  .long 0x00F001FF      # spurious vector 0xFF, enabled
  .long 0x0320FFFE      # timer          (FFFE: masked)
  .long 0x0330FFFE      # thermal
  .long 0x0340FFFE      # performance
  .long 0x0370FFFE      # error
  .long 0x03500700      # LINT0: the 8259
  .long 0x0380FFFD      # timer count 0  (FFFD: zero)
  .long 0x0080FFFD      # task priority 0: all pending ones come out below
  .long 0
write:                  # register ecx := eax
  cmp eax, 0xFFFE
  jne w1
  mov eax, 0x10000
w1:
  cmp eax, 0xFFFD
  jne w2
  xor eax, eax
w2:
  cmp r9d, 2
  je w3
  mov [rbx+rcx], eax
  ret
w3:
  shr ecx, 4
  add ecx, 0x800
  xor edx, edx
  wrmsr
  ret
# what is pending already: taken through a table of 256 gates that only say EOI, on the stack
drain:
  sub rsp, 0x1010
  mov rdi, rsp
  lea rdx, [rip+isr]
  mov ecx, 256
gate:
  mov eax, edx
  and eax, 0xFFFF
  or eax, 0x100000
  mov [rdi], eax
  mov eax, edx
  mov ax, 0x8E00
  mov [rdi+4], eax
  mov rax, rdx
  shr rax, 32
  mov [rdi+8], rax
  add rdi, 16
  dec ecx
  jnz gate
  mov word ptr [rsp+0x1000], 0xFFF
  mov [rsp+0x1002], rsp
  lidt [rsp+0x1000]
  sti
  mov ecx, 20000
wait:
  pause
  dec ecx
  jnz wait
  cli
  add rsp, 0x1010
# and the door shut: priority 0xFF holds every vector; ExtINT (the 8259) and NMI do not ask it
  mov ecx, 0x80
  mov eax, 0xFF
  call write
  jmp done
isr:
  push rax
  push rcx
  push rdx
  mov ecx, 0xB0
  xor eax, eax
  call write
  pop rdx
  pop rcx
  pop rax
  iretq
done:
  pop rbx
end:
