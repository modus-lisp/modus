# Source of mvm/jit-i386-native.lisp %N386-SHA-HEX: as --32 -o sha.o sha256-i386.s && objcopy -O binary -j .text sha.o sha.bin && xxd -p sha.bin
# SHA-256 compression, i386.  Entry = base+64; arg block at base:
#   +0..+31 state H0..H7 (native u32), +32 data ptr, +36 block count.
# Called by %JIT-CALL: preserves every register, returns EAX = 0 (fixnum 0).
        .intel_syntax noprefix
        .text
        .globl sha_entry
sha_entry:
        pushad
        call 1f
1:      pop ebp
        sub ebp, (1b - sha_entry) + 64
        sub esp, 288                    # W[64] at esp, a..h at esp+256
        cmp dword ptr [ebp+36], 0
        je 9f
2:      mov esi, [ebp+32]
        xor edi, edi
3:      mov eax, [esi+edi*4]
        bswap eax
        mov [esp+edi*4], eax
        inc edi
        cmp edi, 16
        jb 3b
4:      mov eax, [esp+edi*4-60]
        mov ebx, eax
        ror eax, 7
        mov edx, ebx
        ror edx, 18
        xor eax, edx
        shr ebx, 3
        xor eax, ebx
        mov ecx, [esp+edi*4-8]
        mov ebx, ecx
        ror ecx, 17
        mov edx, ebx
        ror edx, 19
        xor ecx, edx
        shr ebx, 10
        xor ecx, ebx
        add eax, ecx
        add eax, [esp+edi*4-64]
        add eax, [esp+edi*4-28]
        mov [esp+edi*4], eax
        inc edi
        cmp edi, 64
        jb 4b
        xor edi, edi
5:      mov eax, [ebp+edi*4]
        mov [esp+256+edi*4], eax
        inc edi
        cmp edi, 8
        jb 5b
        xor edi, edi
6:      mov eax, [esp+256+16]
        mov ebx, eax
        ror ebx, 6
        mov ecx, eax
        ror ecx, 11
        xor ebx, ecx
        mov ecx, eax
        ror ecx, 25
        xor ebx, ecx
        mov ecx, [esp+256+20]
        and ecx, eax
        mov edx, eax
        not edx
        and edx, [esp+256+24]
        xor ecx, edx
        add ebx, ecx
        add ebx, [esp+256+28]
        add ebx, [esp+edi*4]
        add ebx, [ebp+edi*4+(K - sha_entry)+64]
        mov eax, [esp+256+0]
        mov ecx, eax
        ror ecx, 2
        mov edx, eax
        ror edx, 13
        xor ecx, edx
        mov edx, eax
        ror edx, 22
        xor ecx, edx
        mov edx, [esp+256+4]
        mov esi, edx
        or esi, [esp+256+8]
        and esi, eax
        and edx, [esp+256+8]
        or esi, edx
        add ecx, esi
        mov eax, [esp+256+24]
        mov [esp+256+28], eax
        mov eax, [esp+256+20]
        mov [esp+256+24], eax
        mov eax, [esp+256+16]
        mov [esp+256+20], eax
        mov eax, [esp+256+12]
        add eax, ebx
        mov [esp+256+16], eax
        mov eax, [esp+256+8]
        mov [esp+256+12], eax
        mov eax, [esp+256+4]
        mov [esp+256+8], eax
        mov eax, [esp+256+0]
        mov [esp+256+4], eax
        lea eax, [ebx+ecx]
        mov [esp+256+0], eax
        inc edi
        cmp edi, 64
        jb 6b
        xor edi, edi
7:      mov eax, [esp+256+edi*4]
        add [ebp+edi*4], eax
        inc edi
        cmp edi, 8
        jb 7b
        add dword ptr [ebp+32], 64
        dec dword ptr [ebp+36]
        jnz 2b
9:      add esp, 288
        popad
        xor eax, eax
        ret
        .p2align 2
K:      .long 0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5
        .long 0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174
        .long 0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da
        .long 0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967
        .long 0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85
        .long 0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070
        .long 0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3
        .long 0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
