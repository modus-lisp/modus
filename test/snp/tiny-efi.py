#!/usr/bin/env python3
"""tiny-efi.py OUT.efi MESSAGE -- a minimal x86-64 EFI application that prints MESSAGE on
ConOut and spins.  A stand-in for code the launch measurement does not cover
(test/snp/sev-hashes-boot.sh's etc/boot/shim case)."""
import struct, sys
out, msg = sys.argv[1], sys.argv[2]
text = (msg + "\r\n").encode('utf-16-le') + b'\0\0'
code = bytearray()
code += b'\x48\x83\xEC\x28'                 # sub rsp, 0x28
code += b'\x48\x8B\x4A\x40'                 # mov rcx, [rdx+0x40]   ConOut
lea_at = len(code); code += b'\x48\x8D\x15\0\0\0\0'   # lea rdx, [rip+msg]
code += b'\xFF\x51\x08'                     # call [rcx+8]          OutputString
code += b'\xEB\xFE'                         # jmp $
struct.pack_into('<i', code, lea_at + 3, len(code) - (lea_at + 7))
code += text
fsize = (len(code) + 0x1FF) & ~0x1FF
vsize = (len(code) + 0xFFF) & ~0xFFF
h = bytearray(0x200)
h[0:2] = b'MZ'; struct.pack_into('<I', h, 0x3C, 0x40); h[0x40:0x44] = b'PE\0\0'
struct.pack_into('<HHIIIHH', h, 0x44, 0x8664, 1, 0, 0, 0, 240, 0x2022)
o = 0x58
struct.pack_into('<HBBIIIIIQIIHHHHHHIIIIHHQQQQII', h, o, 0x20B, 0, 0, fsize, 0, 0, 0x1000, 0x1000,
                 0, 0x1000, 0x200, 0, 0, 0, 0, 0, 0, 0, 0x1000 + vsize, 0x200, 0, 10, 0,
                 0, 0, 0, 0, 0, 16)
s = o + 240
h[s:s + 8] = b'.text\0\0\0'
struct.pack_into('<IIIIIIHHI', h, s + 8, vsize, 0x1000, fsize, 0x200, 0, 0, 0, 0, 0xE0000060)
open(out, 'wb').write(bytes(h) + bytes(code) + b'\0' * (fsize - len(code)))
