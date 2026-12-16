#!/bin/sh
# BOOTX64.EFI (kept in the tree, so a disk needs no C compiler) from first.c: freestanding, rip-relative only, loadable anywhere.  -DDIAG also asks the
# firmware to load \MODUS.EFI itself and says how much of it arrived.
set -e
cd "$(dirname "$0")"; O=${1:-BOOTX64.EFI}; T=$(mktemp -d); [ $# -eq 0 ] || shift
gcc -O2 -ffreestanding -fno-stack-protector -fpie -mno-red-zone -fshort-wchar -fno-asynchronous-unwind-tables -fno-tree-loop-distribute-patterns -mno-sse -nostdlib -static-pie -Wall -Wno-misleading-indentation "$@" \
    -Wl,-e,efi_main -Wl,--no-dynamic-linker -Wl,--build-id=none -o "$T/f.elf" first.c
[ -z "$(readelf -r "$T/f.elf" | grep -v 'no relocations' | tr -d '\n')" ] || { echo "relocations present"; exit 1; }
objcopy --target=efi-app-x86_64 -j .text -j .data -j .rodata -j .bss "$T/f.elf" "$O"
python3 - "$O" <<'P'
import struct,sys
b=bytearray(open(sys.argv[1],'rb').read()); o=struct.unpack_from('<I',b,0x3c)[0]+4+18
struct.pack_into('<H',b,o,struct.unpack_from('<H',b,o)[0]&~1); open(sys.argv[1],'wb').write(b)
P
rm -rf "$T"
