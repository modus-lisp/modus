#!/bin/sh
set -e
gcc -Os -ffreestanding -fno-stack-protector -fpie -mno-red-zone -mno-sse -mno-mmx -fno-asynchronous-unwind-tables -fno-jump-tables -fno-tree-loop-distribute-patterns -nostdlib -static-pie -Wl,-e,start -Wl,--no-dynamic-linker -Wl,--build-id=none -Wl,-T,early.ld -Wall -Wno-unused-function -o early.elf x64-early.c
[ -z "$(readelf -r early.elf | grep -v 'no relocations' | tr -d '\n')" ] || { readelf -r early.elf; exit 1; }
objcopy -O binary early.elf early.bin; nm early.elf | sort | head -40; wc -c early.bin
