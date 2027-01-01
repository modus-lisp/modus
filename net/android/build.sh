#!/bin/sh
# build.sh OUT [NAME] -- makes mapper.modus.so from mapper.c, or libNAME.so from NAME.c.  Any gcc for x86-64 will do: Android's libc is only named.
d=$(cd "$(dirname "$0")" && pwd); t=$(mktemp -d); trap 'rm -rf "$t"' EXIT; n=${2:-mapper}; so=mapper.modus.so v=hidden; [ $n = mapper ] || { so=lib$n.so; v=default; }
for f in malloc free mmap munmap close fcntl poll memcpy strcmp strlen; do echo "void $f(void){}"; done > "$t/c.c"
gcc -w -fno-builtin -shared -nostdlib -fPIC -Wl,-soname,libc.so -o "$t/libc.so" "$t/c.c" &&
gcc -O2 -fPIC -shared -nostdlib -fno-stack-protector -fvisibility=$v -fno-asynchronous-unwind-tables -Wl,-soname,$so -Wl,-z,max-page-size=4096 -Wl,-z,relro -Wl,--hash-style=both -Wl,-z,noexecstack -s -o "$1" "$d/$n.c" "$t/libc.so"
