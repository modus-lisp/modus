#!/bin/bash
# gen-clock.sh -- compile clock.c and put its bytes into net/x64-linux.lisp
set -e
here=$(cd "$(dirname "$0")/../.." && pwd); t=$(mktemp -d); trap 'rm -rf "$t"' EXIT; cd "$here/test/x64-spaces"
gcc -O2 -fPIC -shared -nostdlib -nostartfiles -ffreestanding -fno-stack-protector -fcf-protection=none -fno-asynchronous-unwind-tables -mno-sse \
    -Wl,-T,clock.lds,-soname,linux-vdso.so.1,--hash-style=both,--build-id=none,-Bsymbolic,-z,norelro,-z,noexecstack,-z,max-page-size=4096 -o $t/c.so clock.c
if readelf -rW $t/c.so | grep -q R_X86; then echo "clock.c has relocations" >&2; exit 1; fi
strip -s $t/c.so 2>/dev/null; cp $t/c.so "${KEEP:-$t/kept}"
python3 -I - "$here/net/x64-linux.lisp" $t/c.so <<'P'
import re,struct,sys
p=sys.argv[1]; b=bytearray(open(sys.argv[2],'rb').read()); ph,n=struct.unpack_from('<Q',b,32)[0],struct.unpack_from('<H',b,56)[0]
end=max(struct.unpack_from('<Q',b,ph+56*i+8)[0]+struct.unpack_from('<Q',b,ph+56*i+32)[0] for i in range(n)); assert end<=0xFC0,end
b[40:48]=bytes(8); b[60:64]=bytes(4)                      # no section headers
for i in range(n):                                        # the numbers, too, are in the page that is loaded
    if struct.unpack_from('<I',b,ph+56*i)[0]==1: struct.pack_into('<QQ',b,ph+56*i+32,4096,4096)
h=bytes(b[:end]).hex(); h='\n   '.join(h[i:i+96] for i in range(0,len(h),96))
s=open(p).read(); s,k=re.subn(r'\(defparameter \*lx-clock-hex\*\n  "[^"]*"\)',lambda m:'(defparameter *lx-clock-hex*\n  "'+h+'")',s); assert k==1
open(p,'w').write(s); print(end,'bytes')
P
