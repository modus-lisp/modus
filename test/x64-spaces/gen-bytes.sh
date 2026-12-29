#!/bin/bash
# gen.sh -- assemble enter.s and put its bytes into net/x64-spaces.lisp
set -e
here=$(cd "$(dirname "$0")/../.." && pwd); t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
as --64 -o $t/e.o $here/test/x64-spaces/enter.s
if objdump -dr $t/e.o | grep -q R_X86; then echo "enter.s has relocations" >&2; exit 1; fi
objcopy -O binary -j .text $t/e.o $t/e.bin
hex=$(od -An -v -tx1 $t/e.bin | tr -d ' \n' | fold -w 96 | sed '2,$s/^/   /')
python3 -I - "$here/net/x64-spaces.lisp" "$hex" <<'P'
import re,sys
p=sys.argv[1]; s=open(p).read()
s=re.sub(r'\(defparameter \*sp-enter-hex\*\n  "[^"]*"\)','(defparameter *sp-enter-hex*\n  "'+sys.argv[2].replace('\\','')+'")',s)
open(p,'w').write(s)
P
