#!/bin/sh
# listing.sh -- GNU as gives the ROM's hand-written code (rom.lisp: START, *ROUTINES*) the bytes rom.lisp gives it.
set -e
here=$(cd "$(dirname "$0")" && pwd); tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
sbcl --script "$here/listing.lisp" "$tmp/x"
as --64 -o "$tmp/x.o" "$tmp/x.s"
objcopy -O binary -j .text "$tmp/x.o" "$tmp/x.gas"
readelf -r "$tmp/x.o" | grep -q 'no relocations' || { echo "FAIL: relocations"; readelf -r "$tmp/x.o"; exit 1; }
cmp "$tmp/x.gas" "$tmp/x.bin" || { echo FAIL; exit 1; }
echo "PASS: $(grep -c '^  ' "$tmp/x.s") lines, $(stat -c %s "$tmp/x.bin") bytes, as GNU as has them"
