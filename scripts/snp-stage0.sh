#!/bin/sh
# snp-stage0.sh BLOB OUT.rom -- build the SEV-SNP stage 0 firmware (scripts/snp-stage0.lisp;
# docs/snp-stage0.md) for BLOB: a 64 KB ROM that runs BLOB only if its SHA-256 is BLOB's.
# snp-stage0.sh --payload OUT.bin -- build the test payload instead (scripts/snp-stage0-payload.lisp).
#
# x86-forms assembles the forms; the same program, printed as GNU-as source, is assembled by GNU
# as and by LLVM's assembler, and OUT is written only if all three give the same bytes and
# neither assembler left a relocation.
set -e
here=$(cd "$(dirname "$0")" && pwd)
LLVM_MC=${LLVM_MC:-$(command -v llvm-mc || command -v llvm-mc-19 || command -v llvm-mc-17 || command -v llvm-mc-15 || command -v llvm-mc-14)}
tmp=$(mktemp -d); [ -n "$KEEP" ] && echo "keeping $tmp" || trap 'rm -rf "$tmp"' EXIT
if [ "$1" = --payload ]; then
  what=payload; hash=-; out=${2:?usage: snp-stage0.sh --payload OUT.bin}
else
  blob=${1:?usage: snp-stage0.sh BLOB OUT.rom}; out=${2:?usage: snp-stage0.sh BLOB OUT.rom}
  what=rom; hash=$(sha256sum < "$blob" | cut -c1-64)
fi
sbcl --script "$here/snp-stage0-build.lisp" "$what" "$hash" "$tmp/forms.bin" >"$tmp/sbcl.log" 2>&1 \
  || { cat "$tmp/sbcl.log"; exit 1; }
as --64 -o "$tmp/gas.o" "$tmp/forms.bin.s"
"$LLVM_MC" -triple=x86_64-unknown-linux-gnu -filetype=obj -o "$tmp/llvm.o" "$tmp/forms.bin.s"
for a in gas llvm; do
  if [ -n "$(readelf -r "$tmp/$a.o" | grep -v 'There are no relocations')" ]; then
    echo "snp-stage0.sh: $a left relocations:"; readelf -r "$tmp/$a.o"; exit 1; fi
  objcopy -O binary -j .text "$tmp/$a.o" "$tmp/$a.bin"
done
cmp "$tmp/forms.bin" "$tmp/gas.bin" || { echo "snp-stage0.sh: x86-forms and GNU as disagree"; exit 1; }
cmp "$tmp/gas.bin" "$tmp/llvm.bin" || { echo "snp-stage0.sh: GNU as and $LLVM_MC disagree"; exit 1; }
cp "$tmp/forms.bin" "$out"
cp "$tmp/forms.bin.s" "$out.s"
cp "$tmp/forms.bin.lst" "$out.lst"
echo "$out: $(stat -c %s "$out") bytes, sha256 $(sha256sum < "$out" | cut -c1-64) (x86-forms == GNU as == $(basename "$LLVM_MC"))"
