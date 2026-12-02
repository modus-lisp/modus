#!/bin/sh
# snp-stage1.sh OUT.efi -- assemble scripts/snp-stage1.s (the first-stage loader of a measured
# SEV-SNP boot; docs/snp-stage1.md) twice, with GNU as and with LLVM's assembler, require the two
# to agree byte for byte and to need no relocation, and write the result -- the whole EFI
# application, headers included -- to OUT.efi.
set -e
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?usage: snp-stage1.sh OUT.efi}
LLVM_MC=${LLVM_MC:-$(command -v llvm-mc || command -v llvm-mc-19 || command -v llvm-mc-17 || command -v llvm-mc-15 || command -v llvm-mc-14)}
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
as --64 -o "$tmp/gas.o" "$here/snp-stage1.s"
"$LLVM_MC" -triple=x86_64-unknown-linux-gnu -filetype=obj -o "$tmp/llvm.o" "$here/snp-stage1.s"
for a in gas llvm; do
  if [ -n "$(readelf -r "$tmp/$a.o" | grep -v 'There are no relocations')" ]; then
    echo "snp-stage1.sh: $a left relocations:"; readelf -r "$tmp/$a.o"; exit 1; fi
  objcopy -O binary -j .text "$tmp/$a.o" "$tmp/$a.bin"
done
cmp "$tmp/gas.bin" "$tmp/llvm.bin" || { echo "snp-stage1.sh: GNU as and $LLVM_MC disagree"; exit 1; }
cp "$tmp/gas.bin" "$out"
echo "$out: $(stat -c %s "$out") bytes, sha256 $(sha256sum < "$out" | cut -c1-64) (GNU as == $(basename "$LLVM_MC"))"
