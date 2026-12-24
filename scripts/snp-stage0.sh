#!/bin/sh
# snp-stage0.sh BLOB OUT.rom -- build the SEV-SNP stage 0 firmware (scripts/snp-stage0.lisp;
# docs/snp-stage0.md) for BLOB: a 64 KB ROM that runs BLOB only if its SHA-256 is BLOB's.
# snp-stage0.sh --test-plain | --test-simulated-snp | --test-no-cbit[-work] BLOB OUT.rom -- TEST ROMs, tagged
#   as such at #xFF20 (scripts/snp-stage0.lisp says what each is for): never a release's.
# snp-stage0.sh --payload OUT.bin -- the test payload (scripts/snp-stage0-payload.lisp).
# snp-stage0.sh --battery OUT.bin -- the encoder battery (test/snp/asm-host.lisp).
# snp-stage0.sh --builder-shim LAYOUT KSIZE OUT.bin -- the attested builder's entry shim
#   (scripts/snp-stage0-builder.lisp) for the image whose layout file is LAYOUT and whose
#   kernel is KSIZE bytes (scripts/snp-stage0-builder.sh runs this).
#
# The forms are assembled with the tree's own encoders (MODUS.ASM, translate-i386.lisp);
# the same program printed as GNU-as source is assembled by GNU as and by llvm-mc, and OUT is
# written only if all three give the same bytes and neither assembler left a relocation.
#
# Loading the MVM system takes SBCL about two minutes, so the first run saves an SBCL core
# with it loaded, named by a hash of the sources it read ($SNP_STAGE0_CACHE, default
# ${TMPDIR:-/tmp}/modus-snp-stage0-UID); later runs take a second or two.
set -e
here=$(cd "$(dirname "$0")" && pwd)
tree=$(cd "$here/.." && pwd)
LLVM_MC=${LLVM_MC:-$(command -v llvm-mc || command -v llvm-mc-19 || command -v llvm-mc-17 || command -v llvm-mc-15 || command -v llvm-mc-14)}
tmp=$(mktemp -d); [ -n "$KEEP" ] && echo "keeping $tmp" || trap 'rm -rf "$tmp"' EXIT
unset SNP_STAGE0_TEST_ROM
case "$1" in
  --test-plain|--test-simulated-snp|--test-no-cbit|--test-no-cbit-work)
     SNP_STAGE0_TEST_ROM=${1#--test-}; export SNP_STAGE0_TEST_ROM; shift ;;
  *) unset SNP_STAGE0_TEST_STATUS_MSR ;;
esac
case "$1" in
  --payload) what=payload; hash=-; out=${2:?usage: snp-stage0.sh --payload OUT.bin} ;;
  --battery) what=battery; hash=-; out=${2:?usage: snp-stage0.sh --battery OUT.bin} ;;
  --builder-shim) what=builder; hash=-
     SNP_STAGE0_LAYOUT=$(cd "$(dirname "$2")" && pwd)/$(basename "$2"); SNP_STAGE0_KSIZE=${3:?usage: snp-stage0.sh --builder-shim LAYOUT KSIZE OUT.bin}
     export SNP_STAGE0_LAYOUT SNP_STAGE0_KSIZE
     out=${4:?usage: snp-stage0.sh --builder-shim LAYOUT KSIZE OUT.bin} ;;
  *) blob=${1:?usage: snp-stage0.sh BLOB OUT.rom}; out=${2:?usage: snp-stage0.sh BLOB OUT.rom}
     what=rom; hash=$(sha256sum < "$blob" | cut -c1-64) ;;
esac

cache=${SNP_STAGE0_CACHE:-${TMPDIR:-/tmp}/modus-snp-stage0-$(id -u)}
key=$(cd "$tree" && cat lib/*.lisp mvm/*.lisp boot/*.lisp | sha256sum | cut -c1-16)
core=$cache/mvm-$key.core
if [ ! -f "$core" ]; then
  mkdir -p "$cache"
  echo "snp-stage0.sh: loading the MVM system once (about two minutes) -> $core"
  (cd "$tree" && sbcl --dynamic-space-size 4096 --non-interactive \
     --eval '(load "lib/load-mvm.lisp")' \
     --eval "(sb-ext:save-lisp-and-die \"$core.tmp\")") > "$tmp/core.log" 2>&1 \
    || { tail -30 "$tmp/core.log"; exit 1; }
  mv "$core.tmp" "$core"
  ls "$cache"/mvm-*.core | grep -v "$key" | xargs -r rm -f    # older trees' cores
fi
sbcl --core "$core" --script "$here/snp-stage0-build.lisp" "$what" "$hash" "$tmp/forms.bin" \
  >"$tmp/sbcl.log" 2>&1 || { cat "$tmp/sbcl.log"; exit 1; }

as --64 --defsym LLVM=0 -o "$tmp/gas.o" "$tmp/forms.bin.s"
"$LLVM_MC" --defsym=LLVM=1 -triple=x86_64-unknown-linux-gnu -filetype=obj -o "$tmp/llvm.o" "$tmp/forms.bin.s"
for a in gas llvm; do
  if [ -n "$(readelf -r "$tmp/$a.o" | grep -v 'There are no relocations')" ]; then
    echo "snp-stage0.sh: $a left relocations:"; readelf -r "$tmp/$a.o"; exit 1; fi
  objcopy -O binary -j .text "$tmp/$a.o" "$tmp/$a.bin"
done
cmp "$tmp/forms.bin" "$tmp/gas.bin" || { echo "snp-stage0.sh: the tree's encoders and GNU as disagree"; exit 1; }
cmp "$tmp/gas.bin" "$tmp/llvm.bin" || { echo "snp-stage0.sh: GNU as and $LLVM_MC disagree"; exit 1; }
cp "$tmp/forms.bin" "$out"
cp "$tmp/forms.bin.s" "$out.s"
cp "$tmp/forms.bin.lst" "$out.lst"
echo "$out: $(stat -c %s "$out") bytes, sha256 $(sha256sum < "$out" | cut -c1-64) (tree's encoders == GNU as == $(basename "$LLVM_MC"))"
