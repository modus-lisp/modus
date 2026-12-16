#!/bin/sh
# snp-stage0-builder.sh BUILDER.efi INPUTS.tar OUT.blob -- the attested builder as the blob
# SEV-SNP stage 0 runs (docs/snp-stage0.md, "The builder under stage 0"):
#   the entry shim (scripts/snp-stage0-builder.lisp, assembled by snp-stage0.sh with the tree's
#   encoders, GNU as and llvm-mc agreeing), padded to 64 KB, then the builder's kernel exactly as
#   the UEFI image carries it, then the input archive (scripts/make-builder-input.py).
# BUILDER.efi.layout (written by mvm/build-uefi-builder.lisp) gives the shim the image's
# addresses.  Then `snp-stage0.sh OUT.blob ROM' makes the firmware that runs exactly this blob.
set -e
here=$(cd "$(dirname "$0")" && pwd)
efi=${1:?usage: snp-stage0-builder.sh BUILDER.efi INPUTS.tar OUT.blob}
inputs=${2:?usage: snp-stage0-builder.sh BUILDER.efi INPUTS.tar OUT.blob}
out=${3:?usage: snp-stage0-builder.sh BUILDER.efi INPUTS.tar OUT.blob}
layout=${LAYOUT:-$efi.layout}
[ -f "$layout" ] || { echo "snp-stage0-builder.sh: no $layout (mvm/build-uefi-builder.lisp writes it)"; exit 1; }
set -- $(python3 "$here/snp-stage0-blob.py" kernel "$efi")
ksize=$2
sh "$here/snp-stage0.sh" --builder-shim "$layout" "$ksize" "$out.shim"
python3 "$here/snp-stage0-blob.py" assemble "$out.shim" "$efi" "$inputs" "$out"
echo "$out: sha256 $(sha256sum < "$out" | cut -c1-64)"
