#!/bin/bash
# make-attested-builder.sh OUTDIR -- the attested builder, ONCE for every release:
#   OUTDIR/builder.efi (+ .layout)   mvm/build-uefi-builder.lisp, built by SBCL from THIS tree
#   OUTDIR/builder.blob              the stage-0 blob: entry shim + the builder's kernel, nothing else
#   OUTDIR/stage0.rom                the 64 KB firmware that runs exactly that blob: stage0/build.sh's, the
#                                    program proof/stage0/ is about, with the blob's hash in it
#   OUTDIR/expected-measurement.hex  the SEV-SNP launch measurement, predicted twice
#                                    (sev-snp-measure and scripts/snp-stage0-measure.py; they must agree)
#   OUTDIR/builder.txt               the hashes, the commit, the guest RAM
# A release is not in any of these: it is an archive (scripts/make-release-archive.py) whose
# SHA-256 the host gives the guest as HOST_DATA (scripts/stage0-attested-build.sh).
#   BUILDER=path.efi   use this builder image (and path.efi.layout) instead of building one
#   CPU=EPYC-Milan     the vCPU type the measurement is predicted for (its VMSA is measured)
#   MODUS_NATRIUM=DIR/ natrium, whose SHA-2 sources the image bakes: name a checkout at a recorded
#                      commit (the image's bytes depend on it); default ../natrium beside this tree
set -u
O=${1:?usage: make-attested-builder.sh OUTDIR}; mkdir -p "$O"; O=$(cd "$O" && pwd)
TREE=$(cd "$(dirname "$0")/.." && pwd); cd "$TREE"
CPU=${CPU:-EPYC-Milan}
# SOURCE_COMMIT: the commit this tree is (a clean `git archive' extraction has no .git), else HEAD.
# Build from a clean tree with vessel (at vessel.pin) and natrium beside it, and no MODUS_VESSEL /
# MODUS_NATRIUM: the build records every MODUS_* variable it reads, paths included.
COMMIT=${SOURCE_COMMIT:-$(git rev-parse HEAD)} || exit 2
export TMPDIR=${TMPDIR:-$O/tmp}; mkdir -p "$TMPDIR"
if [ -z "${BUILDER:-}" ]; then
  echo "== building the builder image from $COMMIT (~15 min)"
  MODUS_SOURCE_COMMIT=$COMMIT MODUS_BUILD_ID=$((16#${COMMIT:0:7})) MODUS_FASL=0 MODUS_CL_REPL_OUT=$O/builder.efi \
    sbcl --dynamic-space-size 16384 --script mvm/build-uefi-builder.lisp > $O/builder-build.log 2>&1 \
    || { tail -20 $O/builder-build.log; exit 2; }
else
  cp "$BUILDER" $O/builder.efi && cp "$BUILDER.layout" $O/builder.efi.layout || exit 2
fi
sh scripts/snp-stage0-builder.sh $O/builder.efi $O/builder.blob || exit 2
HOST=sbcl sh stage0/build.sh $O/builder.blob $O/stage0.rom || exit 2
python3 scripts/snp-stage0-blob.py release-rom $O/stage0.rom $O/builder.blob || exit 2
( cd $O && rm -f vmsa*.bin
  sev-snp-measure --mode snp --vcpus 1 --vcpu-type $CPU --ovmf stage0.rom --dump-vmsa > m1.hex
  python3 $TREE/scripts/snp-stage0-measure.py stage0.rom vmsa0.bin | tail -1 > m2.hex )
M=$(cat $O/m1.hex)
[ -n "$M" ] && [ "$M" = "$(cat $O/m2.hex)" ] || { echo "the two predictions differ: $M vs $(cat $O/m2.hex)"; exit 1; }
echo $M > $O/expected-measurement.hex
MEM=$(python3 scripts/snp-stage0-blob.py ram-mb $O/builder.efi.layout) || exit 2
{ echo "commit $COMMIT"
  echo "builder.efi sha256:$(sha256sum < $O/builder.efi | cut -c1-64) $(stat -c %s $O/builder.efi)"
  echo "builder.blob sha256:$(sha256sum < $O/builder.blob | cut -c1-64) $(stat -c %s $O/builder.blob)"
  echo "stage0.rom sha256:$(sha256sum < $O/stage0.rom | cut -c1-64)"
  echo "measurement $M (stage 0, 1 vCPU, $CPU)"
  echo "natrium ${MODUS_NATRIUM:-../natrium} $(cd ${MODUS_NATRIUM:-$TREE/../natrium} 2>/dev/null && git rev-parse HEAD 2>/dev/null)"
  echo "guest-ram-mb $MEM"; } | tee $O/builder.txt
