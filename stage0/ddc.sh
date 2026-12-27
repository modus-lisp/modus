#!/bin/bash
# ddc.sh BLOB WORKDIR [HOST ...] -- stage 0 for BLOB made by SBCL, CCL and ABCL (or the HOSTs named), compared, and
# measured: what an SEV-SNP report's MEASUREMENT must be for a guest that runs BLOB.
#   MEASUREMENT=HEX   what it must come to; without it, it is printed
#   CPU=EPYC-Milan    the vCPU type the measurement is for
#   CCL=... ABCL_JAR=... MODUS=...   as for build.sh
# The measurement is worked out twice (sev-snp-measure, scripts/snp-stage0-measure.py), and they must agree.
# scripts/ddc-builder.sh is the same for BLOB, the builder.
set -u
here=$(cd "$(dirname "$0")" && pwd)
blob=$(realpath "${1:?usage: ddc.sh BLOB WORKDIR [HOST ...]}"); mkdir -p "${2:?usage: ddc.sh BLOB WORKDIR [HOST ...]}"
cd "$2" || exit 2; shift 2; hosts=${*:-sbcl ccl abcl}; CPU=${CPU:-EPYC-Milan}
bad(){ echo "FAIL: $*"; exit 1; }
rm -f ./*.rom vmsa*.bin; first=
for h in $hosts; do
  HOST=$h "$here/build.sh" "$blob" $h.rom || bad "$h: no ROM"
  first=${first:-$h}; cmp $first.rom $h.rom || bad "$h's ROM is not $first's"
done
[ "$(xxd -p -s $((0xFF00)) -l 32 $first.rom | tr -d '\n')" = "$(sha256sum < "$blob" | cut -c1-64)" ] || bad "the hash in the ROM is not the blob's"
m=$(sev-snp-measure --mode snp --vcpus 1 --vcpu-type $CPU --ovmf $first.rom --dump-vmsa)
[ -n "$m" ] && [ "$m" = "$(python3 "$here/../scripts/snp-stage0-measure.py" $first.rom vmsa0.bin | tail -1)" ] || bad "the two measurements differ"
echo "measurement $m ($CPU, 1 vCPU)"
[ -z "${MEASUREMENT:-}" ] || [ "$m" = "$MEASUREMENT" ] || bad "expected $MEASUREMENT"
echo "PASS: $hosts"
