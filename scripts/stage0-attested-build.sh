#!/bin/bash
# stage0-attested-build.sh WORKDIR -- one whole attested-builder round under our own SEV-SNP
# firmware, stage 0 (scripts/snp-stage0.lisp), on THIS host's SNP (kvm_amd sev_snp=Y, $QEMU):
#   1. the input archive (scripts/make-builder-input.py): this tree + build.conf;
#   2. the builder image (mvm/build-uefi-builder.lisp) and its layout file;
#   3. the blob (scripts/snp-stage0-builder.sh): the entry shim, the builder's kernel, the
#      archive -- and the 64 KB stage-0 ROM that runs exactly that blob (its SHA-256 is in it);
#   4. the launch measurement predicted twice: sev-snp-measure and scripts/snp-stage0-measure.py;
#   5. boot it as an SNP guest (ROM as -bios, blob over fw_cfg, virtio-net behind user
#      networking with a hostfwd on 127.0.0.1, ephemeral port), wait for AB-SERVING;
#   6. fetch the manifest, the report and every output; QEMU killed by PID;
#   7. check: the report's signature chains to AMD's ARK (VCEK/ASK/ARK from KDS), its
#      MEASUREMENT == the prediction, REPORT_DATA == SHA-512(manifest), the manifest's inputs ==
#      the archive in the blob, each output == the manifest and == SBCL's build of the tree.
#
#   BUILDER=path.efi     use this builder image (needs path.efi.layout) instead of building one
#   REF=path             SBCL's build of the output (else built here, ~3 min)
#   SCRIPT=mvm/build-generic-cli.lisp OUTPUT=modus-linux-x64   what the round builds
#   OUT_VAR=NAME         the variable SCRIPT takes its output path from (default: make-builder-input.py's
#                        choice for SCRIPT -- MODUS_WIN64_OUT for build-win64-cli, else MODUS_CLI_OUT, ...)
#   ENV="NAME=VALUE ..." more environment for SCRIPT, in build.conf and for SBCL's build (default:
#                        MODUS_NO_JIT=1 for build-web.lisp, which refuses to run without it)
#   INPUT_ARGS="..."     more arguments to make-builder-input.py (--repo NAME=PATH, --also PATH)
#   QEMU=... CPU=EPYC-Milan TIMEOUT=1800 (s)
#   MEM=MB               the guest's RAM (default: what the builder's layout file asks for)
#   VCEK_CACHE=DIR       AMD's certificates, kept per chip_id and TCB (test/snp/kds-fetch.py)
#   SNP_CPUS=96-127,224-255   host CPUs the guest runs on (taskset -c; not what picks the signing chip)
#   CHIP_ID=HEX          the report's chip_id must be this (64 bytes, hex); the round FAILs if not
#   TREE=path            the modus tree the round builds (default: this script's tree); the
#                        host-side checks (test/snp/*.py) are this script's tree's
set -u
W=${1:?usage: stage0-attested-build.sh WORKDIR}; mkdir -p "$W"; W=$(cd "$W" && pwd)
TOOLS=$(cd "$(dirname "$0")/.." && pwd); TREE=$(cd "${TREE:-$TOOLS}" && pwd); cd "$TREE"
SNP_CPUS=${SNP_CPUS:-96-127,224-255}
QEMU=${QEMU:-/mnt/data-fast/claude/qemu-snp/build/qemu-system-x86_64}; CPU=${CPU:-EPYC-Milan}
SCRIPT=${SCRIPT:-mvm/build-generic-cli.lisp}; OUTPUT=${OUTPUT:-modus-linux-x64}
OUT_VAR=${OUT_VAR:-$(python3 scripts/make-builder-input.py - --script $SCRIPT --print-out-var)} || exit 2
case $SCRIPT in mvm/build-web.lisp) ENV=${ENV-MODUS_NO_JIT=1} ;; *) ENV=${ENV-} ;; esac
ENV_ARGS=(); for e in $ENV; do ENV_ARGS+=(--env "$e"); done
COMMIT=${MODUS_SOURCE_COMMIT:-$(git rev-parse HEAD)}; BUILD_ID=${MODUS_BUILD_ID:-$((16#${COMMIT:0:7}))}
FAIL=0; say(){ echo "== $*"; }; bad(){ echo "FAIL: $*"; FAIL=1; }
export TMPDIR=${TMPDIR:-$W/tmp}; mkdir -p "$TMPDIR"

# ---- 1. inputs
python3 scripts/make-builder-input.py $W/inputs.tar --script $SCRIPT --output $OUTPUT --out-var $OUT_VAR \
  --env MODUS_SOURCE_COMMIT=$COMMIT --env MODUS_BUILD_ID=$BUILD_ID "${ENV_ARGS[@]}" \
  --ip 10.0.2.15 --gw 10.0.2.2 --port 8000 ${INPUT_ARGS:-} || exit 2
say "inputs $(stat -c %s $W/inputs.tar) bytes sha256 $(sha256sum < $W/inputs.tar | cut -c1-64)"

# ---- 2. the builder image
if [ -z "${BUILDER:-}" ]; then
  BUILDER=$W/builder.efi
  say "building the builder image (~10 min)"
  MODUS_SOURCE_COMMIT=$COMMIT MODUS_BUILD_ID=$BUILD_ID MODUS_FASL=0 MODUS_CL_REPL_OUT=$BUILDER \
    sbcl --dynamic-space-size 16384 --script mvm/build-uefi-builder.lisp > $W/builder-build.log 2>&1 \
    || { tail -20 $W/builder-build.log; exit 2; }
fi
MEM=${MEM:-$(python3 $TOOLS/scripts/snp-stage0-blob.py ram-mb $BUILDER.layout)} || exit 2
say "builder $(sha256sum < $BUILDER | cut -c1-64), guest RAM $MEM MB"

# ---- 3. the blob and the ROM
sh scripts/snp-stage0-builder.sh $BUILDER $W/inputs.tar $W/builder.blob || exit 2
sh scripts/snp-stage0.sh $W/builder.blob $W/stage0.rom || exit 2

# ---- 4. the prediction
( cd $W && rm -f vmsa*.bin
  sev-snp-measure --mode snp --vcpus 1 --vcpu-type $CPU --ovmf stage0.rom --dump-vmsa > m1.hex
  python3 $TREE/scripts/snp-stage0-measure.py stage0.rom vmsa0.bin | tail -1 > m2.hex )
MEAS=$(cat $W/m1.hex)
[ -n "$MEAS" ] && [ "$MEAS" = "$(cat $W/m2.hex)" ] || { bad "the two predictions differ: $MEAS vs $(cat $W/m2.hex)"; exit 1; }
echo $MEAS > $W/expected-measurement.hex
say "expected launch measurement (stage 0, 1 vCPU, $CPU): $MEAS"

# ---- 5. boot
PORT=$(python3 -c "import socket;s=socket.socket();s.bind(('127.0.0.1',0));print(s.getsockname()[1])")
rm -f $W/serial.txt; : > $W/serial.txt
taskset -c $SNP_CPUS "$QEMU" -accel kvm -machine q35,confidential-guest-support=sev0 \
  -object sev-snp-guest,id=sev0,cbitpos=51,reduced-phys-bits=1 -cpu $CPU -smp 1 -m $MEM \
  -bios $W/stage0.rom -fw_cfg name=opt/modus/blob,file=$W/builder.blob \
  -nodefaults -display none -no-reboot -monitor none \
  -netdev user,id=n0,hostfwd=tcp:127.0.0.1:$PORT-:8000 \
  -device virtio-net-pci,netdev=n0,disable-legacy=on,addr=0x3 \
  -serial file:$W/serial.txt > $W/qemu.log 2>&1 &
QP=$!; echo $QP > $W/qemu.pid; T0=$(date +%s)
cleanup(){ kill $QP 2>/dev/null; wait $QP 2>/dev/null; }
trap cleanup EXIT
say "qemu pid $QP (host CPUs $SNP_CPUS), results on 127.0.0.1:$PORT"
while kill -0 $QP 2>/dev/null; do
  grep -aq "AB-SERVING\|AB-NET no\|AB-NET failed\|AB-INPUTS none\|REPL-DIED\|AB-AUTORUN-DIED\|HALT" $W/serial.txt 2>/dev/null && break
  (( $(date +%s) - T0 > ${TIMEOUT:-1800} )) && { bad "timed out"; break; }
  sleep 5
done
grep -aq AB-SERVING $W/serial.txt && say "round reached serving after $(( $(date +%s) - T0 )) s"
tr -d '\r' < $W/serial.txt | grep -a "^stage0\|^snp-stage0\|^AB" | grep -v "^AB-MEMMAP 0" | head -80
grep -aq AB-SERVING $W/serial.txt || { bad "the image is not serving"; cat $W/qemu.log; exit 1; }

# ---- 6. fetch
get(){ curl -sS -f -m 600 -o "$2" "http://127.0.0.1:$PORT$1"; }
mkdir -p $W/got
for f in manifest.txt report-status.txt log.txt memmap.txt; do get /attest/$f $W/got/$f || bad "GET /attest/$f"; done
STATUS=$(cat $W/got/report-status.txt 2>/dev/null)
say "report status: $STATUS"
[ "$STATUS" = ok ] && { get /attest/report.bin $W/got/report.bin || bad "GET report.bin"; }
while read -r kind path size hash; do
  [ "$kind" = output ] || continue
  t1=$(date +%s%N); get "$path" "$W/got/$(basename $path)" || { bad "GET $path"; continue; }
  say "fetched $path $(stat -c %s $W/got/$(basename $path)) bytes in $(( ($(date +%s%N) - t1) / 1000000 )) ms"
done < $W/got/manifest.txt
kill $QP 2>/dev/null; wait $QP 2>/dev/null; trap - EXIT
echo "--- manifest"; cat $W/got/manifest.txt

# ---- 7. checks: outputs
grep -q "^result ok$" $W/got/manifest.txt || bad "the manifest says: $(grep ^result $W/got/manifest.txt)"
grep -q "^output-missing " $W/got/manifest.txt && bad "the builder wrote no output: $(grep ^output-missing $W/got/manifest.txt)"
grep -q "^inputs $(stat -c %s $W/inputs.tar) sha256:$(sha256sum < $W/inputs.tar | cut -c1-64)$" $W/got/manifest.txt \
  && say "manifest inputs == the archive in the blob" || bad "manifest inputs != the archive in the blob"
while read -r kind path size hash; do
  [ "$kind" = output ] || continue
  f=$W/got/$(basename $path)
  [ "sha256:$(sha256sum < $f | cut -c1-64)" = "$hash" ] && [ "$(stat -c %s $f)" = "$size" ] \
    && say "$path: fetched bytes match the manifest" || bad "$path does not match the manifest"
done < $W/got/manifest.txt
if [ -z "${REF:-}" ]; then
  REF=$W/ref-sbcl-$OUTPUT; say "SBCL's build of $SCRIPT"
  env MODUS_SOURCE_COMMIT=$COMMIT MODUS_BUILD_ID=$BUILD_ID MODUS_FASL=0 $ENV "$OUT_VAR=$REF" \
    sbcl --dynamic-space-size 16384 --script $SCRIPT > $W/ref-build.log 2>&1 || bad "SBCL's build failed"
fi
if [ ! -s "$W/got/$OUTPUT" ]; then bad "no output: the round produced no $OUTPUT"
elif [ ! -s "$REF" ]; then bad "no SBCL reference to compare $OUTPUT with"
else cmp -s "$REF" "$W/got/$OUTPUT" && say "$OUTPUT == SBCL's build ($(sha256sum < $REF | cut -c1-64))" || bad "$OUTPUT differs from SBCL's build"
fi

# ---- 7. checks: the report
if [ -f $W/got/report.bin ]; then
  RD=$(python3 -c "import hashlib,sys;print(hashlib.sha512(open(sys.argv[1],'rb').read()).hexdigest())" $W/got/manifest.txt)
  mkdir -p $W/kds; rm -f $W/kds/*.pem
  python3 $TOOLS/test/snp/kds-fetch.py $W/got/report.bin $W/kds --cache ${VCEK_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/modus-vcek} > $W/kds.log 2>&1 || { cat $W/kds.log; bad "KDS fetch"; }
  python3 $TOOLS/test/snp/verify-report.py $W/got/report.bin --vcek $W/kds/vcek.pem --chain $W/kds/chain.pem \
      --measurement $MEAS --report-data $RD ${CHIP_ID:+--chip-id $CHIP_ID} > $W/verify.txt 2>&1 \
    && say "report: chains to AMD's ARK, signature good, MEASUREMENT == prediction, REPORT_DATA == SHA-512(manifest)${CHIP_ID:+, chip_id == CHIP_ID}" \
    || { bad "report verification"; cat $W/verify.txt; }
  sed 's/^/    /' $W/verify.txt | head -8
else
  bad "no report (status $STATUS)"
fi
[ $FAIL = 0 ] && echo PASS || echo FAIL; exit $FAIL
