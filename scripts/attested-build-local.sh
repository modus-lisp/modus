#!/bin/bash
# attested-build-local.sh -- one whole attested-builder round under local QEMU + OVMF (TCG):
#   1. the input archive (scripts/make-builder-input.py): this tree + build.conf;
#   2. the builder image (mvm/build-uefi-builder.lisp) and its UKI (scripts/make-uki.py), the
#      archive IN it as the section .inputs -- so the launch measurement covers the inputs;
#   3. boot it with -m 1024 as VPSBG's measured boot does -- the UKI as -kernel, an empty
#      command line, no disk (the image reads no file system), virtio-net (modern only)
#      behind QEMU user networking;
#   4. wait for it to serve;
#   5. fetch /attest/manifest.txt, report-status.txt, report.bin, log.txt, memmap.txt and
#      every output the manifest names, over a hostfwd on 127.0.0.1 (ephemeral port);
#   6. check each output against the manifest and against SBCL's build of the same tree;
#   7. check report_data == SHA-512(manifest) (TEST_PSP=1: the image's request is answered by
#      test/snp/fake-psp.py and the report's signature checked with its key);
#   and print the SNP launch measurement VPSBG's firmware will give this UKI (sev-snp-measure).
#
#   scripts/attested-build-local.sh WORKDIR
#   BUILDER=path.efi     use this builder image instead of building one
#   REF=path             SBCL's build of the output (else built here, ~3 min)
#   SCRIPT=mvm/build-generic-cli.lisp OUTPUT=modus-linux-x64   what the round builds
#   OUT_VAR=NAME         the variable SCRIPT takes its output path from (default: make-builder-input.py's
#                        choice for SCRIPT -- MODUS_WIN64_OUT for build-win64-cli, else MODUS_CLI_OUT, ...)
#   ENV="NAME=VALUE ..." more environment for SCRIPT, in build.conf and for SBCL's build (default:
#                        MODUS_NO_JIT=1 for build-web.lisp, which refuses to run without it)
#   INPUT_ARGS="..."     more arguments to make-builder-input.py (--repo NAME=PATH, --also PATH),
#                        the same for the VPS round
#   BOOT=kernel|disk     -kernel UKI (default) or the image as the disk's BOOTX64.EFI
#   TEST_PSP=1           answer the report request with a fake PSP (our own key)
#   VPSBG_OVMF=path      VPSBG's OVMF_SEV_MEASUREDBOOT_4M.fd (fetched and checked if unset)
#   MEM=1024 TIMEOUT=7200 (s)
# Nothing is left listening: QEMU is killed by PID at the end, the forward is 127.0.0.1 only.
set -u
W=${1:?usage: attested-build-local.sh WORKDIR}; mkdir -p "$W"; W=$(cd "$W" && pwd)
TREE=$(cd "$(dirname "$0")/.." && pwd); cd "$TREE"
SCRIPT=${SCRIPT:-mvm/build-generic-cli.lisp}; OUTPUT=${OUTPUT:-modus-linux-x64}
OUT_VAR=${OUT_VAR:-$(python3 scripts/make-builder-input.py - --script $SCRIPT --print-out-var)} || exit 2
case $SCRIPT in mvm/build-web.lisp) ENV=${ENV-MODUS_NO_JIT=1} ;; *) ENV=${ENV-} ;; esac
ENV_ARGS=(); for e in $ENV; do ENV_ARGS+=(--env "$e"); done
COMMIT=${MODUS_SOURCE_COMMIT:-$(git rev-parse HEAD)}; BUILD_ID=${MODUS_BUILD_ID:-$((16#${COMMIT:0:7}))}
FAIL=0; say(){ echo "== $*"; }; bad(){ echo "FAIL: $*"; FAIL=1; }
export TMPDIR=${TMPDIR:-$W/tmp}; mkdir -p "$TMPDIR"

# ---- 1. inputs
VMPCK=""; [ -n "${TEST_PSP:-}" ] && VMPCK=$(python3 -c "import os;print(os.urandom(32).hex())") && echo $VMPCK > $W/vmpck.hex
python3 scripts/make-builder-input.py $W/inputs.tar --script $SCRIPT --output $OUTPUT --out-var $OUT_VAR \
  --env MODUS_SOURCE_COMMIT=$COMMIT --env MODUS_BUILD_ID=$BUILD_ID "${ENV_ARGS[@]}" \
  --ip 10.0.2.15 --gw 10.0.2.2 --port 8000 ${VMPCK:+--test-vmpck $VMPCK} ${CENSUS:+--census} ${INPUT_ARGS:-} || exit 2
say "inputs $(stat -c %s $W/inputs.tar) bytes sha256 $(sha256sum < $W/inputs.tar | cut -c1-64)"

# ---- 2. the builder image and its UKI
if [ -z "${BUILDER:-}" ]; then
  BUILDER=$W/builder.efi
  say "building the builder image (~10 min)"
  MODUS_SOURCE_COMMIT=$COMMIT MODUS_BUILD_ID=$BUILD_ID MODUS_FASL=0 MODUS_CL_REPL_OUT=$BUILDER \
    sbcl --dynamic-space-size 16384 --script mvm/build-uefi-builder.lisp > $W/builder-build.log 2>&1 \
    || { tail -20 $W/builder-build.log; exit 2; }
fi
printf 'ID=modus\nNAME="Modus attested builder"\nVERSION_ID=%s\n' "${COMMIT:0:12}" > $W/osrel
: > $W/cmdline
python3 scripts/make-uki.py $BUILDER $W/builder-uki.efi $W/osrel $W/cmdline --inputs $W/inputs.tar >/dev/null || exit 2
say "builder $(sha256sum < $BUILDER | cut -c1-64)  uki $(sha256sum < $W/builder-uki.efi | cut -c1-64)"

# ---- the expected SNP launch measurement under VPSBG's measured-boot firmware
FW=${VPSBG_OVMF:-$W/OVMF_SEV_MEASUREDBOOT_4M.fd}
FW_SHA=e4ac90be71f3b455922ebc7106c5630536bf67027de585e34319b0a42fcd716e
[ -f "$FW" ] || curl -sSfL -o "$FW" https://raw.githubusercontent.com/vpsbg/ovmf-measured-boot/main/OVMF_SEV_MEASUREDBOOT_4M.fd
if [ "$(sha256sum < "$FW" | cut -c1-64)" = $FW_SHA ]; then
  MEAS=$(~/.local/bin/sev-snp-measure --mode snp --vcpus 1 --vcpu-family 25 --vcpu-model 1 --vcpu-stepping 1 \
         --guest-features 0x1 --ovmf "$FW" --kernel $W/builder-uki.efi --append '' 2>/dev/null)
  echo "$MEAS" > $W/expected-measurement.hex
  say "expected launch measurement (VPSBG measured boot, 1 vCPU, Milan): $MEAS"
else bad "VPSBG firmware sha256 is not $FW_SHA"; fi

# ---- 3. boot: the UKI (inputs inside) by -kernel, or as a disk's BOOTX64.EFI (BOOT=disk)
if [ "${BOOT:-kernel}" = disk ]; then
  ESP=$W/esp.img; SZ=$(( $(stat -c %s $W/builder-uki.efi) / 1048576 + 16 ))
  rm -f $ESP; dd if=/dev/zero of=$ESP bs=1M count=$SZ status=none
  mformat -i $ESP :: && mmd -i $ESP ::/EFI ::/EFI/BOOT && mcopy -i $ESP $W/builder-uki.efi ::/EFI/BOOT/BOOTX64.EFI || exit 2
  KARGS=(-drive format=raw,file=$ESP,if=virtio)
else KARGS=(-kernel $W/builder-uki.efi -append ''); fi
cp /usr/share/OVMF/OVMF_VARS_4M.fd $W/vars.fd
PORT=$(python3 -c "import socket;s=socket.socket();s.bind(('127.0.0.1',0));print(s.getsockname()[1])")
rm -f $W/serial.txt
qemu-system-x86_64 -M pc -m ${MEM:-1024} -smp 1 -display none -no-reboot -monitor none \
  -drive if=pflash,format=raw,readonly=on,file=/usr/share/OVMF/OVMF_CODE_4M.fd \
  -drive if=pflash,format=raw,file=$W/vars.fd \
  "${KARGS[@]}" \
  -netdev user,id=n0,hostfwd=tcp:127.0.0.1:$PORT-:8000 \
  -device virtio-net-pci,netdev=n0,disable-legacy=on \
  -serial file:$W/serial.txt &
QP=$!; echo $QP > $W/qemu.pid; T0=$(date +%s)
cleanup(){ kill $QP 2>/dev/null; wait $QP 2>/dev/null; }
trap cleanup EXIT
say "qemu pid $QP, results on 127.0.0.1:$PORT"

# ---- 4. wait
while kill -0 $QP 2>/dev/null; do
  grep -aq "AB-SERVING\|AB-NET no\|AB-NET failed\|AB-INPUTS none\|REPL-DIED\|AB-AUTORUN-DIED" $W/serial.txt 2>/dev/null && break
  (( $(date +%s) - T0 > ${TIMEOUT:-7200} )) && { bad "timed out"; break; }
  sleep 10
done
say "round reached serving after $(( $(date +%s) - T0 )) s"
tr -d '\r' < $W/serial.txt | grep -a "^AB" | grep -v "^AB-MEMMAP 0" | head -60
grep -aq AB-SERVING $W/serial.txt || { bad "the image is not serving"; exit 1; }

# ---- 5. fetch
get(){ curl -sS -f -m 600 -o "$2" "http://127.0.0.1:$PORT$1"; }
mkdir -p $W/got
for f in manifest.txt report-status.txt log.txt memmap.txt; do get /attest/$f $W/got/$f || bad "GET /attest/$f"; done
get / $W/got/index.txt || bad "GET /"
STATUS=$(cat $W/got/report-status.txt 2>/dev/null)
if [ "$STATUS" = test-psp-waiting ]; then
  get /attest/psp-request.bin $W/got/psp-request.bin || bad "GET psp-request"
  python3 test/snp/fake-psp.py keygen $W/psp >/dev/null
  MEAS_FAKE=${MEAS:-$(printf 'ab%.0s' $(seq 48))}
  python3 test/snp/fake-psp.py respond $W/vmpck.hex $W/got/psp-request.bin $W/got/psp-response.bin $MEAS_FAKE $W/psp/vcek-key.pem >/dev/null \
    || bad "the fake PSP refused the image's request"
  curl -sS -f -m 60 --data-binary @$W/got/psp-response.bin -H 'Content-Type: application/octet-stream' \
    http://127.0.0.1:$PORT/attest/psp-response.bin -o $W/got/post.txt || bad "POST psp-response"
  get /attest/report-status.txt $W/got/report-status.txt; STATUS=$(cat $W/got/report-status.txt)
fi
say "report status: $STATUS"
[ "$STATUS" = ok ] || [ "$STATUS" = test-psp ] && { get /attest/report.bin $W/got/report.bin || bad "GET report.bin"; }
while read -r kind path size hash; do
  [ "$kind" = output ] || continue
  t1=$(date +%s%N); get "$path" "$W/got/$(basename $path)" || { bad "GET $path"; continue; }
  say "fetched $path $(stat -c %s $W/got/$(basename $path)) bytes in $(( ($(date +%s%N) - t1) / 1000000 )) ms"
done < $W/got/manifest.txt
kill $QP 2>/dev/null; wait $QP 2>/dev/null; trap - EXIT
echo "--- manifest"; cat $W/got/manifest.txt

# ---- 6. outputs vs the manifest and vs SBCL
grep -q "^result ok$" $W/got/manifest.txt || bad "the manifest says: $(grep ^result $W/got/manifest.txt)"
grep -q "^inputs $(stat -c %s $W/inputs.tar) sha256:$(sha256sum < $W/inputs.tar | cut -c1-64)$" $W/got/manifest.txt \
  && say "manifest inputs == the archive in the UKI" || bad "manifest inputs != the archive in the UKI"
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
cmp -s "$REF" "$W/got/$OUTPUT" && say "$OUTPUT == SBCL's build ($(sha256sum < $REF | cut -c1-64))" || bad "$OUTPUT differs from SBCL's build"

# ---- 7. the report
if [ -f $W/got/report.bin ]; then
  RD=$(python3 -c "import hashlib,sys;print(hashlib.sha512(open(sys.argv[1],'rb').read()).hexdigest())" $W/got/manifest.txt)
  V=(python3 test/snp/verify-report.py $W/got/report.bin --report-data $RD)
  [ "$STATUS" = test-psp ] && V+=(--vcek $W/psp/vcek.pem)
  [ -n "${MEAS:-}" ] && V+=(--measurement $MEAS)
  "${V[@]}" > $W/verify.txt 2>&1 && say "report: report_data == SHA-512(manifest)$([ "$STATUS" = test-psp ] && echo ', signed by the fake PSP key')" \
    || { bad "report verification"; cat $W/verify.txt; }
else
  say "no report (status $STATUS): report_data check skipped"
fi
[ $FAIL = 0 ] && echo PASS || echo FAIL; exit $FAIL
