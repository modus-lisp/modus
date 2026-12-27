#!/bin/bash
# stage0-attested-build.sh WORKDIR -- ONE target of ONE release, built by the attested builder as an
# SEV-SNP guest under stage 0 on THIS host's SNP (kvm_amd sev_snp=Y, $QEMU), and verified.
#
#   B=DIR        the builder, as scripts/make-attested-builder.sh left it (stage0.rom, builder.blob,
#                builder.efi.layout, expected-measurement.hex): the same for every release
#   ARCHIVE=TAR  the release (scripts/make-release-archive.py); H = its SHA-256 goes to the guest as
#                HOST_DATA (sev-snp-guest host-data=), the archive itself over fw_cfg opt/modus/inputs
#   TARGET=NAME  which of the recipe's targets (fw_cfg opt/modus/target)
#   REF=PATH     SBCL's build of the target's output; the guest's output must equal it
#
# The guest: asks the PSP for a report to read HOST_DATA; refuses unless HOST_DATA is non-zero and
# == SHA-256 of its private copy of the archive; builds TARGET (it must be in the recipe); writes
# the manifest; asks for the report over SHA-512(manifest); erases every copy of the PSP keys and
# shows none is left; only then copies its results to memory it shares with the host, and halts.
# scripts/ab-results.py reads them there through QEMU's QMP socket (a unix socket in WORKDIR).
#
# Checks: the report chains to AMD's ARK (VCEK/ASK/ARK from KDS) and is signed; MEASUREMENT ==
# the builder's (predicted offline); HOST_DATA == H; REPORT_DATA == SHA-512(manifest); debug off;
# VMPL 0; chip_id == CHIP_ID; reported TCB >= MIN_TCB; and, as release-verify.py has it, the pinned policy and
# platform bits, and nothing of the chain on AMD's revocation list -- twice, by test/snp/verify-builder-report.lisp
# (cl-sev-snp) and test/snp/verify-report.py; the manifest's inputs == the archive and its target ==
# TARGET; each output == the manifest == REF.
#
# For the refusal checks (EXPECT=refuse: PASS only if the guest says AB-REFUSED, stops, and leaves
# no results; no report comes back):
#   HOST_DATA_HEX=64 hex    give the guest this HOST_DATA instead of H; NO_HOST_DATA=1: give none (zero)
#   FWCFG_INPUTS=PATH       put this file in opt/modus/inputs instead of ARCHIVE (H stays ARCHIVE's)
#   NO_INPUTS=1 / NO_TARGET=1
#
#   QEMU=... CPU=EPYC-Milan TIMEOUT=1800 (s) SNP_CPUS=96-127,224-255 (taskset -c)
#   CHIP_ID=HEX MIN_TCB=d517000000000004 (the report's reported_tcb u64, hex)
#   VCEK_CACHE=DIR   AMD's certificates, kept per chip_id and TCB (test/snp/kds-fetch.py)
set -u
W=${1:?usage: stage0-attested-build.sh WORKDIR}; mkdir -p "$W"; W=$(cd "$W" && pwd)
TOOLS=$(cd "$(dirname "$0")/.." && pwd)
B=$(cd "${B:?B=builder dir}" && pwd); ARCHIVE=${ARCHIVE:?ARCHIVE=release.tar}; TARGET=${TARGET:?TARGET=name}
SNP_CPUS=${SNP_CPUS:-96-127,224-255}; MIN_TCB=${MIN_TCB:-d517000000000004}
# this host, an EPYC 7C13 (the chip the reports must name; release-round.sh has the same default)
CHIP_ID=${CHIP_ID:-b081501a3d2844f1b52bbfed551b50f29704af6feebd05183ccebaefe404d7706ab3060432cf176ba33a2632eb74272ff92f64c47289f113052658472f4d96d6}
QEMU=${QEMU:-/mnt/data-fast/claude/qemu-snp/build/qemu-system-x86_64}; CPU=${CPU:-EPYC-Milan}
EXPECT=${EXPECT:-build}
FAIL=0; say(){ echo "== $*"; }; bad(){ echo "FAIL: $*"; FAIL=1; }

python3 $TOOLS/scripts/snp-stage0-blob.py release-rom $B/stage0.rom $B/builder.blob || exit 2
H=$(sha256sum < "$ARCHIVE" | cut -c1-64)
MEAS=$(cat $B/expected-measurement.hex)
MEM=$(python3 $TOOLS/scripts/snp-stage0-blob.py ram-mb $B/builder.efi.layout) || exit 2
HD=${HOST_DATA_HEX:-$H}
HDARG=""; [ -z "${NO_HOST_DATA:-}" ] && HDARG=",host-data=$(python3 -c "import base64,sys;print(base64.b64encode(bytes.fromhex(sys.argv[1])).decode())" $HD)"
say "release $ARCHIVE $(stat -c %s $ARCHIVE) bytes, H $H"
say "target $TARGET; HOST_DATA given: $([ -n "${NO_HOST_DATA:-}" ] && echo none || echo $HD); expect $EXPECT"
say "builder measurement $MEAS, guest RAM $MEM MB"
printf '%s' "$TARGET" > $W/target.txt
FW=(-fw_cfg name=opt/modus/blob,file=$B/builder.blob)
[ -z "${NO_INPUTS:-}" ] && FW+=(-fw_cfg name=opt/modus/inputs,file=${FWCFG_INPUTS:-$ARCHIVE})
[ -z "${NO_TARGET:-}" ] && FW+=(-fw_cfg name=opt/modus/target,file=$W/target.txt)

rm -rf $W/got $W/qmp.sock; rm -f $W/serial.txt; : > $W/serial.txt
taskset -c $SNP_CPUS "$QEMU" -accel kvm -machine q35,confidential-guest-support=sev0 \
  -object sev-snp-guest,id=sev0,cbitpos=51,reduced-phys-bits=1$HDARG -cpu $CPU -smp 1 -m $MEM \
  -bios $B/stage0.rom "${FW[@]}" \
  -nodefaults -display none -no-reboot -monitor none \
  -qmp unix:$W/qmp.sock,server=on,wait=off \
  -serial file:$W/serial.txt > $W/qemu.log 2>&1 &
QP=$!; echo $QP > $W/qemu.pid; T0=$(date +%s)
cleanup(){ kill $QP 2>/dev/null; wait $QP 2>/dev/null; rm -f $W/qmp.sock; }
trap cleanup EXIT
say "qemu pid $QP (host CPUs $SNP_CPUS)"
while kill -0 $QP 2>/dev/null; do
  grep -aq "AB-STOP\|GUEST-STOPPED\|HALT" $W/serial.txt 2>/dev/null && break
  (( $(date +%s) - T0 > ${TIMEOUT:-1800} )) && { bad "timed out"; break; }
  sleep 5
done
sleep 2
say "guest stopped waiting after $(( $(date +%s) - T0 )) s"
tr -d '\r' < $W/serial.txt | grep -a "^stage0\|^snp-stage0\|^AB\|^GUEST" | grep -v "^AB-MEMMAP 0" | head -80

if [ "$EXPECT" = refuse ]; then
  grep -aq "^AB-REFUSED" $W/serial.txt && say "refused: $(grep -a -m1 '^AB-REFUSED' $W/serial.txt | tr -d '\r')" || bad "no AB-REFUSED"
  grep -aq "^AB-STOP" $W/serial.txt && say "stopped (halted for good)" || bad "no AB-STOP"
  grep -aq "AB-REPORT \|AB-RESULTS\|AB: building" $W/serial.txt && bad "it built, reported or published" \
    || say "no build, no report over a manifest"
  python3 $TOOLS/scripts/ab-results.py $W/qmp.sock $B/builder.efi.layout $W/got > $W/fetch.txt 2>&1; [ $? = 3 ] \
    && say "no results in the shared region" || { bad "the results region is not empty"; cat $W/fetch.txt; }
  [ $FAIL = 0 ] && echo PASS || echo FAIL; exit $FAIL
fi
grep -aq "^AB-STOP" $W/serial.txt || { bad "the guest did not finish"; cat $W/qemu.log; exit 1; }

# ---- the results, out of the guest's memory (each checked against the region's header)
t1=$(date +%s%N)
python3 $TOOLS/scripts/ab-results.py $W/qmp.sock $B/builder.efi.layout $W/got > $W/fetch.txt 2>&1 || { bad "no results"; cat $W/fetch.txt; exit 1; }
say "read $(wc -l < $W/fetch.txt) files from the guest in $(( ($(date +%s%N) - t1) / 1000000 )) ms"
STATUS=$(cat $W/got/report-status.txt 2>/dev/null)
say "report status: $STATUS"
cleanup; trap - EXIT
echo "--- manifest"; cat $W/got/manifest.txt

# ---- checks: the manifest and the outputs
grep -q "^result ok$" $W/got/manifest.txt || bad "the manifest says: $(grep ^result $W/got/manifest.txt)"
grep -q "^output-missing " $W/got/manifest.txt && bad "the builder wrote no output: $(grep ^output-missing $W/got/manifest.txt)"
grep -q "^inputs $(stat -c %s $ARCHIVE) sha256:$H$" $W/got/manifest.txt \
  && say "manifest inputs == the release archive" || bad "manifest inputs != the release archive"
grep -q "^host-data $H$" $W/got/manifest.txt && say "manifest host-data == H" || bad "manifest host-data != H"
grep -q "^target $TARGET$" $W/got/manifest.txt && say "manifest target == $TARGET" || bad "manifest target != $TARGET"
OUTPUT=
while read -r kind path size hash; do
  [ "$kind" = output ] || continue
  f=$W/got/$(basename $path); OUTPUT=$(basename $path)
  [ "sha256:$(sha256sum < $f | cut -c1-64)" = "$hash" ] && [ "$(stat -c %s $f)" = "$size" ] \
    && say "$path: the bytes match the manifest" || bad "$path does not match the manifest"
done < $W/got/manifest.txt
if [ -z "$OUTPUT" ] || [ ! -s "$W/got/$OUTPUT" ]; then bad "no output"
elif [ -z "${REF:-}" ] || [ ! -s "$REF" ]; then bad "no SBCL reference to compare $OUTPUT with"
else cmp -s "$REF" "$W/got/$OUTPUT" && say "$OUTPUT == SBCL's build ($(sha256sum < $REF | cut -c1-64))" || bad "$OUTPUT differs from SBCL's build"
fi

# ---- checks: the report, twice
if [ -f $W/got/report.bin ]; then
  RD=$(python3 -c "import hashlib,sys;print(hashlib.sha512(open(sys.argv[1],'rb').read()).hexdigest())" $W/got/manifest.txt)
  mkdir -p $W/kds; rm -f $W/kds/*.pem $W/kds/crl.der
  python3 $TOOLS/test/snp/kds-fetch.py $W/got/report.bin $W/kds --cache ${VCEK_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/modus-vcek} > $W/kds.log 2>&1 || { cat $W/kds.log; bad "KDS fetch"; }
  pin(){ awk -v k=$1 '$1 == k { print $2 }' $TOOLS/scripts/release-pins.txt; }
  curl -sSf --retry 5 -o $W/kds/crl.der https://kdsintf.amd.com/vcek/v1/Milan/crl || bad "AMD's revocation list"
  python3 $TOOLS/test/snp/verify-report.py $W/got/report.bin --vcek $W/kds/vcek.pem --chain $W/kds/chain.pem \
      --policy $(pin policy) --platform-bits $(pin platform-bits) --crl $W/kds/crl.der \
      --measurement $MEAS --report-data $RD --host-data $H --min-tcb $MIN_TCB --chip-id $CHIP_ID \
      --ark-sha256 $(pin ark) > $W/verify.txt 2>&1 \
    && say "verify-report.py: PASS" || { bad "verify-report.py"; cat $W/verify.txt; }
  sbcl --script $TOOLS/test/snp/verify-builder-report.lisp $W/got/report.bin $W/got/manifest.txt \
      $W/kds/vcek.pem $W/kds/chain.pem $MEAS $H $CHIP_ID $MIN_TCB > $W/verify-cl.txt 2>&1 \
    && say "verify-builder-report.lisp (cl-sev-snp): PASS" || { bad "verify-builder-report.lisp"; cat $W/verify-cl.txt; }
  sed 's/^/    /' $W/verify-cl.txt
else
  bad "no report (status $STATUS)"
fi
[ $FAIL = 0 ] && echo PASS || echo FAIL; exit $FAIL
