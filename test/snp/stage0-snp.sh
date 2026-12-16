#!/bin/sh
# stage0-snp.sh [WORKDIR] -- boot scripts/snp-stage0.lisp's ROM as a REAL SEV-SNP guest (an
# SNP host: kvm_amd sev_snp=Y and QEMU >= 9.1, $QEMU) and check what the PSP says about it:
#   1. the test payload asks the PSP for an attestation report through the GHCB (VMPCK0,
#      AES-256-GCM) and prints it; the report is read back off the serial log;
#   2. its MEASUREMENT equals the prediction for that ROM, from scripts/snp-stage0-measure.py
#      and from sev-snp-measure (--vcpus 1 --vcpu-type EPYC-Milan);
#   3. REPORT_DATA is the payload's fixed user_data, and the signature chains to AMD
#      (test/snp/verify-report.py, VCEK and ASK/ARK fetched from AMD KDS by kds-fetch.py);
#   4. control: a ROM for another blob (the payload plus one zero byte) is measured
#      differently, and that report's measurement equals ITS prediction too;
#   5. control: the report with one measurement byte changed fails the signature check.
# The QEMU processes are this script's own, killed by PID.
set -e
here=$(cd "$(dirname "$0")/../.." && pwd)
work=${1:-$(mktemp -d)}; mkdir -p "$work"; cd "$work"
QEMU=${QEMU:-/mnt/data-fast/claude/qemu-snp/build/qemu-system-x86_64}
CPU=${CPU:-EPYC-Milan}
ok() { echo "PASS $*"; }
die() { echo "FAIL $*"; exit 1; }
user_data=$(python3 -c "print(b'modus snp-stage0 payload: attestation report request'.ljust(64, b'\0').hex())")

snp_boot() {   # snp_boot ROM BLOB LOG
  : > "$3"
  "$QEMU" -accel kvm -machine q35,confidential-guest-support=sev0 \
      -object sev-snp-guest,id=sev0,cbitpos=51,reduced-phys-bits=1 -cpu "$CPU" -smp 1 -m 512 \
      -bios "$1" -fw_cfg "name=opt/modus/blob,file=$2" -nodefaults -display none -no-reboot \
      -serial "file:$3" > "$3.qemu" 2>&1 &
  pid=$!; t=0
  while kill -0 $pid 2>/dev/null && [ $t -lt 300 ]; do
    grep -q -e 'HALT' -e 'payload: done' "$3" 2>/dev/null && break
    sleep 0.2; t=$((t + 1))
  done
  sleep 0.3; kill $pid 2>/dev/null || true; wait $pid 2>/dev/null || true
  grep -q 'payload: done' "$3" || { sed 's/^/    /' "$3" "$3.qemu"; die "$1: the payload did not finish"; }
  grep '^report: ' "$3" | cut -c9- | tr -d '\r\n' | xxd -r -p > "$3.report"
  [ "$(stat -c %s "$3.report")" = 1184 ] || { sed 's/^/    /' "$3"; die "$1: no 1184-byte report"; }
}
measured() { od -An -tx1 -j $((0x90)) -N48 "$1" | tr -d ' \n'; }
predict() {
  rm -f vmsa*.bin
  m1=$(sev-snp-measure --mode snp --vcpus 1 --vcpu-type "$CPU" --ovmf "$1" --dump-vmsa)
  m2=$(python3 "$here/scripts/snp-stage0-measure.py" "$1" vmsa0.bin | tail -1)
  [ "$m1" = "$m2" ] || die "$1: the two predictions differ: $m1 vs $m2"
  echo "$m1"
}

sh "$here/scripts/snp-stage0.sh" --payload payload.bin
sh "$here/scripts/snp-stage0.sh" payload.bin stage0.rom
snp_boot stage0.rom payload.bin snp.log
grep -q "SEV_STATUS 0000000000000007" snp.log && ok "SEV_STATUS 7 (SEV, SEV-ES, SNP)" || die "not an SNP guest"
grep -q "AES-256-GCM known answer: ok" snp.log && ok "AES-256-GCM known answer, in the guest" || die "known answer"
grep -q "SNP_GUEST_REQUEST exit_info_2 0000000000000000" snp.log && ok "SNP_GUEST_REQUEST answered" \
  || die "guest request: $(grep exit_info_2 snp.log)"
grep -q "response authenticated, status 0000000000000000" snp.log \
  && ok "response tag checked in the guest, status 0" || die "response"
want=$(predict stage0.rom); got=$(measured snp.log.report)
echo "    predicted $want"; echo "    measured  $got"
[ "$want" = "$got" ] && ok "the PSP's measurement equals the prediction" || die "measurement differs"

mkdir -p kds
python3 "$here/test/snp/kds-fetch.py" snp.log.report kds > kds.log 2>&1 || { cat kds.log; die "KDS fetch"; }
python3 "$here/test/snp/verify-report.py" snp.log.report --vcek kds/vcek.pem --chain kds/chain.pem \
    --measurement "$want" --report-data "$user_data" > verify.log \
  && ok "verify-report.py: chain to the ARK, signature, measurement, report_data" \
  || { cat verify.log; die "verify-report.py"; }
sed 's/^/    /' verify.log | head -3

cp snp.log.report flipped.report
printf '\001' | dd of=flipped.report bs=1 seek=$((0x90)) conv=notrunc 2>/dev/null
python3 "$here/test/snp/verify-report.py" flipped.report --vcek kds/vcek.pem --chain kds/chain.pem >/dev/null \
  && die "control: a changed report verified" || ok "control: one changed byte fails the signature"

cp payload.bin other.bin; printf '\000' >> other.bin
sh "$here/scripts/snp-stage0.sh" other.bin other.rom
snp_boot other.rom other.bin other.log
want2=$(predict other.rom); got2=$(measured other.log.report)
[ "$want2" != "$want" ] || die "control: two blobs, one prediction"
[ "$want2" = "$got2" ] && ok "control: another blob's ROM measures $got2, as predicted" \
  || die "control: another ROM: predicted $want2, measured $got2"
echo "stage0-snp: all passed (in $work)"
