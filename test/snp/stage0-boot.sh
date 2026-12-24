#!/bin/sh
# stage0-boot.sh [WORKDIR] -- boot scripts/snp-stage0.lisp's ROM in plain QEMU (no SEV) and check
# that it runs the blob it was built for and nothing else.  Every case must end the way it says:
# the test payload exits QEMU through isa-debug-exit (status 33); a halt prints its line and
# stops, and the harness kills that QEMU (by its own PID) once the line is there.
set -e
here=$(cd "$(dirname "$0")/../.." && pwd)
work=${1:-$(mktemp -d)}
mkdir -p "$work"; cd "$work"
QEMU=${QEMU:-qemu-system-x86_64}
kvm=; [ -w /dev/kvm ] && kvm=kvm
pass=0; fail=0

sh "$here/scripts/snp-stage0.sh" --payload payload.bin
sh "$here/scripts/snp-stage0.sh" payload.bin good.rom

# boot NAME ROM ACCEL EXPECT [fw_cfg args...]: EXPECT is a fixed string the serial log must hold
boot() {
  name=$1 rom=$2 accel=$3 expect=$4; shift 4
  log=$name.log; : > "$log"
  "$QEMU" -accel "$accel" -machine q35 -m 512 -nodefaults -display none -no-reboot \
      -bios "$rom" -serial "file:$log" -device isa-debug-exit,iobase=0xf4,iosize=4 "$@" &
  pid=$!; t=0
  while kill -0 $pid 2>/dev/null && [ $t -lt 600 ]; do
    grep -q -e 'HALT' -e 'payload: done' "$log" 2>/dev/null && break
    sleep 0.2; t=$((t + 1))
  done
  sleep 0.3; kill $pid 2>/dev/null || true; wait $pid 2>/dev/null || true
  if grep -qF "$expect" "$log"; then
    pass=$((pass + 1)); echo "PASS $name ($accel): $(grep -e HALT -e 'payload: hash' -e 'payload: done' "$log" | head -1)"
  else
    fail=$((fail + 1)); echo "FAIL $name ($accel): wanted '$expect'"; sed 's/^/    /' "$log"
  fi
}

blob() { echo "-fw_cfg name=opt/modus/blob,file=$1"; }

# the payload runs its AES-256-GCM known-answer test where the CPU has AES-NI (TCG's `max',
# KVM's `host'), and says it skipped it where it has not (TCG's default qemu64)
boot honest-tcg good.rom tcg "payload: AES-256-GCM known answer: ok" -cpu max $(blob payload.bin)
[ -n "$kvm" ] && boot honest-kvm good.rom kvm "payload: AES-256-GCM known answer: ok" -cpu host $(blob payload.bin)
boot honest-pc good.rom tcg "payload: done" -machine pc $(blob payload.bin)
boot honest-noaes good.rom tcg "payload: no AES-NI, AES-GCM not run" $(blob payload.bin)
# control: one byte of the expected ciphertext changed (and a ROM for that blob), so the
# known-answer test must fail
python3 -c "
import sys; b = bytearray(open(sys.argv[1], 'rb').read())
i = b.find(bytes.fromhex('e3d71445e3330b09')); assert i > 0; b[i + 20] ^= 1
open(sys.argv[2], 'wb').write(b)" payload.bin katbad.bin
sh "$here/scripts/snp-stage0.sh" katbad.bin katbad.rom
boot kat-control katbad.rom tcg "payload: AES-256-GCM known answer: FAIL" -cpu max $(blob katbad.bin)

cp payload.bin flipped.bin
printf '\001' | dd of=flipped.bin bs=1 seek=300 conv=notrunc 2>/dev/null
boot flipped good.rom tcg "HALT: hash mismatch -- code 04" $(blob flipped.bin)

boot missing good.rom tcg "HALT: no opt/modus/blob -- code 02"
boot wrong-name good.rom tcg "HALT: no opt/modus/blob -- code 02" -fw_cfg name=opt/modus/blob2,file=payload.bin
: > empty.bin
boot empty good.rom tcg "HALT: no opt/modus/blob -- code 02" $(blob empty.bin)

truncate -s $((0x6000000 + 1)) toobig.bin
boot too-big good.rom tcg "HALT: blob larger than 96 MB -- code 03" $(blob toobig.bin)

# a blob at exactly the cap, the payload at its start: 96 chunks through the bounce buffer
big=${kvm:-tcg}
cp payload.bin cap.bin
head -c $((0x6000000 - $(stat -c %s payload.bin))) /dev/urandom >> cap.bin
sh "$here/scripts/snp-stage0.sh" cap.bin cap.rom
boot at-cap cap.rom "$big" "payload: blob size 0000000006000000" $(blob cap.bin)
boot at-cap-flipped cap.rom "$big" "HALT: hash mismatch" $(blob flipped.bin)
# the same 96 MB with its LAST byte changed: the whole file is hashed, not a prefix
cp cap.bin cap2.bin
printf '\377' | dd of=cap2.bin bs=1 seek=$((0x6000000 - 1)) conv=notrunc 2>/dev/null
cmp -s cap.bin cap2.bin && printf '\376' | dd of=cap2.bin bs=1 seek=$((0x6000000 - 1)) conv=notrunc 2>/dev/null
boot at-cap-lastbyte cap.rom "$big" "HALT: hash mismatch" $(blob cap2.bin)

# the #GP path: a CPU that faults on the SEV_STATUS read (here: another MSR number, which KVM
# refuses; TCG reads every unknown MSR as 0, so this case needs KVM)
if [ -n "$kvm" ]; then
  SNP_STAGE0_TEST_STATUS_MSR=DEAD0001 sh "$here/scripts/snp-stage0.sh" payload.bin gp.rom
  boot gp-path gp.rom kvm "payload: done" $(blob payload.bin)
fi

# `no SEV' is believed only where no PSP filled in the CPUID page: under SNP the hypervisor could
# inject the #GP that says it.  A count there (what an SNP guest would find) and a SEV_STATUS of 0,
# or a fault on reading it: the ROM must stop before its first character.
silent() {
  name=$1 rom=$2 accel=$3 at=$4 want=$5; log=$name.log; : > "$log"
  "$QEMU" -accel "$accel" -machine q35 -m 512 -nodefaults -display none -no-reboot -bios "$rom" \
      -serial "file:$log" -device isa-debug-exit,iobase=0xf4,iosize=4 $(blob payload.bin) \
      -device loader,addr=$at,data=64,data-len=4 & pid=$!
  sleep 8; kill $pid 2>/dev/null || true; wait $pid 2>/dev/null || true
  if [ "$want" = "$([ -s "$log" ] && echo runs || echo silent)" ]; then
    pass=$((pass + 1)); echo "PASS $name ($accel): $want"
  else fail=$((fail + 1)); echo "FAIL $name ($accel): wanted $want"; fi
}
silent no-sev-but-psp-page good.rom tcg 0x810000 silent
silent no-sev-control good.rom tcg 0x812000 runs
[ -n "$kvm" ] && silent gp-but-psp-page gp.rom kvm 0x810000 silent
[ -n "$kvm" ] && silent gp-control gp.rom kvm 0x812000 runs

# the SNP path on a plain machine: SEV_STATUS reads 7, the CPUID page holds one entry, and the
# hypervisor (GHCB MSR protocol + IOIO through the GHCB page) and PVALIDATE are simulated in the
# ROM (scripts/snp-stage0.lisp SIM-ROUTINES).  It checks the requests stage 0 makes: 512 pages
# made shared, then one PSC-private + one PVALIDATE per 4 KB page of the blob, and every serial
# byte through the GHCB.  What it cannot check is anything the real PSP or CPU does.
SNP_STAGE0_TEST_SIMULATE_SNP=1 sh "$here/scripts/snp-stage0.sh" payload.bin sim.rom
pages=$(printf '%016x' $(( ($(stat -c %s payload.bin) + 4095) / 4096 )))
boot sim-honest sim.rom tcg "PSC shared 0000000000000200, PSC private $pages, PVALIDATE $pages" $(blob payload.bin)
boot sim-honest-runs sim.rom tcg "C-bit mask 0008000000000000" $(blob payload.bin)
boot sim-flipped sim.rom tcg "terminate, code 04" $(blob flipped.bin)
boot sim-missing sim.rom tcg "terminate, code 02"
SNP_STAGE0_TEST_SIMULATE_SNP=1 sh "$here/scripts/snp-stage0.sh" cap.bin simcap.rom
boot sim-at-cap simcap.rom "$big" "PSC private 0000000000006000, PVALIDATE 0000000000006000" $(blob cap.bin)

# other fw_cfg files around it (the directory is scanned, not indexed)
boot crowded good.rom tcg "payload: done" -fw_cfg name=opt/modus/blo,string=x \
     -fw_cfg name=opt/modus/blobb,string=y $(blob payload.bin) -fw_cfg name=opt/zz,string=z

rm -f cap.bin cap2.bin toobig.bin
echo "stage0-boot: $pass passed, $fail failed (in $work)"
[ $fail -eq 0 ]
