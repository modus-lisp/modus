#!/bin/bash
# stage0-cpuid-count.sh [WORKDIR] -- on an SNP host: stage 0 against a CPUID page and page tables that
# are not what they should be.  The CPUID page is the HOST's: the PSP checks the entries in it, not that
# there are any, and leaves its contents out of the measurement.  (test/snp/snp-count0-preload.c plays
# that host, inside our QEMU process.)
#   count-as-is     the preload sets the COUNT QEMU had: the control, the payload runs to its end
#   count-0         the PSP takes the page; the release ROM must halt before its first character
#   count-65        more than there are: the PSP itself refuses to launch it
#   no-cbit-work    a TEST ROM whose page tables lack the C-bit on stage 0's work area: the C-bit check
#                   must end the guest (terminate, code 0A) before its first character
#   no-cbit         a TEST ROM with no C-bit at all: it does not get as far as the check, since the far
#                   jump finds no code descriptor in a GDT it now reads from shared memory; the CPU
#                   shuts down.  (A host that supplied a GDT there would meet the check.)
set -u
here=$(cd "$(dirname "$0")/../.." && pwd); W=${1:-$(mktemp -d)}; mkdir -p "$W"; cd "$W" || exit 2
QEMU=${QEMU:-/mnt/data-fast/claude/qemu-snp/build/qemu-system-x86_64}; CPU=${CPU:-EPYC-Milan}; fail=0
sh "$here/scripts/snp-stage0.sh" --payload payload.bin >/dev/null || exit 2
sh "$here/scripts/snp-stage0.sh" payload.bin release.rom >/dev/null || exit 2
sh "$here/scripts/snp-stage0.sh" --test-no-cbit payload.bin nocbit.rom >/dev/null || exit 2
sh "$here/scripts/snp-stage0.sh" --test-no-cbit-work payload.bin nocbit-work.rom >/dev/null || exit 2
cc -shared -fPIC -Wall -o count.so "$here/test/snp/snp-count0-preload.c" -ldl || exit 2
run() {   # run NAME ROM COUNT|- SECONDS: the serial log in NAME.log, QEMU's words in NAME.qemu
  : > $1.log
  ( unset SNP_TEST_COUNT; [ "$3" = - ] || export SNP_TEST_COUNT=$3; export LD_PRELOAD=$W/count.so
    exec "$QEMU" -accel kvm -machine q35,confidential-guest-support=sev0 \
      -object sev-snp-guest,id=sev0,cbitpos=51,reduced-phys-bits=1 -cpu $CPU -smp 1 -m 512 -bios $2 \
      -fw_cfg name=opt/modus/blob,file=payload.bin -nodefaults -display none -no-reboot -serial file:$1.log ) > $1.qemu 2>&1 &
  local q=$! t=0; while kill -0 $q 2>/dev/null && [ $t -lt $(($4 * 5)) ]; do sleep 0.2; t=$((t + 1)); done
  ENDED=$(kill -0 $q 2>/dev/null && echo running || echo exited); kill $q 2>/dev/null; wait $q 2>/dev/null
  sed 's/^/      QEMU: /' $1.qemu | grep -v "terminating on signal" | head -3; }
ok() { echo "PASS $*"; }; no() { echo "FAIL $*"; fail=1; }
run plain-launch release.rom - 30
grep -q "payload: done" plain-launch.log && ok "the release ROM runs the payload" || no "the release ROM did not run"
run count-0 release.rom 0 20
[ ! -s count-0.log ] && grep -q "COUNT was .* with 0: ret 0, firmware error 0" count-0.qemu \
  && ok "count-0: the PSP launched it, stage 0 stopped ($ENDED), silent" || no "count-0"
N=$(sed -n 's/.*COUNT was \([0-9]*\),.*/\1/p' count-0.qemu | head -1)
run count-as-is release.rom ${N:-0} 30
grep -q "payload: done" count-as-is.log && ok "count-as-is ($N): the preload alone changes nothing" || no "count-as-is"
run count-65 release.rom 65 20
[ ! -s count-65.log ] && grep -q "with 65: ret -1" count-65.qemu && ok "count-65: the PSP refused the launch" || no "count-65"
run no-cbit-work nocbit-work.rom - 20
[ ! -s no-cbit-work.log ] && grep -q "GHCB MSR 0xaa100" no-cbit-work.qemu \
  && ok "no-cbit-work: the C-bit check terminated it, set A code 0A, silent" || no "no-cbit-work: $ENDED"
run no-cbit nocbit.rom - 20
[ ! -s no-cbit.log ] && grep -q "the CPU shut down\|GHCB MSR 0xaa100" no-cbit.qemu && ok "no-cbit: silent, over" || no "no-cbit: $ENDED"
[ $fail = 0 ] && echo PASS || { echo FAIL; exit 1; }
