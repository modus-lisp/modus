#!/bin/bash
# sev-hashes-boot.sh UKI [WORKDIR] -- the firmware's own check of a measured-boot UKI, under plain
# QEMU/TCG: VPSBG's measured-boot OVMF (AmdSevX64) with the SEV hashes table QEMU would write for
# UKI (test/snp/sev-hashes-table.py) placed in guest memory by QEMU's generic loader at reset.
# With no SEV, QEMU writes no table itself; this one is computed exactly as sev-snp-measure (and
# so the launch measurement) computes it.  Four cases, each its own QEMU, 90 s each:
#   good     UKI, its table                 -> the image runs (its stub prints MODUS-CL, and the
#                                              builder reports AB-INPUTS loader step=10)
#   tampered one byte of UKI's .inputs section changed AFTER the table was computed, same table
#                                           -> nothing at all on the console: OVMF's VerifyBlob
#                                              found the hash different and CpuDeadLoop'd
#   no-table UKI, no table                  -> the firmware refuses -kernel (BdsDxe, no image)
#   shim     UKI and its table, plus an etc/boot/shim fw_cfg file the hashes table does not
#            cover (test/snp/tiny-efi.py)   -> REPORTED, not asserted: this firmware runs it
# VPSBG_OVMF=path (default WORKDIR/OVMF_SEV_MEASUREDBOOT_4M.fd, fetched and checked).
set -u
UKI=$(realpath "${1:?usage: sev-hashes-boot.sh UKI [WORKDIR]}"); W=${2:-$(mktemp -d)}; mkdir -p "$W"; W=$(cd "$W" && pwd)
T=$(cd "$(dirname "$0")" && pwd)
FW=${VPSBG_OVMF:-$W/OVMF_SEV_MEASUREDBOOT_4M.fd}
[ -f "$FW" ] || curl -sSfL -o "$FW" https://raw.githubusercontent.com/vpsbg/ovmf-measured-boot/main/OVMF_SEV_MEASUREDBOOT_4M.fd
[ "$(sha256sum < "$FW" | cut -c1-64)" = e4ac90be71f3b455922ebc7106c5630536bf67027de585e34319b0a42fcd716e ] || { echo "not VPSBG's firmware: $FW"; exit 2; }
GPA=$(python3 "$T/sev-hashes-table.py" "$FW" "$UKI" "$W/table.bin") || exit 2
# the tampered copy: one byte of .inputs (the first byte of the archive's first member's data)
python3 - "$UKI" "$W/tampered.efi" <<'PY' || exit 2
import struct, sys
d = bytearray(open(sys.argv[1], 'rb').read())
pe = struct.unpack_from('<I', d, 0x3C)[0]; n = struct.unpack_from('<H', d, pe + 6)[0]
t = pe + 24 + struct.unpack_from('<H', d, pe + 20)[0]
for i in range(n):
    e = t + 40 * i
    if d[e:e + 8] == b'.inputs\0':
        raw = struct.unpack_from('<I', d, e + 20)[0]
        at = raw + 512                       # build.conf's first byte
        print('tampering .inputs at file offset %#x: %r -> ' % (at, chr(d[at])), end='')
        d[at] ^= 0x20; print(repr(chr(d[at])))
        open(sys.argv[2], 'wb').write(d); break
else:
    sys.exit('no .inputs section in ' + sys.argv[1])
PY
python3 "$T/tiny-efi.py" "$W/shim.efi" "UNMEASURED SHIM RAN" || exit 2
LOADER="-device loader,file=$W/table.bin,addr=$GPA,force-raw=on"
run(){  # name kernel extra...
  local n=$1 k=$2; shift 2
  timeout ${SECS:-90} qemu-system-x86_64 -M pc -m 1024 -smp 1 -display none -no-reboot -monitor none \
    -drive if=pflash,format=raw,readonly=on,file="$FW" -kernel "$k" -append '' "$@" \
    -serial file:"$W/serial-$n.txt" 2>"$W/qemu-$n.txt"
  tr -d '\r' < "$W/serial-$n.txt" | strings > "$W/console-$n.txt"
}
run good "$UKI" $LOADER & run tampered "$W/tampered.efi" $LOADER & run no-table "$UKI" &
run shim "$UKI" $LOADER -fw_cfg name=etc/boot/shim,file="$W/shim.efi" & wait
FAIL=0; ok(){ echo "ok   $*"; }; bad(){ echo "FAIL $*"; FAIL=1; }
c(){ cat "$W/console-$1.txt"; }
echo "table at $GPA: kernel sha256 $(sha256sum < "$UKI" | cut -c1-64)"
c good | grep -q MODUS-CL && ok "good: the measured UKI runs ($(c good | grep -a -m1 'AB-INPUTS loader' || echo 'stub started'))" || bad "good: the measured UKI did not run"
[ ! -s "$W/console-tampered.txt" ] && ok "tampered: nothing ran ($(stat -c %s "$W/serial-tampered.txt") console bytes in ${SECS:-90} s: VerifyBlob's CpuDeadLoop)" \
  || bad "tampered: something ran: $(head -c 300 "$W/console-tampered.txt")"
! c no-table | grep -q MODUS-CL && ok "no-table: the firmware refused -kernel ($(c no-table | grep -a -m1 'No bootable' || echo no image))" || bad "no-table: the image ran"
if c shim | grep -q "UNMEASURED SHIM RAN"; then echo "NOTE shim: this firmware RAN an etc/boot/shim the hashes table does not cover, in place of the measured UKI"
else echo "NOTE shim: the unmeasured shim did not run"; fi
[ $FAIL = 0 ] && echo PASS || echo FAIL; exit $FAIL
