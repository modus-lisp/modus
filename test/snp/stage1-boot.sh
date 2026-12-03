#!/bin/bash
# stage1-boot.sh BLOB [WORKDIR] -- the first-stage loader (scripts/snp-stage1.s, docs/snp-stage1.md)
# under VPSBG's measured-boot firmware, plain QEMU/TCG.  BLOB is what stage 1 is to start (the
# attested builder's UKI, .inputs and all); it sits on a FAT disk as \modus\stage2.efi.  Every case
# boots stage 1 as the -kernel UKI with the SEV hashes table QEMU would write for it (computed as
# sev-snp-measure computes it: test/snp/sev-hashes-table.py's construction) placed in guest memory
# at its GPA, so OVMF's own VerifyBlob passes the UKI and the command line exactly as under SEV.
#
#   good-embed     hash in the UKI's .cmdline, the blob on virtio-scsi (VPSBG's shape) -> the blob runs
#   tampered-embed same UKI, one byte of the blob flipped                        -> stage 1 halts
#   good-cmdline   hash as the command line (-append), .cmdline empty           -> the blob runs
#   wrong-cmdline  the command line names another hash                           -> stage 1 halts
#   no-cmdline     no command line and no .cmdline                              -> stage 1 halts
#   bad-cmdline    a command line that is not 64 hex digits                      -> stage 1 halts
#   no-disk        the hash, but no volume holds the blob                        -> stage 1 halts
# then prints the launch measurements VPSBG's firmware gives these UKIs (sev-snp-measure).
# SECS=240 per case (all in parallel); VPSBG_OVMF=path (default WORKDIR/OVMF_SEV_MEASUREDBOOT_4M.fd).
# Disk images go to /dev/shm and are removed at the end.  No network: QEMU gets -nic none.
set -u
BLOB=$(realpath "${1:?usage: stage1-boot.sh BLOB [WORKDIR]}"); W=${2:-$(mktemp -d)}; mkdir -p "$W"; W=$(cd "$W" && pwd)
T=$(cd "$(dirname "$0")" && pwd); TREE=$(cd "$T/../.." && pwd)
FW=${VPSBG_OVMF:-$W/OVMF_SEV_MEASUREDBOOT_4M.fd}
[ -f "$FW" ] || curl -sSfL -o "$FW" https://raw.githubusercontent.com/vpsbg/ovmf-measured-boot/main/OVMF_SEV_MEASUREDBOOT_4M.fd
[ "$(sha256sum < "$FW" | cut -c1-64)" = e4ac90be71f3b455922ebc7106c5630536bf67027de585e34319b0a42fcd716e ] || { echo "not VPSBG's firmware: $FW"; exit 2; }
SHM=$(mktemp -d /dev/shm/stage1.XXXXXX); trap 'rm -rf "$SHM"' EXIT

"$TREE/scripts/snp-stage1.sh" "$W/stage1.efi" || exit 2
H=$(sha256sum < "$BLOB" | cut -c1-64)
python3 - "$BLOB" "$SHM/tampered.efi" <<'PY' || exit 2
import sys
d = bytearray(open(sys.argv[1], 'rb').read()); at = len(d) // 2
d[at] ^= 0x01; open(sys.argv[2], 'wb').write(d)
print('tampered: byte %#x flipped' % at)
PY
HT=$(sha256sum < "$SHM/tampered.efi" | cut -c1-64)
printf 'ID=modus-stage1\nNAME="Modus SNP stage 1"\n' > "$W/osrel"
printf '%s' "$H" > "$W/cmdline-embed"; printf '%s' "$HT" > "$W/cmdline-embed-tampered"; : > "$W/cmdline-empty"
mkuki(){ python3 "$TREE/scripts/make-uki.py" "$W/stage1.efi" "$W/$1" "$W/osrel" "$W/$2" >/dev/null || exit 2; }
mkuki uki-embed.efi cmdline-embed; mkuki uki-embed-tampered.efi cmdline-embed-tampered; mkuki uki-plain.efi cmdline-empty
mkdisk(){  # name blob
  local img=$SHM/$1.img
  dd if=/dev/zero of="$img" bs=1M count=$(( $(stat -c %s "$2") / 1048576 + 16 )) status=none
  mformat -i "$img" :: && mmd -i "$img" ::/modus && mcopy -i "$img" "$2" ::/modus/stage2.efi || exit 2
}
mkdisk honest "$BLOB"; mkdisk tampered "$SHM/tampered.efi"
table(){ python3 -c "
import sys
from sevsnpmeasure.ovmf import OVMF
from sevsnpmeasure.sev_hashes import SevHashes
open(sys.argv[3], 'wb').write(SevHashes(sys.argv[2], None, sys.argv[4]).construct_table())
print(hex(OVMF(sys.argv[1]).sev_hashes_table_gpa()))" "$FW" "$W/$1" "$SHM/$2.bin" "$3"; }
SCSI(){ echo "-device virtio-scsi-pci,id=scsi0 -drive if=none,id=d0,format=raw,readonly=on,file=$SHM/$1.img -device scsi-hd,drive=d0"; }
BLK(){ echo "-drive if=virtio,format=raw,readonly=on,file=$SHM/$1.img"; }
run(){  # name uki append disk-args...
  local n=$1 k=$2 a=$3; shift 3
  local gpa; gpa=$(table "$k" "tab-$n" "$a") || exit 2
  timeout ${SECS:-240} qemu-system-x86_64 -M pc -m 1024 -smp 1 -display none -no-reboot -monitor none -nic none \
    -drive if=pflash,format=raw,readonly=on,file="$FW" -kernel "$W/$k" -append "$a" \
    -device loader,file="$SHM/tab-$n.bin",addr=$gpa,force-raw=on "$@" \
    -serial file:"$W/serial-$n.txt" 2>"$W/qemu-$n.txt"
  tr -d '\r' < "$W/serial-$n.txt" | strings > "$W/console-$n.txt"
}
run good-embed     uki-embed.efi '' $(SCSI honest) &
run tampered-embed uki-embed.efi '' $(SCSI tampered) &
run good-cmdline   uki-plain.efi "$H" $(BLK honest) &
run wrong-cmdline  uki-plain.efi "$HT" $(BLK honest) &
run no-cmdline     uki-plain.efi '' $(BLK honest) &
run bad-cmdline    uki-plain.efi "not-a-hash" $(BLK honest) &
run no-disk        uki-embed.efi '' &
wait

FAIL=0; ok(){ echo "ok   $*"; }; bad(){ echo "FAIL $*"; FAIL=1; }
c(){ cat "$W/console-$1.txt"; }
s1(){ c "$1" | grep -a 'stage1:' | sed 's/^/       /'; }
runs(){ c "$1" | grep -q MODUS-CL; }
echo "blob sha256 $H ($(stat -c %s "$BLOB") bytes); tampered $HT"
for n in good-embed good-cmdline; do
  if c $n | grep -q 'stage1: match' && runs $n; then ok "$n: the blob runs ($(c $n | grep -a -m1 'AB-INPUTS loader' || echo MODUS-CL))"
  else bad "$n: the blob did not run"; fi; s1 $n
done
expect_halt(){  # name reason
  if c $1 | grep -q "stage1: HALT: $2" && ! runs $1; then ok "$1: halted, nothing from the blob ($(stat -c %s "$W/serial-$1.txt") console bytes)"
  else bad "$1: expected 'HALT: $2' and no MODUS-CL"; fi; s1 $1
}
expect_halt tampered-embed 'hash mismatch'
expect_halt wrong-cmdline 'hash mismatch'
expect_halt no-cmdline 'no valid expected hash'
expect_halt bad-cmdline 'no valid expected hash'
expect_halt no-disk 'no blob'

M(){ ~/.local/bin/sev-snp-measure --mode snp --vcpus 1 --vcpu-family 25 --vcpu-model 1 --vcpu-stepping 1 \
       --guest-features 0x1 --ovmf "$FW" --kernel "$W/$1" --append "$2" 2>/dev/null; }
echo "launch measurements (VPSBG firmware, 1 vCPU, Milan, guest features 0x1):"
m1=$(M uki-embed.efi ''); m1b=$(M uki-embed.efi ''); m2=$(M uki-embed-tampered.efi '')
m3=$(M uki-plain.efi "$H"); m4=$(M uki-plain.efi "$HT"); m5=$(M uki-plain.efi '')
echo "  stage1 UKI, .cmdline = blob hash, no command line (VPSBG): $m1"
echo "  the same, computed again:                                   $m1b"
echo "  stage1 UKI, .cmdline = the tampered blob's hash:            $m2"
echo "  stage1 UKI, empty .cmdline, command line = blob hash:       $m3"
echo "  stage1 UKI, empty .cmdline, command line = tampered hash:   $m4"
echo "  stage1 UKI, empty .cmdline, no command line:                $m5"
[ "$m1" = "$m1b" ] && [ "$m1" != "$m2" ] && [ "$m3" != "$m4" ] && [ "$m3" != "$m5" ] && [ "$m1" != "$m3" ] \
  && ok "measurements: a function of stage 1 + the expected hash only; the blob's bytes are not an input" \
  || bad "measurements do not behave"
echo "  stage1.efi sha256 $(sha256sum < "$W/stage1.efi" | cut -c1-64); uki-embed sha256 $(sha256sum < "$W/uki-embed.efi" | cut -c1-64)"
[ $FAIL = 0 ] && echo PASS || echo FAIL; exit $FAIL
