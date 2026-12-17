#!/bin/sh
# uefi-disk.sh EFI CORE OUT [SECTORS [BEFORE]] -- a GPT disk that boots a bare x64 UEFI image: one
# FAT32 EFI System Partition (at sector 2048) holding \EFI\BOOT\BOOTX64.EFI and, when CORE is not
# empty, \CORE.BIN (boot/boot-uefi-x64.lisp's stub reads it to 0x20000000 and the image restores
# it).  With a CORE, BOOTX64.EFI is boot/efi-first's small loader and EFI is \MODUS.EFI beside
# \MODUS.SUM, a check word for each megabyte of both files: two Apple firmwares said success for a
# 36.7 MB BOOTX64.EFI and left its end unread.
# The partition is 120 MB, or larger when the two files need it, and the FAT is made the
# partition's size: formatted to the end of the image instead, it put a big core's clusters past
# the partition, where mtools read them back but the firmware (whose volume ends with the
# partition) failed the Read and the desk started without its core.  SECTORS (default: the
# partition's end) sizes the disk, so a region after the partition can be kept for a desk's log
# and command channel (vessel src/t420.lisp); BEFORE, when given, is that region's first sector,
# and a partition reaching it is an error.  Every file is read back and compared.
# make-uefi-usb.sh's recipe; needs sfdisk and mtools.
set -e
EFI=$1 CORE=$2 OUT=$3 SECTORS=${4:-0} BEFORE=${5:-0}
O=1048576
CORE_BYTES=0
[ -z "$CORE" ] || CORE_BYTES=$(stat -c %s "$CORE")
# the files, rounded up to MB, and 8 MB (SPARE_MB) for the FAT's own sectors and slack
PART_MB=$(( ($(stat -c %s "$EFI") + CORE_BYTES + 1048575) / 1048576 + ${SPARE_MB:-8} ))
[ "$PART_MB" -ge 120 ] || PART_MB=120
# SECTORS without BEFORE: nothing is kept past the partition, so it takes the disk but its last MB
if [ "$SECTORS" -gt 0 ] && [ "$BEFORE" -eq 0 ] && [ $(( SECTORS / 2048 - 2 )) -gt "$PART_MB" ]; then
  PART_MB=$(( SECTORS / 2048 - 2 )); PAST=2
fi
PART_SEC=$(( PART_MB * 2048 ))
if [ "$BEFORE" -gt 0 ] && [ $(( 2048 + PART_SEC )) -gt "$BEFORE" ]; then
  echo "uefi-disk: the EFI System Partition ($PART_MB MB) ends at sector $(( 2048 + PART_SEC )), past sector $BEFORE" >&2
  exit 1
fi
# the disk: the partition, the 1 MB before it and room for the backup GPT, or SECTORS
MB=$(( PART_MB + ${PAST:-8} ))
if [ "$SECTORS" -gt 0 ]; then
  S_MB=$(( (SECTORS * 512 + 1048575) / 1048576 ))
  [ "$S_MB" -le "$MB" ] || MB=$S_MB
fi
rm -f "$OUT"
dd if=/dev/zero of="$OUT" bs=1M count=0 seek="$MB" status=none
printf 'label: gpt\ntype=C12A7328-F81F-11D2-BA4B-00A0C93EC93B, size=%sM\n' "$PART_MB" | /sbin/sfdisk "$OUT" >/dev/null 2>&1
mformat -i "$OUT@@$O" -T "$PART_SEC" -F ::
mmd -i "$OUT@@$O" ::/EFI
mmd -i "$OUT@@$O" ::/EFI/BOOT
T=$(mktemp)
BOOT=::/EFI/BOOT/BOOTX64.EFI
if [ -n "$CORE" ]; then
  FIRST="$(dirname "$0")/../boot/efi-first"
  mcopy -i "$OUT@@$O" "$FIRST/BOOTX64.EFI" "$BOOT"
  mcopy -o -i "$OUT@@$O" "$BOOT" "$T"
  cmp "$T" "$FIRST/BOOTX64.EFI"
  BOOT=::/MODUS.EFI
  python3 "$FIRST/sums.py" "$EFI" "$CORE" "$T" >/dev/null
  mcopy -i "$OUT@@$O" "$T" ::/MODUS.SUM
fi
mcopy -i "$OUT@@$O" "$EFI" "$BOOT"
[ -z "$CORE" ] || mcopy -i "$OUT@@$O" "$CORE" ::/CORE.BIN
mcopy -o -i "$OUT@@$O" "$BOOT" "$T"
cmp "$T" "$EFI"
[ -z "$CORE" ] || { mcopy -o -i "$OUT@@$O" ::/CORE.BIN "$T" && cmp "$T" "$CORE"; }
rm -f "$T"
echo "uefi-disk: $OUT (${MB} MB, the partition ${PART_MB} MB to sector $(( 2048 + PART_SEC ))${CORE:+, with a core})"
