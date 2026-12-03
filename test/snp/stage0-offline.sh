#!/bin/sh
# stage0-offline.sh [WORKDIR] -- the SEV-SNP side of scripts/snp-stage0.lisp's ROM, checked
# without SNP hardware:
#   1. the ROM builds reproducibly, and two ROMs for two blobs differ in the 32 hash bytes only;
#   2. QEMU's OWN table/metadata parsers (compiled from a QEMU source tree, $QEMU_SRC) find the
#      AP reset address and the three metadata descriptors, and reject a ROM without the footer;
#   3. the launch measurement from scripts/snp-stage0-measure.py (written from the SNP ABI and
#      QEMU's code) equals sev-snp-measure's, for 1 and 2 vCPUs, and changes with the hash.
set -e
here=$(cd "$(dirname "$0")/../.." && pwd)
work=${1:-$(mktemp -d)}; mkdir -p "$work"; cd "$work"
QEMU_SRC=${QEMU_SRC:-/home/claude/qemu-zero/src}
CPU=${CPU:-EPYC-Milan}
ok() { echo "PASS $*"; }
die() { echo "FAIL $*"; exit 1; }

sh "$here/scripts/snp-stage0.sh" --payload payload.bin >/dev/null
sh "$here/scripts/snp-stage0.sh" payload.bin a.rom >/dev/null
sh "$here/scripts/snp-stage0.sh" payload.bin b.rom >/dev/null
cmp -s a.rom b.rom && ok "reproducible: two builds, same bytes" || die "two builds differ"
printf 'another blob' > other.bin
sh "$here/scripts/snp-stage0.sh" other.bin c.rom >/dev/null
diffs=$(cmp -l a.rom c.rom | awk '{print $1 - 1}')
outside=$(echo "$diffs" | awk '$1 < 65280 || $1 > 65311' | wc -l)
[ "$outside" -eq 0 ] && ok "per-blob ROMs differ only in #xFF00..#xFF1F ($(echo "$diffs" | wc -l) bytes)" \
  || die "ROMs for two blobs differ outside the hash: $outside bytes"
[ "$(od -An -tx1 -j $((0xFF00)) -N32 a.rom | tr -d ' \n')" = "$(sha256sum < payload.bin | cut -c1-64)" ] \
  && ok "the hash at #xFF00 is the blob's SHA-256" || die "hash bytes"

if [ -d "$QEMU_SRC/target/i386" ]; then
  s=$(grep -n "^sev_es_parse_reset_block" "$QEMU_SRC/target/i386/sev.c" | cut -d: -f1)
  e=$(grep -n "^static void seg_to_vmsa" "$QEMU_SRC/target/i386/sev.c" | cut -d: -f1)
  sed -n "$((s - 1)),$((e - 1))p" "$QEMU_SRC/target/i386/sev.c" > reset.inc
  awk '/^static const int bytes_after_table_footer/,/^void x86_firmware_configure/' \
      "$QEMU_SRC/hw/i386/pc_sysfw_ovmf.c" | sed '$d' > ovmf.inc
  awk '/^static OvmfSevMetadata \*ovmf_sev_metadata_table;/,/^static SevAttestationReport/' \
      "$QEMU_SRC/target/i386/sev.c" | sed '$d' > meta.inc
  gcc -w -o qemu-parse "$here/test/snp/stage0-qemu-parse.c" -I.
  ./qemu-parse a.rom > parse.txt
  cat parse.txt | sed 's/^/    /'
  grep -q "reset_addr 0xffffff" parse.txt && grep -q "desc 0x00800000 +0x10000 type 1" parse.txt \
    && grep -q "desc 0x00810000 +0x1000 type 3" parse.txt && grep -q "desc 0x00811000 +0x1000 type 2" parse.txt \
    && ok "QEMU's parsers ($(cat "$QEMU_SRC/VERSION")) find the reset block and the metadata" || die "QEMU parse"
  cp a.rom nofooter.rom
  printf '\000' | dd of=nofooter.rom bs=1 seek=$((65536 - 48)) conv=notrunc 2>/dev/null
  ./qemu-parse nofooter.rom > /dev/null 2>&1 && die "QEMU's parser took a ROM without the footer" \
    || ok "control: QEMU's parser rejects the ROM with one footer byte zeroed"
else
  echo "SKIP QEMU's parsers: no QEMU source at $QEMU_SRC"
fi

for n in 1 2; do
  rm -f vmsa*.bin
  m1=$(sev-snp-measure --mode snp --vcpus $n --vcpu-type "$CPU" --ovmf a.rom --dump-vmsa)
  m2=$(python3 "$here/scripts/snp-stage0-measure.py" a.rom $(ls vmsa*.bin | sort) | tail -1)
  [ $n = 1 ] && mone=$m1
  [ "$m1" = "$m2" ] && ok "measurement, $n vCPU ($CPU): $m1" || die "measurement $n: $m1 vs $m2"
done
mc=$(sev-snp-measure --mode snp --vcpus 1 --vcpu-type "$CPU" --ovmf c.rom)
[ "$mc" != "$mone" ] && ok "another blob's ROM measures differently: $mc" || die "same measurement"
