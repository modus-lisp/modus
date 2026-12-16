#!/bin/bash
# run-ab-fail-closed.sh BUILDER.efi WORKDIR -- the attested builder (with its .layout file) must
# not sign `result ok' over a build that failed.  Boots it under stage 0 on a plain machine (no
# SNP needed) with test/ab-fail-closed.lisp in each of its ways of failing, and reads the
# manifest; `none' is the control, which must say ok.  127.0.0.1, an ephemeral port; QEMU is
# killed by PID.   QEMU=... ACCEL=kvm|tcg  TIMEOUT=600 (s per case)
set -u
B=${1:?usage: run-ab-fail-closed.sh BUILDER.efi WORKDIR}; W=${2:?}
mkdir -p "$W"; W=$(cd "$W" && pwd); B=$(cd "$(dirname "$B")" && pwd)/$(basename "$B")
cd "$(dirname "$0")/.." || exit 2
MEM=$(python3 scripts/snp-stage0-blob.py ram-mb $B.layout) || exit 2
ACCEL=${ACCEL:-$([ -w /dev/kvm ] && echo kvm || echo tcg)}; FAIL=0; QP=
trap '[ -n "$QP" ] && kill $QP 2>/dev/null' EXIT
for c in none:"result ok" no-output:"result failed no output /out/x.bin" \
         error:"result failed the build went wrong" exhaust:"result failed heap exhausted"; do
  how=${c%%:*}; want=${c#*:}; D=$W/$how; mkdir -p $D; rm -f $D/serial.txt $D/manifest.txt
  python3 scripts/make-builder-input.py $D/inputs.tar --script test/ab-fail-closed.lisp --also test/ab-fail-closed.lisp \
    --output x.bin --out-var MODUS_AB_FAIL_OUT --env MODUS_AB_FAIL=$how --ip 10.0.2.15 --gw 10.0.2.2 --port 8000 >/dev/null 2>&1 \
    && sh scripts/snp-stage0-builder.sh $B $D/inputs.tar $D/builder.blob >/dev/null \
    && sh scripts/snp-stage0.sh $D/builder.blob $D/stage0.rom >/dev/null || { echo "$how: no blob"; exit 2; }
  PORT=$(python3 -c "import socket;s=socket.socket();s.bind(('127.0.0.1',0));print(s.getsockname()[1])")
  ${QEMU:-qemu-system-x86_64} -accel $ACCEL -M q35 -m $MEM -smp 1 -display none -no-reboot -monitor none -nodefaults \
    -bios $D/stage0.rom -fw_cfg name=opt/modus/blob,file=$D/builder.blob \
    -netdev user,id=n0,hostfwd=tcp:127.0.0.1:$PORT-:8000 -device virtio-net-pci,netdev=n0,disable-legacy=on,addr=0x3 \
    -serial file:$D/serial.txt & QP=$!
  for ((i = 0; i < ${TIMEOUT:-600}; i += 2)); do
    kill -0 $QP 2>/dev/null || break
    grep -aq "AB-SERVING\|AB-NET no\|AB-NET failed\|REPL-DIED" $D/serial.txt 2>/dev/null && break
    sleep 2
  done
  curl -sS -f -m 30 -o $D/manifest.txt http://127.0.0.1:$PORT/attest/manifest.txt
  kill $QP 2>/dev/null; wait $QP 2>/dev/null; QP=
  got=$(grep '^result ' $D/manifest.txt 2>/dev/null)
  case $got in "$want"*) echo "ok    $how: $got" ;; *) echo "FAIL  $how: '$got', wanted '$want'"; FAIL=1 ;; esac
done
[ $FAIL = 0 ] && echo PASS || echo FAIL; exit $FAIL
