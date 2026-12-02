#!/bin/bash
# run-uefi-builder.sh -- boot the attested builder (mvm/build-uefi-builder.lisp) under
# OVMF with an input archive (scripts/make-builder-input.py) as \CORE.BIN on the boot
# volume, wait for the build, and dump its output from guest RAM over QMP.
#
#   scripts/run-uefi-builder.sh BUILDER.efi INPUT.tar WORKDIR
#   MEM=m (default 3500)  TIMEOUT=s (default 36000)  MACHINE=pc|q35 (default pc)
#
# Writes WORKDIR/serial.txt, and when the image prints AB-EXPOSED addr=A len=N,
# WORKDIR/output.bin (those N bytes) and its sha256.  QEMU is killed at the end.
# QMP is a unix socket in WORKDIR (nothing listens on the network).
set -u
EFI=${1:?usage}; IN=${2:?usage}; W=${3:?usage}
OVMF=${OVMF:-/usr/share/OVMF/OVMF_CODE_4M.fd}
mkdir -p "$W"
IMG=$W/boot.img; VARS=$W/vars.fd; OUT=$W/serial.txt; QMP=$W/qmp.sock
SZ=$(( ( ($(stat -c %s "$EFI") + $(stat -c %s "$IN")) / 1048576 ) + 16 ))
(( SZ < 40 )) && SZ=40
rm -f "$IMG" "$QMP"
dd if=/dev/zero of=$IMG bs=1M count=$SZ status=none
mformat -i $IMG -F :: && mmd -i $IMG ::/EFI && mmd -i $IMG ::/EFI/BOOT \
  && mcopy -i $IMG "$EFI" ::/EFI/BOOT/BOOTX64.EFI && mcopy -i $IMG "$IN" ::/CORE.BIN || exit 1
cp /usr/share/OVMF/OVMF_VARS_4M.fd $VARS
START=$(date +%s)
timeout ${TIMEOUT:-36000} qemu-system-x86_64 -M ${MACHINE:-pc} \
  -drive if=pflash,format=raw,readonly=on,file=$OVMF -drive if=pflash,format=raw,file=$VARS \
  -drive format=raw,file=$IMG -m ${MEM:-3500} -display none -no-reboot \
  -serial file:$OUT -monitor none -qmp unix:$QMP,server=on,wait=off ${QEMU_EXTRA:-} &
QP=$!
echo "qemu pid $QP" > $W/qemu.pid
qmp() {  # one QMP command, after the capabilities handshake
  python3 -I - "$QMP" "$1" <<'PY'
import json, socket, sys
s = socket.socket(socket.AF_UNIX); s.connect(sys.argv[1]); f = s.makefile("rw")
f.readline()
for cmd in ('{"execute":"qmp_capabilities"}', sys.argv[2]):
    f.write(cmd + "\n"); f.flush()
    while True:
        r = json.loads(f.readline())
        if "return" in r or "error" in r: print(json.dumps(r)); break
PY
}
while kill -0 $QP 2>/dev/null; do
  if grep -q "AB-SHA256\|AB-FAILED\|AB-END\|REPL-DIED\|AB-AUTORUN-DIED" $OUT 2>/dev/null; then
    sleep 2; break
  fi
  sleep 10
done
END=$(date +%s); echo "elapsed $((END-START)) s" | tee $W/elapsed.txt
L=$(grep -a "AB-EXPOSED" $OUT | tail -1)
if [ -n "$L" ] && kill -0 $QP 2>/dev/null; then
  A=$(echo "$L" | sed -n 's/.*addr=\([0-9]*\).*/\1/p'); N=$(echo "$L" | sed -n 's/.*len=\([0-9]*\).*/\1/p')
  qmp "{\"execute\":\"pmemsave\",\"arguments\":{\"val\":$A,\"size\":$N,\"filename\":\"$W/output.bin\"}}"
  sleep 2; sha256sum $W/output.bin | tee $W/output.sha256
fi
kill $QP 2>/dev/null; wait $QP 2>/dev/null
tr -d '\r' < $OUT | grep -a "^AB" 
