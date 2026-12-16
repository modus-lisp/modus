#!/bin/bash
# run-ab-lossy-fetch.sh -- the attested builder's HTTP server over a bad path: boots BUILDER
# (an mvm/build-uefi-builder.lisp image, with its .layout file) under stage 0 (scripts/snp-stage0.lisp,
# the attested builder's launch firmware; plain QEMU, no SNP needed) with its virtio-net frames going
# through test/lossy-relay.py (loss, delay, jitter, a bottleneck) to QEMU user networking,
# "builds" one big file with test/ab-big-output.lisp, and fetches it N times with curl,
# checking every byte.  One line per fetch: try, result, seconds, bytes.
#
#   test/run-ab-lossy-fetch.sh BUILDER.efi WORKDIR [FETCHES]
#   RELAY="--loss 0.03 --delay 40 --jitter 10 --rate 20 --queue 65536"   (lossy-relay.py's flags)
#   BYTES=41943040   CURL_MAX=600 (s per fetch)   STALL=30 (s below 20 KB/s = a stall)
#   PARALLEL=1: while fetch k runs, a second client asks for /attest/manifest.txt every 5 s
#   (the "no SYN-ACK while busy" check); each answer's time is printed.
#   RANGE=1: then a byte range (curl -r) and a resume of a half-fetched file (curl -C -),
#   both checked against the expected bytes.
# Everything binds 127.0.0.1 on ephemeral ports; QEMU and the relay are killed by PID.
set -u
B=${1:?usage: run-ab-lossy-fetch.sh BUILDER.efi WORKDIR [FETCHES]}; W=${2:?}; N=${3:-5}
mkdir -p "$W"; W=$(cd "$W" && pwd); B=$(cd "$(dirname "$B")" && pwd)/$(basename "$B")
TREE=$(cd "$(dirname "$0")/.." && pwd); cd "$TREE"
BYTES=${BYTES:-41943040}
python3 scripts/make-builder-input.py $W/inputs.tar --script test/ab-big-output.lisp --also test/ab-big-output.lisp \
  --output big.bin --out-var MODUS_AB_BIG_OUT --env MODUS_AB_BIG_BYTES=$BYTES \
  --ip 10.0.2.15 --gw 10.0.2.2 --port 8000 2>/dev/null || exit 2
python3 - $BYTES $W/expected.bin <<'PY'
import sys
n=int(sys.argv[1]); b=bytearray(); x=1
for i in range(65521):
    x=(x*25173+13849)&0xFFFF; b.append(x>>8)
out=(bytes(b)*(n//65521+1))[:n]; open(sys.argv[2],"wb").write(out)
PY
EXP=$(sha256sum < $W/expected.bin | cut -c1-64)
# the archive goes in the stage-0 blob after the builder's kernel (the image reads no file system)
sh scripts/snp-stage0-builder.sh $B $W/inputs.tar $W/builder.blob >/dev/null || exit 2
sh scripts/snp-stage0.sh $W/builder.blob $W/stage0.rom >/dev/null || exit 2
MEM=${MEM:-$(python3 scripts/snp-stage0-blob.py ram-mb $B.layout)} || exit 2
PORT=$(python3 -c "import socket;s=socket.socket();s.bind(('127.0.0.1',0));print(s.getsockname()[1])")
coproc RELAY_P { exec python3 -u test/lossy-relay.py ${RELAY:-} --stats $W/relay-stats.txt; }
RP=$RELAY_P_PID; read -r P0 P1 P2 P3 <&${RELAY_P[0]}
rm -f $W/serial.txt
ACCEL=${ACCEL:-$([ -w /dev/kvm ] && echo kvm || echo tcg)}
${QEMU:-qemu-system-x86_64} -accel $ACCEL -M q35 -m $MEM -smp 1 -display none -no-reboot -monitor none -nodefaults \
  -bios $W/stage0.rom -fw_cfg name=opt/modus/blob,file=$W/builder.blob \
  -netdev user,id=n0,hostfwd=tcp:127.0.0.1:$PORT-:8000 \
  -device virtio-net-pci,netdev=n0,disable-legacy=on,addr=0x3 \
  -chardev socket,id=ga,host=127.0.0.1,port=$P0 -chardev socket,id=gb,host=127.0.0.1,port=$P1 \
  -chardev socket,id=ha,host=127.0.0.1,port=$P2 -chardev socket,id=hb,host=127.0.0.1,port=$P3 \
  -object filter-redirector,id=rg,netdev=n0,queue=rx,outdev=ga,indev=gb \
  -object filter-redirector,id=rh,netdev=n0,queue=tx,outdev=ha,indev=hb \
  -serial file:$W/serial.txt &
QP=$!; T0=$(date +%s)
cleanup(){ kill $QP 2>/dev/null; wait $QP 2>/dev/null; kill $RP 2>/dev/null; wait $RP 2>/dev/null; }
trap cleanup EXIT
echo "== qemu $QP relay $RP (${RELAY:-defaults}) port 127.0.0.1:$PORT"
while kill -0 $QP 2>/dev/null; do
  grep -aq "AB-SERVING\|AB-NET no\|AB-NET failed\|REPL-DIED" $W/serial.txt 2>/dev/null && break
  (( $(date +%s) - T0 > ${TIMEOUT:-1800} )) && { echo "FAIL: not serving"; exit 1; }
  sleep 5
done
grep -aq AB-SERVING $W/serial.txt || { echo "FAIL: not serving"; tr -d '\r' < $W/serial.txt | tail -20; exit 1; }
echo "== serving after $(( $(date +%s) - T0 )) s"
OK=0
for k in $(seq 1 $N); do
  rm -f $W/got.bin
  PP=""
  if [ -n "${PARALLEL:-}" ]; then
    ( while :; do t1=$(date +%s%N)
        if curl -sS -f -m 60 -o /dev/null http://127.0.0.1:$PORT/attest/manifest.txt 2>/dev/null
        then echo "   side GET manifest $(( ($(date +%s%N)-t1)/1000000 )) ms"; else echo "   side GET manifest FAILED after $(( ($(date +%s%N)-t1)/1000000 )) ms"; fi
        sleep 5; done ) & PP=$!
  fi
  t1=$(date +%s%N)
  curl -sS -f -m ${CURL_MAX:-600} -y ${STALL:-30} -Y 20000 -o $W/got.bin http://127.0.0.1:$PORT/out/big.bin 2>$W/curl.err; rc=$?
  ms=$(( ($(date +%s%N) - t1) / 1000000 ))
  [ -n "$PP" ] && { kill $PP; wait $PP 2>/dev/null; }
  got=$(stat -c %s $W/got.bin 2>/dev/null || echo 0)
  if [ $rc = 0 ] && [ "$(sha256sum < $W/got.bin | cut -c1-64)" = $EXP ]; then r=ok; OK=$((OK+1))
  elif [ $rc = 0 ]; then r=CORRUPT; else r="FAIL rc=$rc $(tr -d '\n' < $W/curl.err)"; fi
  echo "fetch $k: $r $(( ms / 1000 )).$(( ms % 1000 / 100 )) s $got bytes"
done
echo "== $OK/$N whole and byte-identical"
if [ -n "${RANGE:-}" ]; then
  N=$(( N + 2 ))
  curl -s -m ${CURL_MAX:-600} -r 1000000-2999999 -o $W/range.bin "http://127.0.0.1:$PORT/out/big.bin"
  if cmp -s $W/range.bin <(tail -c +1000001 $W/expected.bin | head -c 2000000); then
    echo "range 1000000-2999999: ok"; OK=$(( OK + 1 )); else echo "range: WRONG"; fi
  HALF=$(( $(stat -c %s $W/expected.bin) / 2 ))
  head -c $HALF $W/expected.bin > $W/resume.bin
  curl -s -m ${CURL_MAX:-600} -C - -o $W/resume.bin "http://127.0.0.1:$PORT/out/big.bin"
  if cmp -s $W/resume.bin $W/expected.bin; then
    echo "resume from $HALF (curl -C -): ok"; OK=$(( OK + 1 )); else echo "resume: WRONG"; fi
  rm -f $W/range.bin $W/resume.bin
fi
tr -d '\r' < $W/serial.txt | grep -a "AB-HTTP" | tail -$(( N * 2 + 4 ))
cleanup; trap - EXIT; cat $W/relay-stats.txt 2>/dev/null
[ $OK = $N ]
