#!/bin/bash
# snp.sh [WORKDIR] -- stage 0 as the firmware of real SEV-SNP guests: that it runs its blob and nothing else, and
# what a hostile host gets out of it.  Needs an SNP host, and a QEMU from 9.1 on ($QEMU).  About five minutes.
# The blob is scripts/snp-stage0-payload.lisp's, which checks what it was handed and gets a report from the PSP.
# host.c, preloaded into QEMU, plays the hostile host.  Every QEMU is this script's own, killed by its PID.
set -u
here=$(cd "$(dirname "$0")" && pwd); tree=$(cd "$here/../.." && pwd)
W=${1:-$(mktemp -d)}; mkdir -p "$W"; cd "$W" || exit 2; W=$PWD
QEMU=${QEMU:-/mnt/data-fast/claude/qemu-snp/build/qemu-system-x86_64}; CPU=${CPU:-EPYC-Milan}
PLAIN_QEMU=${PLAIN_QEMU:-qemu-system-x86_64}; SNP_CPUS=${SNP_CPUS:-96-127,224-255}
pass=0; fail=0
ok(){ pass=$((pass + 1)); echo "PASS $*"; }
no(){ fail=$((fail + 1)); echo "FAIL $*"; sed 's/^/     /' "$name.log" "$name.qemu" | head -20; }
build(){ "$here/../build.sh" "$1" "$2" > build.log || { cat build.log; exit 2; }; }

cc -shared -fPIC -Wall -o host.so "$here/host.c" -ldl -lpthread || exit 2
[ -s payload.bin ] || sh "$tree/scripts/snp-asm.sh" --payload payload.bin > /dev/null || exit 2
build payload.bin good.rom
sbcl --script "$here/listing.lisp" "$W/list" || exit 2
at(){ awk -v n="$1" '$1 == n { print $2; exit }' list.names; }

# run NAME ROM SECONDS QEMU-ARGS...: until it prints the payload's last line, or ends, or the time is up.
# S0_... are host.c's.  POKE=1: once it has run for a second, stop and continue the CPU, with S0_INJECT_FILE there.
run(){
  name=${1//,/-}; local rom=$2 secs=$3 t=0; shift 3; : > "$name.log"; rm -f "$name.sock" go
  LD_PRELOAD=$W/host.so taskset -c "$SNP_CPUS" "$QEMU" -accel kvm -machine q35,confidential-guest-support=sev0 \
    -object sev-snp-guest,id=sev0,cbitpos=51,reduced-phys-bits=1 -cpu "$CPU" -smp 1 -m 512 -bios "$rom" "$@" \
    -nodefaults -display none -no-reboot -serial "file:$name.log" -qmp "unix:$name.sock,server=on,wait=off" > "$name.qemu" 2>&1 &
  local q=$!
  [ -z "${POKE:-}" ] || { until [ -S "$name.sock" ]; do sleep 0.1; done; sleep 2; touch "$S0_INJECT_FILE"
    python3 -c "
import socket, sys
s = socket.socket(socket.AF_UNIX); s.connect(sys.argv[1]); f = s.makefile('rw')
for c in ('qmp_capabilities', 'stop', 'cont'): f.readline(); f.write('{\"execute\": \"%s\"}\n' % c); f.flush()
f.readline()" "$name.sock"; }
  while kill -0 $q 2> /dev/null && [ $t -lt $((secs * 5)) ]; do
    grep -q 'payload: done' "$name.log" && break; sleep 0.2; t=$((t + 1)); done
  ended=$(kill -0 $q 2> /dev/null && echo running || echo exited); kill $q 2> /dev/null; wait $q 2> /dev/null; rm -f "$name.sock"
}
blob(){ echo "-fw_cfg name=opt/modus/blob,file=$1"; }
silent(){ [ ! -s "$name.log" ]; }
runs(){ grep -q "payload: done" "$name.log" && ok "$name: $1" || no "$name: wanted the payload to run"; }
stops(){ silent && grep -q "asked to end, GHCB MSR 0x$1a100\$" "$name.qemu" && ok "$name: $2 (terminate, code $1)" || no "$name: wanted code $1"; }
shut(){ silent && grep -q "the CPU shut down" "$name.qemu" && ok "$name: $1" || no "$name: wanted a shutdown"; }
hangs(){ silent && [ "$ended" = running ] && ok "$name: $1" || no "$name: wanted silence and a CPU still there"; }
psp_refused(){ silent && grep -q "the PSP refused" "$name.qemu" && ok "$name: $1" || no "$name: wanted the PSP to refuse"; }

# ---- the blob, and everything that is not the blob
run honest good.rom 60 $(blob payload.bin); runs "the payload runs, SEV_STATUS and all"
grep '^report: ' honest.log | cut -c9- | tr -d '\r\n' | xxd -r -p > report.bin
rm -f vmsa*.bin; want=$(sev-snp-measure --mode snp --vcpus 1 --vcpu-type "$CPU" --ovmf good.rom --dump-vmsa)
[ "$want" = "$(python3 "$tree/scripts/snp-stage0-measure.py" good.rom vmsa0.bin | tail -1)" ] \
  && [ "$want" = "$(xxd -p -s $((0x90)) -l 48 report.bin | tr -d '\n')" ] && ok "measurement: the PSP's is the predicted $want" || no "measurement: $want"
mkdir -p kds; data=$(python3 -c "print(b'modus snp-stage0 payload: attestation report request'.ljust(64, b'\0').hex())")
python3 "$tree/test/snp/kds-fetch.py" report.bin kds --cache "${VCEK_CACHE:-$HOME/.cache/modus-vcek}" > kds.log 2>&1
python3 "$tree/test/snp/verify-report.py" report.bin --vcek kds/vcek.pem --chain kds/chain.pem --measurement "$want" --report-data "$data" \
  > verify.log 2>&1 && ok "report: signed, up to AMD's root, with that measurement" || { no report; cat verify.log; }
cp report.bin changed.bin; printf '\001' | dd of=changed.bin bs=1 seek=$((0x90)) conv=notrunc 2> /dev/null
python3 "$tree/test/snp/verify-report.py" changed.bin --vcek kds/vcek.pem --chain kds/chain.pem > /dev/null 2>&1 \
  && no "report: a changed one verified" || ok "report: with a byte changed it does not verify"

cp payload.bin flipped.bin; printf '\001' | dd of=flipped.bin bs=1 seek=300 conv=notrunc 2> /dev/null
cmp -s payload.bin flipped.bin && exit 2
run changed good.rom 20 $(blob flipped.bin); stops 4 "a byte of the blob changed"
{ cat payload.bin; printf '\0'; } > longer.bin
run longer good.rom 20 $(blob longer.bin); stops 4 "a zero byte added"
run missing good.rom 20; stops 5 "no blob"
run misnamed good.rom 20 -fw_cfg name=opt/modus/blob2,file=payload.bin; stops 5 "another name"
: > empty.bin; run empty good.rom 20 $(blob empty.bin); stops 5 "an empty blob"
truncate -s $((0x6000001)) big.bin; run oversize good.rom 20 $(blob big.bin); stops 3 "96 MB and a byte"
{ cat payload.bin; head -c $((0x6000000 - $(stat -c %s payload.bin))) /dev/urandom; } > cap.bin; build cap.bin cap.rom
run at-cap cap.rom 90 $(blob cap.bin); runs "a blob of 96 MB"
b=$(xxd -p -s $((0x5FFFFFF)) -l 1 cap.bin); printf "\\x$(printf %02x $((0x$b ^ 1)))" | dd of=cap.bin bs=1 seek=$((0x5FFFFFF)) conv=notrunc 2> /dev/null
run at-cap-last cap.rom 90 $(blob cap.bin); stops 4 "its last byte changed"; rm -f cap.bin big.bin
run crowded good.rom 60 -fw_cfg name=opt/modus/blo,string=x -fw_cfg name=opt/modus/blobb,string=y $(blob payload.bin) -fw_cfg name=opt/zz,string=z
runs "among other files"

# ---- the CPUID page, which the host fills
F=$(blob payload.bin)
S0_LEAF=0,73 run cpuid-same good.rom 60 $F; runs "the page rewritten with what it had"
S0_COUNT=0 run cpuid-count-0 good.rom 5 $F; grep -q "the PSP took" "$name.qemu" && hangs "COUNT 0, which the PSP launches: halted" || no "$name"
S0_COUNT=65 run cpuid-count-65 good.rom 5 $F; psp_refused "COUNT 65: the PSP refuses it"
S0_LEAF=0,72 run cpuid-cbit-50 good.rom 5 $F; psp_refused "a false C-bit: the PSP refuses it"
S0_LEAF=7,73 run cpuid-subleaf good.rom 5 $F; psp_refused "the leaf under another subleaf: the PSP refuses it"
S0_DUP=72 run cpuid-two good.rom 5 $F; psp_refused "a second entry with a false C-bit: the PSP refuses it"

# ---- exceptions.  A ROM with an instruction replaced by UD2 (a fault), and the control: by a jump to itself, which
# hangs, so the CPU does get there and what ends it is the fault
patch(){ cp good.rom "$1.rom"; printf "$3" | dd of="$1.rom" bs=1 seek=$((0x$(at "$2") - 0xFFFF0000)) conv=notrunc 2> /dev/null; }
for l in start16 start32 found pdpt entry stage0 sha256 fw_prim_pvalidate; do
  patch "ud2-$l" $l '\x0F\x0B'; patch "spin-$l" $l '\xEB\xFE'
  run "ud2-$l" "ud2-$l.rom" 10 $F; shut "a fault there is a shutdown"
  run "spin-$l" "spin-$l.rom" 3 $F; hangs "(control) it does get there"
done
# ---- events the host injects: at the reset vector, in 32-bit code (which has to wait for it), in 64-bit code
S0_INJECT=1,6 run inject-reset good.rom 10 $F; shut "#UD at the reset vector"
for v in 13,0 2; do
  S0_INJECT=1,$v S0_INJECT_FILE=$W/go POKE=1 run "inject-32-$v" spin-found.rom 10 $F; shut "vector $v in 32-bit code"
done
for v in 2 6 8,0 13,0 14,0 30,0 14,irq 29,irq 48,irq; do S0_INJECT=40,$v run "inject-64-$v" good.rom 10 $F; shut "vector $v in 64-bit code"; done
S0_INJECT=40,29,7b run inject-64-29-7b good.rom 10 $F
silent && grep -q "entry failed" $name.qemu && ok "$name: #VC as an exception: the CPU itself refuses it" || no $name
for v in 13 29 48 128; do S0_INJECT=40,$v,soft run "inject-64-$v-soft" good.rom 5 $F   # a software interrupt, EVENTINJ type 4
  silent && grep -q "injected vector $v " $name.qemu && grep -q "entry failed" $name.qemu && ok "$name: the CPU itself refuses it" || no $name; done
# a host that runs the CPU again after the shutdown: the event has done nothing, and the blob is still the blob
S0_INJECT=40,6 S0_AGAIN=1 run again good.rom 60 $F
grep -q "running it again" again.qemu && runs "run again after the shutdown, it goes on where it was" || no again
S0_INJECT=40,6 S0_AGAIN=1 run again-changed good.rom 20 $(blob flipped.bin)
grep -q "running it again" again-changed.qemu && stops 4 "the same with a changed blob" || no again-changed

# ---- no SEV-SNP, no stage 0: a plain machine
for a in tcg kvm; do
  name=plain-$a; : > $name.log
  "$PLAIN_QEMU" -accel $a -machine q35 -m 512 -nodefaults -display none -no-reboot -bios good.rom -serial file:$name.log $F > $name.qemu 2>&1 & q=$!
  sleep 5; ended=$(kill -0 $q 2> /dev/null && echo running || echo exited); kill $q 2> /dev/null; wait $q 2> /dev/null
  silent && ok "$name: silent ($ended)" || no "$name"
done
rm -f ud2-*.rom spin-*.rom
echo "snp.sh: $pass passed, $fail failed (in $W)"; [ $fail = 0 ]
