#!/bin/sh
# first-snap.sh CLI DIR [LISP] -- the memory of the hosted AArch64 CLI where a collection of the first thread's space starts, once threads are on, for `readycheck --all`.
# Runs it under qemu-user as `first-gc.sh` does and stops where the collector is entered.  The first N collections (N=2) go to DIR/1, DIR/2 ..., each with a SNAP:
#   r NAME HEX        a register, or `at`, the collector's address
#   m HEX-START FILE  memory from there on, in FILE
# The stopped program writes its memory itself, by system calls put in at an `svc` of its own; its registers and the bytes used for the name are put back.
# A snapshot is as long as the space is: 0.6 GB.  Needs qemu-aarch64-static, gdb-multiarch, python3.  AT as for `first-gc.sh`.
set -eu
[ $# -ge 2 ] || { echo "usage: first-snap.sh CLI DIR [LISP]" >&2; exit 2; }
cli=$(readlink -f "$1"); mkdir -p "$2/home"; dir=$(readlink -f "$2"); port=$((20000 + $$ % 20000)); at=${AT:-0x2119a0c}
lisp=${3:-'(let* ((stop nil) (th (sb-thread:make-thread (lambda () (let ((keep (list 1 2 3))) (loop until stop do (sleep 1)) (length keep)))))) (sleep 1) (dotimes (i 6) (let ((k nil)) (dotimes (j 4000000) (setq k (list i j))) k)) (setq stop t) (print (sb-thread:join-thread th)))'}
export HOME="$dir/home" XDG_CACHE_HOME="$dir/home"
svc=$(python3 - "$cli" <<'P'
import struct, sys
d = open(sys.argv[1], 'rb').read(); off, va = struct.unpack_from('<QQ', d, 64 + 8); n, = struct.unpack_from('<Q', d, 64 + 32)
for i in range(off + (-off) % 4, off + n, 4):
    if d[i:i + 4] == b'\x01\0\0\xd4': print(hex(va + i - off)); break
P
)
rm -f "$dir"/*/SNAP
qemu-aarch64-static -g $port "$cli" --non-interactive --eval "$lisp" > "$dir/run.log" 2>&1 & q=$!
trap 'kill $q 2>/dev/null || true' EXIT
sleep 1
cat > "$dir/snap.gdb" <<G
set pagination off
set confirm off
set architecture aarch64
target remote localhost:$port
python
import gdb, os
A = $at; SVC = $svc
r = lambda n: int(gdb.parse_and_eval('\$' + n)) & (2**64 - 1)
rd = lambda a, n=8: int.from_bytes(bytes(gdb.selected_inferior().read_memory(a, n)), 'little')
def call(n, *a):
    s = {k: r(k) for k in ['x%d' % i for i in range(9)] + ['pc']}
    for i, v in enumerate(a): gdb.execute('set \$x%d = 0x%x' % (i, v & (2**64 - 1)))
    gdb.execute('set \$x8 = %d' % n); gdb.execute('set \$pc = 0x%x' % SVC)
    b = gdb.Breakpoint('*0x%x' % (SVC + 4)); b.silent = True; b.thread = gdb.selected_thread().num
    gdb.execute('continue', to_string=True); b.delete()
    assert r('pc') == SVC + 4, hex(r('pc'))
    v = r('x0')
    for k in s: gdb.execute('set \$%s = 0x%x' % (k, s[k]))
    return v - 2**64 if v >> 63 else v
def write(path, a, n):
    i = gdb.selected_inferior(); p = r('sp') - 0x10000; old = bytes(i.read_memory(p, 512)); i.write_memory(p, path.encode() + b'\0')
    fd = call(56, -100, p, 0o1101, 0o644); i.write_memory(p, old); assert fd >= 0, (path, fd)
    k = 0
    while k < n:
        m = call(64, fd, a + k, min(n - k, 1 << 30)); assert m > 0, (hex(a + k), m); k += m
    call(57, fd)
seen = 0; made = 0
gdb.execute('break *0x%x' % (A + 4 * 1278))
while seen < ${N:-2}:
    gdb.execute('continue')
    if not gdb.selected_inferior().pid: break
    da = rd(0x10000DA8)
    if r('TPIDR_EL0') or da == 0 or rd(da + 0x13050) == 0: continue
    seen += 1; d = os.path.join(r'$dir', str(seen)); os.makedirs(d, exist_ok=True); f = open(d + '/SNAP.part', 'w')
    gdb.execute('set scheduler-locking on')
    f.write('r at %x\n' % (A - 4))
    for n in ['x%d' % k for k in range(31)] + ['sp', 'TPIDR_EL0']: f.write('r %s %x\n' % (n, r(n)))
    cb = rd(0x1000FFE8); cpu = rd(cb + 16); rb = rd(0x10000F08 + (cpu << 2)); sp = r('sp'); t = da + 0x13000; ac = rd(t + 0x58)
    lo, ts, sz, sb = (rd(rb + 8 * i) >> 1 for i in range(4)); pb, b, c = (rd(x) >> 1 for x in (0x10000E00, 0x10000E18, 0x10000E40))
    la, lb = rd(ac + 0xBC00), rd(ac + 0xBC08); ends = [rd(ac + 0xA000 + 64 * j + 48) >> 1 for j in range(rd(t + 0x60)) if rd(ac + 0xA000 + 64 * j)]; n = (max([lo + sz, ts + sz, lb] + ends) - pb) // 128 + 16
    def mem(name, a, n):
        if n > 0: write(d + '/' + name, a, n); f.write('m %x %s\n' % (a, name)); f.flush()
    mem('low', 0x10000000, 0x20000); mem('cpu', cb, 64); mem('table', da, 0x14000); mem('band', ac, 0xC000)
    mem('starts', b, n); mem('conses', c, n); mem('space', lo, r('x24') - lo); mem('arena', la, lb - la); mem('stack', sp - 1024, sb - sp + 1024)
    for i in range(16):
        q = t + 128 * i; s = rd(q + 0x168)
        if s and (i + 1) * 2 != cpu + 2:
            a, e, wn = rd(q + 0x170), rd(q + 0x178), rd(q + 0x138)
            mem('stack%d' % i, a, e - a)
            if wn:
                h = 0x10000000 + wn; k, w = rd(h + 0xC58) >> 1, rd(h + 0xC60) >> 1; w = w + 8 if w else h + 3192
                mem('win%d' % i, h, 0x1000); mem('binds%d' % i, w - 8, 16 * k + 16)
    h = 0x10000000 + (rd(0x10000D60) >> 8 << 8); k, w = rd(h + 0xC58) >> 1, rd(h + 0xC60) >> 1
    if h > 0x10000000: mem('hbw', h + 0xC00, 256); mem('binds', w if w else h + 3184, 16 * k + 16)
    for j in range(rd(t + 0x60)):
        q = ac + 0xA000 + 64 * j; a, e = rd(q) >> 1, rd(q + 48) >> 1
        if a: mem('piece%d' % j, a, e - a)
    f.close(); os.rename(d + '/SNAP.part', d + '/SNAP')
    gdb.execute('stepi', to_string=True)      # off the breakpoint: the pc has been elsewhere
    gdb.execute('set scheduler-locking off')
end
kill
quit
G
timeout ${T:-300} gdb-multiarch -q -batch -x "$dir/snap.gdb" > "$dir/gdb.log" 2>&1 || true
[ -s "$dir/1/SNAP" ] || { tail -8 "$dir/gdb.log" >&2; exit 1; }
