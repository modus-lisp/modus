#!/bin/sh
# snap.sh CLI DIR [ARG...] -- runs the hosted AArch64 CLI under qemu-user and stops it at the entry of the first function that KERNEL-MAIN calls after
# %GC-BITMAP-INIT: from there on objects are made and marked.  Writes DIR/SNAP, for `readycheck`:
#   r NAME HEX        a register, or `at`, that function's address
#   m HEX-START FILE  memory from there on, in DIR/FILE
#   b WORD COUNT AT   where it collects, the first few times: the word at 0x10000D60, how many bindings there are and where they begin, as the block that it names has them
# Needs qemu-aarch64-static, gdb-multiarch, readelf, python3.
set -eu
[ $# -ge 2 ] || { echo "usage: snap.sh CLI DIR [ARG...]" >&2; exit 2; }
cli=$(readlink -f "$1"); dir=$2; shift 2
mkdir -p "$dir/home"; dir=$(readlink -f "$dir"); port=$((20000 + $$ % 20000))
export HOME="$dir/home" XDG_CACHE_HOME="$dir/home"
[ $# -gt 0 ] || set -- --non-interactive --eval '(progn (gc) (let ((*print-base* 10)) (gc)) (print 1))'
at=$(python3 - "$cli" <<'P'
import struct, subprocess, sys
f = sys.argv[1]; d = open(f, 'rb').read()
sym = {}
for l in subprocess.run(['readelf', '-sW', f], capture_output=True, text=True, check=True).stdout.splitlines():
    p = l.split()
    if len(p) >= 8 and p[3] == 'FUNC': sym[p[7]] = (int(p[1], 16), int(p[2], 0))
base, = struct.unpack_from('<Q', d, 64 + 16)
def calls(name):
    a, n = sym[name]
    for x in range(a, a + n, 4):
        w, = struct.unpack_from('<I', d, x - base)
        if w >> 26 == 0x25: o = w & 0x3ffffff; yield x + 4 * (o - ((o >> 25) << 26))
it = calls('KERNEL-MAIN')
init = sym['%GC-BITMAP-INIT'][0] - 16      # a call goes to the header before the symbol
for t in it:
    if t == init: print(hex(next(it))); break
P
)
[ -n "$at" ] || { echo "no call found after %GC-BITMAP-INIT" >&2; exit 1; }
qemu-aarch64-static -g $port "$cli" "$@" > "$dir/run.log" 2>&1 & q=$!
trap 'kill $q 2>/dev/null || true' EXIT
sleep 1
cat > "$dir/snap.gdb" <<G
set pagination off
set confirm off
set architecture aarch64
target remote localhost:$port
break *$at
continue
python
import gdb, os
r = lambda n: int(gdb.parse_and_eval('\$' + n)) & (2**64 - 1)
i = gdb.selected_inferior()
w = lambda a: int.from_bytes(bytes(i.read_memory(a, 8)), 'little') >> 1
f = open(r'$dir/SNAP', 'w')
assert r('pc') == $at
f.write('r at %x\n' % r('pc'))
for n in ['x%d' % k for k in range(31)] + ['sp', 'TPIDR_EL0']: f.write('r %s %x\n' % (n, r(n)))
lo, ts, sz, b, c = w(0x10000040), w(0x10000048), w(0x10000050), w(0x10000E18), w(0x10000E40)
n = (ts + sz - lo) // 128 + 16
def mem(name, a, n):
    with open(os.path.join(r'$dir', name), 'wb') as o:
        for x in range(a, a + n, 1 << 20): o.write(bytes(i.read_memory(x, min(1 << 20, a + n - x))))
    f.write('m %x %s\n' % (a, name))
mem('low', 0x10000000, 0x20000)
mem('starts', b, n)
mem('conses', c, n)
f.flush()
gdb.execute('delete')
gdb.execute('break *0x%x' % r('x28'))
raw = lambda a: int.from_bytes(bytes(i.read_memory(a, 8)), 'little')
for k in range(4):
    gdb.execute('continue')
    i = gdb.selected_inferior()
    if not i.pid: break
    d = raw(0x10000D60); h = 0x10000000 + (d >> 8 << 8)
    f.write('b %x %x %x\n' % (d, raw(h + 0xC58), raw(h + 0xC60))); f.flush()
end
kill
quit
G
timeout 300 gdb-multiarch -q -batch -x "$dir/snap.gdb" > "$dir/gdb.log" 2>&1 || true
[ -s "$dir/SNAP" ] || { tail -5 "$dir/gdb.log" >&2; exit 1; }
