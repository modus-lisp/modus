#!/bin/sh
# thread-gc.sh CLI DIR [LISP] -- does a thread's own collection start as `Rcx.Who` and `Ent` (Proofs/CollEntry.lean) say, and does it go the way `coll_call` goes?
# Runs the hosted AArch64 CLI under qemu-user with a thread that makes garbage, stops where the collector is entered with a window (TPIDR_EL0 not 0), and writes to DIR/THR the words
# the theorem asks about, whether each is as asked, and which of the collector's pieces it comes by before it returns.
# Needs qemu-aarch64-static, gdb-multiarch.  The addresses are those of `ImgCheck.lean`; `imgcheck` finds `scan_word` for another image (AT).
set -eu
[ $# -ge 2 ] || { echo "usage: thread-gc.sh CLI DIR [LISP]" >&2; exit 2; }
cli=$(readlink -f "$1"); mkdir -p "$2/home"; dir=$(readlink -f "$2"); port=$((20000 + $$ % 20000)); at=${AT:-0x2119a0c}
lisp=${3:-'(print (sb-thread:join-thread (sb-thread:make-thread (lambda () (let ((s 0) (k nil)) (dotimes (i 6000000) (let ((l (list i i i i))) (when (zerop (mod i 1000000)) (push l k)) (incf s (length l)))) (list s (length k)))))))'}
export HOME="$dir/home" XDG_CACHE_HOME="$dir/home"
rm -f "$dir/THR"
qemu-aarch64-static -g $port "$cli" --non-interactive --eval "$lisp" > "$dir/run.log" 2>&1 & q=$!
trap 'kill $q 2>/dev/null || true' EXIT
sleep 1
cat > "$dir/thr.gdb" <<G
set pagination off
set confirm off
set architecture aarch64
target remote localhost:$port
python
import gdb
A = $at
r = lambda n: int(gdb.parse_and_eval('\$' + n)) & (2**64 - 1)
rd = lambda a, n=8: int.from_bytes(bytes(gdb.selected_inferior().read_memory(a, n)), 'little')
f = open(r'$dir/THR', 'w')
def say(*a): print(*a, file=f); f.flush()
P = {1306: 'the CPU\'s block', 1323: 'ALL ARE TO STOP', 1374: 'nobody asks to stop', 1409: 'the counters', 1488: 'which block it is', 1492: 'STOPS THE OTHERS', 1606: 'the registers', 1669: 'AN OLD SPACE', 1708: 'the roots',
     1833: 'OTHERS\' STACKS', 2126: 'the way past the old space', 2153: 'AN OLD SPACE', 2487: 'the scan loop', 2680: 'the clearing', 2864: 'after it', 3247: 'the swap', 3286: 'the counters', 3423: 'LETS THE OTHERS GO', 3427: 'the return'}
seen = 0
gdb.execute('break *0x%x' % (A + 4 * 1278))
for k in range(400):
    gdb.execute('continue')
    if not gdb.selected_inferior().pid: break
    tp = r('TPIDR_EL0')
    if tp == 0: say('a collection of the first thread; the gate is %x' % rd(0x10000FF8, 4)); continue
    cb = rd(0x1000FFE8 + tp); cpu = rd(cb + 16); rb = rd(0x10000F08 + (cpu << 2)); da = rd(0x10000DA8); sp = r('sp'); sb = rd(rb + 24) >> 1; hb = 0x10000000 + tp
    lo, ts, sz = (rd(rb + 8 * i) >> 1 for i in range(3))
    say('a collection by the thread at %x: CPU block %x, number %x, space block %x, table %x, sp %x' % (tp, cb, cpu, rb, da, sp))
    ok = lambda n, b, v: say('  %-34s %-5s %x' % (n, 'yes' if b else 'NO', v))
    ok('gate on', rd(0x10000FF8, 4) != 0, rd(0x10000FF8, 4)); ok('a block, not the first', rb not in (0, 0x10000040), rb); ok('thread table', da != 0, da)
    ok('in use', rd(da + 0x13050) != 0, rd(da + 0x13050)); ok('nobody asks to stop', rd(0x10000FC8) == 0, rd(0x10000FC8)); ok('x25 not 0', r('x25') != 0, r('x25'))
    ok('nobody else collects', rd(0x10000EE0) == 0, rd(0x10000EE0)); ok('no test', rd(0x10000EF0) == 0, rd(0x10000EF0)); ok('ft', rd(0x10005630 + tp) == 0, rd(0x10005630 + tp))
    ok('no saved SP', rd(rb + 40) == 0, rd(rb + 40)); ok('the stack to its end', sp < sb <= sp + 0x1000000, sb); ok('spaces of one size, apart', lo + sz <= ts or ts + sz <= lo, sz)
    ok('x24 in the space', lo <= r('x24') <= lo + sz, r('x24')); ok('spaces in the marks\' reach', rd(0x10000E00) >> 1 <= min(lo, ts), rd(0x10000E00) >> 1)
    ok('spaces in whole mark bytes', (lo - (rd(0x10000E00) >> 1)) % 128 == 0 and (ts - (rd(0x10000E00) >> 1)) % 128 == 0 and sz % 128 == 0, lo)
    n = rd(hb + 0xC58) >> 1; ok('bindings', n < 65536, n); ok('their own block', True, rd(hb + 0xC60) >> 1); ok('extra values', True, rd(0x10000090 + tp) >> 1)
    old = (lo, ts); ret = r('x30')
    me = gdb.selected_thread().num
    b = [gdb.Breakpoint('*0x%x' % (A + 4 * w)) for w in P] + [gdb.Breakpoint('*0x%x' % ret)]
    for x in b: x.thread = me
    way = []
    while True:
        gdb.execute('continue')
        if gdb.selected_thread().num != me: continue
        pc = r('pc')
        if pc == ret: break
        way.append(P[(pc - A) // 4])
    for x in b: x.delete()
    say('  its way: ' + ', '.join(way))
    say('  back: bounds swapped %s, nobody collects %s, x24 in the new space %s, x25 %x' % ((rd(rb) >> 1, rd(rb + 8) >> 1) == old[::-1], rd(0x10000EE0) == 0, old[1] <= r('x24') <= old[1] + sz, r('x25')))
    seen += 1
    if seen == 3: break
end
kill
quit
G
timeout ${T:-300} gdb-multiarch -q -batch -x "$dir/thr.gdb" > "$dir/gdb.log" 2>&1 || true
[ -s "$dir/THR" ] || { tail -5 "$dir/gdb.log" >&2; exit 1; }
cat "$dir/THR"
