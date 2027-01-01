#!/bin/sh
# first-gc.sh CLI DIR [LISP] -- does a collection of the first thread's space, once threads are on, start as `call_stopped` (Proofs/CollStopMoved.lean) says, and does it go the way of its pieces?
# Runs the hosted AArch64 CLI under qemu-user with a thread that waits while the first one makes garbage, stops where the collector is entered without a window, and writes to DIR/FIRST the words
# the theorem asks about, whether each is as asked, and which of the collector's pieces it comes by before it returns.  That the others are stopped is what the theorem assumes: what they are asked
# (their records, pieces and the arena) is looked at where the first root is, after the stop.
# Needs qemu-aarch64-static, gdb-multiarch.  The addresses are those of `ImgCheck.lean`; `imgcheck` finds `scan_word` for another image (AT).
set -eu
[ $# -ge 2 ] || { echo "usage: first-gc.sh CLI DIR [LISP]" >&2; exit 2; }
cli=$(readlink -f "$1"); mkdir -p "$2/home"; dir=$(readlink -f "$2"); port=$((20000 + $$ % 20000)); at=${AT:-0x2119a0c}
lisp=${3:-'(let* ((stop nil) (th (sb-thread:make-thread (lambda () (let ((keep (list 1 2 3))) (loop until stop do (sleep 1)) (length keep)))))) (sleep 1) (dotimes (i 6) (let ((k nil)) (dotimes (j 4000000) (setq k (list i j))) k)) (setq stop t) (print (sb-thread:join-thread th)))'}
export HOME="$dir/home" XDG_CACHE_HOME="$dir/home"
rm -f "$dir/FIRST"
qemu-aarch64-static -g $port "$cli" --non-interactive --eval "$lisp" > "$dir/run.log" 2>&1 & q=$!
trap 'kill $q 2>/dev/null || true' EXIT
sleep 1
cat > "$dir/first.gdb" <<G
set pagination off
set confirm off
set architecture aarch64
target remote localhost:$port
python
import gdb
A = $at
r = lambda n: int(gdb.parse_and_eval('\$' + n)) & (2**64 - 1)
rd = lambda a, n=8: int.from_bytes(bytes(gdb.selected_inferior().read_memory(a, n)), 'little')
f = open(r'$dir/FIRST', 'w')
def say(*a): print(*a, file=f); f.flush()
ok = lambda n, b, v: say('  %-44s %-5s %x' % (n, 'yes' if b else 'NO', v))
P = {1278: 'FROM THE START AGAIN', 1306: 'the CPU\'s block', 1374: 'whether all are to stop', 1409: 'the counters', 1488: 'which block it is', 1492: 'takes the flag', 1518: 'are they stopped', 1546: 'WAITS', 1583: 'they are', 1606: 'the registers', 1669: 'whether there is an old space',
     1708: 'the roots', 1833: 'the others\' stacks', 2022: 'the arena', 2126: 'the way past the old space', 2487: 'the scan loop', 2680: 'the clearing', 2864: 'after it', 3247: 'the swap', 3286: 'the counters', 3323: 'the arena, emptied',
     3390: 'the flag', 3427: 'the return'}
def objects(a, e, pb, c):
    """how many objects from a on, and where the last ends"""
    at0 = a; n = 0; m = bytes(gdb.selected_inferior().read_memory(a, max(e - a, 8))); g0 = (a - pb) // 128; k = bytes(gdb.selected_inferior().read_memory(c + g0, (e - a) // 128 + 2))
    while a < e:
        g = (a - pb) // 16
        if k[g // 8 - g0] >> (g % 8) & 1: s = 16
        else:
            h = int.from_bytes(m[a - at0:a - at0 + 8], 'little'); l = h >> 8; y = h & 255
            s = ((l if y in (17, 19) else 4 * l if y in (18, 21, 23) else 8 * l) + 31) // 16 * 16
        a += s; n += 1
    return n, a
seen = 0
gdb.execute('break *0x%x' % (A + 4 * 1278))
for k in range(400):
    gdb.execute('continue')
    if not gdb.selected_inferior().pid: break
    tp = r('TPIDR_EL0'); da = rd(0x10000DA8)
    if tp != 0: say('a collection by the thread at %x' % tp); continue
    if da == 0 or rd(da + 0x13050) == 0: say('a collection without threads'); continue
    cb = rd(0x1000FFE8); cpu = rd(cb + 16); rb = rd(0x10000F08 + (cpu << 2)); sp = r('sp'); t = da + 0x13000; ac = rd(t + 0x58)
    lo, ts, sz, sb = (rd(rb + 8 * i) >> 1 for i in range(4)); pb, b_, c_ = (rd(x) >> 1 for x in (0x10000E00, 0x10000E18, 0x10000E40))
    say('a collection of the first space: CPU block %x, number %x, table %x, band %x, sp %x' % (cb, cpu, da, ac, sp))
    ok('gate on', rd(0x10000FF8, 4) != 0, rd(0x10000FF8, 4)); ok('the first block', rb == 0x10000040, rb); ok('nobody has the flag', rd(0x10000FC8) == 0, rd(0x10000FC8)); ok('x25 not 0', r('x25') != 0, r('x25'))
    ok('nobody else collects', rd(0x10000EE0) == 0, rd(0x10000EE0)); ok('no test', rd(0x10000EF0) == 0, rd(0x10000EF0)); ok('ft', rd(0x10005630) == 0, rd(0x10005630)); ok('no old space', rd(0x10000CC8) == 0 and rd(0x10000D88) == 0, rd(0x10000CC8))
    ok('no saved SP', rd(rb + 40) == 0, rd(rb + 40)); ok('the stack to its end', sp < sb <= sp + 0x1000000, sb); ok('its record has that end', rd(t + 0x178 + (cpu << 6)) == sb, rd(t + 0x178 + (cpu << 6)))
    ok('spaces of one size, apart', lo + sz <= ts or ts + sz <= lo, sz); ok('x24 in the space', lo <= r('x24') <= lo + sz, r('x24')); ok('spaces in whole mark bytes', (lo - pb) % 128 == 0 and sz % 128 == 0, lo)
    la, lb = rd(ac + 0xBC00), rd(ac + 0xBC08); say('  the arena has %x bytes' % (lb - la)); ok('nobody has its lock', rd(0x10000DC0, 4) == 0, rd(0x10000DC0, 4))
    used = la < lb
    if used: ok('it is in whole mark bytes', pb <= la and (la - pb) % 128 == 0 and (lb - la) % 1024 == 0, la); ok('its marks end below the others', b_ + (lb - pb) // 128 <= c_, c_)
    say('  the space and the arena have %x bytes in use, the other space %x: %s' % ((r('x24') - lo) + (lb - la), sz, 'room even if all of it lives' if (r('x24') - lo) + (lb - la) <= sz else 'not all of it can live')); ok('nobody waits for the flag', rd(t + 0xC8) == 0, rd(t + 0xC8))
    for i in range(16):
        if (i + 1) * 2 != cpu + 2: 
            s = rd(t + 0x168 + 128 * i)
            if s == 3: say('  record %d still runs: the collector will wait for it, which the proof leaves out' % i)
    old = (lo, ts); ret = r('x30'); me = gdb.selected_thread().num
    b = [gdb.Breakpoint('*0x%x' % (A + 4 * w)) for w in P if w != 1278] + [gdb.Breakpoint('*0x%x' % ret)]
    for x in b: x.thread = me
    way = []; looked = False
    while True:
        gdb.execute('continue')
        if gdb.selected_thread().num != me: continue
        pc = r('pc')
        if pc == ret: break
        w = (pc - A) // 4
        if w == 1278: way.append(P[w]); continue
        if w == 1708 and not looked:
            looked = True; S = r('sp')
            ok('the three words of the frame', (rd(S), rd(S + 8), rd(S + 16)) == (t, cpu + 2, 1), rd(S + 16)); ok('the flag is taken', rd(0x10000FC8) == cpu + 2, rd(0x10000FC8))
            ok('the arena is to be emptied', rd(t + 0x88) != 0, rd(t + 0x88)) if used else ok('no arena is to be emptied', rd(t + 0x88) == 0, rd(t + 0x88))
            for i in range(16):
                q = t + 128 * i; s = rd(q + 0x168)
                if (i + 1) * 2 == cpu + 2 or s == 0: continue
                a, e, wn = rd(q + 0x170), rd(q + 0x178), rd(q + 0x138); h = 0x10000000 + (wn or (rd(0x10000D60) >> 8 << 8))
                say('  record %d: state %x, stack %x to %x, window %x, %d bindings, %d values' % (i, s, a, e, wn, rd(h + 0xC58) >> 1, max(0, (rd(0x10000090 + wn) >> 1) - 1)))
                ok('  is stopped, its stack in order', s != 3 and a % 8 == 0 and a <= e, s)
            for j in range(rd(t + 0x60)):
                q = ac + 0xA000 + 64 * j; a, e = rd(q) >> 1, rd(q + 48) >> 1
                if a:
                    n, z = objects(a, e, pb, c_); ok('piece %d: %d objects, to where it is in use' % (j, n), z == e and a % 16 == 0 and pb <= a and not (ts <= a < ts + sz), e)
            if rd(t + 0x88) == 0 and la:
                n, z = objects(la, lb, pb, c_); ok('the arena, looked at: %d objects, to where it is in use' % n, z == lb, lb)
        if not way or way[-1] != P[w]:
            if P[w] in ('are they stopped', 'the others\' stacks', 'the scan loop', 'the clearing') and P[w] in way: gdb.execute('delete %d' % b[list(P).index(w) - 1].number)
            else: way.append(P[w])
        else: gdb.execute('delete %d' % b[list(P).index(w) - 1].number)
    for x in b:
        try: x.delete()
        except Exception: pass
    say('  its way: ' + ', '.join(way))
    ok('back: bounds swapped', (rd(rb) >> 1, rd(rb + 8) >> 1) == old[::-1], rd(rb)); ok('back: the flag is cleared', rd(0x10000FC8) == 0, rd(0x10000FC8)); ok('back: x24 in the new space', old[1] <= r('x24') <= old[1] + sz, r('x24'))
    ok('back: room for what could be got at (Wf.room)', r('x24') - old[1] <= sz, r('x24') - old[1])
    ok('back: the first block has x24 and x25', rd(0x10000070) == r('x24') * 2 and rd(0x10000078) == r('x25') * 2, rd(0x10000070))
    if used: ok('back: the arena begins anew, its bytes 0', rd(ac + 0xBC08) == la and not any(bytes(gdb.selected_inferior().read_memory(la, lb - la))), lb - la)
    seen += 1
    if seen == ${SEEN:-2}: break
end
kill
quit
G
timeout ${T:-300} gdb-multiarch -q -batch -x "$dir/first.gdb" > "$dir/gdb.log" 2>&1 || true
[ -s "$dir/FIRST" ] || { tail -5 "$dir/gdb.log" >&2; exit 1; }
cat "$dir/FIRST"
