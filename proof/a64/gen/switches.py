#!/usr/bin/env python3
# switches.py CLI -- which functions of the hosted AArch64 CLI leave their stack by a context switch (`restore-ctx`: `br x17` right after the
# `dmb ish` that follows the lock's release), and which functions lead there by direct calls.  For each: its callers, and who else takes its address (MOVZ and MOVK of the entry, tagged 3 or not).
# Needs readelf.
import bisect, collections, struct, subprocess, sys
f = sys.argv[1]; d = open(f, 'rb').read(); base, = struct.unpack_from('<Q', d, 64 + 16)
S = []
for l in subprocess.run(['readelf', '-sW', f], capture_output=True, text=True, check=True).stdout.splitlines():
    p = l.split()
    if len(p) >= 8 and p[3] == 'FUNC' and int(p[2], 0): S.append((int(p[1], 16), int(p[2], 0), p[7]))
if not S: sys.exit('no function symbols')
ent = {a - 16: n for a, _, n in S}; ent.update({a: n for a, _, n in S})     # a call goes to the header before the symbol
calls, refs, away, places = collections.defaultdict(set), collections.defaultdict(set), set(), 0
for a, n, name in S:
    n //= 4; ws = struct.unpack_from('<%dI' % n, d, a - base)
    for i, w in enumerate(ws):
        if w >> 26 in (0x25, 5):
            o = w & 0x3ffffff; t = ent.get(a + 4 * (i + o - ((o >> 25) << 26)))
            if t and t != name: calls[t].add(name)
        if w == 0xD61F0220 and i and ws[i - 1] == 0xD5033BBF: away.add(name); places += 1
        if w & 0xffe00000 == 0xd2800000:
            v = w >> 5 & 0xffff
            for x in ws[i + 1:i + 4]:
                if x & 0xff800000 == 0xf2800000 and x & 31 == w & 31: v |= (x >> 5 & 0xffff) << 16 * (x >> 21 & 3)
            for u in (v, v - 3):
                if u in ent and ent[u] != name: refs[ent[u]].add(name)
seen, q = set(away), list(away)
while q:
    for c in calls[q.pop()] - seen: seen.add(c); q.append(c)
print(len(S), 'functions;', places, 'switches in', len(away), 'of them:', *sorted(away))
print(len(seen), 'with those that lead there')
for x in sorted(seen): print(x, '| called by', *sorted(calls[x]), '| address in', *sorted(refs[x] - calls[x]))
