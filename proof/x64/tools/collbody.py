#!/usr/bin/env python3
"""Makes the bytes in lean/Mvmproof/CollBody.lean, CollLoop.lean and CollRoots.lean from a dump of the image's code: collbody.py DUMP BASE [loop|roots] > bytes
scan_word and copy_object are 1154 bytes; they begin with the bytes below.  The scan loop is the 401 bytes from 3891 before them, and the pieces that look at the
roots are where `R` says."""
import sys
d = open(sys.argv[1], 'rb').read(); base = int(sys.argv[2], 0)
pat = bytes.fromhex('5250488b304889f04883e00f4883f801')
i = d.find(pat)
assert i >= 0 and d.find(pat, i + 1) < 0, 'not there, or there twice'
R = [('rtAB', 8028, 501, '833c25'), ('rtBB', 7527, 935, '48c745e0'), ('rtDB', 6163, 515, '4151415241544156'), ('rtEB', 5648, 99, '833c25'), ('rtFB', 3993, 102, '833c25')]
if sys.argv[3:] == ['loop']: P = [('loopB', 3891, 401, '4d39ea')]
elif sys.argv[3:] == ['roots']: P = R
else: P = [('scanB', 0, 1154, '5250')]
for name, o, n, h in P:
    b = d[i - o:i - o + n]
    assert b.startswith(bytes.fromhex(h)), name + ': ' + b[:8].hex()
    print('-- at 0x%x' % (base + i - o))
    print('def %s : List UInt8 := [' % name)
    r = [', '.join('0x%02x' % x for x in b[k:k + 24]) for k in range(0, len(b), 24)]
    print(',\n'.join('  ' + x for x in r) + ']')
