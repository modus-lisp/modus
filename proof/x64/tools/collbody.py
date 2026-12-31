#!/usr/bin/env python3
"""Makes the bytes in lean/Mvmproof/CollBody.lean, CollLoop.lean, CollRoots.lean, CollSwap.lean, CollEntry.lean, Park.lean and Raise.lean from a dump of the image's code: collbody.py DUMP BASE [loop|roots|swap|entry|park|raise] > bytes
scan_word and copy_object are 1632 bytes; they begin with the bytes below.  The scan loop is the 401 bytes from 4074 before them, and the pieces that look at the
roots are where `R` says; those after the loop where `W` does (the first is the loop, too, for it goes back there).
The entry is what comes before the roots.  The routine in which a thread waits for a collection is the last before scan_word; the one a check calls when there is no room after a collection comes 1675 after it."""
import sys
d = open(sys.argv[1], 'rb').read(); base = int(sys.argv[2], 0)
pat = bytes.fromhex('5250488b304889f04883e00f4883f801')
i = d.find(pat)
assert i >= 0 and d.find(pat, i + 1) < 0, 'not there, or there twice'
R = [('rtAB', 8250, 521, '833c25'), ('rtBB', 7729, 1374, '48c745e0'), ('rtDB', 6355, 515, '4151415241544156'), ('rtEB', 5840, 99, '833c25'), ('rtFB', 4176, 102, '833c25')]
W = [('swAB', 4074, 1079, '4d39ea'), ('swBB', 2489, 275, '833c25'), ('swCB', 987, 167, '833c25'), ('swXB', 820, 121, 'e856000000'), ('swDB', 699, 321, '4c89e0'), ('swEB', -1632, 43, '4889ec')]
if sys.argv[3:] == ['loop']: P = [('loopB', 4074, 401, '4d39ea')]
elif sys.argv[3:] == ['roots']: P = R
elif sys.argv[3:] == ['swap']: P = W
elif sys.argv[3:] == ['entry']: P = [('enB', 10267, 2017, '505657')]
elif sys.argv[3:] == ['park']: P = [('parkB', 378, 378, '57565241')]
elif sys.argv[3:] == ['raise']: P = [('raB', -1675, 289, '5152833c25')]
else: P = [('scanB', 0, 1632, '5250')]
for name, o, n, h in P:
    b = d[i - o:i - o + n]
    assert b.startswith(bytes.fromhex(h)), name + ': ' + b[:8].hex()
    print('-- at 0x%x' % (base + i - o))
    print('def %s : List UInt8 := [' % name)
    r = [', '.join('0x%02x' % x for x in b[k:k + 24]) for k in range(0, len(b), 24)]
    print(',\n'.join('  ' + x for x in r) + ']')
