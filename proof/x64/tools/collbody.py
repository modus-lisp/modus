#!/usr/bin/env python3
"""Makes the bytes in lean/Mvmproof/CollBody.lean, CollLoop.lean, CollRoots.lean, CollSwap.lean and CollEntry.lean from a dump of the image's code: collbody.py DUMP BASE [loop|roots|swap|entry] > bytes
scan_word and copy_object are 1154 bytes; they begin with the bytes below.  The scan loop is the 401 bytes from 3906 before them, and the pieces that look at the
roots are where `R` says; those after the loop where `W` does (the first is the loop, too, for it goes back there).
The entry is what comes before the roots."""
import sys
d = open(sys.argv[1], 'rb').read(); base = int(sys.argv[2], 0)
pat = bytes.fromhex('5250488b304889f04883e00f4883f801')
i = d.find(pat)
assert i >= 0 and d.find(pat, i + 1) < 0, 'not there, or there twice'
R = [('rtAB', 8073, 521, '833c25'), ('rtBB', 7552, 982, '48c745e0'), ('rtDB', 6178, 515, '4151415241544156'), ('rtEB', 5663, 99, '833c25'), ('rtFB', 4008, 102, '833c25')]
W = [('swAB', 3906, 1079, '4d39ea'), ('swBB', 2321, 275, '833c25'), ('swCB', 953, 133, '833c25'), ('swXB', 820, 121, 'e856000000'), ('swDB', 699, 321, '4c89e0'), ('swEB', -1154, 43, '4889ec')]
if sys.argv[3:] == ['loop']: P = [('loopB', 3906, 401, '4d39ea')]
elif sys.argv[3:] == ['roots']: P = R
elif sys.argv[3:] == ['swap']: P = W
elif sys.argv[3:] == ['entry']: P = [('enB', 10080, 2007, '505657')]
else: P = [('scanB', 0, 1154, '5250')]
for name, o, n, h in P:
    b = d[i - o:i - o + n]
    assert b.startswith(bytes.fromhex(h)), name + ': ' + b[:8].hex()
    print('-- at 0x%x' % (base + i - o))
    print('def %s : List UInt8 := [' % name)
    r = [', '.join('0x%02x' % x for x in b[k:k + 24]) for k in range(0, len(b), 24)]
    print(',\n'.join('  ' + x for x in r) + ']')
