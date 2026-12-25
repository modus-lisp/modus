#!/usr/bin/env python3
"""Makes the bytes in lean/Mvmproof/CollBody.lean and CollLoop.lean from a dump of the image's code: collbody.py DUMP BASE [loop] > bytes
scan_word and copy_object are 1154 bytes; they begin with the bytes below.  The scan loop is the 401 bytes from 3891 before them."""
import sys
d = open(sys.argv[1], 'rb').read(); base = int(sys.argv[2], 0)
pat = bytes.fromhex('5250488b304889f04883e00f4883f801')
i = d.find(pat)
assert i >= 0 and d.find(pat, i + 1) < 0, 'not there, or there twice'
if sys.argv[3:] == ['loop']:
    name = 'loopB'; i -= 3891; b = d[i:i + 401]
    assert b[:3] == bytes.fromhex('4d39ea') and b[-5] == 0xe9
else:
    name = 'scanB'; b = d[i:i + 1154]
    assert b[-1] == 0xc3
print('-- at 0x%x' % (base + i))
print('def %s : List UInt8 := [' % name)
r = [', '.join('0x%02x' % x for x in b[k:k + 24]) for k in range(0, len(b), 24)]
print(',\n'.join('  ' + x for x in r) + ']')
