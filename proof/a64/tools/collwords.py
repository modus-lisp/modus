#!/usr/bin/env python3
"""The collector's words, as a Lean table: collwords.py IMAGE FROM TO NAME  (addresses in hex, TO not included; file offset = address - 0x400000)."""
import struct, sys
img, a, b, name = sys.argv[1], int(sys.argv[2], 16), int(sys.argv[3], 16), sys.argv[4]
d = open(img, 'rb').read()[a - 0x400000:b - 0x400000]
w = ['0x%08x' % x for x in struct.unpack('<%dI' % (len(d) // 4), d)]
print('def %s : List UInt32 := [' % name)
print(',\n'.join('  ' + ', '.join(w[i:i + 12]) for i in range(0, len(w), 12)) + ']')
