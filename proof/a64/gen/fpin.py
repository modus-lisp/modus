"""python3 -I fpin.py SEED COUNT > pairs: operands for fprun.s, of every kind of double (and, for the last column, of integer)."""
import random, struct, sys
r = random.Random(int(sys.argv[1])); F = 2**52 - 1
def pick():
    g = r.getrandbits(1) << 63; f = r.getrandbits(52); k = r.randrange(12)
    if k == 0: return g
    if k == 1: return g | 0x7FF << 52
    if k == 2: return g | 0x7FF << 52 | 1 << r.randrange(52)            # NaNs, both sorts
    if k == 3: return g | 0x7FF << 52 | f
    if k == 4: return g | f >> r.randrange(52)                          # subnormals
    if k == 5: return g | r.randrange(1, 60) << 52 | f                  # the smallest normals: products and quotients that underflow
    if k == 6: return g | r.randrange(0x7F0, 0x7FF) << 52 | f
    if k == 7: return g | r.randrange(0x438, 0x442) << 52 | f           # near 2^63
    if k == 8: return g | r.randrange(0x438, 0x442) << 52 | r.choice([0, F, 1])
    if k == 9: n = r.randrange(52); return g | r.randrange(0x3C0, 0x440) << 52 | f >> n << n   # few bits: ties
    if k == 10: return r.getrandbits(64) >> r.randrange(64)
    return r.getrandbits(64)
o = bytearray()
for _ in range(int(sys.argv[2])):
    a = pick(); b = pick(); k = r.randrange(8)
    if k == 0: b = a ^ r.randrange(4) ^ r.getrandbits(1) << 63          # near-equal
    if k == 1: b = (a & ~(0x7FF << 52)) | ((a >> 52 & 0x7FF) - r.randrange(50, 56)) % 0x7FF << 52   # the rounding bit apart
    o += struct.pack('<QQ', a, b)
sys.stdout.buffer.write(o)
