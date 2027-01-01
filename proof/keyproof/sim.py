#!/usr/bin/env python3
"""sim.py SIMULATE [N] -- the Lean model of the CPU (Ops.intel) runs the released crypto block; the answers are checked against
Python's `cryptography` (AES-256-GCM, SP 800-38D) and against a count done here.

  seal     N random messages (sizes 4000, 1216, 96, 0, 16, then 0 .. 256 by 16; random keys, IVs and headers): ciphertext and tag are AESGCM's, RAX 2
  open     the same sealed by AESGCM, opened: RAX 2 and the payload; with one bit of tag, header or ciphertext changed: RAX 0, and
           the page as it was
  size     a size not a multiple of 16, or over 4000: RAX 0, the page as it was
  erase    random keys (one of them zero), copies of the five forms of key 0 and key 2 and near misses planted, the scan's table
           cut down to what is planted (the real one is 3 GB): every record is the count done here, the keys are zero
  and in every case: all XMM registers zero, the return taken (RIP the return address, RSP + 8).
"""
import os
import random
import struct
import subprocess
import sys

from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

sim = subprocess.Popen([sys.argv[1]], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
N = int(sys.argv[2]) if len(sys.argv) > 2 else 40
fails = 0


def ask(line):
    sim.stdin.write(line + "\n")
    sim.stdin.flush()
    w = sim.stdout.readline().split()
    if not w or w[0] != "ok":
        raise SystemExit("simulate: %s" % " ".join(w))
    return int(w[1]), int(w[2]), w[3] == "true", bytes.fromhex(w[4]), bytes.fromhex(w[5]), int(w[6]), int(w[7])


def check(ok, what):
    global fails
    if not ok:
        fails += 1
        print("FAIL", what)


def returned(r, what):
    rax, steps, xz, page, keys, rip, rsp = r
    check(xz, what + ": XMM registers not zero")
    check(rip == 0x7FFF000 and rsp == 0x8000008, what + ": no return (rip %x rsp %x)" % (rip, rsp))
    return r


def page_for(size, payload, seq, aad):
    p = bytearray(os.urandom(4096))
    p[0:16] = os.urandom(16)
    p[0x20:0x28] = struct.pack("<Q", seq)
    p[0x30:0x60] = aad
    p[0x36:0x38] = struct.pack("<H", size)
    p[0x60:0x60 + len(payload)] = payload
    return p


def gcm(op, keys, page):
    return returned(ask("gcm %d %s %s" % (op, keys.hex(), bytes(page).hex())), "gcm %d" % op)


steps = {}
for n in range(N):
    keys = os.urandom(128)
    k0 = keys[:32]
    size = [4000, 1216, 96, 0, 16][n] if n < 5 else 16 * random.randrange(0, 17)   # the model takes about 0.2 ms a step
    seq = random.getrandbits(64)
    aad = bytearray(os.urandom(48))
    aad[6:8] = struct.pack("<H", size)
    payload = os.urandom(size)
    iv = struct.pack("<Q", seq) + bytes(4)
    out = AESGCM(k0).encrypt(iv, payload, bytes(aad))
    ct, tag = out[:-16], out[-16:]
    # seal
    p = page_for(size, payload, seq, aad)
    rax, st, _, page, _, _, _ = gcm(0, keys, p)
    want = bytearray(p); want[0:16] = tag; want[0x60:0x60 + size] = ct
    check(rax == 2 and page == bytes(want), "seal, size %d" % size)
    steps.setdefault("seal %d" % size, st)
    # open
    p = page_for(size, ct, seq, aad); p[0:16] = tag
    rax, st, _, page, _, _, _ = gcm(1, keys, p)
    want = bytearray(p); want[0x60:0x60 + size] = payload
    check(rax == 2 and page == bytes(want), "open, size %d" % size)
    steps.setdefault("open %d" % size, st)
    # one bit changed: in the tag, the header (not its size), or the ciphertext
    where = random.choice([b for b in range(0, 128)] + [b for b in range(0x180, 0x300) if not 0x1B0 <= b < 0x1C0] +
                          [b for b in range(0x300, 0x300 + 8 * size)])
    q = bytearray(p); q[where // 8] ^= 1 << (where % 8)
    rax, _, _, page, _, _, _ = gcm(1, keys, q)
    check(rax == 0 and page == bytes(q), "open, bit %d changed: not refused" % where)
# sizes refused
for size in (8, 17, 4016, 4096, 0xFFF0):
    p = page_for(size, b"", 1, os.urandom(48))
    for op in (0, 1):
        rax, _, _, page, _, _, _ = gcm(op, os.urandom(128), p)
        check(rax == 0 and page == bytes(p), "size %d, op %d: not refused" % (size, op))


# ---------------------------------------------------------------- the end of the keys
def forms(key):
    h = Cipher(algorithms.AES(key), modes.ECB()).encryptor().update(bytes(16))
    r = int.from_bytes(h[::-1], "little") << 1
    if r >> 128:
        r ^= (1 << 128) | (1 << 127) | (1 << 126) | (1 << 121) | 1
    return [key[:16], key[16:], h, h[::-1], r.to_bytes(16, "little")]


PLANT = 0x30000
for n in range(max(4, N // 10)):
    keys = [os.urandom(32) for _ in range(4)]
    keys[random.choice([1, 3])] = bytes(32)
    field = bytearray(os.urandom(4096))
    slots = random.sample(range(64), 10)          # 64-byte slots: a form, then a near miss or an unaligned copy
    for (k, f), slot in zip([(k, f) for k in (0, 2) for f in forms(keys[k])], slots):
        at = 64 * slot + 4 * random.randrange(0, 4)
        field[at:at + 16] = f
        near = bytearray(f); near[random.randrange(16)] ^= 1 << random.randrange(8)
        at2 = 64 * slot + 32 + random.choice([0, 1, 2, 3])
        field[at2:at2 + 16] = near if at2 % 4 == 0 else f
    rows = [(0x1C000, 0x1D000, 16), (PLANT, PLANT + 4096 - 12, 4)]
    mem = {}
    for i, b in enumerate(b"".join(keys)):
        mem[0x1C020 + i] = b
    for i, b in enumerate(field):
        mem[PLANT + i] = b
    places = [a for lo, hi, s in rows for a in range(lo, hi, s)]

    def cnt(v):
        return sum(1 for a in places if bytes(mem.get(a + i, 0) for i in range(16)) == v) % 2 ** 32
    recs = bytearray(128)
    for k in range(4):
        if keys[k] == bytes(32):
            continue
        f = forms(keys[k])
        before = [cnt(f[0]), cnt(f[1]), cnt(f[2]) + cnt(f[3]) + cnt(f[4])]
        for i in range(32):
            mem[0x1C020 + 32 * k + i] = 0
        after = [cnt(f[0]), cnt(f[1]), cnt(f[2]) + cnt(f[3]) + cnt(f[4])]
        recs[32 * k:32 * k + 28] = struct.pack("<7I", 1, *before, *after)
    rowtxt = ";".join("%d,%d,%d" % r for r in rows)
    r = returned(ask("erase %s %s %s %d:%s" % (b"".join(keys).hex(), bytes(4096).hex(), rowtxt, PLANT, field.hex())), "erase")
    rax, st, _, page, ks, _, _ = r
    check(rax == 0, "erase: RAX %d" % rax)
    check(ks == bytes(128), "erase: keys left")
    check(page[:128] == bytes(recs) and page[128:] == bytes(4096 - 128), "erase: records %s, want %s" % (page[:128].hex(), recs.hex()))
    check(all(struct.unpack_from("<3I", recs, 32 * k + 4) == (2, 2, 3) for k in (0, 2)), "erase: the plants were not counted")
    steps.setdefault("erase", st)

sim.stdin.close()
print("steps: " + ", ".join("%s %d" % kv for kv in sorted(steps.items())))
if fails:
    print("FAIL sim.py: %d" % fails)
    sys.exit(1)
print("PASS sim.py: %d messages sealed, opened, opened changed; 10 sizes refused; %d erasures" % (N, max(4, N // 10)))
