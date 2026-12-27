#!/usr/bin/env python3
"""gcm-test.py -- the attested builder's crypto block (AES-256-GCM, the end of the keys), run here.

  gcm-test.py BUILDER_DIR [VECTORS]

The block is taken out of BUILDER_DIR/builder.blob, the very bytes an SNP guest runs, mapped at its own
address in this process and called.  (Needs AES-NI and PCLMULQDQ, and vm.mmap_min_addr <= 65536.)
  * seal: VECTORS random messages (every number of blocks 0 to 16, the largest, all-zero and all-one keys among
    them) against Python's `cryptography', and against the Lisp implementation (crypto/gcm.lisp, on SBCL)
    for the shorter ones;
  * open: gives the text back; one random bit changed in the AAD, the ciphertext, the tag or the
    sequence number is refused, with the page left as it was; so is a size over 4000, or not whole blocks;
  * the end of the keys (LISP-ERASE), with its ranges pointed at a megabyte of ours: finds copies planted in
    memory -- a key's halves, its H as AES gives it, reversed, and as the cipher holds it -- and not near misses;
    a zero key is none; and the keys, not the copies, are zeroed.
builder-machine-test.py steps through both and looks at memory after every instruction.
"""
import ctypes
import os
import random
import re
import struct
import subprocess
import sys
import tempfile

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

B, N = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 3000
TREE = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../.."))
layout = open(B + "/builder.efi.layout").read()


def word(k):
    return int(re.search(":" + k + r"\s+#x([0-9A-Fa-f]+)", layout).group(1), 16)


CODE, MSG, SECRETS, FIELD = word("GCM-CODE"), word("MESSAGE-PAGE"), word("SECRETS-COPY"), 0x30000000
lst = open(B + "/builder.blob.shim.lst").read().split("\n")


def label(n):
    return next(int(x[:6], 16) for x in lst if x.endswith(" " + n + ":"))


C0, C1 = label("crypto-start"), label("crypto-end")
libc = ctypes.CDLL(None, use_errno=True)
libc.mmap.restype = ctypes.c_void_p
libc.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_long]


def mapped(addr, size):
    if libc.mmap(addr, size, 7, 0x100032, -1, 0) != addr:      # RWX, PRIVATE|ANON|FIXED_NOREPLACE
        sys.exit("gcm-test: cannot map %#x: errno %d" % (addr, ctypes.get_errno()))


mapped(SECRETS, 4096)
mapped(CODE, 4096)
mapped(MSG, 4096)
mapped(FIELD, 1 << 20)
put, get = lambda a, b: ctypes.memmove(a, bytes(b), len(b)), ctypes.string_at
put(CODE, open(B + "/builder.blob", "rb").read()[C0:C1])
fn = {n: ctypes.CFUNCTYPE(ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64)(CODE + label(n) - C0)
      for n in ("lisp-gcm", "lisp-erase")}


def call(n, a, b=0):
    """As Lisp calls it: A in RSI, B in RDI, tagged."""
    return fn[n](2 * b, 2 * a) // 2


rnd = random.Random(20261224)
fails = []


def check(ok, what):
    if not ok:
        fails.append(what)
        if len(fails) < 20:
            print("FAIL", what)


def page(seq, aad, text, tag=bytes(16)):
    return (tag + bytes(16) + seq.to_bytes(8, "little") + bytes(8) + aad + text).ljust(4096, b"\0")


vectors = []
for i in range(N):
    key = [bytes(32), b"\xff" * 32][i] if i < 2 else rnd.randbytes(32)
    n = 16 * (i if i <= 16 else 250 if i < 20 else rnd.choice([rnd.randrange(20), rnd.randrange(251), 76, 6]))
    seq = rnd.choice([1, 2, 3, (1 << 64) - 1, rnd.getrandbits(64)])
    aad = bytearray(rnd.randbytes(48))
    aad[6:8] = n.to_bytes(2, "little")
    text = rnd.randbytes(n)
    iv = seq.to_bytes(8, "little") + bytes(4)
    want = AESGCM(key).encrypt(iv, text, bytes(aad))
    ct, tag = want[:n], want[n:]
    put(SECRETS + 0x20, key)
    put(MSG, page(seq, bytes(aad), text))
    check(call("lisp-gcm", 0) == 1, "seal %d: refused" % i)
    sealed = page(seq, bytes(aad), ct, tag)
    check(get(MSG, 4096) == sealed, "seal %d (%d bytes): differs from `cryptography'" % (i, n))
    check(call("lisp-gcm", 1) == 1 and get(MSG, 4096) == page(seq, bytes(aad), text, tag), "open %d" % i)
    # one bit: of the tag, the sequence number, the AAD (not the size), the ciphertext
    at = rnd.choice([rnd.randrange(16), rnd.randrange(0x20, 0x28), rnd.choice([0x30, 0x35, 0x38, 0x5F])]
                    + ([0x60 + rnd.randrange(n)] if n else []))
    bad = bytearray(sealed)
    bad[at] ^= 1 << rnd.randrange(8)
    try:
        AESGCM(key).decrypt(bytes(bad[0x20:0x28]) + bytes(4), bytes(bad[0x60:0x60 + n] + bad[:16]), bytes(bad[0x30:0x60]))
        check(False, "tamper %d: `cryptography' takes it" % i)
    except InvalidTag:
        pass
    put(MSG, bad)
    check(call("lisp-gcm", 1) == 0 and get(MSG, 4096) == bytes(bad), "tamper %d at %#x: accepted or changed" % (i, at))
    if n <= 300 and len(vectors) < 400:
        vectors.append((key, iv, text, bytes(aad), ct, tag))
print("seal, open, tamper: %d messages" % N)
for n in (4001, 4016, 65535, 65520, 1, 15, 17, 95, 1217):
    p = bytearray(page(1, bytes(48), b""))
    p[0x36:0x38] = n.to_bytes(2, "little")
    put(MSG, p)
    check(call("lisp-gcm", 0) == 0 and call("lisp-gcm", 1) == 0 and get(MSG, 4096) == bytes(p), "size %d taken" % n)

# ---- the Lisp implementation, on the same inputs
with tempfile.TemporaryDirectory() as d:
    with open(d + "/v", "w") as f:
        for v in vectors:
            f.write("(%s)\n" % " ".join('"%s"' % x.hex() for x in v))
    prog = """(load "crypto/aes.lisp") (load "crypto/gcm.lisp")
(defun un (s) (let ((v (make-array (floor (length s) 2) :element-type '(unsigned-byte 8))))
  (dotimes (i (length v) v) (setf (aref v i) (parse-integer s :start (* 2 i) :end (+ 2 (* 2 i)) :radix 16)))))
(let ((n 0) (bad 0))
  (with-open-file (s "%s") (loop for v = (read s nil) while v do
    (destructuring-bind (k iv pt aad ct tag) (mapcar #'un v)
      (let ((r (aes-gcm-encrypt k iv pt aad)))
        (incf n) (unless (and (equalp (car r) ct) (equalp (cdr r) tag) (equalp (aes-gcm-decrypt k iv ct aad tag) pt)) (incf bad))))))
  (format t "~&LISP ~D ~D~%%" n bad))""" % (d + "/v")
    open(d + "/p.lisp", "w").write(prog)
    o = subprocess.run(["sbcl", "--noinform", "--non-interactive", "--load", d + "/p.lisp"], cwd=TREE,
                       capture_output=True, text=True).stdout
m = re.search(r"LISP (\d+) (\d+)", o)
check(m and m.group(1) == str(len(vectors)) and m.group(2) == "0", "the Lisp implementation: %r" % o[-200:])
print("crypto/gcm.lisp agrees on %s of them" % (m and m.group(1)))

# ---- the end of the keys
def h(k):
    return Cipher(algorithms.AES(k), modes.ECB()).encryptor().update(bytes(16))


def held(k):
    """H as the cipher holds it: reversed, times x in the field of x^128 + x^127 + x^126 + x^121 + 1."""
    n = int.from_bytes(h(k), "big") << 1
    return (n ^ (n >> 128) * (1 << 128 | 0xC2 << 120 | 1)).to_bytes(16, "little")


RANGES = CODE + label("count-ranges") - C0
put(RANGES, struct.pack("<6Q", FIELD, FIELD + (1 << 20) - 12, 4, 0, 0, 0))
keys = [rnd.randbytes(32) for _ in range(4)]
keys[2] = bytes(32)
field = bytearray(rnd.randbytes(1 << 20))
want, taken = [[0, 0, 0] for _ in range(4)], []
plant = [(k, i, p) for k in (0, 1, 3) for i, p in enumerate((keys[k][:16], keys[k][16:], h(keys[k]), h(keys[k])[::-1], held(keys[k])))]
for n, (k, i, p) in enumerate(plant + plant[::2] + plant[::3]):
    a = {0: 0, 1: (1 << 20) - 16}.get(n) if n < 2 else None         # the first place and the last
    while a is None or any(abs(a - x) < 32 for x in taken):
        a = 4 * rnd.randrange(8, (1 << 18) - 16)
    taken.append(a)
    field[a:a + 16] = p
    want[k][min(i, 2)] += 1
    while any(abs(a - x) < 32 for x in taken):
        a = 4 * rnd.randrange(8, (1 << 18) - 16)
    taken.append(a)                                                 # and a near miss: one bit
    miss = bytearray(p)
    miss[rnd.randrange(16)] ^= 1 << rnd.randrange(8)
    field[a:a + 16] = miss
    while any(abs(a - x) < 32 for x in taken):                      # and one 4-aligned places do not see
        a = 4 * rnd.randrange(8, (1 << 18) - 16) + rnd.randrange(1, 4)
    taken.append(a)
    field[a:a + 16] = p
page = rnd.randbytes(32) + b"".join(keys) + rnd.randbytes(4096 - 160)
put(SECRETS, page)
put(MSG, bytes(4096))
put(FIELD, field)
call("lisp-erase", 0)
got = struct.unpack("<32I", get(MSG, 128))
for k in range(4):
    w = [0] * 7 if k == 2 else [1, *want[k], *want[k]]
    check(list(got[8 * k:8 * k + 7]) == w, "key %d: counted %s, wanted %s" % (k, got[8 * k:8 * k + 7], w))
check(get(SECRETS, 4096) == page[:32] + bytes(128) + page[160:], "the keys are not zeroed, or more is")
check(get(FIELD, 1 << 20) == bytes(field), "counting changed what it looked at")
print("the end of the keys: %d planted, each counted; near misses not" % len(plant + plant[::2] + plant[::3]))
print("FAIL (%d)" % len(fails) if fails else "PASS")
sys.exit(1 if fails else 0)
