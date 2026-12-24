#!/usr/bin/env python3
"""gcm-test.py -- the attested builder's crypto block (AES-256-GCM, key patterns, key scan), run here.

  gcm-test.py BUILDER_DIR [VECTORS]

The block is taken out of BUILDER_DIR/builder.blob, the very bytes an SNP guest runs, mapped at its own
address in this process and called.  (Needs AES-NI and PCLMULQDQ, and vm.mmap_min_addr <= 65536.)
  * seal: VECTORS random messages (every size 0..64, the largest, all-zero and all-one keys among them)
    against Python's `cryptography', and against the Lisp implementation (crypto/gcm.lisp, on SBCL)
    for the shorter ones;
  * open: gives the text back; one random bit changed in the AAD, the ciphertext, the tag or the
    sequence number is refused, with the page left as it was; so is a size over 4000;
  * the work area is zero after every call;
  * patterns: both halves of a key, its H and H reversed; a zero key gives none;
  * scan: finds copies planted in memory, not near misses, and zeroes them when told to.
"""
import ctypes
import os
import random
import re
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


CODE, WORK, SECRETS = word("GCM-CODE"), word("GCM-WORK"), word("SECRETS-COPY")
MSG, PAT, FIELD = WORK + 0x1000, WORK + 0x2000, 0x30000000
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
mapped(WORK, 3 * 4096)
mapped(FIELD, 1 << 20)
put, get = lambda a, b: ctypes.memmove(a, bytes(b), len(b)), ctypes.string_at
put(CODE, open(B + "/builder.blob", "rb").read()[C0:C1])
fn = {n: ctypes.CFUNCTYPE(ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64)(CODE + label(n) - C0)
      for n in ("lisp-gcm", "lisp-patterns", "lisp-scan")}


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


def quiet(what):
    check(get(WORK, 4096) == bytes(4096), what + ": the work area is not zero")


vectors = []
for i in range(N):
    key = [bytes(32), b"\xff" * 32][i] if i < 2 else rnd.randbytes(32)
    n = i if i <= 64 else 4000 if i < 70 else rnd.choice([rnd.randrange(300), rnd.randrange(4001), 1216, 96])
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
    quiet("seal %d" % i)
    check(call("lisp-gcm", 1) == 1 and get(MSG, 4096) == page(seq, bytes(aad), text, tag), "open %d" % i)
    quiet("open %d" % i)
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
    quiet("tamper %d" % i)
    if n <= 300 and len(vectors) < 400:
        vectors.append((key, iv, text, bytes(aad), ct, tag))
print("seal, open, tamper: %d messages" % N)
for n in (4001, 65535):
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

# ---- patterns
keys = [rnd.randbytes(32) for _ in range(4)]
put(SECRETS + 0x20, keys[0] + keys[1] + bytes(32) + keys[3])


def h(k):
    return Cipher(algorithms.AES(k), modes.ECB()).encryptor().update(bytes(16))


pats, n = [], 0
put(PAT, bytes(4096))
for k in range(4):
    r = call("lisp-patterns", k, n)
    check(r == (0 if k == 2 else 4), "patterns of key %d: %d" % (k, r))
    if r:
        pats += [keys[k][:16], keys[k][16:], h(keys[k]), h(keys[k])[::-1]]
        n += 4
    quiet("patterns")
check(get(PAT, 256) == b"".join(pats).ljust(256, b"\0"), "patterns: not the halves, H, H reversed")
check(get(MSG, 16) == pats[2] and get(MSG + 64, 16) == pats[3], "patterns: no H for the scan to find")

# ---- the scan
field = bytearray(rnd.randbytes(1 << 20))
where = {}
for i, p in enumerate(pats):
    for _ in range(i % 3):
        a = 4 * rnd.randrange(4, (1 << 18) - 8)
        if all(abs(a - x) >= 16 for x in where):
            where[a] = i
            field[a:a + 16] = p
        near = 4 * rnd.randrange(4, (1 << 18) - 8)
        if all(abs(near - x) >= 32 for x in where):
            field[near:near + 16] = p[:15] + bytes([p[15] ^ 1])
for a in (0, (1 << 20) - 16):                                       # the first place and the last
    where[a] = 0
    field[a:a + 16] = pats[0]


def scan(zero):
    put(PAT + 0x100, bytes(0x44))
    put(PAT + 0x144, n.to_bytes(4, "little") + bytes([zero, 0, 0, 0]))
    call("lisp-scan", FIELD, FIELD + (1 << 20))
    c = get(PAT + 0x100, 0x44)
    return [int.from_bytes(c[4 * i:4 * i + 4], "little") for i in range(17)]


put(FIELD, field)
want = [sum(v == i for v in where.values()) for i in range(16)]
got = scan(0)
check(got[:16] == want and got[16] == min(16, len(where)), "scan: %s, wanted %s" % (got, want))
check(get(FIELD, 1 << 20) == bytes(field), "scan: changed what it was only to count")
check(scan(1)[:16] == want, "scan, zeroing: counts")
for a in where:
    field[a:a + 16] = bytes(16)
check(get(FIELD, 1 << 20) == bytes(field), "scan: did not zero exactly what it found")
check(sum(scan(0)[:16]) == 0, "scan: still finds something")
print("scan: %d planted, each found, zeroed, gone; near misses left alone" % len(where))
print("FAIL (%d)" % len(fails) if fails else "PASS")
sys.exit(1 if fails else 0)
