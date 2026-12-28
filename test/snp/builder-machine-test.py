#!/usr/bin/env python3
"""builder-machine-test.py -- the attested builder, its very ROM and blob, on a plain machine (machine.py).

  builder-machine-test.py BUILDER_DIR WORKDIR [CASE ...]        JOBS=8: guests at once, about 6 GB of RAM each

machine.py plays the SEV-SNP host and the PSP, so what an SNP host never shows can be looked at here:
  pages        what the kernel finds when it starts: every page private and valid, or shared, never validated twice;
               all of RAM zero but what is meant to be there, though the machine started full of rubbish and the host
               put more behind the blob's end; the page tables; one copy of the PSP's keys
  shim-WHAT    a host that refuses a page state, a PVALIDATE that fails, a GHCB not registered, a port refused: the
               guest ends, with the code for it
  scan-table   the places the blob's own scan looks at, its ranges and steps, are exactly what they must be
  keys-differ  the crypto block (seal, open, an open that is refused, the end of the keys), an instruction at a time, under
               64 sets of random VMPCKs with everything else equal.  At every step RIP, the flags and all general
               registers, and so every address, must be the same for all; so must what is written, but for the
               message's ciphertext and tag and the keys themselves.  An XMM register that is not the same may give away
               its value if it can have few: one is flagged if two of the 64 sets give it the same value (2^11 values or
               fewer almost surely do, 2^16 seldom), or if all that varies in it is one 32-bit word, or copies of one.
               The end of the keys runs over part of the secrets page, at the blob's own step, and over 1 KB of memory made of pieces
               of the first set's keys: of both halves and the three forms of H of all four, less one bit, and half of each
  depends-WHAT the same routines, once for every bit of a key and once for every bit of H (put in its register as
               AES gives it), that bit flipped: which bits of what the host may see then change, at each step?  A bit of a
               general register, of the flags or of RIP must depend on none of them or on 64 or more; so must
               an XMM register, whole, since the host sees 16 bytes of it at a time, encrypted.  The exceptions are in NARROW.
               In the end of the keys one of the memory's pieces is a whole half: there "all 128 are equal" is seen to
               depend on 128 bits.  (This counts what a value depends on, keys-differ how many values it has: a parity passes
               the first and not the second)
  keys-control-WHAT   that they catch: `count', the scan's loop as it was through commit 9ff6fdd5 (PCMPEQB, PMOVMSKB); `byte', one byte
               of a key left alone in XMM1; `step', the secrets page scanned at every 4 bytes; `depends', the first of them by the
               dependency count
  secrets      in a real round: after each instruction of both messages to the PSP no round key, no form of H and no
               keystream in the pages the cipher works on, in the stack, or as half of a general register; all of RAM searched
               after each message.  Of the end of the keys, two stretches of 4,000 instructions are looked at so, and all
               of RAM three times
  none         a little "build" (test/ab-fail-closed.lisp): the control, `result ok', and the bytes come out right
  no-output error exhaust   it goes wrong: the manifest must never say `result ok'
  big          60 MB through the results region, byte for byte
  too-big      an output larger than the region: said so, no done marker
  wild         a wild read inside a HANDLER-CASE: the guest stops, no handler runs
  planted      the build hides half a VMPCK in RAM: no results, and RAM is zeroed
  unknown-target no-target no-inputs oversize changed-archive wrong-host-data zero-host-data   refused, nothing built
  psp-WHAT     a bad answer from the PSP's side: no report, so refused
  changed-blob stage 0 does not run it
  stop-POINT   any exception or interrupt stops the guest for good: delivered as events, at seven moments of its life,
               all 256 vectors during the build, a choice elsewhere (inside the cipher, at a guest request,
               in the last HLT ...).  After each: the line naming the vector, the request to end the guest, HLT, the
               keys, the registers and RAM zero, and one more NMI changes nothing.  CONTROL: a gate pointed at an
               IRETQ, and the guest goes on
  stop-twice   a second event N instructions into STOP, for every N up to 160: the guest ends, the keys and XMM registers
               zero.  And forty events a few instructions apart: it ends
  stop-before  events before the shim has its interrupt table: the CPU shuts down, and memory is as it was
"""
import hashlib
import multiprocessing
import os
import re
import struct
import sys
import time

from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

from abguest import TREE, ab_results, archive, layout_word
from machine import HOST, REGS, SHARED, VALID, Machine

B, W = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
os.makedirs(W, exist_ok=True)
MB = 1 << 20
ROM, BLOB = (open(B + "/" + n, "rb").read() for n in ("stage0.rom", "builder.blob"))
KERNEL = BLOB[0x10000:]
RAM, RESULTS, SHARE, IDT, SECRETS, MSG, CPUID, PT = (layout_word(B, k) for k in (
    "RAM-END", "RESULTS-BASE", "SNP-SHARED-BASE", "IDT", "SECRETS-COPY", "MESSAGE-PAGE", "CPUID-COPY", "PAGE-TABLES"))
LST = open(B + "/builder.blob.shim.lst").read().split("\n")


def label(n):
    return next(int(x[:6], 16) for x in LST if x.endswith(" " + n + ":"))


def low(n):
    """Where label N of the shim's LOW-IMAGE is once that is copied."""
    return IDT + label(n) - label("low-image")


def check(ok, what):
    if not ok:
        raise AssertionError(what)


# ---------------------------------------------------------------- the archive

BUILDS = {  # case -> (output bytes, what the manifest's result line must start with)
    "none": (1000, "result ok"),
    "no-output": (1000, "result failed no output /out/x.bin"),
    "error": (1000, "result failed the build went wrong"),
    "exhaust": (1000, "result failed heap exhausted"),
    "big": (60 * MB, "result ok"),
    "too-big": (113 * MB, None),
    "wild": (1000, None),
    "planted": (1000, None),
}
TAR = W + "/machine.tar"


def make_archive():
    return archive(TAR, "\n".join(
        ['("%s" :script "x.lisp" :root "/modus/" :env (("MODUS_AB_FAIL" . "%s") ("MODUS_AB_BYTES" . "%d") '
         '("MODUS_AB_FAIL_OUT" . "/out/x.bin")) :outputs ("/out/x.bin"))' % (c, c, n) for c, (n, _) in BUILDS.items()]
        + ['("forever" :script "f.lisp" :root "/modus/" :env () :outputs ("/out/x"))']),
        {"modus/x.lisp": open(TREE + "/test/ab-fail-closed.lisp", "rb").read(),
         "modus/f.lisp": b"(let ((n 0)) (loop (setq n (logand (+ n (length (list n n))) 1048575))))"})


H = make_archive()
INPUTS = open(TAR, "rb").read()
os.unlink(TAR)


def machine(target="none", inputs=INPUTS, host_data=None, blob=BLOB):
    files = {} if inputs is None else {"opt/modus/inputs": inputs}
    if target is not None:
        files["opt/modus/target"] = target.encode()
    return Machine(ROM, blob, RAM, files, bytes.fromhex(host_data or H))


def results(m, work):
    class Memory:
        def memory(self, at, n, tmp):
            return m.shared[at:at + n]
    os.makedirs(work, exist_ok=True)
    try:
        got = ab_results.fetch(Memory(), B + "/builder.efi.layout", work)
    except SystemExit as e:
        if e.code == 3:
            return None
        raise AssertionError(str(e.code))
    out = {n: open(os.path.join(work, os.path.basename(n)), "rb").read() for n, _, _ in got}
    for n in out:
        os.unlink(os.path.join(work, os.path.basename(n)))
    return out


# ---------------------------------------------------------------- the shim

def pages():
    m = machine()
    m.debug(more=[0x100000])
    check(m.run() == "breakpoint" and m.reg("rip") == 0x100000, "the kernel was not reached")
    check(not m.faults, m.faults[:5])
    want = bytearray(RAM >> 12)
    for lo, hi, state in ((0, 0xA0000, VALID), (0x100000, SHARE, VALID), (SHARE, SHARE + 2 * MB, SHARED),
                          (SHARE + 2 * MB, RESULTS, VALID), (RESULTS, RAM, SHARED)):
        want[lo >> 12:hi >> 12] = bytes([state]) * (hi - lo >> 12)
    check(m.pages == want, "page states: %s" % [(hex(i << 12), a, b) for i, (a, b) in enumerate(zip(m.pages, want)) if a != b][:5])
    p = m.private
    check(p[0x100000:0x100000 + len(KERNEL)] == KERNEL, "the kernel is not at #x100000")
    image = bytearray(BLOB[label("low-image"):label("low-end")])
    image[low("wipe-end") - IDT:low("wipe-end") - IDT + 8] = RAM.to_bytes(8, "little")
    for a in (SECRETS, CPUID):
        image[a - IDT:a - IDT + 4096] = p[a:a + 4096]
    now = bytearray(p[IDT:IDT + len(image)])
    now[low("gdt") - IDT + 0x25] &= ~2                       # LTR sets the TSS's busy bit
    check(now == image, "low RAM is not the shim's image")
    check(p[SECRETS + 0x20:SECRETS + 0xA0] == b"".join(m.keys), "the keys' copy")
    check(all(p.find(k) == [SECRETS + 0x20 + 32 * i] for i, k in enumerate(m.keys)), "a key is in RAM twice")
    for lo, hi in ((0, PT), (PT + 0x6000, IDT), (IDT + len(image), 0xA0000), (0x100000 + len(KERNEL), SHARE),
                   (SHARE + 2 * MB, RESULTS)):
        check(p.zero(lo, hi), "[%x, %x) is not zero" % (lo, hi))
    for a in range(0, 1 << 32, 2 * MB):
        shared = SHARE <= a < SHARE + 2 * MB or RESULTS <= a < RAM
        check(m.translate(a) == (a if shared else a + (1 << 40)), "%x is mapped to %x" % (a, m.translate(a) or 0))
    check([m.reg(r) for r in ("r12", "r14", "r15", "rsp")] == [0x10000000, layout_word(B, "HEAP-END"), 0xDEAD0001,
                                                                layout_word(B, "STACK-TOP")], "registers")
    m.close()
    return "%d pages valid, each once, %d shared; the rest of RAM zero" % (want.count(VALID), want.count(SHARED))


def shim(kind, bad, code):
    """A host that answers BAD to one request of KIND by the shim (not by stage 0): the guest ends with CODE."""
    def host_says(k, v):
        if k != kind:
            return v
        if k == "port":
            return bad
        if not 0x1000000 <= m.reg("rip") < 0x1010000:
            return v
        m.n += 1
        return bad if m.n == (1 if k == "register" else 40) else v
    m = machine()
    m.n, m.host_says = 0, host_says
    r = m.run(until=lambda: m.ended is not None)
    check(r == "until" and m.ended == 0xB100 | code << 16, "%s, %x" % (r, m.ended or 0))
    check(m.run() == "hlt" and len(m.console) <= 1, "said %r" % bytes(m.console))
    m.close()
    return "terminate, code %d" % code


# ---------------------------------------------------------------- key material

def sbox():
    p = q = 1
    s = [0x63] * 256
    while True:
        p = p ^ (p << 1 & 0xFF) ^ (0x1B if p & 0x80 else 0)
        for i in (1, 2, 4):
            q ^= q << i & 0xFF
        q ^= 0x09 if q & 0x80 else 0
        x = q
        for i in range(1, 5):
            x ^= (q << i | q >> 8 - i) & 0xFF
        s[p] = x ^ 0x63
        if p == 1:
            return s


SBOX = sbox()


def key_material(key):
    """What the cipher makes of KEY and must never store: the round keys (FIPS 197) but the key itself, and H."""
    w, rcon = [key[i:i + 4] for i in range(0, 32, 4)], 1
    for i in range(8, 60):
        t = w[-1]
        if i % 8 == 0:
            t = bytes(SBOX[x] for x in t[1:] + t[:1])
            t, rcon = bytes([t[0] ^ rcon]) + t[1:], rcon * 2
        elif i % 8 == 4:
            t = bytes(SBOX[x] for x in t)
        w.append(bytes(a ^ b for a, b in zip(w[-8], t)))
    out = {"round key %d" % i: b"".join(w[4 * i:4 * i + 4]) for i in range(2, 15)}
    h = Cipher(algorithms.AES(key), modes.ECB()).encryptor().update(bytes(16))
    n = int.from_bytes(h, "big") << 1
    held = (n ^ (n >> 128) * (1 << 128 | 0xC2 << 120 | 1)).to_bytes(16, "little")
    return {**out, "H": h, "H reversed": h[::-1], "H*x": held, "H*x reversed": held[::-1]}


def keystream(key, page, opening):
    """The message's keystream, but where the text is zero: there it is the message, and on the wire."""
    aes = Cipher(algorithms.AES(key), modes.ECB()).encryptor()
    size = struct.unpack_from("<H", page, 0x36)[0]
    out = {}
    for c in range(1, size // 16 + 2):
        ks = aes.update(page[0x20:0x28] + bytes(4) + c.to_bytes(4, "big"))
        text = page[0x50 + 16 * c - 16:0x60 + 16 * c - 16]
        if c == 1 or (text != ks if opening else any(text)):
            out["keystream %d" % c] = ks
    return out


def secrets():
    m = machine()
    gcm, erase, found, steps = low("lisp-gcm"), low("lisp-erase"), [], [0]
    always = key_material(m.keys[0])
    names = ("rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15")

    def look(bad, top):
        halves = {b[i:i + 8]: n for n, b in bad.items() for i in (0, 8)}

        def step():
            steps[0] += 1
            memory = m.private[MSG:MSG + 4096] + m.private[SECRETS:SECRETS + 4096] + m.private[top - 8192:top + 512]
            found.extend((n, hex(m.reg("rip"))) for n, b in bad.items() if b in memory)
            found.extend((halves[r], hex(m.reg("rip"))) for r in (m.reg(x).to_bytes(8, "little") for x in names) if r in halves)
        return step

    m.debug(more=[gcm])
    for i in range(4):                                  # seal, open, seal, open
        check(m.run(limit=900) == "breakpoint" and m.reg("rip") == gcm, "message %d never came" % i)
        page, top, opening = m.private[MSG:MSG + 4096], m.reg("rsp"), m.reg("rsi") // 2
        check(opening == i % 2, "not a seal and an open in turn")
        back = m.private.u(top, 8)
        m.debug(step=True)
        m.run(step=look({**always, **keystream(m.keys[0], page, opening)}, top), until=lambda: m.reg("rip") == back)
        check(m.reg("rax") == 2, "message %d was refused" % i)
        check(not any(b"".join(m.xmm())), "XMM registers are left")
        whole = [n for n, b in always.items() if m.private.find(b)]
        check(not whole, "in RAM after message %d: %s" % (i, whole))
        m.debug(more=[erase] if i == 3 else [gcm])
    check(m.run(limit=900) == "breakpoint" and m.reg("rip") == erase, "the keys' end never came")
    top = m.reg("rsp")
    check(all(m.private.find(k) == [SECRETS + 0x20 + 32 * i] for i, k in enumerate(m.keys)), "a key is in RAM twice")
    for _ in range(2):                                  # its first steps, and some a second later
        stop_at = steps[0] + 4000
        m.debug(step=True)
        m.run(step=look(always, top), until=lambda: steps[0] >= stop_at)
        m.debug()
        whole = [n for n, b in always.items() if m.private.find(b)]
        check(not whole, "in RAM during the keys' end: %s" % whole)
        a_while(m, 1)
    m.run(until=m.says(b"AB-STOP"))
    for i, k in enumerate(m.keys):
        left = [n for n, b in {**key_material(k), "first half": k[:16], "second half": k[16:]}.items() if m.private.find(b)]
        check(not left, "left of VMPCK%d at the end: %s" % (i, left))
    check(not found, "found %s" % found[:5])
    m.private.put(MSG + 800, always["H*x"])             # the control: it does find what is there
    look(always, top)()
    check([n for n, _ in found] == ["H*x"], "the control found %s" % found[:5])
    check(not m.faults, m.faults[:5])
    m.close()
    return "%d instructions looked at; nothing left in RAM" % steps[0]


SCRATCH, RETURN = 0x2E000, 0x2F800                      # free low RAM: public memory to count in, and a HLT


def scan_rows(at):
    """The rows (first place, end, step) of a scan's table, from the function AT(offset) -> u64."""
    rows = []
    while at(24 * len(rows) + 8):
        rows.append(tuple(at(24 * len(rows) + 8 * i) for i in range(3)))
    return rows


def scan_table():
    at = label("count-ranges")
    rows = scan_rows(lambda o: int.from_bytes(BLOB[at + o:at + o + 8], "little"))
    want = [(0, SECRETS - 12, 4), (SECRETS, SECRETS + 4096, 16), (SECRETS + 4096, 0xA0000 - 12, 4),
            (0x100000, SHARE - 12, 4), (SHARE + 2 * MB, RESULTS - 12, 4)]
    check(rows == want, "the scan's table is %s" % [tuple(map(hex, r)) for r in rows])
    return "%d rows: all private RAM at every 4 bytes, the secrets page at every 16" % len(rows)


def first_message(patches, field):
    """A machine at the builder's first message, frozen there, whose scan is cut down to FIELD, public memory, and the part of the
    secrets page the keys are in, at the step the blob has for that page."""
    m = machine()
    m.debug(more=[low("lisp-gcm")])
    check(m.run() == "breakpoint", "no message")
    m.debug()
    for a, b in patches:
        m.private.put(a, b)
    table = low("count-ranges")
    step, = [r[2] for r in scan_rows(lambda o: m.private.u(table + o, 8)) if r[0] <= SECRETS + 0x20 < r[1]]
    check(len(field) <= 0x1000, "too much")
    m.patches = [(SCRATCH, field), (table, struct.pack("<9Q", SCRATCH, SCRATCH + len(field) - 12, 4, SECRETS, SECRETS + 0xC0, step, 0, 0, 0))]
    m.snapshot()
    m.request = m.private[MSG:MSG + 4096]               # what the builder is about to seal
    return m


def forms_of_h(key):
    return [b for n, b in key_material(key).items() if n in ("H", "H reversed", "H*x")]


def response(key, report, tag=None):
    """The PSP's answer over REPORT, sealed under KEY; or with another TAG."""
    header = struct.pack("<BBHBBH", 1, 1, 96, 6, 1, 1216).ljust(48, b"\0")
    seq = (2).to_bytes(8, "little")
    c = AESGCM(key).encrypt(seq + bytes(4), struct.pack("<II24x", 0, 1184) + report, header)
    return ((tag or c[-16:]) + bytes(16) + seq + bytes(8) + header + c[:-16]).ljust(4096, b"\0")


def crypto_trace(m, name, arg, page, keys, check_step, ref=None):
    """Run the crypto block's routine NAME alone, an instruction at a time, from the snapshot, with PAGE for the message and
    KEYS in the secrets page.  -> [(registers, writes)], [XMM]; CHECK_STEP(step, now, REF's) as it goes."""
    m.restore()
    for a, b in m.patches:
        m.private.put(a, b)
    m.private.put(MSG, page)
    m.private.put(SECRETS + 0x20, b"".join(keys))
    top = m.reg("rsp") - 64
    m.private.put(top, RETURN.to_bytes(8, "little"))
    m.private.put(RETURN, b"\xF4")
    m.set(rip=low(name), rsp=top, rsi=2 * arg, **{r: 0 for r in ("rax", "rbx", "rcx", "rdx", "rdi", "rbp", "r8", "r9",
                                                                   "r10", "r11", "r12", "r13", "r14", "r15")})
    trace, xmms, windows = [], [], ((MSG, 4096), (SECRETS, 4096), (top - 1024, 1040))
    before = [m.private[a:a + n] for a, n in windows]

    def step():
        writes = []
        for i, (a, n) in enumerate(windows):
            now = m.private[a:a + n]
            if now != before[i]:
                for o in range(0, n, 16):
                    if now[o:o + 16] != before[i][o:o + 16]:
                        secret = a == MSG and (o == 0 or 0x60 <= o < 0x60 + size) or a == SECRETS
                        writes.append((a + o, None if secret and name != "lisp-erase" else now[o:o + 16]))
                before[i] = now
        now = [m.k64[38 + i] for i in range(18)], writes
        if ref is not None:
            check_step(len(trace), now, ref[len(trace)])
        trace.append(now)
        xmms.append(bytes(m.get(0x8C, 416)[152:408]))
    size = struct.unpack_from("<H", page, 0x36)[0]
    m.flush()
    m.debug(step=True)
    m.run(step=step, until=lambda: m.reg("rip") == RETURN)
    m.debug()
    return trace, xmms


def few_values(traces, sets):
    """The steps and XMM registers that break the rule at the head of this file."""
    out = []
    for step in range(len(traces[0])):
        at = [t[step] for t in traces]
        for r in range(16):
            v = [x[16 * r:16 * r + 16] for x in at]
            n = len(set(v))
            if n == 1:
                continue
            words = {tuple(x[4 * w:4 * w + 4] for x in v) for w in range(4)}
            words = [w for w in words if len(set(w)) > 1]
            if n < sets or len(words) == 1:
                out.append((step, "xmm%d" % r, "%d values" % n if n < sets else "one word"))
    return out


def old_count():
    """The count's loop through commit 9ff6fdd5, in the free end of the crypto block's page, and a jump to it."""
    at, place = low("crypto-end") + 15 & ~15, low("count-place")
    code = b"\xF3\x0F\x6F\x07"
    for p, s in ((8, 0), (9, 1), (7, 2), (6, 2), (10, 2)):
        code += b"\x66" + (b"\x41" if p > 7 else b"") + b"\x0F\x6F" + bytes([0xC8 | p & 7]) + b"\x66\x0F\x74\xC8\x66\x0F\xD7\xC1"
        code += b"\xFF\xC0\xC1\xE8\x10\x41\x01" + bytes([0xC0 | s])
    code += b"\x48\x01\xD7\x48\x39\xCF\x0F\x82"
    code += (-len(code) - 4).to_bytes(4, "little", signed=True) + b"\xE9"
    code += (low("count-range") - (at + len(code) + 4)).to_bytes(4, "little", signed=True)
    return [(at, code), (place, b"\xE9" + (at - place - 5).to_bytes(4, "little", signed=True))]


def keys_differ(patches=()):
    sets = [[os.urandom(32) for _ in range(4)] for _ in range(64)]
    # what is counted in, the same for all: near misses of the first set's keys
    field = b""
    for k in sets[0]:
        for p in (k[:16], k[16:], *forms_of_h(k)):
            at = os.urandom(1)[0] % 128
            field += (int.from_bytes(p, "little") ^ 1 << at).to_bytes(16, "little") + p[:8] + os.urandom(16) + p[8:]
    m = first_message(patches, field)
    report = os.urandom(1184)

    def same(step, now, ref):
        check(now[0] == ref[0], "%s, step %d at %x: registers differ: %s" % (name, step, ref[0][16], [
            (REGS[i], hex(x), hex(y)) for i, (x, y) in enumerate(zip(ref[0], now[0])) if x != y]))
        check(now[1] == ref[1], "%s, step %d at %x: other writes: %s, %s" % (name, step, ref[0][16], ref[1][:2], now[1][:2]))
    said = []
    for name, routine, arg, page in (
            ("the end of the keys", "lisp-erase", 0, lambda k: bytes(4096)), ("seal", "lisp-gcm", 0, lambda k: m.request),
            ("open", "lisp-gcm", 1, lambda k: response(k, report)), ("open, refused", "lisp-gcm", 1, lambda k: response(k, report, os.urandom(16)))):
        ref, xmms = None, []
        for keys in sets:
            t, x = crypto_trace(m, routine, arg, page(keys[0]), keys, same, ref)
            ref = ref or t
            check(len(t) == len(ref), "%s: %d steps, and %d" % (name, len(ref), len(t)))
            xmms.append(x)
        want = {"seal": 1, "open": 1, "open, refused": 0, "the end of the keys": 0}[name]
        check(ref[-1][0][0] == 2 * want, "%s: answered %d" % (name, ref[-1][0][0]))
        check(len(ref) > 1000, "%s: only %d steps" % (name, len(ref)))
        bad = few_values(xmms, len(sets))
        check(not bad, "%s: XMM registers with few values: %s" % (name, [(s, hex(ref[s][0][16]), *r) for s, *r in bad[:6]]))
        said.append("%s, %d steps" % (name, len(ref)))
    m.close()
    return "64 sets of keys: " + "; ".join(said)


# ---------------------------------------------------------------- what depends on which bits

def gf(x, y):
    """GCM's product of two blocks (SP 800-38D, 6.3), as numbers, the first bit the highest."""
    z = 0
    for i in range(128):
        if x >> 127 - i & 1:
            z ^= y
        y = y >> 1 ^ (0xE1 << 120 if y & 1 else 0)
    return z


def tag_for(key, h, page):
    """The tag of PAGE's message if the GHASH subkey were H."""
    size = struct.unpack_from("<H", page, 0x36)[0]
    y = 0
    text = page[0x30:0x60 + size] + struct.pack(">QQ", 48 * 8, size * 8)
    for i in range(0, len(text), 16):
        y = gf(y ^ int.from_bytes(text[i:i + 16], "big"), int.from_bytes(h, "big"))
    first = Cipher(algorithms.AES(key), modes.ECB()).encryptor().update(page[0x20:0x28] + b"\0\0\0\0\0\0\0\1")
    return (y ^ int.from_bytes(first, "big")).to_bytes(16, "big")


# after the first CALL GCM-AES of GCM-KEY: H is in XMM0, as AES gives it, and has not been used
AFTER_H = low("gcm-key") + next(int(b[:6], 16) for a, b in zip(LST[LST.index(next(x for x in LST if x.endswith(" gcm-key:"))):], LST[
    LST.index(next(x for x in LST if x.endswith(" gcm-key:"))) + 1:]) if "(call gcm-aes)" in a) - label("gcm-key")


def visible(m, name, arg, page, keys, h=None):
    """Run routine NAME as CRYPTO_TRACE does; H, 16 bytes, takes the place of the first key's.  -> for each step the 18
    general registers, RIP and RFLAGS among them, and the 16 XMM ones, 400 bytes."""
    m.restore()
    for a, b in m.patches + [(MSG, page), (SECRETS + 0x20, b"".join(keys)), (RETURN, b"\xF4")]:
        m.private.put(a, b)
    top = m.reg("rsp") - 64
    m.private.put(top, RETURN.to_bytes(8, "little"))
    m.set(rip=low(name), rsp=top, rsi=2 * arg, **{r: 0 for r in ("rax", "rbx", "rcx", "rdx", "rdi", "rbp", "r8", "r9",
                                                                   "r10", "r11", "r12", "r13", "r14", "r15")})
    out, todo = [], [h] if h else []

    def step():
        fpu = m.get(0x8C, 416)
        if todo and m.reg("rip") == AFTER_H:
            fpu[152:168] = todo.pop()
            m.put(0x8D, fpu)
        out.append(bytes(m.run_page[304:448]) + bytes(fpu[152:408]))
    m.flush()
    m.debug(step=True)
    m.run(step=step, until=lambda: m.reg("rip") == RETURN)
    m.debug()
    check(not todo, "H was never made")
    return out


# (routine, what is flipped, register) -> the fewest bits of it that the register may depend on, only while the first block of a message is hashed.
# That block is the header's, and fixed: 01 01 60 00 05 01 60 00 of a request, 01 01 60 00 06 01 C0 04 of an answer, then zeros
# (lib/bare-build-host.lisp refuses another).  So the product's low half, the low 64 bits of that times half of H, depends on the
# 51 or 62 bits of H that stand no higher than the header's lowest one bit lets through.  Harmless: the value is the same every time the
# routine runs, so watching it says nothing new, and to know it from its ciphertext the host would have to have had this register hold
# each of 2^51 values it knows, in this guest.
NARROW = {("seal", "h", "xmm2"): 51, ("open", "h", "xmm2"): 62}


def depends(name, routine, arg, flips, patches=(), whole=False):
    """FLIPS: "key" or "h".  See the head of this file."""
    keys = [os.urandom(32) for _ in range(4)]
    report = os.urandom(1184)
    field = os.urandom(16) + (keys[0][16:] if whole else os.urandom(16)) + os.urandom(16)
    m = first_message(patches, field)
    h = key_material(keys[0])["H"]

    def page(key, h=None):
        if routine == "lisp-erase":
            return bytes(4096)
        p = response(key, report) if arg else m.request
        return tag_for(key, h, p) + p[16:] if arg and h else p
    if flips == "h":
        check(not arg or page(keys[0]) == page(keys[0], h), "the test's own GHASH")
    base = visible(m, routine, arg, page(keys[0]), keys, h if flips == "h" else None)
    n = 128 if flips == "h" else 1024 if routine == "lisp-erase" else 256
    general, xmm = [dict() for _ in base], [[0] * 16 for _ in base]     # what changes: bit -> how many flips, and register -> how many
    for bit in range(n):
        if flips == "h":
            h2 = (int.from_bytes(h, "little") ^ 1 << bit).to_bytes(16, "little")
            t = visible(m, routine, arg, page(keys[0], h2), keys, h2)
        else:
            k = (int.from_bytes(b"".join(keys), "little") ^ 1 << bit).to_bytes(128, "little")
            k = [k[32 * i:32 * i + 32] for i in range(4)]
            t = visible(m, routine, arg, page(k[0]), k)
        check(len(t) == len(base) or whole, "%s: bit %d: %d steps, not %d" % (name, bit, len(t), len(base)))
        for i, (x, y) in enumerate(zip(base, t)):
            if x == y:
                continue
            if x[:144] != y[:144]:
                d = int.from_bytes(x[:144], "little") ^ int.from_bytes(y[:144], "little")
                while d:
                    low_bit = d & -d
                    g = low_bit.bit_length() - 1
                    general[i][g] = general[i].get(g, 0) + 1
                    d ^= low_bit
            for r in range(16):
                xmm[i][r] += x[144 + 16 * r:160 + 16 * r] != y[144 + 16 * r:160 + 16 * r]
    m.close()
    bad, fewest, narrow = [], {}, set()
    first_hash = routine == "lisp-gcm" and next(i for i, x in enumerate(base) if x[128:136] == low("gcm-tag").to_bytes(8, "little"))
    second_hash = first_hash and [i for i, x in enumerate(base) if i > first_hash and x[128:136] == low("gcm-tag-next").to_bytes(8, "little")][1]
    for i in range(len(base)):
        rip = hex(int.from_bytes(base[i][128:136], "little"))
        for g, c in general[i].items():
            if c < 64:
                bad.append((i, rip, "%s bit %d" % (REGS[g // 64], g % 64), c))
        for r, c in enumerate(xmm[i]):
            if 0 < c < 64:
                least = NARROW.get((name, flips, "xmm%d" % r)) if first_hash else None
                # and for as long after as it is still there
                still = i - 1 in narrow and base[i][144 + 16 * r:160 + 16 * r] == base[i - 1][144 + 16 * r:160 + 16 * r]
                if least and c >= least and (first_hash < i <= second_hash or still):
                    narrow.add(i)
                    fewest[r] = min(c, fewest.get(r, 64))
                else:
                    bad.append((i, rip, "xmm%d" % r, c))
    check(not bad, "%s, %s bits flipped: seen to depend on fewer than 64 of them: %s" % (name, flips, bad[:8]))
    seen = sorted({c for g in general for c in g.values()})
    if whole:
        check(seen and set(seen) == {128}, "the whole half was not seen: %s" % seen)
    else:
        check(not seen, "general registers depend on the key: %s" % seen)
    return "%d bits flipped, %d steps%s%s" % (n, len(base), "; a whole half of a key in memory: seen, by all 128 bits" if whole else "",
                                             "; the first block: %s" % ", ".join("xmm%d on %d" % x for x in sorted(fewest.items())) if fewest else "")


def one_byte():
    """The count's first PTEST made a PSLLDQ by 15: one byte of a key's half, by itself in XMM1."""
    at = BLOB.index(b"\x66\x0F\x38\x17\xC9", label("count-place"))
    return [(IDT + at - label("low-image"), b"\x66\x0F\x73\xF9\x0F")]


def step_4():
    """The scan's table with every 4 bytes for the secrets page."""
    at = low("count-ranges")
    return [(at + 24 + 16, (4).to_bytes(8, "little"))]


def keys_control(test, *why):
    try:
        test()
    except AssertionError as e:
        check(all(w in str(e) for w in why), "it failed for something else: %s" % e)
        return "caught: %s" % e
    raise AssertionError("it passed")


# ---------------------------------------------------------------- the round

def pattern(n):
    """What ab-fail-closed.lisp writes: byte i is i mod 251."""
    return (bytes(range(251)) * (n // 251 + 1))[:n]


def last(m, k=1):
    return " / ".join(bytes(m.console).decode("latin1").strip().splitlines()[-k:])


def halted(m):
    check(m.run(limit=900) == "hlt", "did not halt")
    check(not m.faults, m.faults[:5])


def ram_zero(m):
    return m.private.zero(MB, SHARE) and m.private.zero(SHARE + 2 * MB, RESULTS)


def build(case):
    n, want = BUILDS[case]
    m = machine(case)
    halted(m)
    out, r = bytes(m.console), results(m, W + "/" + case)
    if case == "too-big":
        check(r is None and b"does not fit the results region" in out and b"AB-STOP" in out, last(m, 3))
    elif want is None:                              # both end in STOP
        check(r is None and re.search(rb"GUEST-STOPPED: exception 0e .* cr2 0000007000000000; keys, and RAM", out)
              and b"RECOVERED" not in out and b"AB-STOP" not in out, last(m, 3))
        check(ram_zero(m), "RAM is not zero")
        check(not any(m.private.find(k[:16]) for k in m.keys), "a key is still there")
        if case == "wild":
            check(b"AB-MANIFEST" not in out, "it went on")
        else:
            check(b"VMPCK1 in RAM: 3 before the erase, 1 after" in out and b"AB-KEYS-LEFT" in out, last(m, 14))
    else:
        check(r is not None and b"AB-STOP" in out and b"GUEST-STOPPED" not in out, last(m, 3))
        manifest = r["/attest/manifest.txt"]
        got = [x for x in manifest.decode().splitlines() if x.startswith("result ")][0]
        check(got.startswith(want), "'%s', wanted '%s'" % (got, want))
        check(case == "no-output" or r["/out/x.bin"] == pattern(n), "the output is not what the build wrote")
        report = r["/attest/report.bin"]
        check(report[0x50:0x90] == hashlib.sha512(manifest).digest() and report[0xC0:0xE0].hex() == H, "the report")
        check(r["/attest/report-status.txt"] == b"ok\n" and "/attest/log.txt" in r, "the report's status, or the log")
        check(len(m.requests) == 2, "%d requests to the PSP" % len(m.requests))
        check(b"VMPCK0 in RAM: 2 before the erase, 0 after" in out, "the keys")
        check(not any(m.private.find(k[:16]) or m.private.find(k[16:]) for k in m.keys), "a key is left")
        said = got
    said = got if want else last(m)
    m.close()
    return said


def refused(why, answer=None, **kw):
    """ANSWER: (kind, function of the machine's answer) for a host or PSP that gives another."""
    m = machine(**kw)
    if answer:
        m.host_says = lambda k, v: answer[1](v) if k == answer[0] else v
    halted(m)
    out = bytes(m.console)
    check(b"AB-REFUSED" in out and why in out and b"AB-STOP" in out, last(m, 3))
    check(b"AB: building" not in out and b"AB-REPORT asked" not in out and results(m, W + "/refused") is None, "it went on")
    check(not any(m.private.find(k[:16]) or m.private.find(k[16:]) for k in m.keys), "a key is left")
    m.close()
    return re.search(rb"AB-REFUSED.*", out).group().decode().strip()


def flip(at):
    return lambda page: page[:at] + bytes([page[at] ^ 1]) + page[at + 1:]


def changed_blob():
    m = machine(blob=flip(len(BLOB) // 2)(BLOB))
    m.run(until=lambda: m.ended is not None)
    check(m.ended == 0x4A100 and not m.console, "%x, %r" % (m.ended or 0, last(m)))
    m.close()
    return "stage 0: terminate, code 4"


# ---------------------------------------------------------------- stopping

CODES = {8: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 2, 17: 0}         # the exceptions that push an error code
EXCEPTIONS = [("exc", v) for v in (0, 1, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19)] + [("nmi", 2)]
SOME = EXCEPTIONS + [("irq", v) for v in (0, 2, 3, 13, 14, 28, 29, 30, 32, 48, 128, 254, 255)]
ALL = EXCEPTIONS + [("irq", v) for v in range(256)]


def give(m, kind, v):
    m.event(v, CODES.get(v) if kind == "exc" else None, irq=kind == "irq")


def a_while(m, seconds):
    t = time.time()
    m.run(until=lambda: time.time() - t > seconds, tick=0.05)


def at_shim(m):
    """In the shim, its table loaded, half of RAM still the host's."""
    m.run(until=lambda: m.pages[0x20000] == VALID)
    check(m.pages[0x40000] == HOST, "not in the middle")


def at_load(m):
    m.run(until=m.says(b"AB-MEMMAP layout fits"))
    a_while(m, 0.5)


def at_cipher(m):
    m.debug(more=[low("gcm-aes")])
    check(m.run() == "breakpoint", "never enciphered")
    n = [0]

    def step():
        n[0] += 1
    m.debug(step=True)
    m.run(step=step, until=lambda: n[0] == 40)           # a few rounds into a block
    m.debug()
    check(m.xmm()[8] == m.keys[0][:16], "no key in XMM8")


def at_request(m):
    asked = []
    m.on_guest_request = lambda: asked.append(1)
    m.run(until=lambda: asked)
    m.on_guest_request = None


def at_build(m):
    m.run(until=m.says(b"AB: building"))
    a_while(m, 2)


def at_erase(m):
    m.debug(more=[low("count")])
    check(m.run() == "breakpoint", "the keys' end never came")
    m.debug()
    a_while(m, 0.5)
    check(m.xmm()[8] == m.keys[0][:16], "no key in XMM8")


def at_end(m):
    halted(m)
    check(b"AB-STOP" in m.console, last(m))


POINTS = {"shim": (at_shim, SOME), "load": (at_load, SOME), "cipher": (at_cipher, SOME), "request": (at_request, SOME),
          "build": (at_build, ALL), "erase": (at_erase, SOME), "end": (at_end, SOME)}


def stop(point, part=0, parts=1):
    get_there, events = POINTS[point]
    m = machine("forever" if point == "build" else "none")
    get_there(m)
    m.snapshot()
    end = 0 if point == "shim" else RAM
    for kind, v in events[part::parts]:
        rip, n = m.reg("rip"), len(m.console)
        who = "%s %d at %x: " % (kind, v, rip)
        for a in (MSG, 0x9000000, RESULTS - 4096) if end else (MSG,):
            m.private.put(a, b"\x5A" * 4096)
        give(m, kind, v)
        r = m.run(limit=120)
        said = bytes(m.console[n:])
        x = re.fullmatch(rb"\r\nGUEST-STOPPED: exception (..) stack (\S+) (\S+) cr2 \S+; keys, and RAM from 1 MB up to (\S+) "
                         rb"zeroed\r\n", said)
        check(r == "hlt" and x, who + "%s, said %r" % (r, said[-200:]))
        check(int(x.group(1), 16) == v and int(x.group(4), 16) == end, who + "said %r" % said)
        code = kind == "exc" and v in CODES
        check(int(x.group(3 if code else 2), 16) == rip and (not code or int(x.group(2), 16) == CODES[v]), who + "the frame: %r" % said)
        check(m.ended == 0x10B100, who + "asked to end with %x" % (m.ended or 0))
        check(low("halt-loop") < m.reg("rip") <= low("halt-loop") + 2 and not m.reg("rflags") & 0x200, who + "not halted for good")
        check(not any(b"".join(m.xmm())), who + "XMM registers left")
        check(m.private.zero(SECRETS, SECRETS + 4096) and m.private.zero(MSG, MSG + 4096), who + "keys left")
        check(not end or ram_zero(m), who + "RAM left")
        m.event(2)
        n = len(m.console)
        check(m.run(limit=60) == "hlt" and len(m.console) == n and m.private.u(low("stopping"), 8) == 2, who + "after another NMI")
        m.restore()
    # the control: with a gate that returns, the same event does no more than interrupt
    for kind, v in (("exc", 6), ("irq", 29)):
        m.private.put(0x2F000, b"\xFF\x05\xFA\x0F\x00\x00\x48\xCF")        # inc dword [rip+0xffa]; iretq
        m.private.put(IDT + 16 * v, struct.pack("<HHHHII", 0xF000, 0x10, 0x8E01, 2, 0, 0))
        n, ended = len(m.console), m.ended
        give(m, kind, v)
        if point == "end":
            check(m.run(limit=30) == "hlt", "the control")
        else:
            a_while(m, 1)
        check(m.private.u(0x30000, 4) == 1 and b"STOPPED" not in m.console[n:] and m.ended == ended, "the control did not go on")
        m.restore()
    check(not m.faults, m.faults[:5])
    m.close()
    return "%d events, each the end; 2 controls went on" % len(events[part::parts])


def stop_twice():
    m = machine("none")
    at_cipher(m)
    m.snapshot()

    def steps(k):
        n = [0]

        def step():
            n[0] += 1
        m.debug(step=True)
        m.run(step=step, until=lambda: n[0] >= k)
        m.debug()

    def ended(who, wiped=True):
        check(m.run(limit=120) == "hlt" and m.ended == 0x10B100, who + "did not end")
        check(not wiped or m.private.zero(SECRETS, SECRETS + 4096), who + "keys left")
        check(not wiped or not any(b"".join(m.xmm())), who + "XMM registers left")
    entry = low("exc-0")
    for k in range(1, 161):
        give(m, "exc", 6)
        steps(k)
        check(m.reg("rip") >= entry, "not in STOP after %d: %x" % (k, m.reg("rip")))
        give(m, *(("irq", 29), ("nmi", 2), ("exc", 14))[k % 3])
        ended("%d steps in: " % k)
        m.restore()
    for apart, wiped in ((3, False), (70, True)):
        for _ in range(40):
            give(m, "irq", 48)
            steps(apart)
        ended("forty, %d apart: " % apart, wiped)
        m.restore()
    m.close()
    return "160 pairs and 2 storms: each ends; the keys gone but in the storm that leaves STOP 3 instructions at a time"


def before_table():
    m = machine()
    n = 0
    for page in (0x10, 0x50, 0x9F, SHARE >> 12):
        m.run(until=lambda: m.pages[page] in (VALID, SHARED))
        check(m.pages[0x100] == HOST, "too late")
        cpu = m.cpu_state()
        for kind, v in (("exc", 6), ("irq", 29), ("nmi", 2)):
            before = m.private[0:0xA0000], m.private[0x800000:0x812000]
            give(m, kind, v)
            check(m.run(limit=10) == "shutdown", "no shutdown")
            check(before == (m.private[0:0xA0000], m.private[0x800000:0x812000]), "it changed something")
            m.set_cpu_state(cpu)                         # KVM resets a plain guest's CPU then; an SNP guest's it cannot
            n += 1
    halted(m)
    check(b"AB-STOP" in m.console and results(m, W + "/before") is not None, last(m))
    m.close()
    return "%d events, each a shutdown, memory as it was; run on, the round is a good one" % n


CASES = {
    "pages": pages,
    "shim-page-state": lambda: shim("page-state", 1 << 32 | 0x15, 7),
    "shim-page-state-other": lambda: shim("page-state", 0x13, 7),
    "shim-pvalidate": lambda: shim("pvalidate", 6, 8),
    "shim-register": lambda: shim("register", 0xFFFFF013, 6),
    "shim-port": lambda: shim("port", 1, 9),
    "scan-table": scan_table,
    "keys-differ": keys_differ,
    "keys-control-count": lambda: keys_control(lambda: keys_differ(old_count()), "registers differ", "'rax'"),
    "keys-control-byte": lambda: keys_control(lambda: keys_differ(one_byte()), "XMM registers with few values", "xmm1"),
    "keys-control-step": lambda: keys_control(lambda: keys_differ(step_4()), "XMM registers with few values", "xmm0", "one word"),
    "keys-control-depends": lambda: keys_control(lambda: depends("the end of the keys", "lisp-erase", 0, "key", old_count()), "fewer than 64", "rax bit"),
    **{"depends-%s-%s" % (w, f): (lambda w=w, r=r, a=a, f=f: depends(w, r, a, f, whole=w == "erase" and f == "key"))
       for w, r, a in (("seal", "lisp-gcm", 0), ("open", "lisp-gcm", 1), ("erase", "lisp-erase", 0)) for f in ("key", "h")},
    "secrets": secrets,
    **{c: (lambda c=c: build(c)) for c in BUILDS},
    "unknown-target": lambda: refused(b"the recipe has no target", target="nonesuch"),
    "no-target": lambda: refused(b"the host names no target", target=None),
    "no-inputs": lambda: refused(b"offers no opt/modus/inputs", inputs=None),
    "oversize": lambda: refused(b"the slot holds", inputs=INPUTS + bytes(128 * MB)),
    "changed-archive": lambda: refused(b"not the one HOST_DATA names", inputs=INPUTS[:-1] + b"\1"),
    "wrong-host-data": lambda: refused(b"not the one HOST_DATA names", host_data=H[:-1] + ("0" if H[-1] != "0" else "1")),
    "zero-host-data": lambda: refused(b"HOST_DATA is zero", host_data="0" * 64),
    "psp-tag": lambda: refused(b"tag is wrong", ("psp", flip(3))),
    "psp-text": lambda: refused(b"tag is wrong", ("psp", flip(0x60 + 32 + 0xC0))),      # its HOST_DATA
    "psp-sequence": lambda: refused(b"sequence number is wrong", ("psp", flip(0x20))),
    "psp-header": lambda: refused(b"header is wrong", ("psp", flip(0x3F))),
    "psp-type": lambda: refused(b"no MSG_REPORT_RSP", ("psp", flip(0x34))),
    "psp-nothing": lambda: refused(b"sequence number is wrong", ("psp", lambda p: bytes(4096))),
    "psp-error": lambda: refused(b"the hypervisor answered 1", ("guest-request", lambda v: 1)),
    "changed-blob": changed_blob,
    "stop-before": before_table,
    "stop-twice": stop_twice,
    **{"stop-" + p: (lambda p=p: stop(p)) for p in POINTS if p != "build"},
    **{"stop-build-%d" % i: (lambda i=i: stop("build", i, 4)) for i in range(4)},
}


def one(name):
    t = time.time()
    try:
        return name, None, CASES[name](), time.time() - t
    except Exception as e:
        return name, "%s: %s" % (type(e).__name__, e), None, time.time() - t


if __name__ == "__main__":
    names = [c for c in CASES if len(sys.argv) < 4 or any(re.fullmatch(p, c) for p in sys.argv[3:])]
    names.sort(key=lambda c: not c.startswith(("stop", "secrets", "keys", "depends")))
    fails = 0
    with multiprocessing.Pool(int(os.environ.get("JOBS", "8")), maxtasksperchild=1) as pool:
        for name, bad, said, t in pool.imap_unordered(one, names):
            print("%s %s: %s (%d s)" % ("FAIL " if bad else "ok   ", name, bad or said, t), flush=True)
            fails += bad is not None
    print("FAIL: %d of %d" % (fails, len(names)) if fails else "PASS: %d cases" % len(names))
    sys.exit(1 if fails else 0)
