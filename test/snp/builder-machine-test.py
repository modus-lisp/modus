#!/usr/bin/env python3
"""builder-machine-test.py -- the attested builder, its very ROM and blob, on a plain machine (machine.py).

  builder-machine-test.py BUILDER_DIR WORKDIR [CASE ...]        JOBS=8: guests at once, about 6 GB of RAM each

machine.py plays the SEV-SNP host and the PSP, so what an SNP host never shows can be looked at here:
  pages        what the kernel finds when it starts: every page private and valid, or shared, never validated twice;
               all of RAM zero but what is meant to be there, though the machine started full of rubbish and the host
               put more behind the blob's end; the page tables; one copy of the PSP's keys
  shim-WHAT    a host that refuses a page state, a PVALIDATE that fails, a GHCB not registered, a port refused: the
               guest ends, with the code for it
  secrets      both messages to the PSP and the end of the keys, an instruction at a time: no round key, no form of H
               and no keystream in memory after any of them, nor in a general register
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

from abguest import TREE, ab_results, archive, layout_word
from machine import HOST, SHARED, VALID, Machine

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
    return "%d instructions, nothing in memory or a general register after any; nothing left in RAM" % steps[0]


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
    "psp-type": lambda: refused(b"no MSG_REPORT_RSP", ("psp", flip(0x34))),
    "psp-nothing": lambda: refused(b"sequence number is wrong", ("psp", lambda p: bytes(4096))),
    "psp-error": lambda: refused(b"the hypervisor answered 1", ("guest-request", lambda v: 1)),
    "changed-blob": changed_blob,
    "stop-before": before_table,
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
    names.sort(key=lambda c: not c.startswith(("stop", "secrets")))
    fails = 0
    with multiprocessing.Pool(int(os.environ.get("JOBS", "8")), maxtasksperchild=1) as pool:
        for name, bad, said, t in pool.imap_unordered(one, names):
            print("%s %s: %s (%d s)" % ("FAIL " if bad else "ok   ", name, bad or said, t), flush=True)
            fails += bad is not None
    print("FAIL: %d of %d" % (fails, len(names)) if fails else "PASS: %d cases" % len(names))
    sys.exit(1 if fails else 0)
