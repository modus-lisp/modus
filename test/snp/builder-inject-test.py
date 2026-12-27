#!/usr/bin/env python3
"""builder-inject-test.py -- a hostile hypervisor injects events into the running builder, on real SEV-SNP.

  builder-inject-test.py BUILDER_DIR WORKDIR [POINT ...]        JOBS=8 guests at once

stage0/test/host.c, preloaded into QEMU, has KVM inject an exception, an NMI or an interrupt (any vector, #VC's
among them) into a guest that is running this builder: one event a guest, at one of these points:
  shim-early    the entry shim before it has an interrupt table: the CPU must shut down
  shim-late     the entry shim, taking RAM
  psp-1         during the first request to the PSP (HOST_DATA)
  before-check  the archive is being copied and hashed, HOST_DATA not yet compared
  check         as the line with the archive's hash comes out, before the comparison
  build         in the build
  psp-2         during the second request (the manifest's report)
  erase         while the keys are counted and erased, one of them in the XMM registers
  results       the keys are gone, the results on their way out
  halted        in the last HLT, the results out
Two kinds the CPU does not let a host inject into an SNP guest, and fails the entry: a software interrupt (EVENTINJ type
4), and #VC as an exception.  And a second event two milliseconds after the first, while STOP is zeroing RAM: the guest is ended, without a word.
At each but the first the guest must say which vector stopped it and where it was (that place is checked), ask to be
ended, and do nothing more: no line after that, no results if there were none before, no report.
CONTROLS, with a builder whose gates for three vectors print `!' and return (another blob, so another ROM and
measurement): the same injections at the same places print the `!', and the round goes on to a good end.  So the
event does arrive, and it is STOP that ends the guest.  And a guest shut down in the shim and run again by its host
goes on as if nothing had been: a good round too.
"""
import concurrent.futures
import os
import re
import shutil
import subprocess
import sys
import time

from abguest import TREE, Guest, archive, layout_word

B, W = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
os.makedirs(W, exist_ok=True)
HOST = W + "/host.so"
subprocess.run(["cc", "-shared", "-fPIC", "-Wall", "-o", HOST, TREE + "/stage0/test/host.c", "-ldl", "-lpthread"], check=True)
IDT = layout_word(B, "IDT")
RAM, KERNEL_END = layout_word(B, "RAM-END"), 0x100000 + os.path.getsize(B + "/builder.blob") - 0x10000
LST = open(B + "/builder.blob.shim.lst").read().split("\n")


def label(n):
    return next(int(x[:6], 16) for x in LST if x.endswith(" " + n + ":"))


def low(n):
    return IDT + label(n) - label("low-image")


# KVM_RUNs before the shim: stage 0 shares 32 pages and registers its GHCB, reads the directory, takes the blob's
# pages, selects it and reads it in 64 KB pieces
CHUNKS = (os.path.getsize(B + "/builder.blob") + 0xFFFF) // 0x10000
SHIM = 32 + 1 + 1 + 16 * CHUNKS + 1 + CHUNKS
SHIM_AT = lambda a: 0x1000000 <= a < 0x1000000 + label("low-image")
SHIM_IO = lambda a: SHIM_AT(a) or IDT <= a < IDT + 0xA000
IN_REQUEST = lambda a: low("ghcb-exit") < a <= low("lisp-vmgexit")
IN_COUNT = lambda a: low("count") <= a < low("count-ranges")
LISP = lambda a: 0x100000 <= a < KERNEL_END or 0x5C00000 <= a < 0x9C00000 or IDT <= a < IDT + 0xA000     # image, JIT, blocks
HALTED = lambda a: 0x100000 <= a < KERNEL_END

# point -> (N of S0_INJECT, text, delay in us, where the guest must have been).  Several delays: a request takes
# milliseconds, so if one of them misses it the next is tried
POINTS = {
    "shim-late": (SHIM + 160 + 29184 + 100000, None, None, SHIM_IO),
    "psp-1": (1, "natrium loaded in ", (40000, 30000, 50000, 20000, 10000, 5000, 15000, 60000), IN_REQUEST),
    "before-check": (1, "AB-HOST-DATA ", 1500000, LISP),
    "check": (1, "AB-INPUTS ", None, SHIM_IO),
    "build": (1, "AB: building", 3000000, LISP),
    "psp-2": (1, "AB-REPORT-DATA ", (8000, 12000, 5000, 16000, 3000, 20000, 10000), IN_REQUEST),
    "erase": (1, "AB-REPORT-STATUS", 2500000, IN_COUNT),
    "results": (1, "AB-END", None, LISP),
    "halted": (1, "AB-STOP", 1000000, HALTED),
}
EVENTS = ["2", "6", "14,0", "29,irq", "48,irq"]
TAR = W + "/inject.tar"
SCRIPT = open(TREE + "/test/ab-fail-closed.lisp", "rb").read()
H = archive(TAR, '("none" :script "x.lisp" :root "/modus/" :env (("MODUS_AB_FAIL" . "none") ("MODUS_AB_BYTES" . "1000000") '
            '("MODUS_AB_FAIL_OUT" . "/out/x.bin")) :outputs ("/out/x.bin"))\n'
            '("forever" :script "f.lisp" :root "/modus/" :env () :outputs ("/out/x"))',
            {"modus/x.lisp": SCRIPT, "modus/f.lisp": b"(let ((n 0)) (loop (setq n (logand (+ n (length (list n n))) 1048575))))",
             "modus/padding": bytes(60 << 20)})                     # so that hashing it takes a while
END = rb"zeroed\r\n|AB-STOP|HALT"


def guest(name, n, event, text, delay, target="none", **kw):
    env = {"S0_INJECT": "%d,%s" % (n, event)}
    if text:
        env["S0_INJECT_TEXT"] = text
    if delay is not None:
        env["S0_INJECT_DELAY"] = str(delay)
    env.update(kw.pop("env", {}))
    shutil.rmtree(W + "/" + name, ignore_errors=True)
    return Guest(B, W + "/" + name, TAR, target, H, preload=(HOST, env), **kw)


def qemu(g):
    return open(g.work + "/qemu.log", "rb").read().decode("latin1")


def results(g):
    try:
        return g.results()
    except (RuntimeError, OSError, SystemExit):
        return None                                                 # QEMU has gone


def good_round(g):
    r = results(g)
    return r is not None and b"\nresult ok\n" in r["/attest/manifest.txt"] and r["/attest/report-status.txt"] == b"ok\n"


def stopped(point, event):
    """-> (None, what it said) or (what is wrong, ...)"""
    delays = POINTS[point][2]
    for d in delays if isinstance(delays, tuple) else [delays]:
        bad, said = stopped_at(point, event, d)
        if not bad or MISSED not in bad:
            break
    return bad, said


MISSED = "not where it should have been"


def stopped_at(point, event, delay):
    n, text, _, where = POINTS[point]
    g = guest(point + "-" + event.replace(",", "-"), n, event, text, delay, "forever" if point == "build" else "none")
    try:
        g.wait(rb"zeroed\r\n" if point == "halted" else END, 600)
        g.wait(rb"never", 4)                                        # and whatever it might do after that
        o, q = g.out(), qemu(g)
        x = re.search(rb"GUEST-STOPPED: exception (..) stack (\S+) (\S+) cr2 \S+; keys, and RAM from 1 MB up to (\S+) zeroed\r\n$", o)
        said = o.decode("latin1").strip().splitlines()[-1] if o.strip() else "nothing"
        if "injected vector %d " % int(event.split(",")[0]) not in q:
            return "host.c injected nothing: " + q[-200:], said
        if not x or int(x.group(1), 16) != int(event.split(",")[0]):
            return "wanted GUEST-STOPPED with that vector, last", said
        rip = int(x.group(3 if event == "14,0" else 2), 16)
        if not where(rip):
            return "it was at %x: %s" % (rip, MISSED), said
        if int(x.group(4), 16) != (0 if point == "shim-late" else RAM):
            return "what it zeroed", said
        if "GHCB MSR 0x10b100" not in q or g.q.poll() is None:
            return "it did not ask to be ended, or QEMU goes on: " + q[-200:], said
        before = o[:x.start()]
        if point != "halted" and (b"AB-STOP" in before or b"AB-DONE" in before) or point not in ("erase", "results", "halted") and b"AB-REPORT asked" in before:
            return "it was too late", said
        return None, "at %x: %s" % (rip, said)
    finally:
        g.kill()


def refused(point, event):
    """An injection the CPU does not take from its host for an SNP guest: it fails the entry, and the guest has not moved."""
    n, text, delay, _ = POINTS[point]
    g = guest("refused-%s-%s" % (point, event.replace(",", "-")), n, event, text, delay)
    try:
        t = time.time()
        while "entry failed" not in qemu(g) and time.time() - t < 300:
            time.sleep(1)
        at = len(g.out())
        g.wait(rb"never", 5)
        q = qemu(g)
        if "host: injected vector %s " % event.split(",")[0] not in q or "entry failed" not in q:
            return "wanted a failed entry: " + q[-200:], repr(g.out()[-100:])
        if len(g.out()) != at or b"GUEST-STOPPED" in g.out():
            return "it went on", repr(g.out()[-100:])
        return None, "the CPU refuses the entry; the guest does not move"
    finally:
        g.kill()


def twice(point, first, then):
    n, text, delay, where = POINTS[point]
    delay = delay[0] if isinstance(delay, tuple) else delay
    g = guest("twice-%s-%s-%s" % (point, first.replace(",", "-"), then.replace(",", "-")), n, first, text, delay, env={"S0_INJECT_THEN": then})
    try:
        g.wait(rb"zeroed\r\n|AB-STOP", 600)                         # neither comes: QEMU ends
        o, q = g.out(), qemu(g)
        if q.count("host: injected vector") != 2 or "GHCB MSR 0x10b100" not in q or g.q.poll() is None:
            return "wanted two events and an end: " + q[-300:], repr(o[-100:])
        if b"GUEST-STOPPED" in o or b"AB-STOP" in o:
            return "the second did not come while STOP was at work", repr(o[-200:])
        return None, "ended by the second, not a word"
    finally:
        g.kill()


def shim_early(event, again=False):
    env = {"S0_AGAIN": "1"} if again else {}
    name = "shim-early-" + event.replace(",", "-") + ("-again" if again else "")
    g = guest(name, SHIM + 80, event, None, None, env=env)
    try:
        g.wait(END, 300 if again else 60)
        o, q = g.out(), qemu(g)
        if "the CPU shut down" not in q:
            return "no shutdown: " + q[-200:], repr(o[-100:])
        if not again:
            return (None, "the CPU shut down, not a word") if not o else ("it said", repr(o[-200:]))
        ok = "running it again" in q and good_round(g)
        return None if ok else "not a good round: " + q[-200:], "shut down, run again: a good round"
    finally:
        g.kill()


def tame():
    """The blob whose EXC-2, EXC-6, EXC-29 and EXC-48 print `!' and return, and its ROM."""
    b = bytearray(open(B + "/builder.blob", "rb").read())
    at = label("resident-start") + 0xF00                              # the end of its page, free
    assert not any(b[at:at + 128])
    # push rax rcx rdx rbx, and the GHCB's fields, which the code interrupted may be half through using
    fields = [layout_word(B, "SNP-SHARED-BASE") + 0x1FF000 + f for f in (0x1F8, 0x390, 0x398, 0x3A0, 0x3F0, 0x3F8)]
    code = b"\x50\x51\x52\x53" + b"".join(b"\xFF\x34\x25" + f.to_bytes(4, "little") for f in fields) + b"\xB0\x21\xE8"
    code += (label("putc") - (at + len(code) + 4)).to_bytes(4, "little", signed=True)
    code += b"".join(b"\x8F\x04\x25" + f.to_bytes(4, "little") for f in reversed(fields)) + b"\x5B\x5A\x59\x58\x48\xCF"
    b[at:at + len(code)] = code
    for v in (2, 6, 29, 48):
        stub = label("exc-%d" % v)
        assert b[stub:stub + 3] == bytes([0xB0, v, 0xE9])
        # over the stub's MOV AL too: a handler that returns must leave every register alone
        b[stub:stub + 5] = b"\xE9" + (at - (stub + 5)).to_bytes(4, "little", signed=True)
    blob, rom = W + "/tame.blob", W + "/tame.rom"
    open(blob, "wb").write(b)
    subprocess.run(["sh", TREE + "/stage0/build.sh", blob, rom], check=True, stdout=subprocess.DEVNULL,
                   env={**os.environ, "HOST": "sbcl"})
    return blob, rom


def control(point, event):
    n, text, delay, _ = POINTS[point]
    delay = delay[0] if isinstance(delay, tuple) else delay
    g = guest("control-" + point + "-" + event.replace(",", "-"), n, event, text, delay, blob=TAME[0], rom=TAME[1])
    try:
        if not g.wait(rb"AB-STOP|zeroed\r\n", 600):
            return "it did not end", repr(g.out()[-200:])
        if point == "halted":
            g.wait(rb"AB-STOP\n?\r?\n?!", 20)
        o = g.out()
        if o.count(b"!") != 1 or b"GUEST-STOPPED" in o or not good_round(g):
            return "wanted one `!' and a good round", repr(o[-200:])
        return None, "`!' after %r, and a good round" % o[:o.index(b"!")].decode("latin1").splitlines()[-1][-40:]
    finally:
        g.kill()


JOBS = [("shim-early " + e, lambda e=e: shim_early(e)) for e in ("2", "6", "29,irq")]
JOBS += [("shim-early again", lambda: shim_early("6", True))]
JOBS += [(p + " " + e, lambda p=p, e=e: stopped(p, e)) for p in POINTS for e in EVENTS]
JOBS += [("refused %s %s" % c, lambda c=c: refused(*c)) for c in (("shim-late", "29,soft"), ("before-check", "29,soft"),
                                                                    ("before-check", "128,soft"), ("erase", "48,soft"), ("before-check", "29,72"))]
# (not two NMIs: the CPU keeps the second until an IRET, and STOP has none)
JOBS += [("twice %s %s %s" % c, lambda c=c: twice(*c)) for c in (("before-check", "6", "2"), ("before-check", "2", "48,irq"),
                                                                  ("psp-2", "29,irq", "48,irq"), ("erase", "2", "14,0"), ("erase", "6", "6"))]
JOBS += [("control " + p + " " + e, lambda p=p, e=e: control(p, e)) for p, e in (
    ("before-check", "6"), ("before-check", "29,irq"), ("psp-1", "2"), ("psp-1", "6"), ("psp-2", "29,irq"), ("erase", "6"), ("halted", "48,irq"))]
JOBS = [j for j in JOBS if len(sys.argv) < 4 or any(re.match(p, j[0]) for p in sys.argv[3:])]
TAME = tame()
fails = 0
with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS", "8"))) as ex:
    for (name, _), (bad, said) in zip(JOBS, ex.map(lambda j: j[1](), JOBS)):
        print("%s %s: %s%s" % ("FAIL " if bad else "ok   ", name, bad + ": " if bad else "", said), flush=True)
        fails += bad is not None
for f in (TAR, *TAME):
    os.unlink(f)
print("FAIL: %d of %d" % (fails, len(JOBS)) if fails else "PASS: %d events" % len(JOBS))
sys.exit(1 if fails else 0)
