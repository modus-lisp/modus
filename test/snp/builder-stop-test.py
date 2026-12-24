#!/usr/bin/env python3
"""builder-stop-test.py -- any exception or interrupt stops the attested builder's guest for good.

  builder-stop-test.py BUILDER_DIR WORKDIR [JOBS]

The builder's own blob on a plain KVM machine (the resident block and the IDT are the ones an SNP
guest has), stopped with QEMU's gdbstub at four points of its life and continued from a snapshot
once per case:
  shim    the entry shim, before it jumps to the kernel
  load    the kernel, loading natrium
  build   inside a target's script (an endless loop)
  end     after the round, at its final HLT
At each point:
  vectors      INT N, so the CPU itself goes through the gate, for every N (all 256 in `build' and
               `end', the 32 exceptions and some interrupts elsewhere)
  frames       #VC as SNP hardware delivers it -- the frame and its exit code written on the gate's
               stack, RIP at the gate's target -- for every exit code the old handler emulated and
               some it did not, with the return address at a NOP and at the very instruction that
               would have caused that exit
  real faults  #DE, #BP, #UD, #GP and #PF taken by an instruction, and an NMI from the machine
After each: the line naming the vector, HLT with interrupts off at the block's last instruction, the
secrets page and the kernel's memory zero, nothing written after it, and an NMI then changes nothing.
The instruction after the interrupted one prints `!': one resumed instruction and the case fails.
And the wipe the image calls once it is done with a key (LISP-WIPE): XMM0-15, the scratch registers
and the stack below the call filled, then found zero (control: still full when it is not called).
CONTROL: a gate pointed at an IRETQ must be reported as resumed.
"""
import concurrent.futures
import json
import os
import re
import shutil
import socket
import struct
import subprocess
import sys
import time

from abguest import Guest, archive, layout_word

B, W = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
JOBS = int(sys.argv[3]) if len(sys.argv) > 3 else 4      # each keeps a ~600 MB snapshot in WORKDIR while it runs
os.makedirs(W, exist_ok=True)
IDT, RES, STACK = (layout_word(B, k) for k in ("IDT", "RESIDENT", "STOP-STACK-PAGE"))
SECRETS, GCM = layout_word(B, "SECRETS-COPY"), layout_word(B, "GCM-WORK")
STACK += 4096
SCRATCH = 0x2F000                       # free low RAM
LST = open(B + "/builder.blob.shim.lst").read().split("\n")
VC = 29


def label(name):
    return next(int(l[:6], 16) for l in LST if l.endswith(" " + name + ":"))


START = label("resident-start")
HALT = RES + label("halt-loop") - START
JUMP = 0x1000000 + next(int(l[:6], 16) for l in LST if "(mem rip msg-jump)" in l)

TELL = bytes.fromhex("66baf803b021eeebfe")          # mov dx,0x3f8 ; mov al,'!' ; out dx,al ; jmp $
# what would have caused each #VC the old handler emulated
CAUSE = {0x7B: b"\xee", 0x72: b"\x0f\xa2", 0x7C: b"\x0f\x30", 0x6E: b"\x0f\x31", 0x87: b"\x0f\x01\xf9"}
CODES = [0x7B, 0x72, 0x7C, 0x6E, 0x87, 0, 0x78, 0x81, 0x400, 0x404, 0x80000005, 0xFFFFFFFFFFFFFFFF]
REAL = {"de": (0, "31c031d2f7f0"), "bp": (3, "cc"), "ud": (6, "0f0b"),
        "gp": (13, "48b800000000000000808b00"), "pf": (14, "48b800000000010000008b00")}


class Gdb:
    """The few packets of the remote protocol this needs."""

    def __init__(self, path):
        for _ in range(100):
            try:
                self.s = socket.socket(socket.AF_UNIX)
                self.s.connect(path)
                break
            except OSError:
                time.sleep(0.1)
        self.s.settimeout(30)
        self.b = b""

    def send(self, p):
        self.s.sendall(b"$" + p + b"#%02x" % (sum(p) & 255))

    def recv(self):
        while True:
            m = re.search(rb"\$([^#]*)#..", self.b)
            if m:
                self.b = self.b[m.end():]
                self.s.sendall(b"+")
                return m.group(1)
            self.b += self.s.recv(65536)

    def cmd(self, p):
        self.send(p)
        return self.recv()

    def ok(self, p):
        r = self.cmd(p)
        assert r == b"OK", (p[:40], r)

    def regs(self):
        r = bytes.fromhex(self.cmd(b"g").decode())
        v = struct.unpack_from("<17QI", r)
        return dict(zip("rax rbx rcx rdx rsi rdi rbp rsp r8 r9 r10 r11 r12 r13 r14 r15 rip fl".split(), v))

    def reg(self, n, v, size=8):
        self.ok(b"P%x=" % n + v.to_bytes(size, "little").hex().encode())

    def read(self, a, n):
        return bytes.fromhex(self.cmd(b"m%x,%x" % (a, n)).decode())

    def write(self, a, d):
        self.ok(b"M%x,%x:" % (a, len(d)) + d.hex().encode())

    def go(self):
        self.send(b"c")

    def stop(self):
        self.s.sendall(b"\x03")
        self.recv()


class Qmp:
    def __init__(self, path):
        self.s = socket.socket(socket.AF_UNIX)
        self.s.connect(path)
        self.f = self.s.makefile("rb")
        self.f.readline()
        self.do("qmp_capabilities")

    def do(self, c, **a):
        self.s.sendall(json.dumps({"execute": c, "arguments": a}).encode() + b"\n")
        while True:
            m = json.loads(self.f.readline())
            if "return" in m or "error" in m:
                assert "error" not in m, m
                return m["return"]

    def hmp(self, line):
        r = self.do("human-monitor-command", **{"command-line": line})
        assert "rror" not in r, (line, r)


def boot(work, tar, target):
    """A guest with a gdbstub and somewhere to keep a snapshot."""
    os.makedirs(work, exist_ok=True)
    disk, gdb = work + "/snap.qcow2", work + "/gdb.sock"
    for p in (disk, gdb):
        if os.path.exists(p):
            os.unlink(p)
    subprocess.run(["qemu-img", "create", "-q", "-f", "qcow2", disk, "4G"], check=True)
    g = Guest(B, work, tar, target, extra=("-S", "-gdb", "unix:" + gdb + ",server=on,wait=off",
                                           "-drive", "if=none,id=snap,format=qcow2,file=" + disk))
    g.gdb = Gdb(gdb)
    g.gdb.cmd(b"?")
    g.qmp = Qmp(g.qmp_path)
    return g


def at_end(work):
    """The address of the final HLT (a vCPU a snapshot finds IN a HLT does not run again)."""
    g = boot(work, TAR, "quick")
    try:
        reach(g, "halted")
        rip = g.gdb.regs()["rip"] - 1
        assert g.gdb.read(rip, 1) == b"\xf4", hex(rip)
        return rip
    finally:
        g.kill()


def reach(g, point):
    if point in ("shim", "end"):
        at = JUMP if point == "shim" else END_AT
        g.gdb.ok(b"Z1,%x,1" % at)
        g.gdb.go()
        g.gdb.s.settimeout(600)
        g.gdb.recv()
        g.gdb.s.settimeout(60)
        g.gdb.ok(b"z1,%x,1" % at)
        assert g.gdb.regs()["rip"] == at
        return
    g.gdb.go()
    line = {"load": rb"AB-MEMMAP layout fits", "build": rb"AB: building", "halted": rb"AB-STOP"}[point]
    if not g.wait(line, 600):
        raise RuntimeError(point + ": never got there: " + repr(g.out()[-300:]))
    time.sleep(0.7)
    g.gdb.stop()


def let_nmi_in(g):
    """QEMU's inject-nmi goes to the local APIC's LINT1, which nothing here has set up: enable the APIC
    and make LINT1 an NMI, from code of ours, and put the registers back."""
    d = g.gdb
    r = d.regs()
    d.write(SCRATCH, bytes.fromhex("b80000e0fe" "c780f0000000ff010000" "c7806003000000040000" "ebfe"))
    d.reg(16, SCRATCH)
    d.go()
    time.sleep(0.2)
    d.stop()
    assert d.regs()["rip"] == SCRATCH + 25, "the APIC code did not run"
    d.reg(0, r["rax"])
    d.reg(16, r["rip"])


def setup(g, case):
    """Put the CASE at RIP; everything else is as the snapshot has it."""
    kind, a, b = case
    d = g.gdb
    if kind in ("vector", "control"):
        code = bytes([0xCD, a])
        if kind == "control":
            d.write(SCRATCH + 0x100, b"\x48\xcf")   # iretq
            d.write(IDT + 16 * a, struct.pack("<HHHHII", (SCRATCH + 0x100) & 0xFFFF, 0x10, 0x8E01,
                                              (SCRATCH + 0x100) >> 16, 0, 0))
        want = a
    elif kind == "real":
        want, code = REAL[a][0], bytes.fromhex(REAL[a][1])
    elif kind == "nmi":
        want, code = 2, b"\xeb\xfe"                 # jmp $
    else:                                           # frame: exit code A, at its cause or at a NOP
        want, code = VC, (CAUSE[a] if b else b"\x90")
    d.write(SCRATCH, code + TELL)
    r = d.regs()
    d.reg(16, SCRATCH)
    if kind == "frame":
        gate = struct.unpack("<HHHHII", d.read(IDT + 16 * VC, 16))
        d.write(STACK - 48, struct.pack("<6Q", a, SCRATCH, 0x10, r["fl"], r["rsp"], 0))
        d.reg(7, STACK - 48)
        d.reg(16, gate[0] | gate[3] << 16 | gate[4] << 32)
        d.reg(17, r["fl"] & ~0x200, 4)
    return want


def run(g, point, case):
    """-> None when the guest stopped as it must, else what went wrong."""
    g.qmp.hmp("loadvm p")
    want = setup(g, case)
    for k in range(3):                      # as if a request were being sealed
        g.gdb.write(GCM + 4096 * k + 256, b"\xa5" * 256)
    at = len(g.out())
    g.gdb.go()
    if case[0] == "nmi":
        time.sleep(0.05)
        g.qmp.do("inject-nmi")
    t, said = time.time(), b""
    while time.time() - t < 60 and b"zeroed\r\n" not in said and b"!" not in said:
        time.sleep(0.02)
        said = g.out()[at:]
    try:
        if b"!" in said:
            return "RESUMED"
        m = re.search(rb"GUEST-STOPPED: exception (..) stack (\S+) (\S+) cr2 (\S+); keys, and RAM from "
                      rb"1 MB up to (\S+) zeroed\r\n$", said)
        if not m or int(m.group(1), 16) != want:
            return "said %r" % said[-120:]
        if int(m.group(5), 16) != (0 if point == "shim" else layout_word(B, "RAM-END")):
            return "it says it zeroed up to %r" % m.group(5)
        if case[0] == "frame" and int(m.group(2), 16) != case[1]:
            return "not the frame's exit code: %r" % said
        time.sleep(0.05)
        g.qmp.do("inject-nmi")                       # one more, into the halted guest
        time.sleep(0.05)
        g.gdb.stop()
        r = g.gdb.regs()
        if not HALT <= r["rip"] <= HALT + 2 or r["fl"] & 0x200:
            return "not in HLT with interrupts off: rip %x flags %x" % (r["rip"], r["fl"])
        if any(g.gdb.read(SECRETS, 1024)) or any(any(g.gdb.read(GCM + 1024 * k, 1024)) for k in range(12)):
            return "the secrets page or the crypto block's pages are not zero"
        if point != "shim" and any(any(g.gdb.read(x, 1024)) for x in (0x100000, 0x1000000, 0x10001000, 0xA0000000)):
            return "RAM is not zero"
        # how often STOP was entered: the second NMI got there (it is blocked while the first is served)
        entered = int.from_bytes(g.gdb.read(RES + label("stopping") - START, 8), "little")
        if entered != (1 if case[0] == "nmi" else 2):
            return "STOP entered %d times" % entered
        if g.out()[at:] != said:
            return "wrote more: %r" % g.out()[at:]
        return None
    finally:
        if g.gdb.b == b"" and "r" not in locals():
            g.gdb.stop()


def wiped(g, call):
    """Fill XMM0-15, the scratch registers and the stack below RSP, CALL the wipe or not, and look.
    -> how many of the three are zero."""
    d, buf = g.gdb, SCRATCH + 0x400
    g.qmp.hmp("loadvm p")
    rsp = d.regs()["rsp"] & ~15

    def xmm(op, i):
        return b"\xf3" + (b"\x44" if i > 7 else b"") + b"\x0f" + op + bytes([4 | (i & 7) << 3, 0x25]) \
            + (buf + 16 * i).to_bytes(4, "little")
    regs = {1: b"\x48\x89\x0c\x25", 2: b"\x48\x89\x14\x25", 6: b"\x48\x89\x34\x25", 7: b"\x48\x89\x3c\x25",
            8: b"\x4c\x89\x04\x25", 9: b"\x4c\x89\x0c\x25", 10: b"\x4c\x89\x14\x25", 11: b"\x4c\x89\x1c\x25"}
    wipe = RES + label("lisp-wipe") - START
    code = b"".join(xmm(b"\x6f", i) for i in range(16))
    code += b"\x48\xb8" + wipe.to_bytes(8, "little") + (b"\xff\xd0" if call else b"\x90\x90")
    code += b"".join(xmm(b"\x7f", i) for i in range(16))
    code += b"".join(op + (buf + 0x100 + 8 * k).to_bytes(4, "little") for k, op in enumerate(regs.values()))
    d.write(buf, b"\xa5" * 0x140)
    d.write(rsp - 1024, b"\xa5" * 1016)
    d.write(SCRATCH, code + TELL)
    for n in (2, 3, 4, 5, 8, 9, 10, 11):            # gdb's rcx rdx rsi rdi r8-r11
        d.reg(n, 0xA5A5A5A5A5A5A5A5)
    d.reg(7, rsp)
    d.reg(16, SCRATCH)
    at, t = len(g.out()), time.time()
    d.go()
    while b"!" not in g.out()[at:] and time.time() - t < 20:
        time.sleep(0.02)
    d.stop()
    # the wipe's own two calls leave their return addresses, code addresses, at RSP-8 and RSP-16
    left = struct.unpack("<Q", d.read(rsp - 16, 8))[0]
    assert not call or RES <= left < RES + 4096, hex(left)
    return sum(not any(x) for x in (d.read(buf, 256), d.read(buf + 0x100, 64), d.read(rsp - 1024, 1008)))


# ---- the guests' archive: an endless target, and one that ends at once
TAR = W + "/stop.tar"
archive(TAR, "\n".join('("%s" :script "%s.lisp" :root "/modus/" :env () :outputs ("/out/x"))' % (n, n)
                       for n in ("forever", "quick")),
        {"modus/forever.lisp": b"(let ((n 0)) (loop (setq n (logand (+ n (length (list n n))) 1048575))))",
         "modus/quick.lisp": b"(with-open-file (o \"/out/x\" :direction :output) (write-string \"x\" o))"})
SOME = list(range(32)) + [0x20, 0x21, 0x2F, 0x30, 0x80, 0xFE, 0xFF]
frames = [("frame", c, False) for c in CODES] + [("frame", c, True) for c in CAUSE]
others = [("real", k, 0) for k in REAL] + [("nmi", 0, 0)]
plan = {p: [("vector", v, 0) for v in (range(256) if p in ("build", "end") else SOME)] + frames + others
        for p in ("shim", "load", "build", "end")}
work = [(p, plan[p][i::n]) for p in plan for n in [6 if p in ("build", "end") else 2] for i in range(n)]


def job(k):
    point, cases = work[k]
    d = "%s/%s-%d" % (W, point, k)
    shutil.rmtree(d, ignore_errors=True)
    g = boot(d, TAR, "quick" if point == "end" else "forever")
    out = []
    try:
        reach(g, point)
        let_nmi_in(g)
        g.qmp.hmp("savevm p")
        if point == "load":
            for call, want in ((True, 3), (False, 0)):
                n = wiped(g, call)
                if n != want:
                    out.append((point, ("wipe", call), "%d of 3 zero" % n))
        for v in (6, VC):
            r = run(g, point, ("control", v, 0))
            if r != "RESUMED":
                out.append((point, ("control", v, 0), "the harness did not see a resumed guest: %s" % r))
        for c in cases:
            r = run(g, point, c)
            if r:
                out.append((point, c, r))
        return point, len(cases), out
    finally:
        g.kill()
        for f in ("/snap.qcow2", "/gdb.sock"):
            if os.path.exists(d + f):
                os.unlink(d + f)


T0, fails, done = time.time(), [], {}
END_AT = at_end(W + "/end-at")
with concurrent.futures.ThreadPoolExecutor(JOBS) as ex:
    for point, n, out in ex.map(job, range(len(work))):
        done[point] = done.get(point, 0) + n
        fails += out
for p, n in done.items():
    print("%-7s %d cases, %d failed" % (p, n, len([f for f in fails if f[0] == p])))
for f in fails[:40]:
    print("FAIL ", f)
os.unlink(TAR)
print("controls: %d gates pointed at an IRETQ, seen to resume; the wipe wipes" % (2 * len(work)) if not fails else "", "(%d s)" % (time.time() - T0))
print("FAIL" if fails else "PASS")
sys.exit(1 if fails else 0)
