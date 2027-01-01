"""machine.py -- TEST ONLY: a small machine that starts stage 0 and its blob without SEV-SNP hardware, on /dev/kvm.

The very ROM and blob an SNP host launches run here, unchanged, from the reset vector on.  This file plays the other
side of everything they ask for: SEV_STATUS, the GHCB's MSR protocol and page (page states, port I/O, the guest
request), QEMU's fw_cfg and COM1, PVALIDATE, and the PSP (its keys, and reports nobody signed).  What it cannot show
is what the hardware does: nothing here is encrypted, and an event is delivered the way a plain guest gets it.
test/snp/builder-inject-test.py and the round itself are on the real thing.

  * Two memories.  The C-bit is guest-physical bit 40 here, and an address with it is other memory than the one
    without: PRIVATE and SHARED.  So a page mapped the wrong way reads the wrong bytes.  Both start full of rubbish.
    (Before paging every access of an SNP guest is private, and so is a table walk: stage 0's 72 KB are the same
    memory both ways.)
  * Every 4 KB page has a state: the host's, assigned to the guest, validated, shared.  A PVALIDATE that the hardware
    would refuse is refused, and a request that makes no sense is noted in FAULTS.
  * SNAPSHOT and RESTORE keep one moment to come back to; STOP_AT, EVENT, REGS, PRIVATE let a test do things there.

Needs /dev/kvm on an AMD machine with 41 or more physical address bits, and `cryptography'.
"""
import ctypes
import fcntl
import hashlib
import mmap
import os
import re
import signal
import struct
import time

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

libc = ctypes.CDLL(None, use_errno=True)
libc.mmap.restype = ctypes.c_void_p
libc.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_long]
libc.madvise.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int]
libc.ioctl.argtypes = [ctypes.c_int, ctypes.c_ulong, ctypes.c_void_p]

CBIT = 1 << 40
ROM_AT = 0xFFFF0000
IO, DEBUG, HLT, SHUTDOWN, INTR, RDMSR, WRMSR = 2, 4, 5, 8, 10, 29, 30
HOST, ASSIGNED, VALID, SHARED = range(4)
REGS = "rax rbx rcx rdx rsi rdi rsp rbp r8 r9 r10 r11 r12 r13 r14 r15 rip rflags".split()
MSR_GHCB = 0xC0010130
PVALIDATE = b"\xF2\x0F\x01\xFF"


def ior(d, nr, size):
    return d << 30 | size << 16 | 0xAE << 8 | nr


class View:
    """SIZE bytes of guest memory: a memfd, seen by us and by the guest at one address."""

    def __init__(self, size, fill=0):
        self.fd, self.size = os.memfd_create("guest"), size
        os.ftruncate(self.fd, size)
        self.at = libc.mmap(None, size, 3, mmap.MAP_SHARED, self.fd, 0)
        if fill:
            ctypes.memset(self.at, fill, size)

    def __getitem__(self, s):
        return ctypes.string_at(self.at + s.start, s.stop - s.start)

    def put(self, a, b):
        assert a + len(b) <= self.size
        ctypes.memmove(self.at + a, bytes(b), len(b))

    def u(self, a, n):
        return int.from_bytes(self[a:a + n], "little")

    def freeze(self):
        """From now on RESTORE brings back what is here now."""
        assert libc.mmap(self.at, self.size, 3, mmap.MAP_PRIVATE | 0x10, self.fd, 0) == self.at

    def restore(self):
        assert libc.madvise(self.at, self.size, mmap.MADV_DONTNEED) == 0

    def zero(self, lo, hi):
        return all(self[a:min(a + (1 << 22), hi)] == bytes(min(a + (1 << 22), hi) - a) for a in range(lo, hi, 1 << 22))

    def find(self, needle, lo=0, hi=None):
        """Every place of NEEDLE in [LO, HI)."""
        m = memoryview((ctypes.c_ubyte * self.size).from_address(self.at)).cast("B")
        return [lo + x.start() for x in re.finditer(re.escape(needle), m[lo:hi or self.size])]


class Machine:
    def __init__(self, rom, blob, ram, files, host_data=bytes(32), fill=0xA5):
        """ROM, BLOB: bytes.  RAM: its size.  FILES: fw_cfg's, name -> bytes (the blob is added)."""
        self.rom, self.ram, self.files = rom, ram, [("etc/other", b"x" * 100)]
        self.files += sorted({"opt/modus/blob": blob, **files}.items())
        self.host_data = host_data
        self.keys = [os.urandom(32) for _ in range(4)]
        self.private, self.shared, self.rom_view = View(ram, fill), View(ram, fill), View(0x10000)
        self.rom_view.put(0, rom)
        self.pages = bytearray(ram >> 12)
        self.faults, self.console, self.requests = [], bytearray(), []
        self.ghcb, self.answer, self.ended = None, 0, None
        self.item, self.directory, self.item_at, self.dma_high = b"", b"", 0, 0
        self.host_says = lambda kind, value: value      # a test may be a worse host: "psp", "guest-request"
        self.on_guest_request = None
        kvm = os.open("/dev/kvm", os.O_RDWR | os.O_CLOEXEC)
        self.vm = fcntl.ioctl(kvm, 0xAE01, 0)
        self.launch(kvm)
        for slot, (gpa, view, at, size) in enumerate([
                (CBIT, self.private, 0, ram), (0, self.shared, 0, 0x800000), (0x800000, self.private, 0x800000, 0x12000),
                (0x812000, self.shared, 0x812000, ram - 0x812000), (ROM_AT, self.rom_view, 0, 0x10000),
                (CBIT + ROM_AT, self.rom_view, 0, 0x10000)]):
            fcntl.ioctl(self.vm, ior(1, 0x46, 32), struct.pack("<IIQQQ", slot, 0, gpa, size, view.at + at))
        fcntl.ioctl(self.vm, ior(1, 0xA3, 104), struct.pack("<IIQ", 188, 0, 4).ljust(104, b"\0"))   # MSR exits: filtered
        deny = ctypes.create_string_buffer(b"\0" * 8)
        one = struct.pack("<IIIIQ", 3, 1, MSR_GHCB, 0, ctypes.addressof(deny))
        fcntl.ioctl(self.vm, ior(1, 0xC6, 8 + 24 * 16), (bytes(8) + one).ljust(8 + 24 * 16, b"\0"))
        self.cpu = fcntl.ioctl(self.vm, 0xAE41, 0)
        cpuid = self.cpuid
        fcntl.ioctl(self.cpu, ior(1, 0x90, 8), bytearray(struct.pack("<II", len(cpuid), 0) + b"".join(cpuid)))
        self.run_page = mmap.mmap(self.cpu, fcntl.ioctl(kvm, 0xAE04, 0))
        self.k32, self.k64 = memoryview(self.run_page).cast("I"), memoryview(self.run_page).cast("Q")
        self.k64[36] = 1                                # give the registers with every exit
        # PVALIDATE is no instruction of a plain guest, and SEV_STATUS a plain CPU answers itself: stop at each,
        # and do it
        self.status = ROM_AT + rom.index(b"\xB9\x31\x01\x01\xC0\x0F\x32") + 5
        self.pvalidates = [a + i.start() for a, b in ((ROM_AT, rom), (0x1000000, blob[:0x10000]))
                           for i in re.finditer(re.escape(PVALIDATE), b)]
        assert len(self.pvalidates) == 2 or len(blob) < 0x10000, self.pvalidates
        self.debug()
        signal.signal(signal.SIGALRM, lambda *_: None)

    def debug(self, step=False, more=()):
        at = [self.status, *self.pvalidates, *more]
        dr7 = sum(2 << 2 * i for i in range(len(at)))
        fcntl.ioctl(self.cpu, ior(1, 0x9B, 72), struct.pack("<II8Q", 0x20001 | (2 if step else 0), 0,
                                                            *at, *[0] * (7 - len(at)), dr7))

    def launch(self, kvm):
        """What the PSP and QEMU put in the launch: 64 KB of zeros, the CPUID page, the secrets page."""
        b = bytearray(struct.pack("<II", 200, 0) + bytes(200 * 40))
        fcntl.ioctl(kvm, ior(3, 5, 8), b)
        leaves = [list(struct.unpack_from("<10I", b, 8 + 40 * i)) for i in range(struct.unpack_from("<I", b)[0])]
        for x in leaves:
            if x[0] == 0x80000008:                      # wide enough for bit 40
                x[3] = x[3] & ~0xFFFF00FF & ~0xFF | 48
        self.cpuid = [struct.pack("<10I", *x) for x in leaves]
        entries = [x for x in leaves if x[0] != 0x8000001F][:40]
        page = struct.pack("<IIQ", len(entries) + 1, 0, 0)
        for x in entries + [[0x8000001F, 0, 0, 0x1F, 40 | 5 << 6, 0, 0]]:   # C-bit 40, and a bit above it to mask off
            page += struct.pack("<IIQQIIIIQ", x[0], x[1], 0, 0, *x[3:7], 0)
        self.private.put(0x800000, bytes(0x10000))
        self.private.put(0x810000, page.ljust(4096, b"\0"))
        self.private.put(0x811000, (struct.pack("<4Q", 3, 0, 0, 0) + b"".join(self.keys)).ljust(4096, b"\0"))
        self.seqno = 1
        self.pages[0x800:0x812] = bytes([VALID]) * 0x12

    # ---------------------------------------------------------------- the CPU's state

    def reg(self, name):
        return self.k64[38 + REGS.index(name)]

    def set(self, **kw):
        for n, v in kw.items():
            self.k64[38 + REGS.index(n)] = v
        self.k64[37] = 1

    def flush(self):
        """Give KVM what SET left for the next run now: DEBUG steps from the RIP that KVM knows."""
        self.put(0x82, struct.pack("<18Q", *(self.k64[38 + i] for i in range(18))))
        self.k64[37] = 0

    def get(self, nr, size):
        b = bytearray(size)
        fcntl.ioctl(self.cpu, ior(2, nr, size), b)
        return b

    def put(self, nr, b):
        fcntl.ioctl(self.cpu, ior(1, nr, len(b)), bytes(b))

    def xmm(self):
        f = self.get(0x8C, 416)
        return [bytes(f[152 + 16 * i:168 + 16 * i]) for i in range(16)]

    def translate(self, va):
        b = bytearray(struct.pack("<QQQ", va, 0, 0))
        fcntl.ioctl(self.cpu, ior(3, 0x85, 24), b)
        return struct.unpack_from("<Q", b, 8)[0] if b[16] else None

    def event(self, vector, code=None, irq=False):
        """An event for the next instruction: exception VECTOR (with an error code CODE), an NMI, or an interrupt."""
        e = self.get(0x9F, 64)
        if irq:
            e[8], e[9] = 1, vector
        elif vector == 2:
            e[12] = 1
        else:
            e[0], e[1], e[2] = 1, vector, code is not None
            struct.pack_into("<I", e, 4, code or 0)
        self.put(0xA0, e)

    def cpu_state(self):
        """Its registers, segment and control registers, FPU and pending events."""
        return [(nr, self.get(nr - 1, size)) for nr, size in ((0x82, 144), (0x84, 312), (0x8D, 416), (0xA0, 64))]

    def set_cpu_state(self, state):
        for nr, b in state:
            self.put(nr, b)
        self.k64[37] = 0
        for i, v in enumerate(struct.unpack("<18Q", state[0][1])):
            self.k64[38 + i] = v

    def snapshot(self):
        self.private.freeze()
        self.shared.freeze()
        self.saved = self.cpu_state()
        self.saved_vars = (bytes(self.pages), bytes(self.console), self.ghcb, self.answer, self.ended, self.item,
                           self.item_at, self.seqno, list(self.faults), list(self.requests))

    def restore(self):
        self.private.restore()
        self.shared.restore()
        self.set_cpu_state(self.saved)
        (p, c, self.ghcb, self.answer, self.ended, self.item, self.item_at, self.seqno, f, r) = self.saved_vars
        self.pages, self.console, self.faults, self.requests = bytearray(p), bytearray(c), list(f), list(r)

    # ---------------------------------------------------------------- running

    def run(self, until=None, limit=600, tick=0, step=None):
        """Run on -> "hlt", "shutdown", or "until" once UNTIL() is true after an exit; TICK: look every so many
        seconds too; STEP: called after every single instruction."""
        t = time.time()
        if tick:
            signal.setitimer(signal.ITIMER_REAL, tick, tick)
        k32, k64 = self.k32, self.k64
        try:
            while True:
                r = libc.ioctl(self.cpu, 0xAE80, None)
                why = k32[2] if r == 0 else INTR
                if r and ctypes.get_errno() != 4:
                    raise OSError(ctypes.get_errno(), "KVM_RUN")
                k64[37] = 0
                if why == WRMSR:
                    k64[4] = 0
                    self.wrmsr(k64[6])
                elif why == RDMSR:
                    k64[4] = 0
                    k64[6] = self.answer
                elif why == DEBUG:
                    if k64[54] in self.pvalidates:
                        self.pvalidate()
                    elif k64[54] == self.status:
                        self.set(rax=self.host_says("sev-status", 7), rdx=0, rip=self.status + 2)
                    elif step is None:
                        return "breakpoint"
                    else:
                        step()
                elif why == HLT:
                    return "hlt"
                elif why == SHUTDOWN:
                    return "shutdown"
                elif why != INTR:
                    raise RuntimeError("exit %d at rip %x: %s" % (why, self.reg("rip"), bytes(self.run_page[32:72]).hex()))
                if until is not None and until():
                    self.settle()
                    return "until"
                if time.time() - t > limit:
                    raise TimeoutError("rip %x, said %r" % (self.reg("rip"), bytes(self.console[-300:])))
        finally:
            if tick:
                signal.setitimer(signal.ITIMER_REAL, 0, 0)

    def settle(self):
        """Finish the instruction whose exit this was, and no more."""
        self.run_page[1] = 1
        libc.ioctl(self.cpu, 0xAE80, None)
        self.run_page[1] = 0
        self.k64[37] = 0

    def says(self, text, after=0):
        return lambda: text in self.console[after:]

    # ---------------------------------------------------------------- what the hardware does

    def pvalidate(self):
        page, page_size, validate = self.reg("rax"), self.reg("rcx") & 0xFFFFFFFF, self.reg("rdx") & 0xFFFFFFFF
        ok = page & 0xFFF == 0 and page_size == 0 and validate == 1
        if page & 0x1FFFFF == 0 or page & 0xFFFFF000 == 0x812000:
            ok = ok and self.translate(page) == page + CBIT
        state = self.pages[page >> 12] if page < self.ram else None
        if not ok or state not in (ASSIGNED, VALID):
            self.faults.append("PVALIDATE of %x, state %s" % (page, state))
        carry = state == VALID
        if state == ASSIGNED:
            self.pages[page >> 12] = VALID
        eax = self.host_says("pvalidate", 0 if state in (ASSIGNED, VALID) else 6)
        self.set(rax=eax, rip=self.reg("rip") + 4, rflags=self.reg("rflags") & ~1 | carry)

    # ---------------------------------------------------------------- what the host does

    def wrmsr(self, v):
        kind = v & 0xFFF
        if kind == 0:
            if v != self.ghcb:
                self.faults.append("GHCB %x, but %x is registered" % (v, self.ghcb or 0))
            self.ghcb_page(v)
        elif kind == 0x012:
            self.ghcb = v & ~0xFFF
            self.answer = self.host_says("register", v | 1)
        elif kind == 0x014:
            gfn, op = v >> 12 & 0xFFFFFFFFFF, v >> 52 & 15
            if gfn >= len(self.pages) or op not in (1, 2) or self.pages[gfn] == VALID:
                self.faults.append("page state request %x, state %s" % (v, self.pages[gfn] if gfn < len(self.pages) else None))
            else:
                self.pages[gfn] = ASSIGNED if op == 1 else SHARED
            self.answer = self.host_says("page-state", 0x015)
        elif kind == 0x100:
            self.ended = v
        else:
            self.faults.append("GHCB MSR %x" % v)

    def ghcb_page(self, g):
        s = self.shared
        assert self.pages[g >> 12] == SHARED, hex(g)
        code, info1, info2 = s.u(g + 0x390, 8), s.u(g + 0x398, 8), s.u(g + 0x3A0, 8)
        valid = s.u(g + 0x3F0, 16)
        if s.u(g + 0xFFA, 2) != 2 or s.u(g + 0xFFC, 4) != 0 or not all(valid >> f // 8 & 1 for f in (0x390, 0x398, 0x3A0)):
            self.faults.append("GHCB: version, usage or valid bits")
        if code == 0x7B:
            port, size = info1 >> 16, {1: 1, 2: 2, 4: 4}[info1 >> 4 & 7]
            if info1 & 1 or not valid >> 0x1F8 // 8 & 1:
                self.faults.append("port read of %x, or RAX not valid" % port)
            self.out(port, size, s.u(g + 0x1F8, 8))
            s.put(g + 0x398, self.host_says("port", 0).to_bytes(8, "little"))
        elif code == 0x80000011:
            self.requests.append((info1, info2))
            if self.on_guest_request:
                self.on_guest_request()
            s.put(info2, self.host_says("psp", self.psp(s[info1:info1 + 4096])))
            s.put(g + 0x3A0, self.host_says("guest-request", 0).to_bytes(8, "little"))
        else:
            self.faults.append("GHCB exit %x" % code)

    def out(self, port, size, v):
        if port == 0x3F8:
            self.console.append(v & 255)
        elif port == 0x514:
            self.dma_high = int.from_bytes((v & 0xFFFFFFFF).to_bytes(4, "little"), "big")
        elif port == 0x518:
            at = self.dma_high << 32 | int.from_bytes((v & 0xFFFFFFFF).to_bytes(4, "little"), "big")
            control, n, to = struct.unpack(">IIQ", self.shared[at:at + 16])
            if control & 8:
                self.select(control >> 16)
            if control & 2:
                b = self.item[self.item_at:self.item_at + n]
                self.item_at += n
                # past a file's end QEMU gives zeros; this host gives rubbish, but in the directory
                self.shared.put(to, b.ljust(n, b"\0" if self.item is self.directory else b"\xA5"))
            self.shared.put(at, bytes(4))
        else:
            self.faults.append("port %x" % port)

    def select(self, item):
        if item == 0x19:
            self.item = self.directory = struct.pack(">I", len(self.files)) + b"".join(
                struct.pack(">IHH56s", len(b), 0x20 + i, 0, n.encode()) for i, (n, b) in enumerate(self.files))
        else:
            self.item = self.files[item - 0x20][1]
        self.item_at = 0

    def psp(self, page):
        """SNP_GUEST_REQUEST: MSG_REPORT_REQ under VMPCK0 -> MSG_REPORT_RSP, or the page as it was."""
        n = struct.unpack_from("<H", page, 0x36)[0]
        seq = page[0x20:0x28]
        if int.from_bytes(seq, "little") != self.seqno or page[0x30:0x36] != bytes([1, 1, 96, 0, 5, 1]):
            self.faults.append("PSP: header %s, sequence number %d wanted" % (page[:0x60].hex(), self.seqno))
            return page
        aes = AESGCM(self.keys[0])
        try:
            text = aes.decrypt(seq + bytes(4), page[0x60:0x60 + n] + page[:16], page[0x30:0x60])
        except InvalidTag:
            self.faults.append("PSP: the tag is wrong")
            return page
        r = bytearray(1184)
        struct.pack_into("<I", r, 0, 3)
        r[0x50:0x90], r[0xC0:0xE0] = text[:64], self.host_data
        r[0x90:0xC0] = hashlib.sha384(self.rom).digest()        # not the measurement, but as long
        self.seqno += 2
        seq = (self.seqno - 1).to_bytes(8, "little")
        body = struct.pack("<II24x", 0, 1184) + r
        aad = struct.pack("<BBHBBH", 1, 1, 96, 6, 1, len(body)).ljust(48, b"\0")
        c = aes.encrypt(seq + bytes(4), body, aad)
        return (c[-16:] + bytes(16) + seq + bytes(8) + aad + c[:-16]).ljust(4096, b"\0")

    def close(self):
        self.k32.release()
        self.k64.release()
        self.run_page.close()
        os.close(self.cpu)
        os.close(self.vm)
        for v in (self.private, self.shared, self.rom_view):
            libc.munmap(ctypes.c_void_p(v.at), ctypes.c_size_t(v.size))
            os.close(v.fd)
