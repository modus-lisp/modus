#!/usr/bin/env python3
"""arm32-core.py IMAGE OUT [--board virt|versatilepb|iphone3g|iphone4] [--mb N] [--keep]
                 [--qemu QEMU --rom ROM --nor NOR]   (iphone3g; iphone4: --qemu)

Make a bare arm32 CL image (mvm/build-arm32-cl-repl.lisp) that boots from a
SAVED CORE: boot init done once, here, under QEMU.  scripts/dos386-core.py's
job for arm32's heap.

The image is booted with a request word in RAM (QEMU's generic loader writes
#x5A7EC0 at RAM + #x1040 before the reset); as boot init ends it collects into
its LOWER semispace and stops ("CORE-SAVE", %ARM32-CORE-SAVE in
build-cl-repl-common).  Through the QEMU monitor this reads:
  - VA (r9) and VL (r10), and the Cheney block at VA #x10000040;
  - the low block [#x10000000, +#x28000): globals, symbol tables, handlers;
  - the OBJECT run [from_start, VA) -- the collection's objects, then what
    the save itself allocated -- and the CONS run [VL + margin, from_end),
    the collection's conses (arm32's collector copies objects up and conses
    down);
  - the kind bytes of [#x10000000, from_end) (the collector's map at
    #x1FC00000, one byte per 16-byte granule);
and checks that boot wrote nothing into the image itself.

OUT is IMAGE with the core appended:
  core (page-aligned): a 4 KB header page -- "MOC1", gc_count, obj_lo,
                     obj_hi, cons_lo, cons_hi, kind_len, low_len, B, and the
                     boot-only code's whole pages (IMAGE.tail) -- then,
                     each from a page boundary, the low block, the object run
                     [obj_lo, page-up obj_hi), the cons run [page-down cons_lo,
                     page-up cons_hi) and the kind bytes of [#x10000000, B),
                     B = the cons run's end rounded up to 64 KB
  trailer (16):      "MCOR", the core's offset in the image, its length, and the native
                     code's length (0: none)
THE NATIVE TIER (MODUS_ARM32_JIT=1, mvm/jit-arm32-native.lisp): the save writes the code
area's end at VA #x1310; when it is past the area's start, the area's bytes go into the
file at the offset that loads them AT the area (VA #x02400000 = file offset #x023F0000),
so the restored heap's native functions are where they were; the image must end below
it.  The core then follows the code and NATIVE_SLACK (512 KB) of room for code translated
after a restore: the stub limits the tier to that and starts the pool past the file, so
the area's unused rest is heap (a small machine's: the Palm's 32 MB).
and word 1 (the image's own length, which the stub places the heap after)
covering all of it.  boot/boot-arm32-cl.lisp's stub copies the core back to
the same addresses, as a static span below two fresh semispaces.
"""
import argparse, os, re, socket, struct, subprocess, sys, tempfile, time

BOARDS = {
    "virt": (0x40000000, ["-M", "virt,highmem=off", "-cpu", "cortex-a15"]),
    "versatilepb": (0, ["-M", "versatilepb", "-cpu", "arm926"]),
    # The iPhone 3G's S5L8900 under devos50's qemu-ios with vessel tools/iphone/qemu-ios-bare.patch:
    # no -kernel, the ROM (IMAGE behind psion-rom.lisp's pre-stub) is loaded where iBoot would be;
    # 128 MB of DRAM at #x08000000 whatever --mb says (the image was built for 126).
    "iphone3g": (0x08000000, None),
    # The iPhone 4's A4 under the same qemu-ios (its iPhone4 machine): -kernel, 512 MB at #x40000000.
    "iphone4": (0x40000000, ["-M", "iPhone4"]),
    # The Palm Tungsten|E2's PXA255 as QEMU's tosa (64 MB at #xA0000000, -m ignored): -kernel.
    "palmte2": (0xA0000000, ["-M", "tosa"]),
}
# A board whose native code area is not the default (boot-arm32-cl's :JIT-AREA): (VA, BYTES)
NATIVE_AREAS = {"palmte2": (0x01000000, 0x00800000)}
LOW, ALLOC_START, KIND = 0x10000000, 0x28000, 0x1FC00000
NATIVE_AREA, NATIVE_AREA_SIZE, NATIVE_END_WORD = 0x02400000, 0x01000000, 0x1310
NATIVE_SLACK = 0x80000     # translate-arm32 +ARM32-NATIVE-SLACK+
COLD_WORD = 0x1314         # jit-arm32-native +NARM-COLD-WORD+: the cold span's low end
REQUEST = 0x5A7EC0
MARGIN_MAX = 0x100000


class CoreError(Exception):
    pass


def make_core(image_path, img, va, vl, vread, native=None):
    """IMAGE (its bytes IMG) with the core appended, from a machine stopped at CORE-SAVE:
    VA and VL its r9 and r10, VREAD(addr, n) n bytes at a virtual address.  Returns
    (bytes, summary); raises CoreError when the heap is not as a save leaves it.
    (vessel tools/nokia/modus-nokia.py calls this for the Nokia 105 emulator.)"""
    frm, _, to, _, space, _, _, _, count, _ = struct.unpack("<10I", vread(0x10000040, 40))
    if not frm < to:
        raise CoreError(f"the live data is in the UPPER semispace (from {frm:#x}, to {to:#x})")
    # The margin below the cons run is min(1 MB, space >> SHIFT), SHIFT a build's choice
    # (translate-arm32 *ARM32-GC-MARGIN-SHIFT*: 2, the Nokia's 4), so find the run itself:
    # the survivors are packed down from the semispace's end, cons kind bytes (2) to its
    # low end; then the margin must be the rule's for some shift.
    cons_hi = frm + space
    top = (cons_hi - LOW) // 16
    kk = vread(KIND + (vl - LOW) // 16, top - (vl - LOW) // 16)
    i = len(kk)
    while i > 0 and kk[i - 1] == 2:
        i -= 1
    found = vl + 16 * i
    margins = [min(MARGIN_MAX, (space >> sh) & ~15) for sh in range(2, 9)]
    margin = next((m for m in margins if vl + m == found), None)
    if margin is None:   # an empty cons run, or an unknown rule: the rule nearest the run
        margin = min(margins, key=lambda m: abs(vl + m - found))
    obj_lo, obj_hi = frm, va
    cons_lo = vl + margin
    if not (frm <= va <= vl < cons_lo <= cons_hi):
        raise CoreError(f"the heap does not have the expected shape: from {frm:#x} "
                 f"VA {va:#x} VL {vl:#x} cons {cons_lo:#x}..{cons_hi:#x}")
    pgdn = lambda x: x & ~0xFFF
    pgup = lambda x: (x + 0xFFF) & ~0xFFF
    if obj_lo != pgdn(obj_lo):
        raise CoreError(f"the object run does not start on a page ({obj_lo:#x})")
    # B, where a restored core's semispaces begin: 64 KB-aligned, so the
    # static span's kind bytes end on a page
    B = (pgup(cons_hi) + 0xFFFF) & ~0xFFFF
    low = vread(LOW, ALLOC_START)
    handlers = struct.unpack_from("<I", low, 0x400)[0]
    objs = vread(obj_lo, pgup(obj_hi) - obj_lo)
    conses = vread(pgdn(cons_lo), pgup(cons_hi) - pgdn(cons_lo))
    kinds = bytearray(vread(KIND, (B - LOW) // 16))
    gap = kinds[(obj_hi - LOW) // 16:(cons_lo - LOW) // 16]
    if any(gap):
        raise CoreError("kind bytes between the runs -- an object outside both")
    kinds[(cons_hi - LOW) // 16:] = b"\0" * (len(kinds) - (cons_hi - LOW) // 16)
    # boot wrote nothing into the image (word 1 aside, which only the file has)
    mem = bytearray(vread(0x10000, len(img)))
    mem[4:8] = img[4:8]
    if bytes(mem) != img:
        diff = [i for i in range(0, len(img), 4) if mem[i:i + 4] != img[i:i + 4]]
        raise CoreError(f"boot wrote into the image: {len(diff)} words, first at "
                 f"image offset {diff[0]:#x}")

    # every part on a page of its own, so the stub maps the core's pages
    # in place: no copy, no second copy of the static span in RAM
    # the boot-only code (the build's IMAGE.tail): dead once a core is
    # restored, so the stub gives its whole pages to the heap
    tail_lo = tail_hi = 0
    tf = image_path + ".tail"
    if os.path.exists(tf):
        lo, hi = map(int, open(tf).read().split())
        tail_lo, tail_hi = pgup(lo), pgdn(hi)
        if tail_hi <= tail_lo:
            tail_lo = tail_hi = 0
    code = b""
    area, area_size = native or (NATIVE_AREA, NATIVE_AREA_SIZE)
    code_end = struct.unpack("<I", vread(NATIVE_END_WORD, 4))[0]
    # the cold span (jit-arm32-native %JIT-PAGE-OUT-BYTECODE): interpreted modules' bytecode
    # moved to the area's top, [cold_lo, area end), 8 KB-aligned; written where it loads, as the
    # code is, and named in the header (+52 its VA, +56 its bytes, +60 the area) for the packer
    cold_lo = struct.unpack("<I", vread(COLD_WORD, 4))[0]
    cold = b""
    if area < code_end <= area + area_size and code_end < cold_lo < area + area_size:
        if cold_lo % 8192:
            raise CoreError(f"the cold span's low end {cold_lo:#x} is not on an 8 KB page")
        cold = vread(cold_lo, area + area_size - cold_lo)
    else:
        cold_lo = 0
    hdr = struct.pack("<16I", 0x31434F4D, count, obj_lo, obj_hi, cons_lo, cons_hi,
                      len(kinds), ALLOC_START, B, tail_lo, tail_hi, 0, 0,
                      cold_lo, len(cold), area if code_end > area else 0)
    core = hdr + b"\0" * (4096 - len(hdr)) + low + objs + conses + bytes(kinds)
    if area < code_end <= area + area_size:
        # the code where it ran, then NATIVE_SLACK for code translated after a restore (the
        # stub's limit), then the core: the pool follows the file, so the area's unused rest
        # is heap
        code = vread(area, code_end - area)
        at = area - 0x10000
        if len(img) > at:
            raise CoreError(f"the image ends at VA {0x10000 + len(img):#x}, past the native code "
                            f"area at {area:#x}")
        off = at + pgup(len(code)) + NATIVE_SLACK
        if cold:
            # the cold span where it loads (the stub's slack for new code is below it), then the core
            cold_at = cold_lo - 0x10000
            if off > cold_at:
                raise CoreError(f"the cold span at {cold_lo:#x} is inside the code's slack")
            off = cold_at + len(cold)
            body = (b"\0" * (at - len(img)) + code + b"\0" * (cold_at - at - len(code))
                    + cold + core)
        else:
            body = (b"\0" * (at - len(img)) + code
                    + b"\0" * (off - at - len(code)) + core)
    else:
        off = len(img) + (-len(img) % 4096)
        body = b"\0" * (off - len(img)) + core
    total = len(img) + len(body) + 16
    out = bytearray(img + body + struct.pack("<4I", 0x524F434D, off, len(core), len(code)))
    struct.pack_into("<I", out, 4, total)
    return bytes(out), (f"image {len(img)} + core {len(core)} bytes "
                        f"+ native code {len(code)} + cold bytecode {len(cold)} "
          f"(low {len(low)}, objects {len(objs)} at {obj_lo:#x}, conses {len(conses)} at "
          f"{cons_lo:#x}, kinds {len(kinds)}); {count} collections; handler depth {handlers}; "
          f"boot-only code to the heap: {tail_hi - tail_lo} bytes")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("image")
    ap.add_argument("out")
    ap.add_argument("--board", default="virt", choices=sorted(BOARDS))
    ap.add_argument("--mb", type=int, default=64,
                    help="the saving machine's RAM (its semispace bounds the core's span)")
    ap.add_argument("--timeout", type=int, default=900)
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--qemu", default="qemu-system-arm", help="iphone3g, iphone4: qemu-ios's qemu-system-arm")
    ap.add_argument("--rom", help="iphone3g: IMAGE as a ROM (vessel tools/psion/psion-rom.lisp ... #x18000000)")
    ap.add_argument("--nor", help="iphone3g: a 1 MB NOR image")
    ap.add_argument("--qemu-arg", action="append", default=[],
                    help="one more argument for QEMU (repeat), e.g. a -device loader for a boot payload")
    a = ap.parse_args()

    img = open(a.image, "rb").read()
    if struct.unpack_from("<I", img, 4)[0] != len(img):
        sys.exit("arm32-core: word 1 is not the image's length -- already a core image, or not one of ours")
    R, mach = BOARDS[a.board]
    d = tempfile.mkdtemp(prefix="arm32-core.")
    mon = os.path.join(d, "mon")
    ser = os.path.join(d, "serial")
    if mach is None:
        if not (a.rom and a.nor):
            sys.exit("arm32-core: --board iphone3g needs --rom and --nor")
        boot = [a.qemu, "-M", f"iPod-Touch,bare=on,iboot={a.rom}",
                "-drive", f"if=pflash,format=raw,file={a.nor},readonly=on"]
    else:
        boot = [a.qemu] + mach + ["-m", str(a.mb), "-kernel", a.image]
        if a.board == "palmte2":
            # tosa's RAM is 64 MB whatever -m says: --mb reaches the guest as its ATAG_MEM size
            # (the word at RAM + #x11C), as vessel tools/iphone/glass-drive.py --ram-mb sets it
            boot += ["-device", f"loader,addr={R + 0x11C:#x},data={a.mb << 20:#x},data-len=4"]
    q = subprocess.Popen(
        boot + a.qemu_arg + [
         "-device", f"loader,addr={R + 0x1040:#x},data={REQUEST:#x},data-len=4",
         "-display", "none", "-serial", f"file:{ser}",
         "-monitor", f"unix:{mon},server,nowait", "-no-reboot"],
        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        env=dict(os.environ, QEMU_AUDIO_DRV="none"))
    try:
        t0 = time.time()
        while True:
            txt = open(ser, "rb").read().decode(errors="replace") if os.path.exists(ser) else ""
            if "CORE-SAVE" in txt:
                break
            if q.poll() is not None or time.time() - t0 > a.timeout:
                sys.exit("arm32-core: no CORE-SAVE (qemu %s); serial:\n%s"
                         % ("exited" if q.poll() is not None else "timed out", txt[-2000:]))
            if "Modus: heap exhausted" in txt:   # the machine only halts after this
                sys.exit("arm32-core: the heap ran out at --mb %d; serial:\n%s" % (a.mb, txt[-2000:]))
            time.sleep(0.5)
        time.sleep(1.0)           # the save is spinning in HALT now

        def hmp(cmd):
            s = socket.socket(socket.AF_UNIX)
            s.connect(mon)
            s.settimeout(3)
            s.sendall(cmd.encode() + b"\n")
            buf = b""
            try:
                while True:
                    b = s.recv(65536)
                    if not b:
                        break
                    buf += b
            except socket.timeout:
                pass
            s.close()
            return buf.decode(errors="replace")

        def vread(addr, n):
            """N bytes at virtual ADDR (through the guest's page tables)."""
            f = os.path.join(d, "mem.%x" % addr)
            hmp(f'memsave {addr:#x} {n} "{f}"')
            for _ in range(100):
                if os.path.exists(f) and os.path.getsize(f) == n:
                    break
                time.sleep(0.1)
            b = open(f, "rb").read()
            if len(b) != n:
                sys.exit(f"arm32-core: memsave {addr:#x} {n} gave {len(b)} bytes")
            os.unlink(f)
            return b

        regs = hmp("info registers")
        va = int(re.search(r"R09=([0-9a-f]{8})", regs).group(1), 16)
        vl = int(re.search(r"R10=([0-9a-f]{8})", regs).group(1), 16)
        try:
            out, summary = make_core(a.image, img, va, vl, vread, NATIVE_AREAS.get(a.board))
        except CoreError as e:
            sys.exit(f"arm32-core: {e}")
        open(a.out, "wb").write(out)
        print(f"arm32-core: {a.out}: {summary}")
    finally:
        q.kill()
        if not a.keep:
            for f in os.listdir(d):
                os.unlink(os.path.join(d, f))
            os.rmdir(d)


if __name__ == "__main__":
    main()
