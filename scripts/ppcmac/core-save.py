#!/usr/bin/env python3
"""Make a PowerPC Mac image that starts from a saved core: its libraries already loaded.

  core-save.py IMAGE.elf PAYLOAD.list OUT.mdz [--fasls DIR] [--disk OUT.dsk] [--log FILE]

Loading the payload's libraries takes a G4 minutes at every start, even from fasls.  So this
boots IMAGE once under QEMU with the payload less the desk (its last .lisp entry), lets it
collect and stop (build-cl-repl-common.lisp %PPCMAC-CORE-SAVE), and reads the machine's memory
through QEMU's monitor.  OUT.mdz is what the first stage (IMAGE.boot) loads: IMAGE as it was
then, the native tier's code, a payload of the desk alone, and the core's runs, which the entry
stub puts back (boot/boot-ppcmac.lisp +PPCMAC-CORE+).  It needs a G4e with 640 MB or more.

NOTHING SECRET MAY BE IN THE PAYLOAD: whatever a library made while loading is in the core, the
same on every machine and at every start.  (natrium drops its random generator's state in a
restore hook.)

QEMU: MACRUN_QEMU (qemu-system-ppc).  --disk writes an HFS disk for QEMU too, by ppcmac-disk.lisp.
"""
import lzma, os, re, shutil, socket, struct, subprocess, sys, tempfile, time

HEAP, SPACE, LOW = 0x10000000, 0x7000000, 0x28000
KINDS, CORE, MARK = 0x1FC00000, 0x18000000, b'MCOR'
AREA1, AREA1_END, AREA2 = 0x02F00000, 0x04000000, 0x0F000000
PAYLOAD, PAYLOAD_MAX = 0x04800000, 0x2000000
THREADS, MUTEXES = 0x07240000, 0x07D00000
MARGIN = 0x100000                       # what the collector keeps free below the conses
IGC = 0xE50                             # the in-place collector's words (translate-ppc.lisp +PPC-IGC-BLOCK+)

def opt(name, default=None):
    return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else default

def entries(path):
    return [l.split('\t') for l in open(path).read().splitlines() if '\t' in l]

def payload_bytes(ents):
    def blob(b): return struct.pack('>I', len(b)) + b + bytes(-len(b) % 4)
    out = b'MDPL' + struct.pack('>I', len(ents))
    for name, path in ents: out += blob(name.encode()) + blob(open(path, 'rb').read())
    assert len(out) <= PAYLOAD_MAX, 'the payload is over 32 MB'
    return out

class Machine:
    """IMAGE's boot under QEMU, its serial port in a file, its monitor on a socket."""
    def __init__(self, disk, work):
        self.ser, mon = os.path.join(work, 'ser'), os.path.join(work, 'mon')
        self.q = subprocess.Popen(
            [os.environ.get('MACRUN_QEMU', 'qemu-system-ppc'), '-M', 'mac99', '-cpu', '7447', '-m', '1024',
             '-g', '1024x768x32', '-display', 'none', '-prom-env', 'output-device=ttya', '-prom-env', 'input-device=ttya',
             '-drive', f'file={disk},format=raw,media=disk,snapshot=on', '-serial', f'file:{self.ser}',
             '-monitor', f'unix:{mon},server=on,wait=off'], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
        while not os.path.exists(mon):
            if self.q.poll() is not None: sys.exit('core-save: QEMU did not start')
            time.sleep(0.1)
        self.m = socket.socket(socket.AF_UNIX); self.m.connect(mon); self.m.settimeout(120)
        self.reply()
    def reply(self):
        b = b''
        while not b.endswith(b'(qemu) '): b += self.m.recv(65536)
        return b.decode('latin-1')
    def mon(self, cmd):
        self.m.sendall(cmd.encode() + b'\n'); return self.reply()
    def text(self):
        return open(self.ser, encoding='latin-1').read() if os.path.exists(self.ser) else ''
    def wait(self, pat, secs):
        end = time.time() + secs
        while time.time() < end:
            m = re.search(pat, self.text())
            if m: return m
            if self.q.poll() is not None: sys.exit('core-save: QEMU ended')
            time.sleep(1)
        sys.exit(f'core-save: no {pat!r} in {secs} s; the serial port ends:\n' + self.text()[-2000:])

def main():
    image, plist, out = sys.argv[1:4]
    here = os.path.dirname(os.path.abspath(__file__))
    disk_lisp = os.path.join(here, '..', 'ppcmac-disk.lisp')
    ents = entries(plist)
    last = max(i for i, e in enumerate(ents) if e[0].endswith('.lisp'))
    elf = open(image, 'rb').read()
    entry, phoff = struct.unpack('>II', elf[24:32])
    vaddr, = struct.unpack('>I', elf[phoff + 8:phoff + 12])
    memsz, = struct.unpack('>I', elf[phoff + 20:phoff + 24])
    image_end = min(((vaddr + memsz + 0xFFFFF) & ~0xFFFFF) + 0x100000, 0x02360000)   # with its BSS
    work = tempfile.mkdtemp(prefix='core-save-')
    m = None
    try:
        lst, disk = os.path.join(work, 'core.list'), os.path.join(work, 'core.dsk')
        with open(lst, 'w') as f:
            for e in ents[:last] + ents[last + 1:] + [['core-save', '/dev/null']]: f.write('\t'.join(e) + '\n')
        fasls = ['--fasls', opt('--fasls')] if opt('--fasls') else []
        subprocess.run(['sbcl', '--script', disk_lisp, image, disk, '--payload', lst] + fasls, check=True)
        m = Machine(disk, work)
        t0 = time.time()
        got = m.wait(r'CORE-SAVE native=(\d+)\r?\n|CORE-REFUSED.*\n|payload died', int(opt('--timeout', '3000')))
        if got.group(1) is None: sys.exit('core-save: ' + got.group(0))
        print(f'core-save: the payload loaded in {time.time() - t0:.0f} s')
        native = int(got.group(1))
        time.sleep(1)
        m.mon('stop')
        regs = dict((int(a), int(b, 16)) for line in re.findall(r'GPR(\d\d)((?: [0-9a-f]+){4})', m.mon('info registers'))
                    for a, b in ((int(line[0]) + i, w) for i, w in enumerate(line[1].split())))
        va, vl = regs[19], regs[20]
        ram = os.path.join(work, 'ram')
        def read(a, n):
            m.mon(f'pmemsave {a:#x} {n:#x} "{ram}"')
            b = open(ram, 'rb').read(); os.remove(ram)
            assert len(b) == n, f'{n:#x} bytes at {a:#x}: {len(b)}'
            return b
        low = bytearray(read(HEAP, LOW))
        start, to_start, size = (struct.unpack('>I', low[o:o + 4])[0] for o in (0x40, 0x48, 0x50))
        inplace = to_start == start         # one heap, slid together: all of it below VA
        gap_end, cursor, stash, stack, high = (struct.unpack('>I', low[IGC + o:IGC + o + 4])[0] for o in (0, 4, 12, 24, 56))
        end = stack if inplace else HEAP + SPACE
        assert (HEAP + LOW <= start if inplace else start <= HEAP + LOW) and start + size == end and HEAP + SPACE <= end <= HEAP + 2 * SPACE, \
            f'the heap is not the 224 MB one: {start:#x} {size:#x}'
        if inplace:
            assert va <= vl == gap_end == cursor == high and not stash and start < va < CORE, \
                f'the heap did not slide together: {va:#x} {vl:#x} {gap_end:#x} {stash:#x}'
            conses = end
        else:
            assert start < to_start and start < va < vl < end, f'the live heap is not in the lower half: {va:#x} {vl:#x}'
            conses = vl + MARGIN
        # the handlers of the payload's own stack: none is there to unwind to
        for o in (0x180, 0x360, 0x400): low[o:o + 4] = bytes(4)
        def kinds(a, b):
            ka, kb = KINDS + ((a - HEAP) >> 4) & ~3, (KINDS + ((b - HEAP + 15) >> 4) + 3) & ~3
            return ka, read(ka, kb - ka)
        a4, b4 = lambda x: x & ~3, lambda x: (x + 3) & ~3
        page = bytearray(read(THREADS, 0x1000)); page[0xFF4:0xFF8] = bytes(4)     # no deadline
        runs = [(HEAP, bytes(low)), (start, read(start, b4(va) - start)), kinds(start, va),
                (THREADS, bytes(page)), (MUTEXES, read(MUTEXES, 0x10000))]
        if not inplace: runs += [(a4(conses), read(a4(conses), end - a4(conses))), kinds(conses, end)]
        if native >= AREA2: runs.append((AREA2, read(AREA2, b4(native) - AREA2)))
        area1 = read(AREA1, (AREA1_END if native >= AREA2 else b4(native)) - AREA1) if native else b''
        code = bytearray(read(vaddr, image_end - vaddr)); code[12:16] = MARK
        if opt('--log'): open(opt('--log'), 'w').write(m.text())
    finally:
        if m: m.q.kill(); m.q.wait()
        shutil.rmtree(work, ignore_errors=True)
    head, body, at = b'', b'', CORE + 20 + 12 * len(runs)
    for to, b in runs:
        head += struct.pack('>III', to, at + len(body), len(b)); body += b
    core = MARK + struct.pack('>IIII', len(runs), va, vl, size) + head + body
    assert CORE + len(core) <= HEAP + 2 * SPACE, f'the core ({len(core)} bytes) outgrew the upper half of the heap'
    print(f'core-save: {(va - start) / 1e6:.1f} MB of objects{" and conses" if inplace else ""}, '
          f'{(end - conses) / 1e6:.1f} MB of conses apart, '
          f'{len(area1) / 1e6:.1f} MB of native code')
    segs = [(vaddr, bytes(code)), (AREA1, area1), (PAYLOAD, payload_bytes([ents[last]])), (CORE, core)]
    flt = [{'id': lzma.FILTER_LZMA1, 'preset': 9, 'lc': 3, 'lp': 0, 'pb': 2, 'dict_size': 1 << 26}]
    table, streams = b'', b''
    for va_, b in segs:
        if not b: continue
        z = lzma.compress(b, format=lzma.FORMAT_RAW, filters=flt)
        assert lzma.decompress(z, format=lzma.FORMAT_RAW, filters=flt) == b
        print(f'core-save: {va_:#x}: {len(b)} -> {len(z)} bytes')
        table += struct.pack('>IIII', va_, len(z), len(b), len(b)); streams += z
    data = b'MDZ1' + struct.pack('>II', entry, len(table) // 16) + table + streams
    # Apple's TFTP client stops at 32 MB; the first stage reads at most 48
    if len(data) >= 32 * 1024 * 1024 - 512: print('core-save: OVER 32 MB: it boots from a disk only', file=sys.stderr)
    open(out, 'wb').write(data)
    print(f'core-save: {out}: {len(data)} bytes')
    if opt('--disk'):
        subprocess.run(['sbcl', '--script', disk_lisp, out, opt('--disk'), '--loader', image + '.boot'], check=True)

if __name__ == '__main__':
    main()
