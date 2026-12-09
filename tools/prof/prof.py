#!/usr/bin/env python3
"""Read a tools/prof/prof.lisp profile (hosted x86-64 or AArch64 modus).

    prof.py SAMPLES IMAGE [--jitmap MAP] [--top N] [--tid] [--folded OUT]
                          [--callers NAME [--depth K]] [--arch x64|aarch64]

SAMPLES  records from PROF-START, LE u64s: a header [0][1][magic] naming the
         architecture, then [tid][n][rip][ret 1]..[ret n-1] (x86-64) or
         [tid][n][pc][lr][ret 1]..[ret n-2] (AArch64).  A file without the
         header is x86-64 unless --arch says otherwise.
IMAGE    the modus executable (named through `nm`), or a MODUS_SYMMAP file.
--jitmap the JIT's functions, MODUS_SYMMAP rows; default SAMPLES.jitmap,
         which PROF-STOP writes.  JIT'd names print with " [jit]".

Prints functions by SELF samples (the interrupted PC) and INCLUSIVE samples
(anywhere on the stack, counted once per sample).  --callers NAME prints the
commonest K-deep caller chains of the samples with NAME on top.  --folded
writes flamegraph.pl's folded stacks.
"""
import argparse, bisect, collections, os, struct, subprocess, sys


def read_symmap(path, suffix=''):
    """(addr, size, name) rows of a MODUS_SYMMAP-format file."""
    out = []
    for line in open(path, errors='replace'):
        if line.startswith('#'):
            continue
        f = line.rstrip('\n').split('\t')
        if len(f) >= 4:
            out.append((int(f[0], 16), int(f[1]), f[3] + suffix))
    return out


def read_nm(exe):
    out = None
    for nm in ('nm', 'aarch64-linux-gnu-nm', 'llvm-nm'):   # a host nm may not know the image's machine
        try:
            out = subprocess.run([nm, '-n', '-S', exe], capture_output=True, text=True,
                                 check=True).stdout
            break
        except (OSError, subprocess.CalledProcessError):
            pass
    if out is None:
        sys.exit('prof: no nm here reads %s; give a MODUS_SYMMAP file instead' % exe)
    img = []
    for line in out.splitlines():
        f = line.split()
        if len(f) >= 3 and f[-2] in 'tTwW':
            img.append((int(f[0], 16), int(f[1], 16) if len(f) == 4 else 0, f[-1]))
    for i, (a, size, n) in enumerate(img):      # no size: runs to the next symbol
        if size == 0 and i + 1 < len(img):
            img[i] = (a, img[i + 1][0] - a, n)
    return img


def is_elf(path):
    with open(path, 'rb') as f:
        return f.read(4) == b'\x7fELF'


def namer(syms):
    syms = sorted(syms)
    addrs = [s[0] for s in syms]
    cache = {}

    def name(a):
        n = cache.get(a)
        if n is None:
            i = bisect.bisect_right(addrs, a) - 1
            n = '?%x' % a
            if i >= 0 and a < syms[i][0] + max(syms[i][1], 1):
                n = syms[i][2]
            cache[a] = n
        return n
    return name


MAGIC = 0x4D4F4450524F46
ARCHES = {1: 'x64', 2: 'aarch64'}


def header_arch(path):
    """The architecture the samples file's header names, or None."""
    with open(path, 'rb') as f:
        h = f.read(24)
    if len(h) == 24:
        tid, n, w = struct.unpack('<QQQ', h)
        if tid == 0 and n == 1 and w >> 8 == MAGIC:
            return ARCHES.get(w & 0xFF)
    return None


def records(path):
    """(tid, (pc, word, ...)) for each sample record of SAMPLES."""
    data = open(path, 'rb').read()
    off = 0
    while off + 16 <= len(data):
        tid, n = struct.unpack_from('<QQ', data, off)
        if n < 1 or n > 128 or off + 16 + 8 * n > len(data):
            sys.stderr.write('prof: stopped at a bad record, byte %d of %d\n' % (off, len(data)))
            break
        if tid != 0:
            yield tid, struct.unpack_from('<%dQ' % n, data, off + 16)
        off += 16 + 8 * n


def stack_names(words, arch, name):
    """The sample's functions, innermost first.  On AArch64 the second word is
    the interrupted LR: the caller of a function stopped before its prologue
    stored the frame record, which the chain then skips.  It is that only when
    it names a function other than the PC's (else it is a return into this
    function from an earlier call) and other than the chain's first (else the
    record is already there)."""
    if arch != 'aarch64':
        return [name(x) for x in words]
    pc = name(words[0])
    chain = [name(x) for x in words[2:]]
    if len(words) > 1:
        lr = name(words[1])
        if not lr.startswith('?') and lr != pc and (not chain or lr != chain[0]):
            chain.insert(0, lr)
    return [pc] + chain


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('samples')
    ap.add_argument('image')
    ap.add_argument('--jitmap')
    ap.add_argument('--top', type=int, default=30)
    ap.add_argument('--tid', action='store_true', help='samples per thread')
    ap.add_argument('--folded', metavar='OUT')
    ap.add_argument('--callers', metavar='NAME')
    ap.add_argument('--depth', type=int, default=4)
    ap.add_argument('--arch', choices=('x64', 'aarch64'),
                    help='the record layout, for a file without a header')
    a = ap.parse_args()
    arch = header_arch(a.samples) or a.arch or 'x64'

    syms = read_nm(a.image) if is_elf(a.image) else read_symmap(a.image)
    jitmap = a.jitmap or a.samples + '.jitmap'
    if os.path.exists(jitmap):
        syms += read_symmap(jitmap, ' [jit]')
    else:
        sys.stderr.write('prof: no %s; JIT code will show as ?ADDRESS\n' % jitmap)
    name = namer(syms)

    selfc, incl, folded, tids, chains = (collections.Counter() for _ in range(5))
    total = ontop = 0
    for tid, stack in records(a.samples):
        total += 1
        tids[tid] += 1
        names = stack_names(stack, arch, name)
        selfc[names[0]] += 1
        for n in set(names):
            incl[n] += 1
        if a.folded:
            folded[';'.join(reversed(names))] += 1
        if a.callers and names[0] == a.callers:
            ontop += 1
            chains[' <- '.join(names[1:1 + a.depth])] += 1
    if not total:
        sys.exit('prof: no samples in %s' % a.samples)

    print('%d samples (%s)' % (total, arch))
    if a.tid:
        for t, c in tids.most_common():
            print('  tid %d: %d' % (t, c))
    if a.callers:
        print('\n-- callers of %s (%d samples on top) --' % (a.callers, ontop))
        for k, c in chains.most_common(a.top):
            print('%7d %5.1f%%  %s' % (c, 100.0 * c / max(ontop, 1), k))
        return
    print('\n-- self --')
    for n, c in selfc.most_common(a.top):
        print('%7d %5.1f%%  %s' % (c, 100.0 * c / total, n))
    print('\n-- inclusive --')
    for n, c in incl.most_common(a.top):
        print('%7d %5.1f%%  %s' % (c, 100.0 * c / total, n))
    if a.folded:
        with open(a.folded, 'w') as o:
            for s, c in folded.items():
                o.write('%s %d\n' % (s, c))


if __name__ == '__main__':
    main()
