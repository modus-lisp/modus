#!/usr/bin/env python3
"""Read an x64-prof.lisp profile.

    x64prof.py SAMPLES IMAGE [--jitmap MAP] [--top N] [--tid] [--folded OUT]
                             [--callers NAME [--depth K]]

SAMPLES  records from PROF-START: [tid][n][rip][ret 1]..[ret n-1], LE u64s.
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
    out = subprocess.run(['nm', '-n', '-S', exe], capture_output=True, text=True,
                         check=True).stdout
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


def records(path):
    """(tid, (rip, ret1, ...)) for each record of SAMPLES."""
    data = open(path, 'rb').read()
    off = 0
    while off + 16 <= len(data):
        tid, n = struct.unpack_from('<QQ', data, off)
        if n < 1 or n > 128 or off + 16 + 8 * n > len(data):
            sys.stderr.write('x64prof: stopped at a bad record, byte %d of %d\n' % (off, len(data)))
            break
        yield tid, struct.unpack_from('<%dQ' % n, data, off + 16)
        off += 16 + 8 * n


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
    a = ap.parse_args()

    syms = read_nm(a.image) if is_elf(a.image) else read_symmap(a.image)
    jitmap = a.jitmap or a.samples + '.jitmap'
    if os.path.exists(jitmap):
        syms += read_symmap(jitmap, ' [jit]')
    else:
        sys.stderr.write('x64prof: no %s; JIT code will show as ?ADDRESS\n' % jitmap)
    name = namer(syms)

    selfc, incl, folded, tids, chains = (collections.Counter() for _ in range(5))
    total = ontop = 0
    for tid, stack in records(a.samples):
        total += 1
        tids[tid] += 1
        names = [name(x) for x in stack]
        selfc[names[0]] += 1
        for n in set(names):
            incl[n] += 1
        if a.folded:
            folded[';'.join(reversed(names))] += 1
        if a.callers and names[0] == a.callers:
            ontop += 1
            chains[' <- '.join(names[1:1 + a.depth])] += 1
    if not total:
        sys.exit('x64prof: no samples in %s' % a.samples)

    print('%d samples' % total)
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
