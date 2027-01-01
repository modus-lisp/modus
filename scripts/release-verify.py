#!/usr/bin/env python3
"""release-verify.py DIR NAME -- check a modus release's attestations.

DIR is the release as downloaded (the programs, and attest/); NAME is which release you mean, e.g.
20261224.  Run it from a modus checkout (scripts/release-verify.sh), not from the release.

WHAT IS TRUSTED: scripts/release-pins.txt names the builder's launch MEASUREMENT, the release archive's
hash H, the chip, AMD's root key, the oldest firmware, and what is revoked.  It must be signed, by the key
in scripts/nostr_sig.py: release-pins.sig.  That key came with this checkout too, so compare it once with a
copy from elsewhere, or give your own: SIGNER=npub1... release-verify.sh DIR NAME.  The scripts are the
checkout's in any case.  An older signed list is still signed: the date is printed.  To need no one's
word, remake H from git (make-release-archive.py) and the measurement from source (ddc-builder.sh).

A release that has release.sig is signed as a whole: then every file in DIR must be the one signed for.

DIR IS HOSTILE.  Nothing in it is an anchor.  No name found in it is given to another program or
printed raw; which files are read comes from the pins, not from a listing; each is a regular file (no
symlinks), read once, and what is checked is what was read.

A release with no line in the pins yet: H=HEX MEASUREMENT=HEX release-verify.sh DIR -  (also CHIP_ID=,
MIN_TCB=, TARGETS="linux-x64 ...").  Take them from your own builds, not from DIR.

WHICH TARGETS: the ones the release's own line in the pins names; a line that names none has the ones on
the `targets' line.  The set comes from the pins, so a release with one taken out does not pass.

CAVEATS: what a PASS does not mean, from the pins' `caveat' lines.  They are printed with the PASS, and the
last line says so.  A caveat whose first word is a measurement is about that builder only.

For every target: the program's hash and size are the ones in its manifest; the manifest is exactly the
builder's format, says `result ok' and names the target and H; the report's REPORT_DATA is the
manifest's SHA-512, its HOST_DATA is H, its MEASUREMENT the builder's; policy, platform, VMPL, chip and
TCB are as pinned; and it is signed by that chip's VCEK, which chains to AMD's pinned root and is not
revoked (test/snp/verify-report.py).  The three programs inside a release zip (target `zip') are the
ones checked beside it.  With sev-snp-measure installed, stage0.rom is measured too.
Needs python3 with `cryptography', and the network for AMD's certificates and revocation list."""
import datetime, hashlib, io, os, re, shutil, stat, subprocess, sys, tempfile, urllib.request, zipfile
HERE = os.path.dirname(os.path.realpath(__file__))
sys.path.insert(0, HERE)
import importlib, nostr_sig
index = importlib.import_module('release-fetch').index
PINS = os.path.join(HERE, 'release-pins.txt')
REPORT = os.path.join(HERE, '..', 'test', 'snp', 'verify-report.py')
try: import cryptography
except ImportError: sys.exit("this needs python3's `cryptography' package")
KDS = 'https://kdsintf.amd.com/vcek/v1/Milan/'
CAP = 1 << 30
fails = 0

class Bad(Exception): pass

def fail(what):
    global fails; fails += 1; print('FAIL', what)

def day(t): return datetime.datetime.fromtimestamp(t, datetime.timezone.utc).strftime('%Y-%m-%d %H:%M UTC')

def pins(signer):
    p = {'release': {}, 'caveat': []}
    text = open(PINS, 'rb').read()
    try:
        tags = nostr_sig.check(open(PINS[:-4] + '.sig', 'rb').read(1 << 20), signer, 'modus/release-pins')
        if tags.get('x') != hashlib.sha256(text).hexdigest(): raise ValueError('it is for another version of the list')
    except (OSError, ValueError) as e: print('FAIL the trusted list, %s, is not signed: %s' % (PINS, e)); sys.exit(1)
    print('ok   the trusted list is signed by %s, %s' % (nostr_sig.npub(signer), day(tags['created_at'])))
    for l in text.decode('ascii').splitlines():
        f = l.split()
        if not f or f[0].startswith('#'): continue
        if f[0] == 'release': p['release'][f[1]] = f[2:]
        elif f[0] == 'caveat':
            about = f.pop(1) if len(f) > 1 and re.fullmatch('[0-9a-f]{96}', f[1]) else None
            if len(f) < 2: sys.exit('%s has a caveat that says nothing' % PINS)
            p['caveat'].append((about, ' '.join(f[1:])))
        elif f[0] not in ('builder', 'revoked'): p[f[0]] = f[1:]
    for k in ('chip', 'min-tcb', 'ark', 'targets', 'policy', 'platform-bits'):
        if k not in p: sys.exit('%s has no %s line' % (PINS, k))
    return p

def read(root, *parts):
    """The bytes of a regular file under ROOT; no component below ROOT may be a symlink."""
    fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY)
    try:
        for i, part in enumerate(parts):
            last = i == len(parts) - 1
            try: new = os.open(part, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | (0 if last else os.O_DIRECTORY), dir_fd=fd)
            except OSError as e: raise Bad('%s: %s' % ('/'.join(parts), e.strerror))
            os.close(fd); fd = new
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode): raise Bad('%s is not a regular file' % '/'.join(parts))
        if st.st_size > CAP: raise Bad('%s is too large' % '/'.join(parts))
        with os.fdopen(os.dup(fd), 'rb') as f: return f.read(CAP + 1)
    finally: os.close(fd)

LINE = r'modus-attested-build 2\nbuilder [^\n]+\ninputs (\d+) sha256:([0-9a-f]{64})\nhost-data ([0-9a-f]{64})\n' \
       r'target ([^\n]+)\nscript [^\n]+\n(?:env [^\n]+\n)*output /out/([A-Za-z0-9][A-Za-z0-9._-]*) (\d+) sha256:([0-9a-f]{64})\n' \
       r'result ok\nend\n'

def files(root, rel=()):
    """Every name under ROOT that is not a directory, as a tuple of parts; a symlink counts as one."""
    for e in os.scandir(os.path.join(root, *rel)):
        if e.is_dir(follow_symlinks=False): yield from files(root, rel + (e.name,))
        else: yield rel + (e.name,)

def whole(root, name, signer):
    """Check release.sig: every file, and no other, is what the release key signed."""
    tags = nostr_sig.check(read(root, 'release.sig'), signer, 'modus/release/' + name)
    raw = read(root, 'release.index')
    if hashlib.sha256(raw).hexdigest() != tags.get('x'): raise Bad('release.index is not the one signed')
    want = {tuple(p.split('/')): (sha, size) for sha, size, p in index(raw)}
    have = set(files(root)) - {('release.index',), ('release.sig',)}
    for q in sorted(have - set(want))[:5]: raise Bad('%s is not in the signed index' % ascii('/'.join(q)))
    for q, (sha, size) in sorted(want.items()):
        d = read(root, *q)
        if len(d) != size or hashlib.sha256(d).hexdigest() != sha: raise Bad('%s is not the file signed for' % '/'.join(q))
    return len(want), tags['created_at']

def program(root, t, h, archive_size, meas, p, env, tmp):
    """Check target T; returns its program's name."""
    raw = read(root, 'attest', t, 'manifest.txt')
    m = re.fullmatch(LINE, raw.decode('ascii', 'replace'))
    if not m: raise Bad('the manifest is not a successful build in the expected format')
    size, ih, hd, target, name, osize, want = m.groups()
    if (ih, hd, int(size)) != (h, h, archive_size): raise Bad("the manifest's inputs are not release.tar")
    if target != t: raise Bad('the manifest names another target')
    data = read(root, name)
    if len(data) != int(osize) or hashlib.sha256(data).hexdigest() != want: raise Bad('%s is not the file in the manifest' % name)
    rep = os.path.join(tmp, 'report.bin'); open(rep, 'wb').write(read(root, 'attest', t, 'report.bin'))
    r = subprocess.run([sys.executable, REPORT, rep, '--vcek', os.path.join(tmp, 'vcek.pem'),
                        '--chain', os.path.join(tmp, 'amd.pem'), '--crl', os.path.join(tmp, 'crl.der'),
                        '--ark-sha256', p['ark'][0], '--measurement', meas, '--host-data', h,
                        '--report-data', hashlib.sha512(raw).hexdigest(), '--policy', p['policy'][0],
                        '--platform-bits', p['platform-bits'][0], '--min-tcb', env('MIN_TCB', p['min-tcb'][0]),
                        '--chip-id', env('CHIP_ID', p['chip'][0])], capture_output=True, text=True, errors='replace')
    if r.returncode != 0 or not r.stdout.endswith('VERDICT PASS\n'):
        raise Bad('the report\n' + ''.join('    %s\n' % ascii(l)[1:-1] for l in (r.stdout + r.stderr).splitlines()))
    return name

ZIPPED = ('modus-linux-x64', 'modus-macos-arm64', 'modus-windows-x64.exe')

def zipped(raw, root):
    """The programs in the release zip RAW are the files beside it, which their own reports name."""
    try:
        z = zipfile.ZipFile(io.BytesIO(raw)); names = z.namelist()
        if len(set(names)) != len(names): raise Bad('a name twice in the zip')
        for n in ZIPPED:
            at = [i for i in names if i.count('/') == 1 and i.endswith('/' + n)]
            if len(at) != 1: raise Bad('the zip has no %s, or two' % n)
            want = read(root, n)
            if z.getinfo(at[0]).file_size != len(want) or z.read(at[0]) != want: raise Bad('%s in the zip is not the one beside it' % n)
    except (zipfile.BadZipFile, NotImplementedError, RuntimeError, EOFError) as e: raise Bad('the zip: %s' % ascii(str(e)))

def main():
    if len(sys.argv) == 4 and sys.argv[1] == '--zip':      # release-round.sh: this check alone, ZIP DIR
        try: zipped(open(sys.argv[2], 'rb').read(), sys.argv[3])
        except Bad as e: sys.exit('FAIL %s' % e)
        print('ok   the programs in the zip are the ones beside it'); return
    if len(sys.argv) != 3 or sys.argv[1] in ('-h', '--help'):
        sys.exit('usage: release-verify.sh DIR NAME   (NAME a release in scripts/release-pins.txt)')
    root, name = os.path.realpath(sys.argv[1]), sys.argv[2]
    if not os.path.isdir(root): sys.exit('no directory %s' % ascii(sys.argv[1]))
    env = lambda k, d=None: os.environ.get(k) or d
    try: signer = nostr_sig.key(env('SIGNER', nostr_sig.SIGNER))
    except ValueError as e: sys.exit(str(e))
    p = pins(signer)
    if name == '-': h, meas, targets = env('H'), env('MEASUREMENT'), env('TARGETS', '').split()
    elif name in p['release']: h, meas, *targets = p['release'][name]
    else: print('no release %s in %s (is the checkout current? was it withdrawn?)' % (ascii(name), PINS)); sys.exit(1)
    if not re.fullmatch('[0-9a-f]{64}', h or '') or not re.fullmatch('[0-9a-f]{96}', meas or ''):
        sys.exit('with NAME -, set H (64 hex digits) and MEASUREMENT (96)')
    targets = targets or p['targets']
    try: archive = read(root, 'attest', 'release.tar')
    except Bad as e: fail(e); print('FAIL'); sys.exit(1)
    if hashlib.sha256(archive).hexdigest() != h:
        fail('release.tar is not H %s: this is not the release you named, so nothing else was read' % h); sys.exit(1)
    print('ok   release.tar is H', h); n = len(archive); del archive
    with tempfile.TemporaryDirectory() as tmp:
        for u, f in (('cert_chain', 'amd.pem'), ('crl', 'crl.der')):
            for k in range(5):
                try: d = urllib.request.urlopen(KDS + u, timeout=60).read(1 << 20); break
                except Exception as e: err = e
            else: print('cannot fetch %s%s: %s' % (KDS, u, err)); sys.exit(2)
            open(os.path.join(tmp, f), 'wb').write(d)
        try:
            open(os.path.join(tmp, 'vcek.pem'), 'wb').write(read(root, 'attest', 'vcek.pem'))
            if shutil.which('sev-snp-measure'):
                rom = os.path.join(tmp, 'stage0.rom'); open(rom, 'wb').write(read(root, 'attest', 'stage0.rom'))
                got = subprocess.run(['sev-snp-measure', '--mode', 'snp', '--vcpus', '1', '--vcpu-type', 'EPYC-Milan',
                                      '--ovmf', rom], capture_output=True, text=True).stdout.strip()
                if got == meas: print('ok   stage0.rom measures to', meas)
                else: fail('stage0.rom does not measure to ' + meas)
            else: print('note: no sev-snp-measure here, so stage0.rom is not checked (the reports are)')
        except Bad as e: fail(e)
        seen = set()
        for t in targets:
            try:
                f = program(root, t, h, n, meas, p, env, tmp)
                if f in seen: raise Bad('%s is named by two targets' % f)
                if t == 'zip': zipped(read(root, f), root)
                seen.add(f); print('ok  ', f)
            except Bad as e: fail('%s: %s' % (t, e))
    # nothing beside the programs but these; and in attest/ no manifest of a target we do not know
    for e in sorted(os.listdir(root)):
        if e not in seen and e not in ('attest', 'RELEASE.md', 'SHA256SUMS', 'release.index', 'release.sig'):
            fail('%s: no attested manifest names it' % ascii(e))
    for e in sorted(os.listdir(os.path.join(root, 'attest'))):
        if e not in targets and os.path.lexists(os.path.join(root, 'attest', e, 'manifest.txt')):
            fail('attest/%s: a target the pins do not name' % ascii(e))
    signed = os.path.lexists(os.path.join(root, 'release.sig'))
    if signed:
        try: k, t = whole(root, name, signer); print('ok   all %d files are the ones signed for, %s' % (k, day(t)))
        except (Bad, ValueError) as e: fail('release.sig: %s' % e)
    if fails or not seen: print('FAIL'); sys.exit(1)
    if not signed:
      print('Not checked, and this release is not signed as a whole: RELEASE.md, SHA256SUMS,')
      print("and in attest/ everything but release.tar, stage0.rom, vcek.pem and each target's manifest.txt and report.bin.")
    told = [c for about, c in p['caveat'] if about in (None, meas)]
    for c in told: print('CAVEAT:', ascii(c)[1:-1] if not c.isprintable() else c)
    print('PASS: %d programs, release %s%s' % (len(seen), name, ' (with the caveat%s above)' % ('s' if len(told) > 1 else '') if told else ''))
main()
