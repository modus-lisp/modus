#!/usr/bin/env python3
"""Make a PowerPC Mac disk whose boot replays its payload's fasls.

  fasl-record.py IMAGE.elf PAYLOAD.list OUT.dsk [--dir FASLDIR] [--elf-out NET.elf]

A fasl replays only in the image that recorded it (mvm/fasl.lisp: the key
holds the build), so the image records them itself, once, under QEMU:

  1. a disk with --fasl-record, less the desk (the last .lisp entry): the boot
     compiles the payload as always and sends each file's fasl on the serial port (FASL key length / hex / FASL-END;
     build-cl-repl-common.lisp %PPCMAC-FASL-DUMP);
  2. those become FASLDIR/KEY.mfasl;
  3. OUT.dsk is built with --fasls FASLDIR: the fasls ride in the payload ahead
     of the sources, and every boot of IMAGE replays instead of compiling.

Rebuild IMAGE and the fasls must be recorded again (their keys will not match:
they are skipped, and the boot compiles, as before); a record run removes the
fasls in FASLDIR it did not record.  Needs ppcmac-disk.lisp's
environment (CRAM, FS_APPLE) and qemu-system-ppc; macrun.py does the boot.
"""
import os, re, shutil, subprocess, sys, tempfile

def main():
    image, payload, out = sys.argv[1:4]
    here = os.path.dirname(os.path.abspath(__file__))
    disk_lisp = os.path.join(here, '..', 'ppcmac-disk.lisp')
    fdir = sys.argv[sys.argv.index('--dir') + 1] if '--dir' in sys.argv else out + '.fasls'
    os.makedirs(fdir, exist_ok=True)
    # The record disk and its boot log (~85 MB) go away however the run ends:
    # kept, 80 runs filled a 34 GB root disk and the next one stopped at
    # "No space left on device".
    work = tempfile.mkdtemp(prefix='fasl-record-')
    try:
        record(image, payload, out, here, disk_lisp, fdir, work)
    finally:
        shutil.rmtree(work, ignore_errors=True)

def record(image, payload, out, here, disk_lisp, fdir, work):
    rec_disk, log, script = (os.path.join(work, n) for n in ('record.dsk', 'boot.log', 'none.script'))
    open(script, 'w').close()
    # The record boot leaves out the LAST .lisp entry -- the desk, which runs the
    # machine rather than defining a library: recording state and a running desk
    # together outgrew the heap, and the desk's own file is small to compile.
    lines = open(payload).read().splitlines()
    last = max(i for i, l in enumerate(lines) if l.split('\t')[0].endswith('.lisp'))
    rec_list = os.path.join(work, 'record.list')
    open(rec_list, 'w').write('\n'.join(lines[:last] + lines[last + 1:]) + '\n')
    subprocess.run(['sbcl', '--script', disk_lisp, image, rec_disk, '--payload', rec_list, '--fasl-record'], check=True)
    subprocess.run([sys.executable, os.path.join(here, 'macrun.py'), rec_disk, script, '--log', log], check=True)
    # the boot's log beside the fasls, less the hex: which entries failed, and why
    text = open(log, encoding='latin-1').read()
    with open(os.path.join(fdir, '..', os.path.basename(fdir.rstrip('/')) + '-record.log'), 'w') as f:
        f.write(re.sub(r'FASL (\S+) (\d+)\n.*?\nFASL-END', r'FASL \1 \2', text, flags=re.S))
    n, keep = 0, set()
    for m in re.finditer(r'FASL (\S+) (\d+)\n(.*?)\nFASL-END', text, re.S):
        key, length, hexs = m.group(1), int(m.group(2)), re.sub(r'\s', '', m.group(3))
        data = bytes.fromhex(hexs)
        if len(data) != length:
            print(f'fasl-record: {key}: {len(data)} bytes, expected {length}: skipped', file=sys.stderr)
            continue
        with open(os.path.join(fdir, key + '.mfasl'), 'wb') as f:
            f.write(data)
        keep.add(key + '.mfasl')
        n += 1
    # A fasl another build recorded can never replay here (its key holds that
    # build), but ppcmac-disk.lisp packs every one in FASLDIR: rebuild after
    # rebuild they outgrew the payload's 24 MB.  Only this image's stay.
    stale = [f for f in os.listdir(fdir) if f.endswith('.mfasl') and f not in keep] if n else []
    for f in stale: os.remove(os.path.join(fdir, f))
    print(f'fasl-record: {n} fasls in {fdir}' + (f' ({len(stale)} stale removed)' if stale else ''))
    extra = ['--elf-out', sys.argv[sys.argv.index('--elf-out') + 1]] if '--elf-out' in sys.argv else []
    if '--compress' in sys.argv: extra.append('--compress')
    subprocess.run(['sbcl', '--script', disk_lisp, image, out, '--payload', payload, '--fasls', fdir] + extra, check=True)

if __name__ == '__main__':
    main()
