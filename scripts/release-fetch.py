#!/usr/bin/env python3
"""release-fetch.py SERVER NAME SIG DIR -- get modus release NAME from a Blossom server into DIR (new; - reads
and checks it all, and keeps nothing).

SIG is the release's release.sig: a file, or the SHA-256 the server has it under.  The signature must be
by modus's release key (nostr_sig.py, or SIGNER=npub...); it names the index, the index names every file
by SHA-256, and a file that is not that is refused.  So the server is not trusted, and which one it is
does not matter.  Then check the attestations: release-verify.sh DIR NAME."""
import hashlib, os, re, sys, urllib.request
sys.path.insert(0, os.path.dirname(os.path.realpath(__file__)))
import nostr_sig

def index(raw):
    """The files an index names, as (sha256, size, path); every path is plain and relative."""
    out = []
    for l in raw.decode('ascii').splitlines():
        m = re.fullmatch(r'([0-9a-f]{64}) (\d{1,10}) ((?:[A-Za-z0-9_][A-Za-z0-9._-]*/)*[A-Za-z0-9_][A-Za-z0-9._-]*)', l)
        if not m: raise ValueError('an odd line in the index: %s' % ascii(l)[:120])
        out.append((m[1], int(m[2]), m[3]))
    if len({p for _, _, p in out}) != len(out) or not out: raise ValueError('an index with nothing, or a name twice')
    return out

def main():
    if len(sys.argv) != 5: sys.exit('usage: release-fetch.py SERVER NAME SIG DIR')
    server, name, sig, dest = sys.argv[1:]
    def get(sha, cap):
        with urllib.request.urlopen('%s/%s' % (server.rstrip('/'), sha), timeout=600) as r: d = r.read(cap + 1)
        if len(d) > cap or hashlib.sha256(d).hexdigest() != sha: raise ValueError('the server gave something else for %s' % sha)
        return d
    try:
        raw = get(sig, 1 << 20) if re.fullmatch('[0-9a-f]{64}', sig) else open(sig, 'rb').read(1 << 20)
        signer = nostr_sig.key(os.environ.get('SIGNER') or nostr_sig.SIGNER)
        tags = nostr_sig.check(raw, signer, 'modus/release/' + name)
        ix = get(tags.get('x', ''), 1 << 20); files = index(ix)
        print('release %s: %d files, signed by %s' % (name, len(files), nostr_sig.npub(signer)))
        if dest != '-': os.mkdir(dest)
        for sha, size, path in files + [(None, 0, 'release.index'), (None, 0, 'release.sig')]:
            data = get(sha, size) if sha else ix if path == 'release.index' else raw
            if sha and len(data) != size: raise ValueError('%s has another size' % path)
            if dest == '-': continue
            out = os.path.join(dest, path); os.makedirs(os.path.dirname(out), exist_ok=True)
            with open(out, 'xb') as f: f.write(data)
    except Exception as e: sys.exit('FAIL: %s' % e)
    print('OK: every file is the one signed for.' + ('' if dest == '-' else '  Now: release-verify.sh %s %s' % (dest, name)))
if __name__ == '__main__': main()
