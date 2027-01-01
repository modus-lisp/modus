"""nostr_sig.py -- check a signed Nostr event (NIP-01, BIP340) with nothing but Python: the signer of
modus's releases (release-verify.py, release-fetch.py).  Checking only, so nothing here is secret."""
import hashlib, json, re

# The key that signs modus's trusted list and releases.  Compare it with a copy you got some other way:
# this file came with the repository it vouches for.
SIGNER = '32ee85ff62209a3af80fe622c74b2ac8672f16c64cf1f4cb634c1bbc9152c036'

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def add(a, b):
    if a is None: return b
    if b is None: return a
    if a[0] == b[0] and (a[1] + b[1]) % P == 0: return None
    m = (3 * a[0] * a[0] * pow(2 * a[1], -1, P) if a == b else (b[1] - a[1]) * pow(b[0] - a[0], -1, P)) % P
    x = (m * m - a[0] - b[0]) % P
    return x, (m * (a[0] - x) - a[1]) % P

def mul(k, a):
    r = None
    while k:
        if k & 1: r = add(r, a)
        a = add(a, a); k >>= 1
    return r

def schnorr_ok(pub, msg, sig):
    """BIP340 verification of the 64-byte SIG by the x-only key PUB over MSG."""
    if len(pub) != 32 or len(sig) != 64: return False
    x = int.from_bytes(pub, 'big'); r = int.from_bytes(sig[:32], 'big'); s = int.from_bytes(sig[32:], 'big')
    if x >= P or r >= P or s >= N: return False
    c = (pow(x, 3, P) + 7) % P; y = pow(c, (P + 1) // 4, P)
    if y * y % P != c: return False
    if y & 1: y = P - y
    t = hashlib.sha256(b'BIP0340/challenge').digest()
    e = int.from_bytes(hashlib.sha256(t + t + sig[:32] + pub + msg).digest(), 'big') % N
    R = add(mul(s, G), mul(N - e, (x, y)))
    return R is not None and R[1] % 2 == 0 and R[0] == r

CHARS = 'qpzry9x8gf2tvdw0s3jn54khce6mua7l'
def polymod(v):
    c = 1
    for d in v:
        t = c >> 25; c = (c & 0x1ffffff) << 5 ^ d
        for i, g in enumerate((0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3)):
            if t >> i & 1: c ^= g
    return c
HRP = [ord(c) >> 5 for c in 'npub'] + [0] + [ord(c) & 31 for c in 'npub']
def bits(data, a, b, pad):
    acc = n = 0; out = []
    for d in data:
        acc = acc << a | d; n += a
        while n >= b: n -= b; out.append(acc >> n & (1 << b) - 1)
        acc &= (1 << n) - 1
    if pad and n: out.append(acc << b - n & (1 << b) - 1)
    elif not pad and acc: raise ValueError('bad npub')
    return out
def npub(hexkey):
    d = bits(bytes.fromhex(hexkey), 8, 5, True); c = polymod(HRP + d + [0] * 6) ^ 1
    return 'npub1' + ''.join(CHARS[i] for i in d + [c >> 5 * (5 - i) & 31 for i in range(6)])
def key(s):
    """A public key given as 64 hex digits or an npub, as hex."""
    if re.fullmatch('[0-9a-f]{64}', s): return s
    if re.fullmatch('npub1[%s]{58}' % CHARS, s):
        d = [CHARS.index(c) for c in s[5:]]
        if polymod(HRP + d) == 1: return bytes(bits(d[:-6], 5, 8, False)).hex()
    raise ValueError('not a public key: %s' % ascii(s))

def check(raw, signer, d):
    """The tags of the event in RAW (bytes), a dict of first values, if SIGNER signed it as D; or ValueError."""
    try: e = json.loads(raw.decode())
    except ValueError: raise ValueError('not an event')
    if not isinstance(e, dict) or set(e) != {'id', 'pubkey', 'created_at', 'kind', 'tags', 'content', 'sig'}: raise ValueError('not an event')
    if e['pubkey'] != signer: raise ValueError('signed by another key: %s' % ascii(e['pubkey'])[:80])
    if type(e['created_at']) is not int or e['kind'] != 30078 or not isinstance(e['content'], str): raise ValueError('not this kind of event')
    if not all(isinstance(t, list) and len(t) == 2 and all(isinstance(x, str) for x in t) for t in e['tags']): raise ValueError('odd tags')
    body = json.dumps([0, e['pubkey'], e['created_at'], 30078, e['tags'], e['content']], separators=(',', ':'), ensure_ascii=False)
    h = hashlib.sha256(body.encode()).digest()
    if h.hex() != e['id']: raise ValueError('its id is not its contents')
    if not re.fullmatch('[0-9a-f]{128}', str(e['sig'])) or not schnorr_ok(bytes.fromhex(signer), h, bytes.fromhex(e['sig'])): raise ValueError('BAD SIGNATURE')
    names = [t[0] for t in e['tags']]
    if len(set(names) - {'server'}) != len([n for n in names if n != 'server']): raise ValueError('a tag twice')
    tags = {t[0]: t[1] for t in reversed(e['tags'])}
    if tags.get('d') != d: raise ValueError('it is about %s, not %s' % (ascii(tags.get('d')), d))
    tags['created_at'] = e['created_at']
    return tags
