#!/usr/bin/env python3
"""archive.py OUT HOSTFILE[=/PATH] ... -- files for LINUX-ARCHIVE: a header, then each file on pages of
its own, zeroes after it; a link, not what it shows, where /PATH ends in @.  Header: "LXRA", count, then per file offset, size, mode, name length, name."""
import os, struct, sys
def build(out, files):
    head = 8 + sum(16 + (len((p[:-1] if p.endswith("@") else p).encode()) + 3 & ~3) for _, p in files); at = head + 4095 & ~4095; h = b"LXRA" + struct.pack("<I", len(files)); body = []
    for data, path in files:
        mode = 0o100755
        if isinstance(data, str) and os.path.islink(data) and path.endswith("@"): path, mode, data = path[:-1], 0o120777, os.readlink(data).encode()
        elif isinstance(data, str): mode = os.stat(data).st_mode; data = open(data, "rb").read()
        n = path.encode(); h += struct.pack("<4I", at, len(data), mode, len(n)) + n + b"\0" * (-len(n) & 3)
        body.append(data + b"\0" * (-len(data) & 4095)); at += len(body[-1])
    with open(out, "wb") as f: f.write(h + b"\0" * (-len(h) & 4095)); [f.write(b) for b in body]
def pack(there, out):
    """The archive THERE as LINUX-UNPACKED reads it, 64 KB by 64 KB, each in another of the ways there are: DEFLATE's three kinds of block, or as it is."""
    import zlib
    size = os.path.getsize(there); at = 16 + 4 * ((size + 65535) // 65536 + 1); ends = [at]; body = []
    with open(there, "rb") as f:
        for i in range((size + 65535) // 65536):
            b = f.read(65536); c = zlib.compressobj((9, 1, 0, 9, 6)[i % 5], zlib.DEFLATED, -15, 9, (0, 0, 0, zlib.Z_FIXED, zlib.Z_HUFFMAN_ONLY)[i % 5]); z = c.compress(b) + c.flush()
            body.append(z if len(z) < len(b) or i % 5 == 2 and len(z) < 65536 else b); at += len(body[-1]); ends.append(at)
    with open(out, "wb") as f: f.write(b"LXRZ" + struct.pack("<IQ", 0, size) + struct.pack("<%dI" % len(ends), *ends) + b"".join(body))
if __name__ == "__main__":
    build(sys.argv[1], [(a.split("=")[0], a.split("=")[-1]) for a in sys.argv[2:]])
