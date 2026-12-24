#!/usr/bin/env python3
"""ab-results.py -- take the attested builder's results out of the guest's memory.

  ab-results.py QMP-SOCKET BUILDER.efi.layout OUTDIR

The guest leaves them in a region it shares with the host and halts (lib/bare-build-host.lisp, "THE
RESULTS REGION"); the layout file says where.  QEMU (started with -qmp unix:SOCKET,server=on,wait=off)
writes guest memory to a file for us (pmemsave).  Every file's SHA-256 is checked against the
region's header and it is written to OUTDIR under its last name component; one line per file.
Exit 1, with a reason, on anything out of place, 3 when the done marker is not there (yet).

The header is no authority: whoever runs QEMU can write that memory.  What the files are worth is
the report over the manifest and the manifest's hashes (test/snp/verify-report.py).
"""
import hashlib
import json
import os
import re
import socket
import struct
import sys

MAGIC, DONE = b"MODUSOUT", b"AB-DONE!"


class Qmp:
    def __init__(self, path):
        self.s = socket.socket(socket.AF_UNIX)
        self.s.connect(path)
        self.f = self.s.makefile("rb")
        self.reply()
        self.do("qmp_capabilities")

    def reply(self):
        while True:
            line = self.f.readline()
            if not line:
                sys.exit("ab-results: QEMU closed the QMP socket")
            m = json.loads(line)
            if "error" in m:
                sys.exit("ab-results: QMP: %s" % m["error"].get("desc"))
            if "event" not in m:
                return m.get("return")

    def do(self, cmd, **args):
        self.s.sendall(json.dumps({"execute": cmd, "arguments": args}).encode() + b"\n")
        return self.reply()

    def memory(self, addr, size, tmp):
        self.do("pmemsave", val=addr, size=size, filename=tmp)
        with open(tmp, "rb") as f:
            b = f.read()
        os.unlink(tmp)
        if len(b) != size:
            sys.exit("ab-results: pmemsave gave %d bytes of %d" % (len(b), size))
        return b


def region(layout):
    t = open(layout).read()
    return [int(re.search(k + r"\s+#x([0-9A-Fa-f]+)", t).group(1), 16)
            for k in (":RESULTS-BASE", ":RESULTS-SIZE")]


def fetch(qmp, layout, out):
    """-> [(name, size, sha256 hex)], the files written to OUT."""
    base, size = region(layout)
    os.makedirs(out, exist_ok=True)
    tmp = os.path.join(os.path.abspath(out), ".pmem")
    h = qmp.memory(base, 4096, tmp)
    magic, version, count, done = struct.unpack_from("<8sII8s", h)
    if done != DONE:
        print("ab-results: no done marker", file=sys.stderr)
        sys.exit(3)
    if magic != MAGIC or version != 1 or not 1 <= count <= 31:
        sys.exit("ab-results: not a results header: %r version %d count %d" % (magic, version, count))
    got = []
    for i in range(count):
        name, off, n, sha = struct.unpack_from("<64sQQ32s", h, 128 + 128 * i)
        name = name.rstrip(b"\0").decode("ascii", "replace")
        if not re.fullmatch(r"/(attest|out)/[A-Za-z0-9_][A-Za-z0-9._-]*", name):
            sys.exit("ab-results: file %d is named %r" % (i, name))
        if off < 4096 or off % 4096 or n > size or off + n > size:
            sys.exit("ab-results: %s at %d+%d is outside the region" % (name, off, n))
        if os.path.basename(name) in [os.path.basename(g[0]) for g in got]:
            sys.exit("ab-results: two files named %s" % os.path.basename(name))
        b = qmp.memory(base + off, n, tmp) if n else b""
        if hashlib.sha256(b).digest() != sha:
            sys.exit("ab-results: %s is not what its header hash says" % name)
        with open(os.path.join(out, os.path.basename(name)), "wb") as f:
            f.write(b)
        got.append((name, n, sha.hex()))
    return got


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    for name, n, sha in fetch(Qmp(sys.argv[1]), sys.argv[2], sys.argv[3]):
        print(name, n, sha)
