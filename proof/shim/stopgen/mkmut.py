#!/usr/bin/env python3
"""mkmut.py DIR NAME [BLOB]: in DIR (a copy of proof/), make Shim/Bytes.lean the mutant NAME's (Simulate.lean's `mutants`), and take out
of the shared Shim/Proof/Decoded.lean the `code_O` lemmas whose 16 bytes the change touches (they would fail first, and they are
not this proof's); print what was changed and taken out.  BLOB: also write DIR/blob, the blob's first 64 KB with the change, for
mkdecoded.py to decode the mutant's own instructions."""
import re
import sys

d, name = sys.argv[1:3]
blob = sys.argv[3] if len(sys.argv) > 3 else None
L = d + "/shim/lean/Shim/"
sim = open(d + "/shim/lean/Simulate.lean").read()
line = [l for l in sim.split("\n") if l.strip().startswith('("%s",' % name)][0]
rest = line.split('", [', 1)[1]
patches = [(int(a, 16), [int(x, 16) for x in re.findall(r"0x[0-9A-F]+", bs)]) for a, bs in re.findall(r"\((0x[0-9A-F]+), \[([^\]]*)\]\)", rest)]
bt = open(L + "Bytes.lean").read()
pieces = [(int(a, 16), p) for a, p in re.findall(r"\((0x[0-9A-F]+), (p\d+)\)", re.search(r"def pieces.*", bt).group(0))]
changed = []
for at, bs in patches:
    for i, b in enumerate(bs):
        o = at + i
        for a, p in pieces:
            mm = re.search(r"def %s : List UInt8 := \[(.*?)\]" % p, bt, re.S)
            vals = re.findall(r"0x[0-9A-F]{2}", mm.group(1))
            if a <= o < a + len(vals):
                vals[o - a] = "0x%02X" % b
                new = "def %s : List UInt8 := [\n  " % p + ", ".join(vals) + "\n]"
                bt = bt[:mm.start()] + new + bt[mm.end():]
                changed.append(o)
                break
        else:
            sys.exit("offset %X in no piece" % o)
open(L + "Bytes.lean", "w").write(bt)
dec = open(L + "Proof/Decoded.lean").read()
out, gone = [], []
for line in dec.split("\n"):
    mm = re.match(r"theorem code_([0-9A-F]{4}) ", line)
    if mm and any(int(mm.group(1), 16) <= o < int(mm.group(1), 16) + 16 for o in changed):
        gone.append(mm.group(1))
        continue
    out.append(line)
open(L + "Proof/Decoded.lean", "w").write("\n".join(out))
if blob:
    b = bytearray(open(blob, "rb").read()[:0x10000])
    for at, bs in patches:
        b[at:at + len(bs)] = bytes(bs)
    open(d + "/blob", "wb").write(bytes(b))
print("changed", ["%X" % o for o in changed], "removed code_", gone)
