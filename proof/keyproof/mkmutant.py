#!/usr/bin/env python3
"""mkmutant.py NAME BLOCK_LEAN OUT_LEAN -- Block.lean with one of the five controls' changes (Controls.lean) made to its bytes, and
`starts` the instructions of the changed code, so that mkdecoded.py can make the proof's decoding lemmas for it.  The controls show
by running the model that each change breaks a part of the claim; the proof, rebuilt on the changed bytes, must fail too."""
import re
import sys

name, src, dst = sys.argv[1:4]
text = open(src).read()
head, rest = text.split("def bytes", 1)
code = [int(x, 16) for x in re.findall(r"0x([0-9A-F]{2})", rest.split("]")[0])]
starts = [int(x, 16) for x in re.findall(r"0x([0-9A-F]+)", text.split("def starts")[1].split("]")[0])]


def le(v, n):
    return [(v >> (8 * i)) & 0xFF for i in range(n)]


def patch(off, bs):
    code[off:off + len(bs)] = bs


if name == "h-to-stack":       # GCM-TAG stores H at RSP: MOVDQU [RSP], XMM7 in place of the load of the lengths block
    patch(0x3A3, [0xF3, 0x0F, 0x7F, 0x3C, 0x24])
elif name == "erase-half":     # LISP-ERASE stores its zero over the key's low half twice, its high half never
    patch(0x7A, [0xF3, 0x41, 0x0F, 0x7F, 0x44, 0x24, 0x00])
elif name == "no-wipe":        # GCM-WIPE clears XMM9 twice, XMM8 never
    patch(0x2A9, [0x66, 0x45, 0x0F, 0xEF, 0xC9])
elif name == "short-scan":     # the scan's table without most of RAM: one row, the secrets page
    patch(0x160, (le(0x1C000, 8) + le(0x1D000, 8) + le(16, 8) + [0] * 24 + [0] * 0x90)[:0x90])
elif name == "old-count":      # the scan's loop of commit 9ff6fdd5 (PCMPEQB, PMOVMSKB into EAX), as Controls.lean's oldBytes
    def rel32(nxt, to):
        return le((to + 2 ** 32 - nxt) % 2 ** 32, 4)
    place = 0xDC
    news = []

    def group(p, s, at):
        mov = [0x66] + ([0x41] if p > 7 else []) + [0x0F, 0x6F, 0xC8 | (p % 8)]
        rest = [0x66, 0x0F, 0x74, 0xC8, 0x66, 0x0F, 0xD7, 0xC1, 0xFF, 0xC0, 0xC1, 0xE8, 0x10, 0x41, 0x01, 0xC0 | s]
        for ln in [len(mov), 4, 4, 2, 3, 3]:
            news.append(at); at += ln
        return mov + rest, at
    body = [0xF3, 0x0F, 0x6F, 0x07]; news.append(place); at = place + 4
    for p, s in [(8, 0), (9, 1), (7, 2), (6, 2), (10, 2)]:
        g, at = group(p, s, at); body += g
    body += [0x48, 0x01, 0xD7, 0x48, 0x39, 0xCF]; news += [at, at + 3]; at += 6
    jb = place + len(body)
    tail = [0x0F, 0x82] + rel32(jb + 6, place) + [0xE9] + rel32(jb + 11, 0xC4) + [0xC3]
    news += [jb, jb + 6, jb + 11]
    done = place + len(body) + len(tail) - 1
    patch(place, body + tail)
    patch(0xD6, [0x0F, 0x84] + rel32(0xDC, done))
    starts = sorted([s for s in starts if not (place <= s < 0x154)] + news)
else:
    sys.exit("no such control: " + name)

assert len(code) == 1472
rows = [", ".join("0x%02X" % b for b in code[i:i + 24]) for i in range(0, len(code), 24)]
srows = [", ".join("0x%03X" % s for s in starts[i:i + 16]) for i in range(0, len(starts), 16)]
out = head.replace("which the entry shim runs at 0x21000.", "which the entry shim runs at 0x21000.  CHANGED: the control `%s` (mkmutant.py)." % name)
out += "def bytes : List UInt8 := [\n  " + ",\n  ".join(rows) + "\n]"
tail = text.split("def bytes", 1)[1].split("]", 1)[1]
between = tail.split("def starts")[0]
out += between + "def starts : List Nat := [\n  " + ",\n  ".join(srows) + "\n]" + text.split("def starts")[1].split("]", 1)[1]
open(dst, "w").write(out)
