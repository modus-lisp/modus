#!/usr/bin/env python3
"""decodecheck.py DECODECHECK BLOCK_LEAN -- the model's decoder against GNU objdump's, at every instruction of the block.

DECODECHECK prints, for each instruction the shim's listing has, the model's decoding.  This writes the block's bytes (from
Keyproof/Block.lean) out, has objdump disassemble them at 0x21000, and requires at every one: the same length, and the same
instruction with the same operands (both written the same way); and that the listing's instructions tile the code between the
data: each ends where the next begins, or at padding.
"""
import re
import subprocess
import sys
import tempfile

text = open(sys.argv[2]).read()
code = bytes(int(x, 16) for x in re.findall(r"0x([0-9A-F]{2})", text.split("def bytes")[1].split("]")[0]))
lines = subprocess.run([sys.argv[1]], capture_output=True, text=True, check=True).stdout.splitlines()

starts_all = [int(l.split(" ", 1)[0]) for l in lines]
obj = {}
with tempfile.NamedTemporaryFile(suffix=".bin") as f:
    f.write(code)
    f.flush()
    for at in starts_all:  # one at a time: a sweep from the start would run through the padding and lose step
        dump = subprocess.run(["objdump", "-D", "-b", "binary", "-mi386:x86-64", "-M", "intel", "--insn-width=16", "--adjust-vma=0x21000",
                               "--start-address=%d" % (0x21000 + at), "--stop-address=%d" % (0x21000 + at + 15), f.name],
                              capture_output=True, text=True, check=True).stdout
        for l in dump.splitlines():
            m = re.match(r"^\s+([0-9a-f]+):\t((?:[0-9a-f]{2} )+)\s*\t?(.*)$", l)
            if m and int(m.group(1), 16) - 0x21000 == at:
                obj[at] = (len(m.group(2).split()), m.group(3).strip())

R64 = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()
R32 = "eax ecx edx ebx esp ebp esi edi r8d r9d r10d r11d r12d r13d r14d r15d".split()
R8 = "al cl dl bl".split()
CC = {2: "jb", 3: "jae", 4: "je", 5: "jne", 7: "ja"}
SET = {4: "sete", 5: "setne"}
CLMUL = {"pclmullqlqdq": 0, "pclmulhqlqdq": 1, "pclmullqhqdq": 0x10, "pclmulhqhqdq": 0x11}


def canon_obj(s):
    s = re.sub(r"\s*#.*$", "", s)
    s = re.sub(r"(XMMWORD|QWORD|DWORD|BYTE) PTR ", "", s)
    m = s.split(None, 1)
    op, args = m[0], (m[1] if len(m) > 1 else "")
    args = [a.strip() for a in args.split(",")] if args else []
    if op in CLMUL:
        op, args = "pclmulqdq", args + [hex(CLMUL[op])]
    args = [hex(int(a, 16)) if re.fullmatch(r"0x[0-9a-f]+", a) else a for a in args]
    return op + " " + ",".join(args)


def tokens(s):
    return re.findall(r"\(|\)|\[|\]|,|[^\s()\[\],]+", s)


def parse(ts):
    """Lean's repr, as a tree: (head, args)."""
    t = ts.pop(0)
    if t == "(":
        v = parse(ts)
        args = []
        while ts[0] != ")":
            args.append(parse(ts))
        ts.pop(0)
        return (v, args) if args else v
    if t == "{":
        raise ValueError
    return t


def lean_items(s):
    ts = tokens(s.replace("{", " { ").replace("}", " } "))
    # turn `{ base := ..., ... }` structures into a token we can read
    return ts


def addr(a, nxt):
    base = re.search(r"base := (none|some \d+)", a).group(1)
    index = re.search(r"index := (none|some \(\d+, \d+\))", a).group(1)
    disp = int(re.search(r"disp := (\d+)", a).group(1))
    rel = "true" in re.search(r"rel := (\w+)", a).group(1)
    parts = []
    if rel:
        parts.append("rip")
    if base != "none":
        parts.append(R64[int(base.split()[1])])
    if index != "none":
        i, sc = re.findall(r"\d+", index)
        parts.append("%s*%s" % (R64[int(i)], sc))
    s = "+".join(parts)
    if disp >= 2 ** 63:
        s += "-" + hex(2 ** 64 - disp)
    elif disp:
        s += "+" + hex(disp)
    return "[" + s + "]"


def opd(o, w, nxt):
    o = o.strip()
    if o.startswith("Keyproof.Opd.reg"):
        r = int(o.split()[-1])
        return {"q": R64, "d": R32, "b": R8}[w][r]
    if o.startswith("Keyproof.Opd.imm"):
        return hex(int(o.split()[-1]))
    return addr(o, nxt)


def split_args(s):
    """The arguments of a constructor application in Lean's repr: parenthesised groups, or single words."""
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "({":
            depth += 1
        if ch in ")}":
            depth -= 1
        if ch == " " and depth == 0:
            if cur:
                out.append(cur)
            cur = ""
            continue
        cur += ch
    if cur:
        out.append(cur)
    return [a[1:-1] if a.startswith("(") and a.endswith(")") else a for a in out]


def canon_lean(r, at, length):
    nxt = 0x21000 + at + length
    head, *rest = split_args(r)
    k = head.split(".")[-1]
    X = lambda n: "xmm%d" % int(n)
    if k == "mov":
        w = rest[0].split(".")[-1]
        return "mov %s,%s" % (opd(rest[1], w, nxt), opd(rest[2], w, nxt))
    if k == "lea":
        return "lea %s,%s" % (R64[int(rest[0])], addr(rest[1], nxt))
    if k == "alu":
        a, w = rest[0].split(".")[-1], rest[1].split(".")[-1]
        return "%s %s,%s" % (a, opd(rest[2], w, nxt), opd(rest[3], w, nxt))
    if k == "shift":
        s, w = rest[0].split(".")[-1], rest[1].split(".")[-1]
        n = int(rest[3])
        return "%s %s,%s" % (s, opd(rest[2], w, nxt), "1" if n == 1 else hex(n))
    if k == "incdec":
        return "%s %s" % ("inc" if rest[0] == "true" else "dec", opd(rest[2], rest[1].split(".")[-1], nxt))
    if k in ("push", "pop"):
        return "%s %s" % (k, R64[int(rest[0])])
    if k in ("call", "jmp"):
        return "%s %s" % (k, hex(int(rest[0])))
    if k == "ret":
        return "ret "
    if k == "jcc":
        return "%s %s" % (CC[int(rest[0])], hex(int(rest[1])))
    if k == "setcc":
        return "%s %s" % (SET[int(rest[0])], R8[int(rest[1])])
    if k == "movdquLd":
        return "movdqu %s,%s" % (X(rest[0]), addr(rest[1], nxt))
    if k == "movdquSt":
        return "movdqu %s,%s" % (addr(rest[0], nxt), X(rest[1]))
    if k == "movqLd":
        return "movq %s,%s" % (X(rest[0]), addr(rest[1], nxt))
    if k == "pslldq":
        return "pslldq %s,%s" % (X(rest[0]), hex(int(rest[1])))
    if k == "pmovmskb":
        return "pmovmskb %s,%s" % (R32[int(rest[0])], X(rest[1]))
    if k == "xop":
        x = rest[0].split(".")[-1]
        name = {"keygen": "aeskeygenassist", "pclmul": "pclmulqdq"}.get(x, x)
        imm = int(rest[3])
        if x in ("pshufd", "keygen", "pclmul"):
            return "%s %s,%s,%s" % (name, X(rest[1]), X(rest[2]), hex(imm))
        return "%s %s,%s" % (name, X(rest[1]), X(rest[2]))
    return "?" + r


fails, n = 0, 0
starts = []
for l in lines:
    at, rest = l.split(" ", 1)
    at = int(at)
    starts.append(at)
    if rest == "none":
        print("FAIL %05X: the model decodes nothing" % at)
        fails += 1
        continue
    length, r = rest.split(" ", 1)
    length = int(length)
    if at not in obj:
        print("FAIL %05X: objdump has no instruction there" % at)
        fails += 1
        continue
    ol, ot = obj[at]
    mine, theirs = canon_lean(r, at, length).strip(), canon_obj(ot).strip()
    if ol != length or mine != theirs:
        print("FAIL %05X: model %d `%s', objdump %d `%s'" % (at, length, mine, ol, theirs))
        fails += 1
    n += 1
# they tile: each ends at the next, or what is between is padding (zeros, up to a 16-byte boundary) or the data
ends = {}
for l in lines:
    at, rest = l.split(" ", 1)
    if rest != "none":
        ends[int(at)] = int(at) + int(rest.split(" ", 1)[0])
DATA = [(0x160, 0x1F0), (0x580, 0x5C0)]
for a, b in zip(starts, starts[1:] + [0x580]):
    e = ends.get(a, a)
    gap = code[e:b]
    zeros = lambda x, y: all(v == 0 for v in code[x:y])
    if e != b and not (zeros(e, b) and (b % 16 == 0 or any(lo == b for lo, _ in DATA))) \
            and not any(hi == b and e <= lo and zeros(e, lo) for lo, hi in DATA):
        print("FAIL %05X..%05X: not instructions, padding or data" % (e, b))
        fails += 1
if fails:
    sys.exit("FAIL decodecheck: %d" % fails)
print("PASS decodecheck: %d instructions, each the same length, instruction and operands as objdump's; they tile the code" % n)
