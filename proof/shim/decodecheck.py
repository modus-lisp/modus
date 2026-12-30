#!/usr/bin/env python3
"""decodecheck.py DECODECHECK BLOB -- the model's decoder (Shim.decode) against GNU objdump's, at every instruction of the shim.

DECODECHECK prints, for each instruction the shim's listing has in the parts the shim runs (its code, the resident block, the last
step), the model's decoding at the instruction's place in the blob (0x1000000 + offset).  This has objdump disassemble the blob's
first 0xB000 bytes there and requires at every one: the same length, and the same instruction with the same operands (both written
the same way); and that the instructions tile the code: each ends where the next begins, or at padding (zeros) or data (the
interrupt stubs' strings and words, which the listing marks).
"""
import re
import subprocess
import sys
import tempfile

BASE = 0x1000000
lines = subprocess.run([sys.argv[1]], capture_output=True, text=True, check=True).stdout.splitlines()
code = open(sys.argv[2], "rb").read()[:0xB000]

starts = [int(l.split(" ", 1)[0]) for l in lines]
obj = {}
with tempfile.NamedTemporaryFile(suffix=".bin") as f:
    f.write(code)
    f.flush()
    for at in starts:  # one at a time: a sweep would run through data and lose step
        dump = subprocess.run(["objdump", "-D", "-b", "binary", "-mi386:x86-64", "-M", "intel", "--insn-width=16",
                               "--adjust-vma=%#x" % BASE, "--start-address=%d" % (BASE + at), "--stop-address=%d" % (BASE + at + 15),
                               f.name], capture_output=True, text=True, check=True).stdout
        for l in dump.splitlines():
            m = re.match(r"^\s+([0-9a-f]+):\t((?:[0-9a-f]{2} )+)\s*\t?(.*)$", l)
            if m and int(m.group(1), 16) - BASE == at:
                obj[at] = (len(m.group(2).split()), m.group(3).strip())

R64 = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()
R32 = "eax ecx edx ebx esp ebp esi edi r8d r9d r10d r11d r12d r13d r14d r15d".split()
R16 = "ax cx dx bx sp bp si di r8w r9w r10w r11w r12w r13w r14w r15w".split()
R8 = "al cl dl bl spl bpl sil dil r8b r9b r10b r11b r12b r13b r14b r15b".split()
CC = {2: "jb", 3: "jae", 4: "je", 5: "jne", 6: "jbe", 7: "ja"}
SET = {4: "sete", 5: "setne"}


def canon_obj(s):
    s = re.sub(r"\s*#.*$", "", s)
    s = re.sub(r"\s*<[^>]*>$", "", s)
    s = re.sub(r"(XMMWORD|QWORD|DWORD|WORD|BYTE) PTR ", "", s)
    s = re.sub(r"\b(ds|es):(0x[0-9a-f]+)", r"[\2]", s)
    s = re.sub(r"\b(ds|es):\[", "[", s)
    m = s.split(None, 1)
    op, args = m[0], (m[1] if len(m) > 1 else "")
    if op == "rep":
        op, args = "rep " + args.split(None, 1)[0], args.split(None, 1)[1] if " " in args else ""
    args = [a.strip() for a in args.split(",")] if args else []
    args = [hex(int(a, 16)) if re.fullmatch(r"0x[0-9a-f]+", a) else a for a in args]
    args = [re.sub(r"\*1\]", "]", a) for a in args]
    return op + " " + ",".join(args)


def split_args(s):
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


def addr(a):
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
        parts.append("%s*%s" % (R64[int(i)], sc) if sc != "1" else R64[int(i)])
    s = "+".join(parts)
    if disp >= 2 ** 63:
        s += "-" + hex(2 ** 64 - disp)
    elif disp or not parts:
        s += ("+" if parts else "") + hex(disp)
    return "[" + s + "]"


def opd(o, w):
    o = o.strip()
    if o.startswith("Keyproof.Opd.reg"):
        return {"q": R64, "d": R32, "b": R8}[w][int(o.split()[-1])]
    if o.startswith("Keyproof.Opd.imm"):
        return hex(int(o.split()[-1]))
    return addr(o)


def canon_k(r, nxt):
    head, *rest = split_args(r)
    k = head.split(".")[-1]
    X = lambda n: "xmm%d" % int(n)
    if k == "mov":
        w = rest[0].split(".")[-1]
        return "mov %s,%s" % (opd(rest[1], w), opd(rest[2], w))
    if k == "lea":
        return "lea %s,%s" % (R64[int(rest[0])], addr(rest[1]))
    if k == "alu":
        a, w = rest[0].split(".")[-1], rest[1].split(".")[-1]
        return "%s %s,%s" % (a, opd(rest[2], w), opd(rest[3], w))
    if k == "shift":
        s, w = rest[0].split(".")[-1], rest[1].split(".")[-1]
        n = int(rest[3])
        return "%s %s,%s" % (s, opd(rest[2], w), "1" if n == 1 else hex(n))
    if k == "incdec":
        return "%s %s" % ("inc" if rest[0] == "true" else "dec", opd(rest[2], rest[1].split(".")[-1]))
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
    if k == "movdquSt":
        return "movdqu %s,%s" % (addr(rest[0]), X(rest[1]))
    if k == "movdquLd":
        return "movdqu %s,%s" % (X(rest[0]), addr(rest[1]))
    if k == "xop":
        return "%s %s,%s" % (rest[0].split(".")[-1], X(rest[1]), X(rest[2]))
    return "?" + r


def canon(r, at, length):
    head, *rest = split_args(r)
    k = head.split(".")[-1]
    if k == "k":
        return canon_k(rest[0], BASE + at + length)
    if k == "movR8":
        return "mov %s,%s" % (R8[int(rest[0])], hex(int(rest[1])))
    if k == "aluA":
        w = rest[1].split(".")[-1]
        return "%s %s,%s" % (rest[0].split(".")[-1], {"q": "rax", "d": "eax"}[w], hex(int(rest[2])))
    if k == "movzx":
        o = rest[1]
        return "movzx %s,%s" % (R32[int(rest[0])], R8[int(o.split()[-1])] if "reg" in o else addr(o))
    if k == "rot":
        return "%s %s,%s" % ("rol" if rest[0] == "true" else "ror", R64[int(rest[1])], hex(int(rest[2])))
    if k == "storeImm":
        return "mov %s,%s" % (addr(rest[1]), hex(int(rest[2])))
    if k in ("cli", "cld", "hlt", "wrmsr", "rdmsr", "vmgexit", "pvalidate"):
        return k + " "
    if k == "rdcr":
        return "mov %s,cr%d" % (R64[int(rest[0])], int(rest[1]))
    if k == "wrcr":
        return "mov cr%d,%s" % (int(rest[0]), R64[int(rest[1])])
    if k in ("lgdt", "lidt"):
        return "%s %s" % (k, addr(rest[0]))
    if k == "ltr":
        return "ltr %s" % R16[int(rest[0])]
    if k == "jmpR":
        return "jmp %s" % R64[int(rest[0])]
    if k == "rep":
        return {"movsb": "rep movs [rdi],[rsi]", "movsq": "rep movs [rdi],[rsi]",
                "stosb": "rep stos [rdi],al", "stosq": "rep stos [rdi],rax"}[rest[0].split(".")[-1]]
    return "?" + r


fails, n, ends, kinds = 0, 0, {}, set()
for l in lines:
    at, rest = l.split(" ", 1)
    at = int(at)
    if rest == "none":
        print("FAIL %04X: the model decodes nothing" % at)
        fails += 1
        continue
    length, r = rest.split(" ", 1)
    length = int(length)
    ends[at] = at + length
    if at not in obj:
        print("FAIL %04X: objdump has no instruction there" % at)
        fails += 1
        continue
    ol, ot = obj[at]
    mine, theirs = canon(r, at, length).strip(), canon_obj(ot).strip()
    if ol != length or mine != theirs:
        print("FAIL %04X: model %d `%s', objdump %d `%s'" % (at, length, mine, ol, theirs))
        fails += 1
    kinds.add(mine.split()[0] if not mine.startswith("rep") else " ".join(mine.split()[:2]))
    n += 1
# they tile: each ends at the next, or what is between is zeros or the data the listing has (the message, words, strings)
DATA = [(0x027D, 0x02A7), (0x2A10, 0x2A9B)]
for a, b in zip(starts, starts[1:]):
    e = ends.get(a, a)
    if e == b:
        continue
    if all(v == 0 for v in code[e:b]) or any(lo == e for lo, _ in DATA) or (b - e > 0x100 and a in (0x027C, 0x2A0D, 0x9039)):
        continue
    print("FAIL %04X..%04X: not instructions, padding or data" % (e, b))
    fails += 1
if fails:
    sys.exit("FAIL decodecheck: %d" % fails)
print("PASS decodecheck: %d instructions (%d kinds), each the same length, instruction and operands as objdump's; they tile the code"
      % (n, len(kinds)))
