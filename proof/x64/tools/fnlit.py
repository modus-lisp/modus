"""fnlit.py DUMP [@NS] NAME=lean ... > lean/Mvmproof/CoBody.lean
@NS: the namespace, Mvmproof.Co without it.  NAME=lean:A-B,C-D gives those instructions only, `leanP`: a list of (first, instructions).
Bodies of the named functions of an image as Lean terms (the instructions the small runtime functions are made
of; anything else is `.other`).  A call names its function by its number in the image.  Nothing rests on this file being
right: `imgcheck` compares each body with the image's (its `prog`)."""
import sys
dump = sys.argv[1]; args = sys.argv[2:]; ns = 'Mvmproof.Co'
if args[0][0] == '@': ns = args.pop(0)[1:]
want = [a.rsplit('=', 1) for a in args]
fs, ins = [], []
for l in open(dump + '.txt', errors='replace'):
    if l[0] == 'i': ins.append(l)
    elif l[0] == 'f':
        p = l.split(None, 6)
        if p[2] != '0': fs.append((int(p[1]), int(p[2]), int(p[3]), p[6].strip()))
num = {f[0]: i for i, f in enumerate(fs)}; byname = {}
for f in fs: byname.setdefault(f[3], f)
# the instructions come in the order of translation, function by function (a closure may come before the function it is in)
starts, first, k = [], {}, 0
for f in fs:
    pos = f[0]; first[f[0]] = k
    while pos < f[0] + f[1]: starts.append(pos); pos = int(ins[k].split('>')[1].split('@')[0]); k += 1
    assert pos == f[0] + f[1], f
lit = {}
for l in open(dump + '.pat'):
    _, p, _, w = l.split(); lit[int(p) - 2] = int(w)
B3 = {0x20: 'add', 0x21: 'sub', 0x22: 'mul', 0x28: 'band', 0x29: 'bor', 0x2A: 'bxor'}
SH = {0x2B: 'shl', 0x2C: 'shr', 0x2D: 'sar'}
BR = {0x40: 'br', 0x41: 'beq', 0x42: 'bne', 0x43: 'blt', 0x44: 'bge', 0x45: 'ble', 0x46: 'bgt'}
CK = {0xAD: 'mul', 0xAE: 'add', 0xAF: 'sub'}
D2 = {0x50: 'car', 0x51: 'cdr', 0x53: 'setcar', 0x54: 'setcdr', 0x63: 'objTag', 0x64: 'objSubtag', 0x67: 'arrayLen', 0x30: 'cmp', 0x31: 'test'}
def one(l, k, i, idx):
    a, b = l.split('>'); w = [int(x) for x in a.split()[1:]]; op, r = w[0], w[1:]
    nx = int(b.split('@')[0]); at = int(b.split('@')[1].split()[0])
    to = lambda d: idx[nx + d]
    if op == 2:
        c = r[0]
        if c < 0x100: return f'.fr (.enter {c})'
        if c >= 0x8000: return f'.fr (.enter {c % 256})'
        if c < 0x300: return '.skip false'
        return {0x502: '.sys .three', 0x504: '.sys .mapS', 0x530: '.copyArgs', 0x510: '.setjmp', 0x511: '.longjmp', 0x512: '.clearH'}.get(c, f'.other {op}')
    if op == 0: return '.skip true'
    if op == 0xBC: return f'.tls (.setNargs {r[0]})'
    if op == 0xB8: return f'.tls (.setMv {r[0]})'
    if op == 0xBD: return f'.tls (.getNargs {r[0]})'
    if op == 0x10: return f'.op (.mov {r[0]} {r[1]})'
    if op == 0x11: return f'.op (.li {r[0]} {r[1] % 2**64})'
    if op == 0x14: return f'.var .none (.li {r[0]} {lit[at]})'
    if op == 0x12: return f'.fr (.push {r[0]})'
    if op == 0x13: return f'.fr (.pop {r[0]})'
    if op == 0x61: return f'.fr (.slotRef {r[0]} {r[2]})' if r[1] == 21 else f'.op (.objRef {r[0]} {r[1]} {r[2]})'
    if op == 0x62: return f'.fr (.slotSet {r[1]} {r[2]})' if r[0] == 21 else f'.op (.objSet {r[0]} {r[1]} {r[2]})'
    if op == 0x65: return f'.fr (.slotAref {r[0]} {r[2]})' if r[1] == 21 else f'.op (.aref {r[0]} {r[1]} {r[2]})'
    if op == 0x66: return f'.op (.aset {r[0]} {r[1]} {r[2]})'
    if op == 0x70: return f'.op (.load {r[0]} {r[1]} {r[2]})' if r[2] < 4 else f'.tls (.load {r[0]} {r[1]} {r[2]-4})'
    if op == 0x71: return f'.op (.store {r[0]} {r[1]} {r[2]})' if r[2] < 4 else f'.tls (.store {r[0]} {r[1]} {r[2]-4})'
    if op == 0x80: return f'.call {num[r[0]]}'
    if op == 0x81: return f'.callInd false {r[0]}'
    if op == 0x82: return '.ret'
    if op == 0x90: return f'.saveCtx {r[0]}'
    if op == 0x91: return f'.restoreCtx {r[0]}'
    if op == 0x92: return '.yield'
    if op == 0x89: return '.op .gcCheck'
    if op == 0x52: return f'.op (.cons {r[0]} {r[1]} {r[2]})'
    if op in (0x33, 0x34): return f'.op (.{"cmpImm" if op == 0x33 else "testImm"} {r[0]} {r[1] % 2**32})'
    if op == 0x47: return f'.br (.bnull {r[0]}) {to(r[1])}'
    if op == 0x48: return f'.br (.bnnull {r[0]}) {to(r[1])}'
    if op in BR: return f'.br .{BR[op]} {to(r[0])}'
    if op in SH: return f'.op (.{SH[op]} {r[0]} {r[1]} {r[2]})'
    if op in B3: return f'.op (.{B3[op]} {r[0]} {r[1]} {r[2]})'
    if op in CK: return f'.chk .{CK[op]} {r[0]} {r[1]} {r[2]}'
    if op in D2: return f'.op (.{D2[op]} {r[0]} {r[1]})'
    if op == 0x26: return f'.op (.inc {r[0]})'
    if op == 0x27: return f'.op (.dec {r[0]})'
    if op == 0x25: return f'.op (.neg {r[0]} {r[1]})'
    if op == 0xA5: return f'.tls (.cpuRef {r[0]} {r[1]})'
    if op == 0xBA: return f'.setCenv {r[0]}'
    if op == 0xBB: return f'.getCenv {r[0]}'
    if op == 0x55: return f'.op (.consp {r[0]} {r[1]})'
    if op == 0x56: return f'.op (.atom {r[0]} {r[1]})'
    if op == 0xC9: return f'.op (.u8ref {r[0]} {r[1]} {r[2]})'
    if op == 0xCA: return f'.op (.u8set {r[0]} {r[1]} {r[2]})'
    if op == 0x60: return f'.op (.allocObj {r[0]} {r[1]} {r[2]})'
    if op == 0x8C: return f'.op (.gcCheckN {r[0]} true)'
    if op == 0xA7: return f'.fnAddr {r[0]} {num[r[1]]}'
    if op == 0x8A and (r[0] < 9 or 16 <= r[0] < 20): return '.skip true'
    return f'.other {op}'
print('import Mvmproof.Program\n\n/-! Made by `tools/fnlit.py` from a dump of the image; `imgcheck` compares it with the image. -/')
print('namespace ' + ns + '\nset_option maxRecDepth 4000\n')
names = []
for nm, lean in want:
    f = byname[nm]; i = first[f[0]]; j = i
    while j < len(starts) and f[0] <= starts[j] < f[0] + f[1]: j += 1
    idx = {starts[k]: k - i for k in range(i, j)}
    lean, _, parts = lean.partition(':')
    print(f'/-- `{nm}` -/\ndef {lean} : Nat := {num[f[0]]}')
    def lst(a, b):
        out = ''; line = '   '
        for k in range(a, b):
            x = one(ins[k], k, i, idx)
            if len(line) + len(x) > 150: out += line + '\n'; line = '   '
            line += ' ' + x + ','
        return (out + line).rstrip(',')
    if parts:
        ps = [[i + int(x) for x in p.split('-')] for p in parts.split(',')]
        print(f'def {lean}N : Nat := {f[2]}\ndef {lean}P : List (Nat × List Ins) := [' + ',\n'.join(f'({a - i}, [\n{lst(a, b)}])' for a, b in ps) + ']\n')
    else: print(f'def {lean}F : Fn := ⟨{f[2]}, [\n{lst(i, j)}]⟩\n'); names.append(lean)
print('/-- All of them. -/\ndef all : List (Nat × Fn) := [' + ', '.join(f'({n}, {n}F)' for n in names) + ']\n\nend ' + ns)
