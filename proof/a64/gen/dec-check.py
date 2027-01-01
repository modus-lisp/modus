#!/usr/bin/env python3
"""Check A64proof's decoder against objdump on every distinct word in templates.txt.
python3 -I dec-check.py TEMPLATES DECTEST-EXE SCRATCH-DIR"""
import struct, subprocess, sys, re, os
tmpl, exe, scratch = sys.argv[1:4]
words = sorted({int(w, 16) for l in open(tmpl) for w in l.split(':')[1].split()})
binf = os.path.join(scratch, 'words.bin'); txtf = os.path.join(scratch, 'words.txt')
open(binf, 'wb').write(b''.join(struct.pack('<I', w) for w in words))
open(txtf, 'w').write(''.join('%08X\n' % w for w in words))
lean = {}
for l in subprocess.run([exe, txtf], capture_output=True, text=True, check=True).stdout.splitlines():
    h, rest = l.split(' ', 1); lean[int(h, 16)] = rest
dis = subprocess.run(['aarch64-linux-gnu-objdump', '-D', '-b', 'binary', '-m', 'aarch64', binf],
                     capture_output=True, text=True, check=True).stdout
M = (1 << 64) - 1
def rel(t, addr):
    'word offset of a branch target, negative ones wrapped by objdump'
    d = (t - addr) & M
    return (d - (d >> 63 << 64)) // 4
def reg(s, sp):
    s = s.strip()
    if s in ('xzr', 'sp'): return 31
    assert s[0] == 'x', s
    return int(s[1:])
def imm(s):
    s = s.strip().lstrip('#'); return int(s, 0)
def norm(addr, w, mn, ops):
    a = [o.strip() for o in re.split(r',(?![^\[]*\])', ops)] if ops else []
    def immop(xs):
        v = imm(xs[0])
        if len(xs) > 1 and xs[1] == 'lsl #12': v <<= 12
        return 'imm %d' % (v & M)
    CC = ['eq','ne','cs','cc','mi','pl','vs','vc','hi','ls','ge','lt','gt','le','al','nv']
    if mn == 'add' and len(a) > 3 and a[2][0] == 'x':
        if a[3].startswith('asr'): return 'addasr %d %d %d %d' % (reg(a[0], 0), reg(a[1], 0), reg(a[2], 0), imm(a[3].replace('asr', '')))
        return 'addlsl %d %d %d %d' % (reg(a[0], 0), reg(a[1], 0), reg(a[2], 0), imm(a[3].replace('lsl', '')))
    if mn in ('mul', 'madd', 'msub', 'mneg', 'smulh', 'sdiv'):
        r = [reg(x, 0) for x in a] + ([31] if mn in ('mul', 'mneg') else [])
        return ' '.join([{'mul': 'madd', 'mneg': 'msub'}.get(mn, mn)] + [str(x) for x in r])
    if mn == 'cmp' and len(a) > 2 and a[2].startswith('asr'):
        return 'subsasr 31 %d %d %d' % (reg(a[0], 0), reg(a[1], 0), imm(a[2].replace('asr', '')))
    if mn == 'ubfiz': return 'ubfiz %d %d %d %d' % (reg(a[0], 0), reg(a[1], 0), imm(a[2]), imm(a[3]))
    v = lambda x: int(x.strip()[1:].split('.')[0])      # d3, v3.16b
    if mn in ('fadd', 'fsub', 'fmul', 'fdiv', 'fabs', 'fcmp') and all(x[0] == 'd' for x in a): return ' '.join([mn] + [str(v(x)) for x in a])
    if mn == 'fmov' and a[0][0] == 'd' and a[1][0] == 'x': return 'fmovdx %d %d' % (v(a[0]), reg(a[1], 0))
    if mn == 'fmov' and a[0][0] == 'x' and a[1][0] == 'd': return 'fmovxd %d %d' % (reg(a[0], 0), v(a[1]))
    if mn == 'scvtf' and a[0][0] == 'd' and a[1][0] == 'x' and len(a) == 2: return 'scvtf %d %d' % (v(a[0]), reg(a[1], 0))
    if mn == 'fcvtzs' and a[0][0] == 'x' and a[1][0] == 'd' and len(a) == 2: return 'fcvtzs %d %d' % (reg(a[0], 0), v(a[1]))
    if mn == 'fsqrt' and a[0][0] == 'd': return 'fsqrt %d %d' % (v(a[0]), v(a[1]))
    if mn == 'fcvt' and a[0][0] + a[1][0] in ('sd', 'ds'): return 'fcvt%s %d %d' % (a[0][0] + a[1][0], v(a[0]), v(a[1]))
    if mn == 'fmov' and a[0][0] == 's' and a[1][0] == 'w': return 'fmovsw %d %d' % (v(a[0]), 31 if a[1] == 'wzr' else int(a[1][1:]))
    if mn == 'fmov' and a[0][0] == 'w' and a[1][0] == 's': return 'fmovws %d %d' % (31 if a[0] == 'wzr' else int(a[0][1:]), v(a[1]))
    if mn in ('ldur', 'stur') and a[0][0] in 'sd' and a[0] != 'sp':
        m = re.match(r'\[(\w+)(?:, #(-?\w+))?\]$', a[1])
        return 'f%s%s %d %d %d' % (mn, a[0][0], v(a[0]), reg(m.group(1), 1), int(m.group(2) or '0', 0))
    if mn == 'mov' and a[0].endswith('.16b'): return 'orrv %d %d %d' % (v(a[0]), v(a[1]), v(a[1]))
    if mn == 'orr' and a[0].endswith('.16b'): return 'orrv %d %d %d' % (v(a[0]), v(a[1]), v(a[2]))
    if mn == 'cset': return 'csinc %d 31 31 %d' % (reg(a[0], 0), CC.index(a[1]) ^ 1)
    if mn in ('csinc', 'cinc'): return 'csinc %d %d %d %d' % ((reg(a[0], 0), reg(a[1], 0), reg(a[2], 0), CC.index(a[3])) if mn == 'csinc' else (reg(a[0], 0), reg(a[1], 0), reg(a[1], 0), CC.index(a[2]) ^ 1))
    if mn == 'csel': return 'csel %d %d %d %d' % (reg(a[0], 0), reg(a[1], 0), reg(a[2], 0), CC.index(a[3]))
    if mn in ('ldur', 'ldurb', 'ldurh', 'stur', 'sturb', 'sturh'):
        m = re.match(r'\[(\w+)(?:, #(-?\w+))?\]$', a[1])
        sz = {'b': 0, 'h': 1}.get(mn[4:], 2 if a[0][0] == 'w' else 3)
        return '%s%d %d %d %d' % (mn[:4], sz, reg(a[0].replace('w', 'x'), 0), reg(m.group(1), 1), int(m.group(2) or '0', 0))
    if mn in ('add', 'sub', 'adds', 'subs'):
        o = 'reg %d' % reg(a[2], 0) if a[2].startswith('x') or a[2] == 'xzr' else immop(a[2:])
        return '%s %d %d %s' % (mn, reg(a[0], 1), reg(a[1], 1), o)
    if mn in ('cmp', 'cmn'):
        o = 'reg %d' % reg(a[1], 0) if a[1][0] == 'x' else immop(a[1:])
        return '%s 31 %d %s' % ('subs' if mn == 'cmp' else 'adds', reg(a[0], 1), o)
    if mn in ('neg', 'negs'):
        return '%s %d 31 reg %d' % ('sub' if mn == 'neg' else 'subs', reg(a[0], 0), reg(a[1], 0))
    if mn in ('and', 'orr', 'eor', 'ands'):
        o = 'reg %d' % reg(a[2], 0) if a[2][0] == 'x' else 'imm %d' % (imm(a[2]) & M)
        return '%s %d %d %s' % (mn, reg(a[0], 1), reg(a[1], 0), o)
    if mn == 'tst':
        o = 'reg %d' % reg(a[1], 0) if a[1][0] == 'x' else 'imm %d' % (imm(a[1]) & M)
        return 'ands 31 %d %s' % (reg(a[0], 0), o)
    if mn == 'mov':
        if a[1][0] == '#':
            v = imm(a[1]) & M
            if (w >> 23) & 0x3F == 0b100100: return 'orr %d 31 imm %d' % (reg(a[0], 1), v)
            return 'movi %d %d' % (reg(a[0], 0), v)
        if 'sp' in (a[0], a[1]): return 'add %d %d imm 0' % (reg(a[0], 1), reg(a[1], 1))
        return 'orr %d 31 reg %d' % (reg(a[0], 0), reg(a[1], 0))
    if mn == 'movk':
        hw = int(a[2].split('#')[1]) // 16 if len(a) > 2 else 0
        return 'movk %d %d %d' % (reg(a[0], 0), imm(a[1]), hw)
    if mn == 'asr' and a[2][0] == 'x': return 'asrv ' + ' '.join(str(reg(x, 0)) for x in a)
    if mn == 'lsl' and a[2][0] == 'x': return 'lslv ' + ' '.join(str(reg(x, 0)) for x in a)
    if mn in ('lsl', 'lsr', 'asr'):
        return '%s %d %d %d' % (mn, reg(a[0], 0), reg(a[1], 0), imm(a[2]))
    if mn == 'ret': return 'ret %d' % (reg(a[0], 0) if a else 30)
    if mn in ('cbz', 'cbnz') and a[0][0] == 'x': return mn + ' %d %d' % (reg(a[0], 0), rel(int(a[1].split()[0], 16), addr))
    if mn == 'ldar': return 'ldr %d %d 0' % (reg(a[0], 0), reg(a[1][1:-1], 1))   # with one thread a load
    if mn == 'ldaxr': return 'ldaxr %d %d' % (reg(a[0], 0), reg(a[1][1:-1], 1))
    if mn == 'stlxr': return 'stlxr %d %d %d' % (reg(a[0].replace('w', 'x'), 0), reg(a[1], 0), reg(a[2][1:-1], 1))
    if mn in ('cbz', 'cbnz') and a[0][0] == 'w': return mn + 'w %d %d' % (reg(a[0].replace('w', 'x'), 0), rel(int(a[1].split()[0], 16), addr))
    if mn == 'bl': return 'bl %d' % (rel(int(a[0].split()[0], 16), addr))
    if mn == 'br' and a[0] == 'x17': return 'none'      # only a context switch has it
    if mn in ('br', 'blr'): return '%s %d' % (mn, reg(a[0], 0))
    if mn == 'adr': return 'adr %d %d' % (reg(a[0], 0), (lambda d: d - (d >> 63 << 64))((int(a[1].split()[0], 16) - addr) & M))
    if mn == 'adrp': return 'adrp %d %d' % (reg(a[0], 0), (lambda d: d - (d >> 51 << 52))(((int(a[1].split()[0], 16) >> 12) - (addr >> 12)) & (M >> 12)))
    if mn == 'stp' and ops.endswith('!'):
        m = re.match(r'\[(\w+), #(-?\w+)\]!$', a[2])
        return 'stppre %d %d %d %d' % (reg(a[0], 0), reg(a[1], 0), reg(m.group(1), 1), int(m.group(2), 0))
    if mn == 'ldp' and len(a) > 3:
        return 'ldppost %d %d %d %d' % (reg(a[0], 0), reg(a[1], 0), reg(a[2][1:-1], 1), imm(a[3]))
    # `svc`, the window's register written, and what a hosted program is refused: not `decode`'s
    if mn in ('svc', 'brk', 'wfi', 'udf') or (mn == 'msr' and a[0] in ('tpidr_el0', 'daifset', 'daifclr')): return 'none'
    if mn == 'nop': return 'nop'
    if mn == 'mrs' and a[1] == 'tpidr_el0': return 'mrstp %d' % reg(a[0], 0)
    if mn == 'dmb' and a[0] == 'ish': return 'dmb'
    # nothing for this machine: the same as `dmb` there
    if (mn == 'dsb' and a[0] in ('sy', 'ish')) or mn == 'isb' or (mn == 'dc' and a[0] == 'cvau') or (mn == 'ic' and a[0] == 'ivau'): return 'dmb'
    if mn == 'stp' and len(a) > 3:
        return 'stppost %d %d %d %d' % (reg(a[0], 0), reg(a[1], 0), reg(a[2][1:-1], 1), imm(a[3]))
    if mn in ('ldp', 'stp'):
        m = re.match(r'\[(\w+)(?:, #(-?\w+))?\]$', a[2])
        return mn + ' %d %d %d %d' % (reg(a[0], 0), reg(a[1], 0), reg(m.group(1), 1), int(m.group(2) or '0', 0))
    if mn in ('ldr', 'str', 'ldrb', 'strb') and (ops.endswith('!') or len(a) > 2) and not a[1].startswith('[sp'):
        pre = ops.endswith('!')
        m = re.match(r'\[(\w+), #(-?\w+)\]!$', a[1]) if pre else re.match(r'\[(\w+)\]$', a[1])
        sz = 0 if mn[-1] == 'b' else 2 if a[0][0] == 'w' else 3
        return '%sx%d %d %d %s %d' % (mn[:2], sz, reg(a[0].replace('w', 'x'), 0), reg(m.group(1), 1), str(pre).lower(), int(m.group(2), 0) if pre else imm(a[2]))
    if mn == "ldr" and len(a) == 2 and not a[1].startswith("["): return "ldrlit %d %d" % (reg(a[0], 0), rel(int(a[1].split()[0], 16), addr))
    if mn == "str" and a[0][0] == "w" and len(a) == 2:
        m = re.match(r"\[(\w+)(?:, #(-?\w+))?\]$", a[1])
        if m: return "strw %d %d %d" % (reg(a[0].replace("w", "x"), 0), reg(m.group(1), 1), int(m.group(2) or "0", 0))
    if mn in ('strb', 'ldrb') or (mn == 'ldr' and a[0][0] == 'w'):
        m = re.match(r'\[(\w+)(?:, #(-?\w+))?\]$', a[1])
        return '%s %d %d %d' % ('ldrw' if mn == 'ldr' else mn, reg(a[0].replace('w', 'x'), 0), reg(m.group(1), 1), int(m.group(2) or '0', 0))
    if mn == 'str' and ops.endswith('!'):
        m = re.match(r'\[sp, #(-?\w+)\]!$', a[1]); return 'strpre %d %d' % (reg(a[0], 0), int(m.group(1), 0))
    if mn == 'ldr' and len(a) > 2 and a[1] == '[sp]': return 'ldrpost %d %d' % (reg(a[0], 0), imm(a[2]))
    if mn in ('ldr', 'str'):
        m = re.match(r'\[(\w+)(?:, #(-?\w+))?\]$', a[1])
        return '%s %d %d %d' % (mn, reg(a[0], 0), reg(m.group(1), 1), int(m.group(2) or '0', 0))
    if mn == 'b' or mn.startswith('b.'):
        off = rel(int(a[0].split()[0], 16), addr)
        if mn == 'b': return 'b %d' % off
        cc = ['eq','ne','cs','cc','mi','pl','vs','vc','hi','ls','ge','lt','gt','le','al','nv']
        return 'bcond %d %d' % (cc.index(mn[2:]), off)
    return '?? ' + mn + ' ' + ops
bad = 0; n = 0
for l in dis.splitlines():
    m = re.match(r'\s+([0-9a-f]+):\t([0-9a-f]{8}) \t(\S+)\s*(.*)$', l)
    if not m: continue
    addr = int(m.group(1), 16); w = int(m.group(2), 16)
    ours = lean[w]; theirs = norm(addr, w, m.group(3), m.group(4).split('//')[0].strip())
    # objdump prints a branch target as an address: compare the offset field
    n += 1
    if ours != theirs:
        bad += 1
        if bad <= 30: print('MISMATCH %08X  lean: %s  objdump: %s %s -> %s' % (w, ours, m.group(3), m.group(4), theirs))
print('%d words, %d mismatches' % (n, bad))
sys.exit(1 if bad else 0)
