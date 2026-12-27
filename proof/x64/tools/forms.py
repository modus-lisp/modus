"""Disassemble every template in gen/templates.txt with GNU objdump; print each distinct
instruction form (mnemonic + operand shape, registers and numbers abstracted) and a count."""
import re, subprocess, sys, tempfile, collections
lines = [l.rstrip('\n') for l in open(sys.argv[1])]
blob = bytearray()
for l in lines:
    hexs = l.split(':', 1)[1].split()
    blob += bytes(int(h, 16) for h in hexs)
with tempfile.NamedTemporaryFile(suffix='.bin') as f:
    f.write(blob); f.flush()
    out = subprocess.run(['objdump', '-D', '-b', 'binary', '-mi386:x86-64', '-M', 'intel', f.name],
                         capture_output=True, text=True).stdout
forms = collections.Counter(); ex = {}
for l in out.splitlines():
    m = re.match(r'\s*[0-9a-f]+:\t([0-9a-f ]+)\t(.*)', l)
    if not m: continue
    ins = m.group(2).strip()
    shape = re.sub(r'\b(r[0-9]+[dwb]?|[re]?[abcd]x|[re]?[sd]il?|[re]?[sb]pl?|al|cl)\b', 'R', ins)
    shape = re.sub(r'0x[0-9a-f]+', 'N', shape)
    key = (m.group(1).split()[0] if not m.group(1).startswith(('4', )) else ' '.join(m.group(1).split()[:2]), shape)
    forms[key] += 1; ex.setdefault(key, (m.group(1).strip(), ins))
for k, n in sorted(forms.items()):
    print(f'{n:7d}  {k[0]:6s} {k[1]:40s} e.g. {ex[k][0]:28s} {ex[k][1]}')
