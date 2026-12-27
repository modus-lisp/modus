import sys
# fnins.py DUMP.txt NAME FROM TO : the function's instructions FROM..TO as imgcheck numbers them
path, name, lo, hi = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
I=[]; F=[]
for l in open(path):
    if l.startswith('i '):
        w=l.split(); k=w.index('>'); I.append((w[1:k], int(w[k+1])))
    elif l.startswith('f '):
        w=l.split(); F.append((int(w[1]), int(w[2]), ' '.join(w[6:])))
j=0
for off,ln,nm in F:
    i=j; pos=off
    while j < len(I) and pos < off+ln:
        pos=I[j][1]; j+=1
    if nm==name:
        start={}
        pos=off
        for q in range(j-i):
            start[pos]=q; pos=I[i+q][1]
        BR={0x40,0x41,0x42,0x43,0x44,0x45,0x46,0x47,0x48,0x49,0x4a,0x4b,0x4c,0x4d,0x4e,0x4f}
        for q in range(max(lo,0), min(hi, j-i)):
            ops=I[i+q][0]; opc=int(ops[0]); nx=I[i+q][1]
            t=''
            if opc in BR: t=' -> %s' % start.get(nx+int(ops[-1]),'?')
            print(q, hex(opc), ops[1:], t)
        break
