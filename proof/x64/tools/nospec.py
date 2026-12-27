import sys
from collections import Counter, defaultdict
# nospec.py DUMP.txt OPS... : the functions using each opcode (hex; trap codes as 02:CODE), with counts
path=sys.argv[1]; want=[a.split(':') for a in sys.argv[2:]]
I=[]; F=[]
for l in open(path):
    if l.startswith('i '):
        w=l.split(); k=w.index('>'); I.append((w[1:k], int(w[k+1])))
    elif l.startswith('f '):
        w=l.split(); F.append((int(w[1]), int(w[2]), ' '.join(w[6:])))
R=defaultdict(Counter); j=0
for off,ln,nm in F:
    pos=off
    while j < len(I) and pos < off+ln:
        ops,pos=I[j]; j+=1
        for t in want:
            if int(ops[0])==int(t[0],16) and (len(t)<2 or int(ops[1])==int(t[1],16)):
                R[':'.join(t)][nm]+=1
                R[':'.join(t)+' operands'][' '.join(ops[1:])]+=1
for k,c in R.items(): print(k, dict(c.most_common(40)))
