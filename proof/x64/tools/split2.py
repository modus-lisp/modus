# split2.py FILE [NAMES…]: lkN.lean per theorem (blank-line separated blocks), all others `sorry`; defs kept
import sys,re
s=open(sys.argv[1]).read(); B=s.split("\n\n")
def isT(b):
    m=re.search(r"^theorem (\S+)",b,re.M); return m and m[1]
def cut(b):
    i=re.search(r"^theorem ",b,re.M).start(); k=re.search(r" where\n| := ",b[i:]); j=i+k.start()
    rest=b[j:]; t=re.search(r"\nend( \S+)?(\n|$)|\n@@",rest)
    return b[:j]+" := sorry"+(rest[t.start():] if t else "")
T=[i for i,b in enumerate(B) if isT(b)]
W=[i for i in T if len(sys.argv)<3 or isT(B[i]) in sys.argv[2:]]
for n,i in enumerate(W): open(f"lk{n+1}.lean","w").write("\n\n".join(b if j==i or j not in T else cut(b) for j,b in enumerate(B)))
print(len(W),[isT(B[i]) for i in W])
