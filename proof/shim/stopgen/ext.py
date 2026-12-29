import re,sys
t=open(sys.argv[1]).read()
ps={}
for m in re.finditer(r'def (p\d+) : List UInt8 := \[(.*?)\]',t,re.S):
    ps[m.group(1)]=[int(x,16) for x in re.findall(r'0x[0-9A-Fa-f]+',m.group(2))]
pc=re.search(r'def pieces.*?:= \[(.*?)\]\n',t,re.S).group(1)
img=bytearray(0xB000)
for a,p in re.findall(r'\((0x[0-9A-F]+), (p\d+)\)',pc):
    a=int(a,16); img[a:a+len(ps[p])]=bytes(ps[p])
open(sys.argv[2],'wb').write(img)
