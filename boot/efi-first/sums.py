# sums.py MODUS.EFI CORE.BIN OUT -- \MODUS.SUM: "SUM1", both sizes, both block counts, a word a megabyte
import sys,struct,array
def blocks(p):
    b=open(p,'rb').read(); r=[]
    for o in range(0,len(b),1<<20):
        x=b[o:o+(1<<20)]; s=0x4D4F4455; n=len(x)&~3
        for w in array.array('I',x[:n]): s=((s<<5|s>>27)^w)&0xFFFFFFFF
        for c in x[n:]: s=((s<<5|s>>27)^c)&0xFFFFFFFF
        r.append(s)
    return len(b),r
(a,x),(b,y)=blocks(sys.argv[1]),blocks(sys.argv[2])
open(sys.argv[3],'wb').write(struct.pack('<5I',0x314D5553,a,b,len(x),len(y))+struct.pack('<%dI'%(len(x)+len(y)),*x,*y))
print(a,len(x),b,len(y))
