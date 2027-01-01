# audit.py FILE...: heap dumps written by dump.lisp (fd 7), checked for a store the card
# barrier missed: a kept (old) object that points at a new one from a card not marked.
#   qemu-ppc-static modus-ppc32 --script work.lisp 7> >(python3 audit.py /dev/stdin)
# where work.lisp loads dump.lisp and calls (dump-heap) now and then.  MISSED and UNLISTED must be 0.
import sys,numpy as np
H=0x10000000; LEAF=np.zeros(256,bool); LEAF[[0x10,0x11,0x12,0x13,0x14,0x16,0x31,0x60,0x64,0x65,0x66]]=True
def look(low,W,K,start,high):
    C=np.frombuffer(low[0x30000:0xB0000],np.uint8); O=np.frombuffer(low[0xB0000:],np.uint8)
    old=(K&0x90)!=0; kind=K&3
    c=np.nonzero(old&(kind==2))[0]; o=np.nonzero(old&(kind==1))[0]
    h=W[o*4].astype(np.int64); ok=~LEAF[h&255]; o=o[ok]; cnt=h[ok]>>8
    cum=np.cumsum(cnt); tot=int(cum[-1]) if len(cum) else 0
    hd=np.repeat(o*4,cnt); sl=hd+1+np.arange(tot)-np.repeat(cum-cnt,cnt)
    slots=np.concatenate([c*4,c*4+1,sl]); heads=np.concatenate([c*4,c*4,hd])
    v=W[slots].astype(np.int64); t=v&15
    m=((t==1)|(t==9))&(v>=start)&(v<high); slots,heads,v=slots[m],heads[m],v[m]
    kk=K[(v-start)>>4]
    m=(((kk&3)==2)&((v&15)==1)|((kk&3)==1)&((v&15)==9))&((kk&0x90)==0); slots,heads,v=slots[m],heads[m],v[m]
    A=start+slots*4; HA=start+heads*4
    cl=lambda a:C[np.minimum((a-H)>>9,len(C)-1)]!=0
    bad=cl(A)&(cl(HA)|(A-HA>2048))
    # the card of each object kept by an earlier sweep says so (the scan skips it otherwise)
    k=np.nonzero((K&0x10)!=0)[0]; lost=int((O[np.minimum((start+k*16-H)>>9,len(O)-1)]==0).sum())
    return len(c)+len(o),len(slots),[(int(a),int(b),int(x)) for a,b,x in zip(A[bad],HA[bad],v[bad])],lost,len(k)
for f in sys.argv[1:]:
    fd=open(f,'rb'); n=ok=refs=lost=kept=0; miss=[]
    while True:
        low=fd.read(0x130000)
        if len(low)<0x130000: break
        w=lambda o:int.from_bytes(low[o:o+4],'big')
        start,high=w(0x40),w(0xE88); s=high-start
        W=np.frombuffer(fd.read(s),'>u4'); K=np.frombuffer(fd.read(s>>4),np.uint8)
        if len(K)<s>>4: print('short'); break
        a,b,bad,l,kk=look(low,W,K,start,high); n+=1; lost+=l; kept+=kk; refs+=b; ok+=a
        for A,HA,v in bad: miss.append((n,hex(A),hex(HA),hex(int(W[(HA-start)//4])),hex(v),hex(int(W[((v&~15)-start)//4]))))
    print(f'{f}: dumps {n} old objects {ok} old->new pointers {refs} kept {kept} UNLISTED {lost} MISSED {len(miss)}',*miss[:6],sep='\n   ')
