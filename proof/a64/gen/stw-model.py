"""stw-model.py [THREADS COLLECTIONS]
Every interleaving of the stop-the-world handshake, one shared access a step.
Thread 0 is main (region 0 is its heap, x24 matters); 1..n-1 are workers.
Any thread may, while running: do nothing, sleep (safe region), poll-and-park, collect region 0.
wrong = a thread runs with a stack or a frontier older than the last collection, or runs during one.
Written from the source by hand (docs/plan.md, 30); memory is one, in one order; the futexes are left out: a wait may end at any time."""
import sys
from collections import deque
def explore(n, maxg, recheck, scan3, earlyref):
    # shared: flag,count,front,g(true generation),coll(moving now)
    # thread: pc, st, stk, x24, snap, i, tmp
    init=((0,0,0,0),tuple(('run',3,0,0,0,0,0) for _ in range(n)))
    seen={init:None}; q=deque([init])
    def nxt(s):
        (flag,count,front,g),ts=s
        for me,t in enumerate(ts):
            pc,st,stk,x,snap,i,tmp=t
            def out(sh=None,o=None,**k):
                d=dict(pc=pc,st=st,stk=stk,x=x,snap=snap,i=i,tmp=tmp); d.update(k)
                l=list(ts) if o is None else list(o)
                l[me]=(d['pc'],d['st'],d['stk'],d['x'],d['snap'],d['i'],d['tmp'])
                return (me,pc),((sh or (flag,count,front,g)),tuple(l))
            S=lambda **k:(k.get('flag',flag),k.get('count',count),k.get('front',front),k.get('g',g))
            if pc=='run':
                yield out(pc='s_snap')                       # sleep
                if flag not in (0,me+1): yield out(pc='p_snap')   # entry: flag seen
                if g<maxg: yield out(pc='cas')
            # ---- safe region
            elif pc=='s_snap': yield out(pc='s_pub',snap=count)
            elif pc=='s_pub': yield out(S(front=x) if me==0 else None,pc='s_st')
            elif pc=='s_st': yield out(pc='asleep',st=2)
            elif pc=='asleep': yield out(pc='l_3')
            elif pc=='l_3': yield out(pc='l_flag',st=3)
            elif pc=='l_flag': yield out(pc='r_cnt' if flag==0 else 'l_2',i=1 if flag==0 else i)
            elif pc=='l_2': yield out(pc='l_wait',st=2)
            elif pc=='l_wait':
                if flag==0: yield out(pc='r_cnt' if earlyref else 'l_3',i=2)
            # ---- refresh; i: 1 -> run, 2 -> back to l_3
            elif pc=='r_cnt':
                to='run' if i==1 else 'l_3'
                if me!=0 or count==snap: yield out(pc=to,i=0)
                else: yield out(pc='r_fr',snap=count)
            elif pc=='r_fr': yield out(pc='run' if i==1 else 'l_3',x=front,i=0)
            # ---- park at the entry (tmp=0) or from the busy flag (tmp=1)
            elif pc=='p_snap': yield out(pc='p_pub',snap=count,tmp=0)
            elif pc=='p_pub': yield out(S(front=x) if me==0 else None,pc='p_1')
            elif pc=='p_1': yield out(pc='p_wait',st=1)
            elif pc=='p_wait':
                if flag==0: yield out(pc='p_3')
            elif pc=='p_3': yield out(pc='p_chk' if recheck else 'p_out',st=3)
            elif pc=='p_chk': yield out(pc='p_out' if flag==0 else 'p_1')
            elif pc=='p_out': yield out(pc='cas' if tmp else 'r_cnt',i=1,tmp=0)
            # ---- collector
            elif pc=='cas':
                if flag: yield out(pc='p_pub',tmp=1)
                else: yield out(S(flag=me+1),pc='wait',i=0)
            elif pc=='wait':
                if i==n: yield out(S(g=g+1),pc='scan',i=0,stk=g+1)
                elif i==me or ts[i][1]!=3: yield out(i=i+1)
            elif pc=='scan':
                if i==n: yield out(S(count=count+1),pc='front')
                else:
                    l=list(ts)
                    if i!=me and (l[i][1] in (1,2) or (scan3 and l[i][1]==3)):
                        a=l[i]; l[i]=a[:2]+(g,)+a[3:]
                    yield out(o=l,i=i+1)
            elif pc=='front': yield out(S(front=g),pc='clear',i=0,x=g if me==0 else x)
            elif pc=='clear': yield out(S(flag=0),pc='run',i=0)
    kinds={}
    while q:
        s=q.popleft(); (flag,count,front,g),ts=s
        bad=None
        for me,t in enumerate(ts):
            if t[0]=='run':
                if t[2]!=g: bad=bad or ('stack',me)
                elif me==0 and t[3]!=g: bad=bad or ('frontier',me)
        if any(t[0]=='scan' for t in ts) and any(t[0]=='run' for t in ts): bad=bad or ('runs during',)
        if bad:
            kinds.setdefault(bad[0],s); continue
        for lab,u in nxt(s):
            if u not in seen: seen[u]=(s,lab); q.append(u)
    def tr(s):
        r=[]
        while seen[s]: s,l=seen[s]; r.append('%d:%s'%l)
        return ' '.join(r[::-1])
    return len(seen),{k:tr(v) for k,v in kinds.items()}
VERSIONS={ # re-check the flag after PARKED -> RUNNING; scan a RUNNING thread too; look at region 0's block while still SAFE
 'a3a12c59':(False,False,True), 'main 788fc779':(True,True,True), 'main, one refresh':(True,True,False)}
if __name__=='__main__':
    n,g=(int(x) for x in (sys.argv[1:3] or (2,3)))      # threads, collections; 3 2 takes a minute and 1.8 million states
    for nm,a in VERSIONS.items():
        c,k=explore(n,g,*a); print(nm,'states',c,'WRONG' if k else 'ok',flush=True)
        for x,y in k.items(): print('   ',x,'|',y)
