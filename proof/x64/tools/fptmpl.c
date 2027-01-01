/* The float templates' bytes (gen/templates-fp.txt, -box.txt, -lane.txt, from the real translator), and
   the exchange's, the CPU words' and the fence's (templates-mem.txt; Tls.lean, stepT), on this CPU:
   random registers, FP registers, spill slots and boxes in; what the spec (Fp.lean, stepFp) says
   checked after, and everything else unchanged.  And the block operations' (templates-blk.txt; Block.lean,
   stepB): objects at random places of one arena, so spans overlap; with the collector on, the exact cards.
   And sap-new, sap-addr and the small traps (templates-trap.txt) on the paths the spec has.
   And save-ctx, both ways through it, and restore-ctx to a place of ours (templates-ctx.txt).
   And AES in counter mode and GHASH (templates-crypt.txt; Crypt.lean, stepCr).
   And the kernels round cpuid (templates-ask.txt; Ask.lean), the same question put to the CPU beside them.
   And the header reads that leave questions out (templates-hdr.txt; Opt.lean).
   Operand lists where one vreg is both a pointer and a number are skipped, and counted.
   gcc -O1 -no-pie -w -o fptmpl fptmpl.c && ./fptmpl ../gen/templates-fp.txt [TRIALS] [SEED]   exit 0 = all right */
#define _GNU_SOURCE
#include <stdio.h>
#include <sched.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <sys/mman.h>
typedef uint64_t u64;
u64 in[16], out[16]; u64 xin[32] __attribute__((aligned(16))), xout[32] __attribute__((aligned(16)));
void *codep; u64 sp0, sp1, flg;
__asm__(".text\n.globl tramp\ntramp:\n push %rbx\n push %rbp\n push %r12\n push %r13\n push %r14\n push %r15\n"
 " sub $264,%rsp\n mov %rsp,sp0(%rip)\n"
 ".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n movaps xin+16*\\n(%rip),%xmm\\n\n.endr\n"
 " mov in+0(%rip),%rax\n mov in+8(%rip),%rcx\n mov in+16(%rip),%rdx\n mov in+24(%rip),%rbx\n mov in+40(%rip),%rbp\n mov in+48(%rip),%rsi\n mov in+56(%rip),%rdi\n"
 " mov in+64(%rip),%r8\n mov in+72(%rip),%r9\n mov in+80(%rip),%r10\n mov in+88(%rip),%r11\n mov in+96(%rip),%r12\n mov in+104(%rip),%r13\n mov in+112(%rip),%r14\n mov in+120(%rip),%r15\n"
 " call *codep(%rip)\n"
 " mov %rax,out+0(%rip)\n mov %rcx,out+8(%rip)\n mov %rdx,out+16(%rip)\n mov %rbx,out+24(%rip)\n mov %rbp,out+40(%rip)\n mov %rsi,out+48(%rip)\n mov %rdi,out+56(%rip)\n"
 " mov %r8,out+64(%rip)\n mov %r9,out+72(%rip)\n mov %r10,out+80(%rip)\n mov %r11,out+88(%rip)\n mov %r12,out+96(%rip)\n mov %r13,out+104(%rip)\n mov %r14,out+112(%rip)\n mov %r15,out+120(%rip)\n"
 ".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n movaps %xmm\\n,xout+16*\\n(%rip)\n.endr\n"
 " mov %rsp,sp1(%rip)\n pushfq\n popq flg(%rip)\n add $264,%rsp\n pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rbp\n pop %rbx\n ret\n");
void tramp(void);
static u64 s=88172645463325252ULL;
static u64 rnd(void){ s^=s<<13; s^=s>>7; s^=s<<17; return s; }
static const u64 edge[]={0,1ULL<<63,0x3ff0000000000000,0xbff0000000000000,0x7ff0000000000000,0xfff0000000000000,
 0x7ff8000000000000,0xfff8000000000001,0x7ff0000000000001,1,0x000fffffffffffff,0x0010000000000000,0x7fefffffffffffff,0x4330000000000000,0x3fe0000000000000};
static u64 dbl(void){ u64 r=rnd(); switch(r%4){ case 0: return edge[(r>>8)%15];
  case 1: return rnd(); case 2: return (rnd()&0x800fffffffffffffULL)|((0x3f0+(rnd()&31))<<52);
  default: { double d=(double)((int64_t)(rnd()%2001)-1000); u64 b; memcpy(&b,&d,8); return b; } } }
/* the vregs: number of the register, or -1 and the offset from RBP */
static int phys(int v){ static const int p[]={6,7,8,9,3,1,2,10,11}; return v<9?p[v]:v>=16&&v<20?(int[]){0,12,14,15}[v-16]:-1; }
static u64 ar(char o,u64 a,u64 b){ double x,y; memcpy(&x,&a,8); memcpy(&y,&b,8);
 if(o=='a') __asm__("addsd %1,%0":"+x"(x):"x"(y)); else if(o=='s') __asm__("subsd %1,%0":"+x"(x):"x"(y));
 else if(o=='m') __asm__("mulsd %1,%0":"+x"(x):"x"(y)); else __asm__("divsd %1,%0":"+x"(x):"x"(y)); memcpy(&a,&x,8); return a; }
/* The boxed ops, and the small ones after them.  A new box goes to R12 (`hp`); with the collector on
   ("f-g...") its start bit to the bitmap, both found through the two words at #x10000E00, #x10000E18. */
static u64 hp[16] __attribute__((aligned(16))), hp0[16], bx[2][8] __attribute__((aligned(16))), bx0[2][8], bm[64], bm0[64];
static u64 fr[64], fr0[64];
#define SLOT(v) fr[48-4-((v)-8)]
static u64 getv(int v){ int q=phys(v); return q>=0?in[q]:SLOT(v); }
static void setv(int v,u64 w){ int q=phys(v); if(q>=0) in[q]=w; else SLOT(v)=w; }
static u64 fb(u64 p){ u64 w=0,x; for(int i=0;i<4;i++){ memcpy(&x,(char*)p+7+8*i,8); w=w<<16|((x>>1)&0xffff); } return w; }
static u64 cvtt(u64 a){ __asm__("movq %1,%%xmm0\n cvttsd2si %%xmm0,%0":"=r"(a):"r"(a):"xmm0"); return a; }
static int boxed(const char*nm,u64*a){ static const char*ks[]={"box","itof","fadd","fsub","fmul","fdiv","ftoi","fptoi","fpabs","fpscale"}; int g=0,k; const char*p=nm+2;
 for(k=0;k<10&&strcmp(p,ks[k]);k++); if(k==10&&*p=='g'){ g=1; for(p++,k=0;k<10&&strcmp(p,ks[k]);k++); } if(k==10) return -1;
 int mk=k<6; if(mk&&a[0]==17) return -2;                       /* outside FpOp.ok */
 for(int i=0;i<16;i++){ in[i]=rnd(); hp[i]=rnd(); } for(int i=0;i<64;i++){ fr[i]=rnd(); bm[i]=rnd()&rnd(); } for(int i=0;i<32;i++) xin[i]=dbl();
 for(int j=0;j<2;j++){ u64 w=dbl(); for(int i=0;i<8;i++) bx[j][i]=rnd(); if(rnd()%4) for(int i=0;i<4;i++) bx[j][2+i]=((w>>(48-16*i))&0xffff)<<1; }
 in[5]=(u64)(fr+48); in[12]=(u64)hp; u64 pb=(u64)hp-16*(rnd()%4000); *(u64*)0x10000E00=pb; *(u64*)0x10000E18=(u64)bm;
 if(k>=2&&k<6){ if(a[1]!=17) setv(a[1],(u64)bx[0]+9); if(a[2]!=17) setv(a[2],(u64)bx[1]+9); }
 if(k==6) setv(a[1],(u64)bx[0]+9);
 if(k==9||(k==1&&a[1]!=17&&rnd()%2)) setv(a[1],2*((rnd()%2200)-1100));
 memcpy(fr0,fr,sizeof fr); memcpy(hp0,hp,sizeof hp); memcpy(bx0,bx,sizeof bx); memcpy(bm0,bm,sizeof bm);
 u64 xe[32],re[16],w=0; memcpy(xe,xin,sizeof xe); memcpy(re,in,sizeof re); int rax=0,hi=-1; double x;
 if(k==0) w=xin[2*a[1]+4]; else if(k==1){ x=(double)((int64_t)getv(a[1])>>1); memcpy(&w,&x,8); }
 else if(k<6) w=ar("asmd"[k-2],fb(getv(a[1])),fb(getv(a[2])));
 else if(k==6) w=cvtt(fb(getv(a[1])))<<1; else if(k==7) w=cvtt(xin[2*a[1]+4])<<1;
 else if(k==8){ hi=2*a[0]+5; xe[hi-1]=xin[2*a[1]+4]&~(1ULL<<63); }
 else { hi=2*a[0]+5; xe[hi-1]=ar('m',xin[hi-1],(u64)(((int64_t)getv(a[1])>>1)+1023)<<52); }
 if(mk){ hp0[0]=0x460; for(int i=0;i<4;i++) hp0[2+i]=((w>>(48-16*i))&0xffff)<<1; re[12]+=48; if(g){ u64 b=((u64)hp-pb)>>4; bm0[b/64]|=1ULL<<(b%64); } w=(u64)hp+9; }
 if(k<8){ int q=phys(a[0]); if(q>=0) re[q]=w; else fr0[48-4-(a[0]-8)]=w; rax=q==0; }
 tramp(); int b=0;
 for(int i=0;i<16;i++) if(i!=4&&(i!=0||rax)&&out[i]!=re[i]) b=1;
 for(int i=4;i<32;i++) if(xout[i]!=xe[i]&&i!=hi) b=2;
 if(memcmp(fr,fr0,sizeof fr)||memcmp(hp,hp0,sizeof hp)||memcmp(bx,bx0,sizeof bx)) b=3; if(memcmp(bm,bm0,sizeof bm)) b=5; if(sp0!=sp1) b=4;
 return b; }
/* atomic-xchg, percpu-ref, percpu-set, fence: the GS base at `cpu` */
static unsigned char cpu[65536+8] __attribute__((aligned(16))), cpu0[65536+8]; static u64 wd[4], wd0[4];
static int memop(const char*nm,u64*a){ int k=!strcmp(nm,"f-xchg")?0:!strcmp(nm,"f-cpuref")?1:!strcmp(nm,"f-cpuset")?2:!strcmp(nm,"f-fence")?3:-1; if(k<0) return -1;
 static int once; if(!once++){ syscall(158,0x1001,cpu); for(int i=0;i<sizeof cpu;i++) cpu[i]=rnd()>>17; memcpy(cpu0,cpu,sizeof cpu); }
 for(int i=0;i<16;i++) in[i]=rnd(); for(int i=0;i<64;i++) fr[i]=rnd(); for(int i=0;i<4;i++) wd[i]=rnd(); for(int i=0;i<32;i++) xin[i]=rnd(); in[5]=(u64)(fr+48);
 int off=rnd()%17; if(k==0) setv(a[1],(u64)wd+off);
 memcpy(fr0,fr,sizeof fr); memcpy(wd0,wd,sizeof wd); u64 re[16],w; memcpy(re,in,sizeof re); int d=-1,rax=1;
 if(k==0){ d=a[0]; w=0; memcpy(&w,(char*)wd+off,8); u64 v=getv(a[2]); memcpy((char*)wd0+off,&v,8); rax=0; }
 else if(k==1){ d=a[0]; memcpy(&w,cpu+a[1],8); rax=phys(d)>=0; }
 else if(k==2){ u64 v=getv(a[1]); memcpy(cpu0+a[0],&v,8); rax=phys(a[1])>=0; }
 if(d>=0){ int q=phys(d); if(q>=0) re[q]=w; else fr0[48-4-(d-8)]=w; if(q==0) rax=1; }
 tramp(); int b=0; for(int i=0;i<16;i++) if(i!=4&&(i!=0||rax)&&out[i]!=re[i]) b=1;
 if(memcmp(xin,xout,sizeof xin)) b=2; if(memcmp(fr,fr0,sizeof fr)||memcmp(wd,wd0,sizeof wd)) b=3; if(memcmp(cpu,cpu0,sizeof cpu)) b=5; if(sp0!=sp1) b=4;
 if(b) memcpy(cpu0,cpu,sizeof cpu); return b; }
/* Singles and lanes (templates-lane.txt): vector, boxes and the new box in one arena, so an operand that is
   any of them, or shares a register with another, is run as long as its bytes are in it. */
static u64 mem[128] __attribute__((aligned(16))), mem0[128];
static unsigned tos(u64 a){ unsigned r; __asm__("movq %1,%%xmm0\n cvtsd2ss %%xmm0,%%xmm0\n movd %%xmm0,%0":"=r"(r):"r"(a):"xmm0"); return r; }
static u64 ofs(unsigned a){ u64 r; __asm__("movd %1,%%xmm0\n cvtss2sd %%xmm0,%%xmm0\n movq %%xmm0,%0":"=r"(r):"r"(a):"xmm0"); return r; }
static u64 sqr(u64 a){ __asm__("movq %1,%%xmm0\n sqrtsd %%xmm0,%%xmm0\n movq %%xmm0,%0":"=r"(a):"r"(a):"xmm0"); return a; }
static u64 sgl(void){ double d=(double)((int64_t)(rnd()%4001)-2000)/8; unsigned w=rnd()%2?tos(*(u64*)&d):(unsigned)rnd(); return rnd()<<32|w; }
static int lane(const char*nm,u64*a){ static const char*ks[]={"f32ref","f32set","f32load","f32store","fround32","fsqrt","fpunbox","fplanest","fpdlaneld","fpdlanest"}; int g=0,k; const char*p=nm+2;
 for(k=0;k<10&&strcmp(p,ks[k]);k++); if(k==10&&*p=='g'){ g=1; for(p++,k=0;k<10&&strcmp(p,ks[k]);k++); } if(k==10) return -1;
 int mk=k==2||k==4||k==5, d=-1,o=-1,ix=-1,v=-1,f=-1,bv=-1; if(mk&&a[0]==17) return -2;
 if(k==0||k==2){ d=a[0];o=a[1];ix=a[2]; } else if(k==1){ o=a[0];ix=a[1];v=a[2]; } else if(k==3){ o=a[0];ix=a[1];bv=a[2]; }
 else if(k==4||k==5){ d=a[0];bv=a[1]; } else if(k==6){ f=a[0];bv=a[1]; } else if(k==8){ f=a[0];o=a[1];ix=a[2]; } else { o=a[0];ix=a[1];f=a[2]; }
 if(ix>=0&&(ix==o||ix==bv||(mk&&ix==17))) return -2;
 int four=k!=8&&k!=9; u64*H=mem+4;
 for(int i=0;i<16;i++) in[i]=rnd(); for(int i=0;i<64;i++){ fr[i]=rnd(); bm[i]=rnd()&rnd(); } for(int i=0;i<32;i++) xin[i]=k==7?sgl():dbl();
 for(int i=0;i<128;i++) mem[i]=rnd()%2?rnd():rnd()%2?dbl():sgl()<<32|(unsigned)sgl();
 for(int j=0;j<2;j++){ u64 w=j?dbl():ofs(sgl()); if(rnd()%4==0){ double x=(double)rnd()/3; memcpy(&w,&x,8); } for(int i=0;i<4;i++) mem[16+8*j+2+i]=((w>>(48-16*i))&0xffff)<<1|(rnd()%8==0)|rnd()<<17; }
 in[5]=(u64)(fr+48); in[12]=(u64)H; u64 pb=(u64)H-16*(rnd()%4000); *(u64*)0x10000E00=pb; *(u64*)0x10000E18=(u64)bm;
 if(v>=0) setv(v,rnd()%2?rnd():2*(rnd()&0xffffffff)); if(ix>=0) setv(ix,rnd()%100-(rnd()%4?0:8));
 if(o>=0&&!(mk&&o==17)) setv(o,(u64)(mem+32+2*(rnd()%8))+9); if(bv>=0&&bv!=o&&!(mk&&bv==17)) setv(bv,(u64)(mem+16+8*(rnd()%2))+9);
 u64 V=v>=0?getv(v):0,B=0,L=0; int n=four?4:8; if(bv>=0){ u64 q=getv(bv); if(q+7<(u64)mem||q+39>(u64)(mem+128)) return -3; B=fb(q); }
 if(o>=0){ u64 i=getv(ix); L=getv(o)+(four?(u64)((int64_t)i>>1)<<2:i<<2)+7; if(L<(u64)mem||L+n>(u64)(mem+128)) return -3; }
 memcpy(fr0,fr,sizeof fr); memcpy(mem0,mem,sizeof mem); memcpy(bm0,bm,sizeof bm);
 u64 xe[32],re[16],w=0; memcpy(xe,xin,sizeof xe); memcpy(re,in,sizeof re); int rax=0; unsigned z=0; if(L) memcpy(&z,(void*)L,4);
#define L0 ((char*)mem0+(L-(u64)mem))
 switch(k){ case 0: w=2*(u64)z; break; case 1: z=(int64_t)V>>1; memcpy(L0,&z,4); break; case 2: w=ofs(z); break; case 3: z=tos(B); memcpy(L0,&z,4); break;
  case 4: w=ofs(tos(B)); break; case 5: w=sqr(B); break; case 6: xe[2*f+4]=xe[2*f+4]>>32<<32|tos(B); break;
  case 7: memcpy(L0,xin+2*f+4,4); break; case 8: memcpy(xe+2*f+4,(void*)L,8); xe[2*f+5]=0; break; case 9: memcpy(L0,xin+2*f+4,8); }
 if(mk){ u64*h=mem0+4; h[0]=k==5?0x460:0x464; for(int i=0;i<4;i++) h[2+i]=((w>>(48-16*i))&0xffff)<<1; re[12]+=48; if(g){ u64 b=((u64)H-pb)>>4; bm0[b/64]|=1ULL<<(b%64); } w=(u64)H+9; }
 if(d>=0){ int q=phys(d); if(q>=0) re[q]=w; else fr0[48-4-(d-8)]=w; rax=q==0; }
 tramp(); int b=0; for(int i=0;i<16;i++) if(i!=4&&(i!=0||rax)&&out[i]!=re[i]) b=1;
 for(int i=4;i<32;i++) if(xout[i]!=xe[i]) b=2; if(memcmp(fr,fr0,sizeof fr)||memcmp(mem,mem0,sizeof mem)) b=3; if(memcmp(bm,bm0,sizeof bm)) b=5; if(sp0!=sp1) b=4; return b; }
/* bulk-move, bulk-fill, kernel.  With the collector on ("f-g...") the page has int3 where the shared-store guard is. */
#define AR 20000
static unsigned char ar0[AR], area[AR] __attribute__((aligned(4096))), card[256], card0[256], cr[256]; static int crn; static unsigned char*page;
static int blk(const char*nm,u64*a,int len){ int g=nm[2]=='g', op=!strcmp(nm+2+g,"move")?0:!strcmp(nm+2+g,"fill")?1:!strcmp(nm,"f-kern")?2:-1; if(op<0) return -1;
 int d=-1,di=-1,sr=-1,si=-1,n,val=-1,k,res=-1; if(op==0){ d=a[0];di=a[1];sr=a[2];si=a[3];n=a[4];k=a[5]; } else if(op==1){ d=a[0];di=a[1];n=a[2];val=a[3];k=a[4]; } else { res=a[0];sr=a[1];si=a[2];val=a[3];n=a[4];k=a[5]; }
 int raw=op==0&&(k==2||k==3); int num[4]={di,si,n,val};
 for(int i=0;i<4;i++) if(num[i]>=0&&(num[i]==sr||(num[i]==d&&!raw))) return -2; if(raw&&(d==sr||d==di||d==si||d==n)) return -2;
 for(int i=0;i<16;i++) in[i]=rnd(); for(int i=0;i<64;i++) fr[i]=rnd(); for(int i=0;i<32;i++) xin[i]=rnd(); in[5]=(u64)(fr+48);
 for(int i=0;i<AR;i++) area[i]=rnd()>>23; memset(card,1,sizeof card);
 u64 cnt=rnd()%4?rnd()%40:rnd()%4, I=rnd()%24, J=rnd()%24, V=rnd(); if(op==2&&k==1){ if(rnd()%4==0) cnt=5540+rnd()%6000; V=2*(rnd()%65521<<16|rnd()%65521); }
 if(op==2&&k==0){ V=2*(rnd()&0xffffffff); if(rnd()%8==0) V=(u64)((int64_t)(V<<31)>>31); }
 if(op==2&&k==2) V=2*((rnd()%200)-100);
 u64 D=(u64)area+16*(rnd()%40)+9, Q=(u64)area+16*(rnd()%40)+9; if(raw) D=2*((u64)area+rnd()%600);
 if(di>=0) setv(di,2*I); if(si>=0) setv(si,2*J); if(val>=0) setv(val,V); setv(n,2*cnt); if(d>=0) setv(d,D); if(sr>=0) setv(sr,Q);
 if(di>=0) I=getv(di)/2; if(si>=0) J=getv(si)/2; if(val>=0) V=getv(val); if(sr>=0) Q=getv(sr); if(d>=0) D=getv(d);
 if(op==2&&k==1&&V>>1>>16>=65521) V=0,setv(val,0),J=getv(si)/2;
 cnt=getv(n)/2; if(cnt>12000||I>200||(J>200&&(op!=2||k!=1))||J+cnt>18000) return -3;
 unsigned char*q=(void*)(Q+7),*w=(void*)(D+7); u64 r=0;
 if(op==2){ if(k==0){ int m=rnd()%2?cnt:rnd()%(cnt+1); q+=4*J; for(int i=0;i<m;i++){ unsigned v=(int64_t)V>>1; memcpy(q+4*i,&v,4); } }
  else if(k==1) q+=J; else { q+=8*J; for(u64 i=0;i<cnt;i++) if(rnd()%4){ u64 v=2*((rnd()%400)-200); memcpy(q+8*i,&v,8); } } }
 memcpy(ar0,area,AR); unsigned char*W=0; u64 wl=0;
#define Z(x) (ar0+((unsigned char*)(x)-area))
 if(op==0){ static unsigned char t[AR];
  if(k==0){ q+=8*J; w+=8*I; wl=8*cnt; memcpy(t,Z(q),wl); memcpy(Z(w),t,wl); W=w; }
  else if(k==1){ q+=J; w+=I; memcpy(t,Z(q),cnt); memcpy(Z(w),t,cnt); }
  else if(k==2){ q+=4*J; w=(void*)(D/2+I); for(u64 i=0;i<cnt;i++){ unsigned v; memcpy(&v,Z(q+4*i),4); v&=0xffffff; memcpy(Z(w+4*i),&v,4); } }
  else if(k==3){ q+=J; w=(void*)(D/2+I); if(w>q&&w<q+cnt) return -3; for(u64 i=0;i<cnt;i++) *Z(w+i)=*Z(q+i); }
  else { q+=4*J; w+=I; for(u64 i=0;i<cnt;i++){ unsigned v; memcpy(&v,Z(q+4*i),4); memcpy(Z(w+3*i),&v,3); } } }
 else if(op==1){ if(k==0){ w+=8*I; wl=8*cnt; W=w; for(u64 i=0;i<cnt;i++) memcpy(Z(w+8*i),&V,8); } else memset(Z(w+I),(unsigned char)((int64_t)V>>1),cnt); }
 else if(k==0){ unsigned v=(int64_t)V>>1; while(r<cnt&&!memcmp(Z(q+4*r),&v,4)) r++; }
 else if(k==1){ u64 x=V>>1&0xffff,y=V>>17; for(u64 i=0;i<cnt;i++){ x=(x+*Z(q+i))%65521; y=(y+x)%65521; } r=y<<16|x; }
 else for(u64 i=0;i<cnt;i++){ int64_t v; memcpy(&v,Z(q+8*i),8); v=v<(int64_t)V?-2:v-(int64_t)V; memcpy(Z(q+8*i),&v,8); }
 memcpy(fr0,fr,sizeof fr); memset(card0,1,sizeof card0); u64 re[16]; memcpy(re,in,sizeof re); if(res>=0){ int p=phys(res); if(p>=0) re[p]=2*r; else fr0[48-4-(res-8)]=2*r; }
 u64 org=(u64)area+512*((int)(rnd()%5)-2)+8*(rnd()%3), nc=rnd()%3?100:1+rnd()%4; int none=rnd()%8==0;
 *(u64*)0x10000CE0=none?0:(u64)card; *(u64*)0x10000CE8=org; *(u64*)0x10000CF0=nc; *(u64*)0x10000DB8=rnd()<<32;
 if(g){ memset(page+len+1,0xCC,0x1ff); memcpy(page+len+0x200,cr,crn); if(!none&&W) for(u64 i=0;i<wl;i++){ u64 x=(u64)W+i; if(x>=org&&(x-org)>>9<nc) card0[(x-org)>>9]=0; } }
 tramp(); int b=0; for(int i=0;i<16;i++) if(i!=4&&!(i==0&&op==2&&res!=16)&&out[i]!=re[i]) b=1;
 if(memcmp(xin,xout,sizeof xin)) b=2; if(memcmp(fr,fr0,sizeof fr)||memcmp(area,ar0,AR)) b=3; if(memcmp(card,card0,sizeof card)) b=5; if(sp0!=sp1) b=4; if(flg>>10&1) b=6; return b; }
/* AES in counter mode, GHASH (templates-crypt.txt; Crypt.lean, stepCr), against the plain code here: the S-box by the
   field's inverse, the products bit by bit.  The state, the input and the output at random places of the arena. */
typedef unsigned char u8;
static u8 xt(u8 a){ return a<<1^(a>>7?0x1b:0); } static u8 gm(u8 a,u8 b){ u8 r=0; for(;b;b>>=1,a=xt(a)) if(b&1) r^=a; return r; }
static u8 sbx[256]; static void sbi(void){ for(int a=0;a<256;a++){ int b=0; if(a) for(b=1;gm(a,b)!=1;b++); u8 x=b; sbx[a]=x^(x<<1|x>>7)^(x<<2|x>>6)^(x<<3|x>>5)^(x<<4|x>>4)^0x63; } }
static void enc(const u8*k,int R,u8*x){ u8 t[16]; for(int i=0;i<16;i++) x[i]^=k[i];
 for(int r=1;r<=R;r++){ k+=16; for(int i=0;i<16;i++) t[i]=sbx[x[(i+4*(i%4))%16]]; for(int i=0;i<16;i++){ int c=i&12; x[i]=(r==R?t[i]:gm(t[i],2)^gm(t[c+(i+1)%4],3)^t[c+(i+2)%4]^t[c+(i+3)%4])^k[i]; } } }
static void gfm(u8*y,const u8*h){ u8 z[16]={0},v[16]; memcpy(v,h,16); for(int i=0;i<128;i++){ if(y[i/8]>>(7-i%8)&1) for(int j=0;j<16;j++) z[j]^=v[j]; int l=v[15]&1; for(int j=15;j;j--) v[j]=v[j]>>1|v[j-1]<<7; v[0]>>=1; if(l) v[0]^=0xE1; } memcpy(y,z,16); }
static int crypt_(const char*nm,u64*a){ if(strcmp(nm,"f-crypt")) return -1; if(!sbx[0]) sbi(); int d=a[0],st=a[1],i=a[2],o=a[3],n=a[4],gh=a[5]==4;
 if(n==st||n==i||n==o||st==i||st==o||(i==o&&gh)) return -2;                                 /* in place: i==o */
 for(int k=0;k<16;k++) in[k]=rnd(); for(int k=0;k<64;k++) fr[k]=rnd(); for(int k=0;k<32;k++) xin[k]=rnd(); for(int k=0;k<AR;k++) area[k]=rnd()>>23; in[5]=(u64)(fr+48);
 int R=rnd()%4?10+2*(rnd()%3):2+rnd()%14; u64 len=rnd()%4?rnd()%100:rnd()%1500; if(gh) len=16*(rnd()%5?rnd()%8:rnd()%60);
 u64 s0=(u64)area+rnd()%700, p=(u64)area+4000+rnd()%700, q=rnd()%3?p-rnd()%600:(u64)area+9000+rnd()%700; if(rnd()%3==0) q=p;
 if(rnd()%4==0) q=s0-len>=(u64)area&&s0>=len?s0-len:q;                                   /* up to the state */
 setv(st,s0-7); setv(i,p-7); if(o!=i) setv(o,q-7); else q=p; setv(n,2*(gh?len:16*len+R)+(rnd()&1));
 u8*S=(void*)s0; if(!gh&&rnd()%2) memset(S+12,0xff,4),S[15]-=rnd()%5; if(gh) for(int k=0;k<16;k++) S[32+k]=15-k;
 memcpy(ar0,area,AR); u8*A0=ar0+(s0-(u64)area);
 if(gh){ u8*y=A0+16; for(u64 k=0;k<len;k+=16){ for(int j=0;j<16;j++) y[j]^=((u8*)p)[k+j]; gfm(y,A0); } }
 else { unsigned c=S[12]<<24|S[13]<<16|S[14]<<8|S[15]; u8 b[16]; for(u64 k=0;k<len;k++){ if(k%16==0){ c++; memcpy(b,S,12); b[12]=c>>24; b[13]=c>>16; b[14]=c>>8; b[15]=c; enc(S+16,R,b); } ar0[q-(u64)area+k]=((u8*)p)[k]^b[k%16]; } }
 memcpy(fr0,fr,sizeof fr); u64 re[16]; memcpy(re,in,sizeof re); int h=phys(d); if(h>=0) re[h]=0; else fr0[48-4-(d-8)]=0;
 tramp(); int b=0; for(int k=0;k<16;k++) if(k!=4&&(k||h==0)&&out[k]!=re[k]) b=1;
 if(memcmp(xin,xout,sizeof xin)) b=2; if(memcmp(fr,fr0,sizeof fr)||memcmp(area,ar0,AR)) b=3; if(sp0!=sp1) b=4; if(flg>>10&1) b=6; return b; }
/* sap-new, sap-addr, the frame's address and the small traps (templates-trap.txt; Spec.lean, Tls.lean, Frame.lean, Traps.lean) */
static u64 tab[0x13200/8]; static u64 tsc(void){ unsigned l,h,c; __asm__("rdtscp":"=a"(l),"=d"(h),"=c"(c)); return (u64)h<<32|l; }
static int trapop(const char*nm,u64*a){ static const char*ks[]={"sapnew","gc-sapnew","f-sapaddr","f-frameaddr","f-jitcall","f-hz","f-page","f-gcenter","f-gcleave","f-clock"}; int k;
 for(k=0;k<10&&strcmp(nm,ks[k]);k++); if(k==10) return -1; if(k<2&&a[0]==17) return -2;                       /* outside Op.ok */
 for(int i=0;i<16;i++){ in[i]=rnd(); hp[i]=rnd(); } for(int i=0;i<64;i++){ fr[i]=rnd(); bm[i]=rnd()&rnd(); } for(int i=0;i<4;i++) wd[i]=rnd(); for(int i=0;i<32;i++) xin[i]=rnd();
 in[5]=(u64)(fr+48); if(k<2) in[12]=(u64)hp; u64 pb=(u64)hp-16*(rnd()%4000); u64*const HZ=(void*)0x10000CB8,*const BU=(void*)0x10000FB8,*const TB=(void*)0x10000DA8;
 *(u64*)0x10000E00=pb; *(u64*)0x10000E18=(u64)bm; *HZ=rnd()|1; *BU=((u64)rnd()>>16&~15ULL)|16; *TB=rnd()%2?(u64)tab:0; for(int i=0;i<64;i++) tab[(0x13050-256)/8+i]=rnd(); tab[0x13050/8]=0;
 if(k==2) setv(a[1],(u64)wd+9+8*(rnd()%3)); if(k==4){ in[6]=2*(u64)(page+0x800); memcpy(page+0x800,"\x48\xc7\xc0\x34\x12\0\0\xc3",8); }
 if(k==6&&rnd()%2) in[6]=2*(rnd()%100000);
 memcpy(fr0,fr,sizeof fr); memcpy(hp0,hp,sizeof hp); memcpy(wd0,wd,sizeof wd); memcpy(bm0,bm,sizeof bm); u64 re[16],w=0,hz=*HZ,bu=*BU,tb=*TB,t0=0,t1; memcpy(re,in,sizeof re); int d=-1,rax=1;
 if(k<2){ d=a[0]; hp0[0]=0x116; hp0[1]=getv(a[1]); hp0[2]=hp0[3]=0; re[12]+=32; w=(u64)hp+9; rax=0; if(k==1){ u64 b=((u64)hp-pb)>>4; bm0[b/64]|=1ULL<<(b%64); } }
 else if(k==2){ d=a[0]; memcpy(&w,(void*)(getv(a[1])-1),8); w*=2; rax=0; } else if(k==3){ d=a[0]; w=in[5]; }
 else if(k==4){ rax=0; } else if(k==5) re[0]=hz; else if(k==6){ re[6]=2*bu; bu+=(((int64_t)in[6]>>1)+15)&~15ULL; rax=0; } else if(k<9) re[6]=in[15]; else rax=0;
 if(d>=0){ int q=phys(d); if(q>=0) re[q]=w; else fr0[48-4-(d-8)]=w; if(q==0) rax=1; }
 if(k==4) re[6]=in[6]/2; if(k==9) t0=tsc(); tramp(); int b=0; if(k==9){ t1=tsc(); if(out[0]&1||out[0]/2<t0||out[0]/2>t1) b=7; } if(k==4&&out[0]!=0x1234) b=7;
 for(int i=0;i<16;i++) if(i!=4&&(i!=0||rax)&&out[i]!=re[i]) b=1; if(memcmp(xin,xout,sizeof xin)) b=2; if(sp0!=sp1) b=4; if(memcmp(bm,bm0,sizeof bm)) b=5;
 if(memcmp(fr,fr0,sizeof fr)||memcmp(hp,hp0,sizeof hp)||memcmp(wd,wd0,sizeof wd)||*HZ!=hz||*BU!=bu||*TB!=tb||tab[0x13050/8]) b=3; return b; }
/* the context switches (templates-ctx.txt; Program.lean, saveCtx, resume, restoreCtx) */
static u64 ca[10], ca0[10];
static int ctxop(const char*nm,u64*a){ int k=!strcmp(nm,"f-savectx")?0:!strcmp(nm,"f-restorectx")?1:-1; if(k<0) return -1; int q=a[0], p=phys(q); u64*const LK=(void*)0x10000FC0;
 for(int i=0;i<16;i++) in[i]=rnd(); for(int i=0;i<64;i++) fr[i]=rnd(); for(int i=0;i<10;i++) ca[i]=rnd(); for(int i=0;i<32;i++) xin[i]=rnd(); *LK=rnd()|1; in[5]=(u64)(fr+48); setv(q,(u64)ca);
 int up=1+rnd()%8; if(k==1){ page[0x800]=0xC3; codep=page+0x800; tramp(); codep=page;                 /* where the stack is */
  memcpy(page+0x800,"\x48\x8D\x64\x24\0\xC3",6); page[0x804]=8*up; ca[0]=sp0-8-8*up; ca[5]=(u64)page+0x800; }
 int b=0; for(int way=0;way<2-k;way++){
  memcpy(fr0,fr,sizeof fr); memcpy(ca0,ca,sizeof ca); u64 re[16],lk=*LK; memcpy(re,in,sizeof re);
  if(k==0){ u64 w=way?2:0; if(p>=0) re[p]=w; else fr0[48-4-(q-8)]=w; if(!way){ ca0[3]=in[3]; ca0[7]=in[5]; } }
  else { re[3]=ca[3]; re[5]=ca[7]; re[11]=(u64)ca; re[0]=ca[5]; lk=0; }
  if(way) codep=(void*)ca[5]; tramp(); codep=page;
  if(k==0&&!way){ ca0[0]=sp0-8; ca0[5]=ca[5]; if(ca[5]<=(u64)page||ca[5]>(u64)page+80) return 7; }
  for(int i=0;i<16;i++) if(i!=4&&!(k==0&&i==0&&p!=0)&&!(k==0&&i==11&&p!=11&&!way)&&out[i]!=re[i]) b=1;
  if(memcmp(xin,xout,sizeof xin)) b=2; if(memcmp(fr,fr0,sizeof fr)||memcmp(ca,ca0,sizeof ca)||*LK!=lk) b=3; if(sp0!=sp1) b=4; if(b) break; }
 return b; }
/* cpuid: kind 5, ECX of leaf 1; kind 6, a register of a leaf, bit 16 of the index for bit 31 */
static int idop(const char*nm,u64*a){ if(strcmp(nm,"f-cpuid")) return -1;
 int d=a[0],i=a[2],v=a[3],one=a[5]==5; for(int k=0;k<16;k++) in[k]=rnd(); for(int k=0;k<64;k++) fr[k]=rnd(); for(int k=0;k<32;k++) xin[k]=rnd(); in[5]=(u64)(fr+48);
 setv(i,2*(rnd()%8|(u64)(rnd()%2)<<16)+(rnd()&1)); if(i!=v) setv(v,rnd()%6?2*(rnd()%5)+(rnd()&1):rnd());
 unsigned l=(int64_t)getv(i)>>1, r[4]; int64_t w=(int64_t)getv(v)>>1; if(l&0x10000) l=(l&0xffff)|0x80000000; if(one) l=1,w=2;
 __asm__("cpuid":"=a"(r[0]),"=b"(r[1]),"=c"(r[2]),"=d"(r[3]):"a"(l),"c"(0)); u64 x=2*(u64)r[w>=1&&w<=3?w:0];
 memcpy(fr0,fr,sizeof fr); u64 re[16]; memcpy(re,in,sizeof re); int p=phys(d); if(p>=0) re[p]=x; else fr0[48-4-(d-8)]=x;
 tramp(); int b=0; for(int k=0;k<16;k++) if(k!=4&&(k||p==0)&&out[k]!=re[k]) b=1; if(memcmp(xin,xout,sizeof xin)) b=2; if(memcmp(fr,fr0,sizeof fr)) b=3; if(sp0!=sp1) b=4; return b; }
/* the header reads that leave questions out: kind 1, the tag is 9 (the word may be T); kind 2, an object */
static int hdrop(const char*nm,u64*a){ if(strcmp(nm,"f-hdr")) return -1; int k=a[0],len=a[1],d=a[2],v=a[3]; if(d==19||d==17||v==17) return -2;
 for(int i=0;i<16;i++) in[i]=rnd(); for(int i=0;i<64;i++) fr[i]=rnd(); for(int i=0;i<32;i++) xin[i]=rnd(); for(int i=0;i<8;i++) bx[0][i]=rnd(); in[5]=(u64)(fr+48);
 in[15]=0xDEAD0001; u64 w=(u64)bx[0]+9; int t=k==1&&v!=19&&rnd()%3==0; if(t) w=in[15]+0x1008; setv(v,w); memcpy(bx0,bx,sizeof bx); memcpy(fr0,fr,sizeof fr);
 u64 h=bx[0][0], x=t?0:len?h>>8<<1:(h&0xff)<<1, re[16]; memcpy(re,in,sizeof re); int p=phys(d); if(p>=0) re[p]=x; else fr0[48-4-(d-8)]=x;
 tramp(); int b=0; for(int i=0;i<16;i++) if(i!=4&&(i||p>=0)&&out[i]!=re[i]) b=1; if(memcmp(xin,xout,sizeof xin)) b=2; if(memcmp(fr,fr0,sizeof fr)||memcmp(bx,bx0,sizeof bx)) b=3; if(sp0!=sp1) b=4; return b; }
int main(int ac,char**av){ cpu_set_t one; CPU_ZERO(&one); CPU_SET(sched_getcpu(),&one); sched_setaffinity(0,sizeof one,&one); /* leaf 1 names the CPU */
 FILE*f=fopen(av[1],"r"); int trials=ac>2?atoi(av[2]):8; if(ac>3) s^=(u64)atoi(av[3])*0x9E3779B97F4A7C15ULL;
 page=mmap(0,4096,7,MAP_PRIVATE|MAP_ANONYMOUS,-1,0); codep=page;
 mmap((void*)0x10000000,4096,3,MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED,-1,0);
 static u64 box[8] __attribute__((aligned(16))), box0[8]; static char line[1<<15]; long n=0,runs=0,bad=0,skip=0;
 while(fgets(line,sizeof line,f)) if(!strncmp(line,"f-cardrange :",13)){ int k; unsigned v; for(char*p=line+13;sscanf(p," %2x%n",&v,&k)==1;p+=k) cr[crn++]=v; } rewind(f);
 while(fgets(line,sizeof line,f)){ char*c=strstr(line," :"); char nm[32]; u64 a[6]={0}; if(!c){bad++;continue;} *c=0;
  sscanf(line,"%31s %lu %lu %lu %lu %lu %lu",nm,a,a+1,a+2,a+3,a+4,a+5); int len=0,k; unsigned v; for(char*p=c+2;sscanf(p," %2x%n",&v,&k)==1;p+=k) page[len++]=v; page[len]=0xC3; if(!strcmp(nm,"f-cardrange")) continue;
  { static const char*no[]={"f-clone","f-signals","f-hlt","f-cli","f-sti","f-badtrap","f-collect"}; int k=0; while(k<7&&strcmp(nm,no[k])) k++; if(k<7) continue; } n++; /* systraps.c */
  for(int t=0;t<trials;t++){
   { int b=idop(nm,a); if(b==-1) b=hdrop(nm,a); if(b==-1) b=ctxop(nm,a); if(b==-1) b=trapop(nm,a); if(b==-1) b=blk(nm,a,len); if(b==-1) b=crypt_(nm,a); if(b==-3) continue; if(b==-2){ skip++; break; } if(b<0) b=memop(nm,a); if(b<0) b=boxed(nm,a); if(b==-2) break; if(b<0){ b=lane(nm,a); if(b==-3) continue; if(b==-2){ skip++; break; } } if(b>=0){ runs++; if(b&&bad++<20) printf("BAD %d %s %lu %lu %lu %lu %lu %lu\n",b,nm,a[0],a[1],a[2],a[3],a[4],a[5]); continue; } } runs++;
   for(int i=0;i<16;i++) in[i]=rnd(); for(int i=0;i<64;i++) fr[i]=rnd(); for(int i=0;i<32;i++) xin[i]=dbl();
   for(int i=0;i<8;i++) box[i]=rnd(); in[5]=(u64)(fr+48);
   int un=!strcmp(nm,"f-fpdunbox"), it=!strcmp(nm,"f-fpditof"), cm=!strncmp(nm,"f-fpdl",6)&&strcmp(nm,"f-fpdli");
   if(un){ u64 p=(u64)box+9; int q=phys(a[1]); if(q>=0) in[q]=p; else SLOT(a[1])=p; }
   else if(it&&rnd()%3==0){ u64 w=2*((rnd()%200)-100); int q=phys(a[1]); if(q>=0) in[q]=w; else SLOT(a[1])=w; }
   memcpy(fr0,fr,sizeof fr); memcpy(box0,box,sizeof box);
   u64 src=0; if(un||it){ int q=phys(a[1]); src=q>=0?in[q]:SLOT(a[1]); }
   /* the spec */
   u64 xe[32]; memcpy(xe,xin,sizeof xe); u64 re[16]; memcpy(re,in,sizeof re); int rax=1, hi=1; int d=a[0]+2;
   if(!strcmp(nm,"f-fpmov")){ xe[2*d]=xin[2*a[1]+4]; xe[2*d+1]=xin[2*a[1]+5]; }
   else if(!strcmp(nm,"f-fpdli")){ xe[2*d]=a[1]<<32|a[2]; rax=0; hi=0; }
   else if(it){ double x=(double)((int64_t)src>>1); memcpy(xe+2*d,&x,8); rax=0; hi=0; }
   else if(un){ u64 w=0; for(int i=0;i<4;i++) w=w<<16|((box0[2+i]>>1)&0xffff); xe[2*d]=w; rax=0; hi=0; }
   else if(cm){ double x,y; memcpy(&x,xin+2*a[1]+4,8); memcpy(&y,xin+2*a[2]+4,8); u64 r=2*(nm[6]=='t'?x<y:x<=y); int q=phys(a[0]);
     if(q>=0) re[q]=r; else fr0[48-4-(a[0]-8)]=r; rax=q==0; d=0; }
   else { xe[2*d]=ar(nm[5],xin[2*a[1]+4],xin[2*a[2]+4]); hi=0; }
   tramp(); int b=0;
   for(int i=0;i<16;i++) if(i!=4&&(i!=0||rax)&&out[i]!=re[i]) b=1;
   for(int i=2;i<32;i++) if(i/2!=0&&xout[i]!=xe[i]&&!(i==2*d+1&&!hi)) b=2;   /* a double op's high half is not the spec's */
   if(memcmp(fr,fr0,sizeof fr)||memcmp(box,box0,sizeof box)) b=3; if(sp0!=sp1) b=4;
   if(b){ if(bad++<20) printf("BAD %d %s %lu %lu %lu\n",b,nm,a[0],a[1],a[2]); }
  } }
 printf("%ld templates (%ld skipped), %ld runs, %ld bad\n",n,skip,runs,bad); return bad!=0; }
