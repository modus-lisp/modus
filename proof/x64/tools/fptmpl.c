/* The float templates' bytes (gen/templates-fp.txt and templates-box.txt, from the real translator), and
   the exchange's, the CPU words' and the fence's (templates-mem.txt; Tls.lean, stepT), on this CPU:
   random registers, FP registers, spill slots and boxes in; what the spec (Fp.lean, stepFp) says
   checked after, and everything else unchanged.
   gcc -O1 -no-pie -w -o fptmpl fptmpl.c && ./fptmpl ../gen/templates-fp.txt [TRIALS] [SEED]   exit 0 = all right */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <sys/mman.h>
typedef uint64_t u64;
u64 in[16], out[16]; u64 xin[32] __attribute__((aligned(16))), xout[32] __attribute__((aligned(16)));
void *codep; u64 sp0, sp1;
__asm__(".text\n.globl tramp\ntramp:\n push %rbx\n push %rbp\n push %r12\n push %r13\n push %r14\n push %r15\n"
 " sub $264,%rsp\n mov %rsp,sp0(%rip)\n"
 ".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n movaps xin+16*\\n(%rip),%xmm\\n\n.endr\n"
 " mov in+0(%rip),%rax\n mov in+8(%rip),%rcx\n mov in+16(%rip),%rdx\n mov in+24(%rip),%rbx\n mov in+40(%rip),%rbp\n mov in+48(%rip),%rsi\n mov in+56(%rip),%rdi\n"
 " mov in+64(%rip),%r8\n mov in+72(%rip),%r9\n mov in+80(%rip),%r10\n mov in+88(%rip),%r11\n mov in+96(%rip),%r12\n mov in+104(%rip),%r13\n mov in+112(%rip),%r14\n mov in+120(%rip),%r15\n"
 " call *codep(%rip)\n"
 " mov %rax,out+0(%rip)\n mov %rcx,out+8(%rip)\n mov %rdx,out+16(%rip)\n mov %rbx,out+24(%rip)\n mov %rbp,out+40(%rip)\n mov %rsi,out+48(%rip)\n mov %rdi,out+56(%rip)\n"
 " mov %r8,out+64(%rip)\n mov %r9,out+72(%rip)\n mov %r10,out+80(%rip)\n mov %r11,out+88(%rip)\n mov %r12,out+96(%rip)\n mov %r13,out+104(%rip)\n mov %r14,out+112(%rip)\n mov %r15,out+120(%rip)\n"
 ".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n movaps %xmm\\n,xout+16*\\n(%rip)\n.endr\n"
 " mov %rsp,sp1(%rip)\n add $264,%rsp\n pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rbp\n pop %rbx\n ret\n");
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
int main(int ac,char**av){ FILE*f=fopen(av[1],"r"); int trials=ac>2?atoi(av[2]):8; if(ac>3) s^=(u64)atoi(av[3])*0x9E3779B97F4A7C15ULL;
 unsigned char*page=mmap(0,4096,7,MAP_PRIVATE|MAP_ANONYMOUS,-1,0); codep=page;
 mmap((void*)0x10000000,4096,3,MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED,-1,0);
 static u64 box[8] __attribute__((aligned(16))), box0[8]; static char line[4096]; long n=0,runs=0,bad=0;
 while(fgets(line,sizeof line,f)){ char*c=strstr(line," :"); char nm[32]; u64 a[3]={0,0,0}; if(!c){bad++;continue;} *c=0;
  sscanf(line,"%31s %lu %lu %lu",nm,a,a+1,a+2); int len=0,k; unsigned v; for(char*p=c+2;sscanf(p," %2x%n",&v,&k)==1;p+=k) page[len++]=v; page[len]=0xC3; n++;
  for(int t=0;t<trials;t++){
   { int b=memop(nm,a); if(b<0) b=boxed(nm,a); if(b==-2) break; if(b>=0){ runs++; if(b&&bad++<20) printf("BAD %d %s %lu %lu %lu\n",b,nm,a[0],a[1],a[2]); continue; } } runs++;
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
 printf("%ld templates, %ld runs, %ld bad\n",n,runs,bad); return bad!=0; }
