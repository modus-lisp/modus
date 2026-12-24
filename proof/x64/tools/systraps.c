/* The system-call traps' bytes (Program.lean: sysT, serialT, exitT; Ask.lean: cloneT, sigT) on this CPU and kernel:
   random registers in, the registers out and what the call did checked.
   gcc -no-pie -fno-stack-protector -w -o systraps systraps.c && ./systraps ../gen/templates-ask.txt    (writes f.bin here; exit 0 = all as the spec says) */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <sys/syscall.h>
#include <signal.h>
/* regs by number; 4 (rsp) skipped */
uint64_t in[16], out[16]; void *codep; uint64_t sp0, sp1;
__asm__(".text\n.globl tramp\ntramp:\n push %rbx\n push %rbp\n push %r12\n push %r13\n push %r14\n push %r15\n"
 " sub $8,%rsp\n mov %rsp,sp0(%rip)\n"
 " mov in+0(%rip),%rax\n mov in+8(%rip),%rcx\n mov in+16(%rip),%rdx\n mov in+24(%rip),%rbx\n mov in+40(%rip),%rbp\n mov in+48(%rip),%rsi\n mov in+56(%rip),%rdi\n"
 " mov in+64(%rip),%r8\n mov in+72(%rip),%r9\n mov in+80(%rip),%r10\n mov in+88(%rip),%r11\n mov in+96(%rip),%r12\n mov in+104(%rip),%r13\n mov in+112(%rip),%r14\n mov in+120(%rip),%r15\n"
 " call *codep(%rip)\n"
 " mov %rax,out+0(%rip)\n mov %rcx,out+8(%rip)\n mov %rdx,out+16(%rip)\n mov %rbx,out+24(%rip)\n mov %rbp,out+40(%rip)\n mov %rsi,out+48(%rip)\n mov %rdi,out+56(%rip)\n"
 " mov %r8,out+64(%rip)\n mov %r9,out+72(%rip)\n mov %r10,out+80(%rip)\n mov %r11,out+88(%rip)\n mov %r12,out+96(%rip)\n mov %r13,out+104(%rip)\n mov %r14,out+112(%rip)\n mov %r15,out+120(%rip)\n"
 " mov %rsp,sp1(%rip)\n add $8,%rsp\n pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rbp\n pop %rbx\n ret\n");
void tramp(void);
/* serial, three, six, mapS, raw, exit */
static const char *H[6]={
 "565752488b44241048d1f88844241048c7c701000000488d74241048c7c20100000048c7c0010000005141530f05415b595a5f5e",
 "565752415041514889f048d1f848d1ff4c89c648d1fe4c89ca48d1fa41524531d24531c04531c95141530f05415b59415a4801c04889c6415941585a5f4883c408",
 "5657415041515241524889f04c89c64989da4989c84c87ca48d1f848d1ff48d1fe48d1fa49d1fa49d1f849d1f95141530f05415b594801c04889c6415a5a415941585f4883c408",
 "57524150415141524153b8090000004831ff48d1feba0300000041ba2100000049c7c0ffffffff4d31c95141530f05415b594801c04889c6415b415a415941585a5f",
 "5752415041514889f048d1f84c89c64c89ca41524531d24531c04531c95141530f05415b59415a4889c6415941585a5f",
 "4889f748d1ff48c7c0e70000000f05"};
static int bad=0;
static unsigned char *page;
static void load(const char *hex){ int n=0; for(const char*p=hex;*p;p+=2){ unsigned v; sscanf(p,"%2x",&v); page[n++]=v; } page[n]=0xC3; }
static void rnd(void){ for(int i=0;i<16;i++) in[i]=((uint64_t)random()<<33)^((uint64_t)random()<<11)^random(); }
static void same(const char*nm,int skip0){ for(int i=0;i<16;i++){ if(i==4||i==0||i==6) continue; if(in[i]!=out[i]){bad++;printf("BAD %s r%d %lx %lx\n",nm,i,in[i],out[i]);} }
  if(sp0!=sp1){bad++;printf("BAD %s rsp\n",nm);} }
#define CK(c) do{ if(!(c)){bad++;printf("BAD line %d\n",__LINE__);} else ok++; }while(0)
/* arch_prctl(op, w) through the trap; the bases before and after.  No libc call while FS is moved. */
static long prctl_(long c,void*a){ long r; __asm__ volatile("syscall":"=a"(r):"0"(158L),"D"(c),"S"(a):"rcx","r11","memory"); return r; }
static uint64_t b0[2],b1[2];
static void __attribute__((noinline)) setb(uint64_t op,uint64_t w){
  prctl_(0x1003,&b0[0]); prctl_(0x1004,&b0[1]);
  in[6]=2*158; in[7]=2*op; in[8]=2*w; tramp();
  prctl_(0x1003,&b1[0]); prctl_(0x1004,&b1[1]); prctl_(0x1002,(void*)b0[0]); prctl_(0x1001,(void*)b0[1]); }
/* the bytes of a template by its name, from the file */
static void loadt(const char*file,const char*nm){ FILE*f=fopen(file,"r"); static char l[1<<16]; int n=0,k=strlen(nm);
  while(f&&fgets(l,sizeof l,f)) if(!strncmp(l,nm,k)&&l[k]==' '){ unsigned v; int j; for(char*p=strchr(l,':')+1;sscanf(p," %2x%n",&v,&j)==1;p+=j) page[n++]=v; }
  if(!n){ bad++; printf("BAD no %s\n",nm); } page[n]=0xC3; }
int main(int ac,char**av){ int ok=0;
 page=mmap(0,8192,7,MAP_PRIVATE|MAP_ANONYMOUS,-1,0); codep=page;
 
 int fd=open("f.bin",O_RDWR|O_CREAT|O_TRUNC,0600); static char buf[8192],rb[64]; for(int i=0;i<8192;i++) buf[i]=i*7+i/256; write(fd,buf,8192);
 load(H[1]); /* three */
 for(int k=0;k<20;k++){ rnd(); in[6]=2*SYS_pread64; in[7]=2*fd; in[8]=(uint64_t)rb*2; in[9]=2*(k+1); memset(rb,0,64); tramp(); same("three",0); CK(out[0]==2*(k+1)&&out[6]==out[0]); CK(!memcmp(rb,buf,k+1)&&rb[k+1]==0); }
 rnd(); in[6]=2*SYS_close; in[7]=2*999; tramp(); same("three-err",0); CK((int64_t)out[6]==2*-9);
 /* the bases: the one asked for set and the other kept, or on an address that is none both kept (Kernel.lean: Bases.after) */
 for(int k=0;k<200;k++){ int g=k&1, e=(k>>1)%8==7; uint64_t w=e? 0x0800000000000000ULL+k : ((uint64_t)random()<<16)&0x7fffffffffffULL;
   rnd(); setb(g?0x1001:0x1002,w); same("bases",0); CK(out[0]==out[6]); CK(e? (int64_t)out[0]==-2 : out[0]==0);
   CK(b1[g]==(e?b0[g]:w)); CK(b1[!g]==b0[!g]); }
 load(H[2]); /* six: mmap(0,4096,PROT_READ,MAP_SHARED,fd,4096) */
 { rnd(); in[6]=2*SYS_mmap; in[7]=0; in[8]=2*4096; in[9]=2*PROT_READ; in[3]=2*MAP_SHARED; in[1]=2*fd; in[2]=2*4096; tramp(); same("six",0); CK(out[0]==out[6]); char*p=(char*)(out[0]>>1); CK((int64_t)out[0]>0&&!memcmp(p,buf+4096,4096)); }
 load(H[3]); /* mapS */
 { rnd(); in[6]=2*8192; tramp(); same("mapS",0); CK(out[0]==out[6]); char*p=(char*)(out[0]>>1); CK((int64_t)out[0]>0); p[8191]=5; if(!fork()){p[1]=77;_exit(0);} wait(0); CK(p[1]==77&&p[0]==0); }
 load(H[4]); /* raw */
 { rnd(); in[6]=2*SYS_pread64; in[7]=fd; in[8]=(uint64_t)rb; in[9]=33; memset(rb,0,64); tramp(); same("raw",0); CK(out[0]==33&&out[6]==33&&!memcmp(rb,buf,33)); }
 load(H[0]); /* serial, stdout a pipe */
 { int p[2]; pipe(p); int o=dup(1); fflush(stdout); for(int k=0;k<256;k++){ rnd(); in[6]=(in[6]&~0x1ffULL)|(2*k); dup2(p[1],1); tramp(); dup2(o,1); same("serial",0); unsigned char c; read(p[0],&c,1); CK(c==k); CK(out[0]==1); CK(out[6]==((in[6]&~0xffULL)|k)); } }
 load(H[5]); /* exit */
 for(int k=0;k<5;k++){ int st; if(!fork()){ rnd(); in[6]=2*(40+k); tramp(); _exit(1);} wait(&st); CK(WIFEXITED(st)&&WEXITSTATUS(st)==40+k); }
loadt(av[1],"f-clone");
 { volatile uint64_t*const W=mmap((void*)0x10005000,4096,3,MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED,-1,0); static unsigned char ch[]=   /* the thread: its FS base, RSP and RBP */
   "\xBF\x03\x10\0\0\xBE\0\x51\0\x10\xB8\x9E\0\0\0\x0F\x05\x48\x89\x24\x25\x08\x51\0\x10\x48\x89\x2C\x25\x10\x51\0\x10\xC3";
   unsigned char*c=page+4096; memcpy(c,ch,sizeof ch); char*st=mmap(0,65536,3,MAP_PRIVATE|MAP_ANONYMOUS,-1,0); static uint64_t tls[8], fs0; syscall(SYS_arch_prctl,0x1003,&fs0); /* no window: the parent's FS */
   for(int k=0;k<100;k++){ volatile uint32_t*tid=(void*)(W+0x200/8+k%8); uint64_t w=k&1?(uint64_t)tls:0, top=(uint64_t)st+65536-16*(k%9); W[0x100/8]=W[0x108/8]=W[0x110/8]=77; W[0x20/8]=w; *tid=0;
     rnd(); in[6]=2*(uint64_t)c; in[7]=2*top; in[8]=2*(uint64_t)tid; tramp();
     for(int i=0;i<16;i++) if(i!=4&&i!=0&&i!=6&&i!=1&&i!=11) CK(in[i]==out[i]); CK(sp0==sp1); CK(out[0]==out[6]&&(int64_t)out[0]>0&&!(out[0]&1));
     for(int j=0;j<2000000&&*tid;j++) usleep(1); CK(*tid==0); /* it has ended */
     CK(W[0x100/8]==(w?w:fs0)&&W[0x108/8]==top-8&&W[0x110/8]==0); CK(W[0x20/8]==w); }
   rnd(); in[6]=2*(uint64_t)c; in[7]=2*((uint64_t)st+65536); in[8]=2*0x4000; tramp(); /* a bad word for the number: the thread starts all the same, or an error */
   CK(out[0]==out[6]); usleep(1000); }
 loadt(av[1],"f-signals");
 for(int k=0;k<20;k++){ int st; fflush(stdout); if(!fork()){ bad=0; rnd(); tramp(); same("signals",0); CK(out[6]==in[15]);
     int nr[4]={11,7,8,4}; for(int j=0;j<4;j++){ uint64_t a[4]={0}; syscall(SYS_rt_sigaction,nr[j],0,a,8); CK(a[0]==(uint64_t)page+5&&a[1]==0x4C000004&&a[2]==(uint64_t)page+5+3094&&a[3]==0); }
     uint64_t ss[3]; syscall(SYS_sigaltstack,0,ss); CK(ss[0]&&!(ss[0]&4095)&&(int)ss[1]==0&&ss[2]==0x10000); ((volatile char*)ss[0])[65535]=1; _exit(bad!=0); }
   wait(&st); CK(WIFEXITED(st)&&WEXITSTATUS(st)==0); }
 /* the four instructions that end a run: refused, each with a signal */
 { static const char*nm[]={"f-hlt","f-cli","f-sti","f-badtrap"}; for(int k=0;k<4;k++){ int st; loadt(av[1],nm[k]); fflush(stdout); if(!fork()){ rnd(); tramp(); _exit(1); } wait(&st); CK(WIFSIGNALED(st)&&WTERMSIG(st)==SIGSEGV); } }
 printf("%d checks ok, %d bad\n",ok,bad); return bad; }
