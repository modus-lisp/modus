/* x64-early.c -- two routines for a bare x64 kernel's first moments, one position independent
   blob (boot-x64.lisp *X64-EARLY-CODE*; built by x64-early.sh).  Offset 0: EARLY, offset 8: PANIC.

   EARLY, called once the stack is set, before anything is trusted: bus mastering off for every USB
   controller and wireless card (a firmware's schedules and rings go on being written after
   ExitBootServices, into memory that is ours by then; our drivers turn it on again), then the
   kernel at 0x100000 compared with the copy in the loaded image it came from, and put right.

   PANIC, jumped to by the fault ISR when no handler is armed, RSP at the interrupt frame and RAX the
   error code: registers, code bytes, stack, kernel damage, memory map and PCI, in text, then HLT.

   Low words, all at 0x1D200: +0 the kernel's source (u64), +8 its bytes, +C magic (the stub's);
   +10 PANIC's address (the entry's); +18 damaged dwords, +1C devices quieted, +20 the first ones. */
typedef unsigned long long u64; typedef unsigned int u32; typedef unsigned short u16; typedef unsigned char u8;
#define V32(a) (*(volatile u32*)(u64)(a))
#define V64(a) (*(volatile u64*)(u64)(a))
#define W 0x1D200
#define MAGIC 0x4B535243
__asm__(".globl start\n.section .start,\"ax\"\nstart:\n jmp early\n .byte 0x66,0x90,0x90\n"
        "panic:\n push %rax\n push %r15\n push %r14\n push %r13\n push %r12\n push %r11\n push %r10\n push %r9\n push %r8\n"
        " push %rdi\n push %rsi\n push %rbp\n push %rbx\n push %rdx\n push %rcx\n cld\n mov %rsp,%rdi\n and $-16,%rsp\n call cpanic\n"
        "1: hlt\n jmp 1b\n.text\n");
static const u8 font[95][8] = {
#include "font.h"
};
static inline void outl(u16 p,u32 v){ __asm__ volatile("outl %0,%1"::"a"(v),"Nd"(p)); }
static inline u32 inl(u16 p){ u32 v; __asm__ volatile("inl %1,%0":"=a"(v):"Nd"(p)); return v; }
static inline void outb(u16 p,u8 v){ __asm__ volatile("outb %0,%1"::"a"(v),"Nd"(p)); }
static inline u8 inb(u16 p){ u8 v; __asm__ volatile("inb %1,%0":"=a"(v):"Nd"(p)); return v; }
static inline u64 tsc(void){ u32 a,d; __asm__ volatile("rdtsc":"=a"(a),"=d"(d)); return ((u64)d<<32)|a; }
static u32 cfg(u32 b,u32 d,u32 f,u32 r){ outl(0xCF8,0x80000000u|b<<16|d<<11|f<<8|r); return inl(0xCFC); }
struct con { u32 *fb; u32 pitch, w, h, x, y, left, scale, fg; };
static void nl(struct con *c){ c->x = c->left; c->y += 8*c->scale+2; }
static void ch(struct con *c, u8 k){
  u32 s=c->scale; outb(0x3F8,k);
  if (c->fb && k>=32 && k<127 && c->y+8*s<=c->h && c->x+8*s<=c->w)
    for (u32 r=0;r<8*s;r++){ u32 *p=c->fb+(u64)(c->y+r)*c->pitch+c->x; u8 m=font[k-32][r/s];
      for (u32 i=0;i<8*s;i++) p[i] = (m & (0x80>>(i/s))) ? c->fg : 0; }
  c->x += 8*s; }
static void str(struct con *c,const char *t){ for (;*t;t++){ if (*t=='\n'){ outb(0x3F8,10); nl(c);} else ch(c,*t);} }
static void hex(struct con *c,u64 v,int n){ while(n--) ch(c,"0123456789abcdef"[(v>>(4*n))&15]); }
static void fld(struct con *c,const char *t,u64 v,int n){ ch(c,' '); str(c,t); hex(c,v,n); }
static void con_init(struct con *c,u32 y){
  u64 fb=V64(0x1B000)>>1; u32 p=V32(0x1B0D0);
  c->pitch = p ? p : V32(0x1B008); c->w=V32(0x1B024); c->h=V32(0x1B028);
  c->fb = (V32(0x1B020)==1 && fb>=0x100000 && fb<0x100000000ULL && c->pitch>=c->w && c->w>=640) ? (u32*)fb : 0;
  c->scale = 1; c->fg=0xFFFFFF; c->left=8; c->x=8; c->y=y; }
static int have_src(void){ u64 s=V64(W); u32 n=V32(W+8);
  return V32(W+12)==MAGIC && s>=0x1000 && s<0x100000000ULL && n>4096 && n<0x10000000; }
/* dwords that differ from the source; the first N to OUT as address, found, wanted; FIX puts them right */
static u32 damage(u32 *out,u32 n,int fix){
  volatile u32 *a=(volatile u32*)0x100000; const u32 *b=(const u32*)V64(W); u32 c=0;
  for (u32 i=0,e=V32(W+8)/4;i<e;i++){ u32 g=a[i]; if (g!=b[i]){
      if (c<n){ out[3*c]=0x100000+4*i; out[3*c+1]=g; out[3*c+2]=b[i]; } c++; if (fix) a[i]=b[i]; } }
  return c; }
static void show(struct con *c,const u32 *o,u32 n){
  for (u32 i=0;i<n;i++){ if (i&&!(i%4)) nl(c); hex(c,o[3*i],8); ch(c,':'); hex(c,o[3*i+1],8); ch(c,'/'); hex(c,o[3*i+2],8); str(c,"  "); } nl(c); }
void early(void){
  u32 q=0;
  for (u32 b=0;b<256;b++) for (u32 d=0;d<32;d++) for (u32 f=0;f<8;f++){
    u32 id=cfg(b,d,f,0); if (id==0xFFFFFFFF||!id){ if(!f) break; continue; }
    u32 cl=cfg(b,d,f,8)>>16;
    if (cl==0x0C03||cl==0x0280){ u32 cmd=cfg(b,d,f,4); if (cmd&4){ cfg(b,d,f,4); outl(0xCFC,cmd&0xFFFB); q++; } }
    if (!f && !(cfg(b,d,f,12)&0x800000)) break; }
  V32(W+0x1C)=q; V32(W+0x18)=0;
  u64 t=tsc(); while (tsc()-t<20000000) ;                       /* what was in flight lands */
  if (have_src()){
    u32 o[24]; u32 n=damage(o,8,1); V32(W+0x18)=n;
    for (u32 i=0;i<24;i++) V32(W+0x20+4*i)= i<3*n ? o[i] : 0;
    if (n){ struct con c; con_init(&c,30); str(&c,"kernel: "); hex(&c,n,8); str(&c," words written over after the copy (at:found/wanted), put right:\n"); show(&c,o,n<8?n:8); } } }
void cpanic(u64 *r){
  struct con c; con_init(&c,30); u64 *f=r+15;                    /* f: RIP CS RFLAGS RSP SS */
  if (c.fb) for (u32 y=28;y<c.h;y++) for (u32 x=0;x<c.w;x++) c.fb[(u64)y*c.pitch+x]=0;
  u64 cr2,cr3,cr0,cr4; __asm__ volatile("mov %%cr2,%0\n mov %%cr3,%1\n mov %%cr0,%2\n mov %%cr4,%3":"=r"(cr2),"=r"(cr3),"=r"(cr0),"=r"(cr4));
  c.fg=0xFFFF00; str(&c,"MODUS: a fault with no handler (error is stale for an illegal instruction)\n"); c.fg=0xFFFFFF;
  fld(&c,"rip ",f[0],16); fld(&c,"error ",r[14],16); fld(&c,"cs ",f[1],4); fld(&c,"rflags ",f[2],8); fld(&c,"rsp ",f[3],16); fld(&c,"ss ",f[4],4); nl(&c);
  fld(&c,"cr2 ",cr2,16); fld(&c,"cr3 ",cr3,8); fld(&c,"cr0 ",cr0,8); fld(&c,"cr4 ",cr4,8); nl(&c);
  fld(&c,"rbx ",r[2],16); fld(&c,"rdx ",r[1],16); fld(&c,"rsi ",r[4],16); fld(&c,"rdi ",r[5],16); nl(&c);
  fld(&c,"rbp ",r[3],16); fld(&c,"r8  ",r[6],16); fld(&c,"r9  ",r[7],16); fld(&c,"r10 ",r[8],16); nl(&c);
  fld(&c,"r11 ",r[9],16); fld(&c,"r12 ",r[10],16); fld(&c,"r13 ",r[11],16); fld(&c,"r14 ",r[12],16); nl(&c);
  u64 ip=f[0]; str(&c,"code from rip-32:\n");
  if (ip>=0x1000 && ip<0xFFFFF000ULL) for (u32 k=0;k<64;k++){ if (k==32){ nl(&c); } ch(&c,' '); hex(&c,*(volatile u8*)(ip-32+k),2); } nl(&c);
  u64 sp=f[3]; str(&c,"stack:\n");
  if (sp>=0x1000 && sp<0xFFFFF000ULL) for (u32 k=0;k<24;k++){ if (k&&!(k%6)) nl(&c); ch(&c,' '); hex(&c,V64(sp+8*k),16); } nl(&c);
  str(&c,"quieted"); hex(&c,V32(W+0x1C),2); str(&c," damage at entry "); hex(&c,V32(W+0x18),8); nl(&c);
  if (V32(W+0x18)){ u32 o[24]; for (u32 i=0;i<24;i++) o[i]=V32(W+0x20+4*i); show(&c,o,V32(W+0x18)<8?V32(W+0x18):8); }
  if (have_src()){ u32 o[48]; u32 n=damage(o,16,0); str(&c,"damage now "); hex(&c,n,8); nl(&c); show(&c,o,n<16?n:16); } else str(&c,"no kernel source to compare\n");
  str(&c,"heap block:"); for (u32 k=0;k<11;k++){ if (k==6) nl(&c); ch(&c,' '); hex(&c,V64(0x6F000+8*k),10); } nl(&c);
  fld(&c,"ebs tries ",V32(0x1B0C0),4); fld(&c,"status ",V64(0x70018),16); u64 mb=V64(0x70000), ds=V64(0x70008); fld(&c,"map ",mb,8); fld(&c,"desc ",ds,4); nl(&c);
  if (ds>=40 && ds<256 && mb<65536){ u32 k=0; u64 s=0,e=0; u32 ty=99;
    for (u64 o=0;;o+=ds){ u64 a=0,z=0; u32 t=98; if (o+ds<=mb){ u64 d=0x70020+o; t=V32(d); a=V64(d+8); z=a+(V64(d+24)<<12); }
      if (t==ty && a==e) { e=z; continue; }
      if (ty<98 && (ty!=7 || e-s>=0x1000000)){ if (k && !(k%5)) nl(&c); hex(&c,ty,1); ch(&c,':'); hex(&c,s,9); ch(&c,'-'); hex(&c,e,9); str(&c,"  "); k++; }
      ty=t; s=a; e=z; if (t==98) break; } nl(&c); }
  u32 k=0; for (u32 b=0;b<256;b++) for (u32 d=0;d<32;d++) for (u32 fn=0;fn<8;fn++){
    u32 id=cfg(b,d,fn,0); if (id==0xFFFFFFFF||!id){ if(!fn) break; continue; }
    u32 cl=cfg(b,d,fn,8)>>16; if (k&&!(k%5)) nl(&c);
    hex(&c,b,2); ch(&c,'.'); hex(&c,d,2); ch(&c,'.'); hex(&c,fn,1); ch(&c,' '); hex(&c,id&0xFFFF,4); ch(&c,':'); hex(&c,id>>16,4); ch(&c,' '); hex(&c,cl,4); ch(&c,' '); hex(&c,cfg(b,d,fn,4)&0xFFFF,4); str(&c,"  "); k++;
    if (!fn && !(cfg(b,d,fn,12)&0x800000)) break; } nl(&c);
  str(&c,"that is all; power off with the button\n"); }
