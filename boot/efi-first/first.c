/* first.c -- BOOTX64.EFI for a desk whose kernel image is large: the firmware loads this, and this
   loads \MODUS.EFI (the UEFI stub and the kernel, boot-uefi-x64.lisp) by the file protocol, a
   megabyte at a time, and starts it.

   WHY: two Apple firmwares (a MacBookAir3,1 and a MacBookPro of 2009) answered success for a
   36.7 MB BOOTX64.EFI and left its end unread: the kernel's first call went into 0xFF on one and
   into leftover bytes on the other.  Nothing here trusts a size the firmware only says: \MODUS.SUM
   (sums.py) has a check word for each megabyte of both files, and a block that differs is said.

   \CORE.BIN is read by the stub, through the same file system.  OpenVolume and Open are wrapped so
   that its one 160 MB Read becomes 1 MB ones, checked the same way. */
typedef unsigned long long u64; typedef unsigned int u32; typedef unsigned short u16; typedef unsigned char u8; typedef u64 st;
#define API __attribute__((ms_abi))
#define F(p,off) (*(void**)((u8*)(p)+(off)))
#define MB 0x100000ULL
typedef struct { u32 a; u16 b, c; u8 d[8]; } guid;
static guid LI  = {0x5B1B31A1,0x9562,0x11d2,{0x8E,0x3F,0x00,0xA0,0xC9,0x69,0x72,0x3B}};
static guid SFS = {0x964E5B22,0x6459,0x11D2,{0x8E,0x39,0x00,0xA0,0xC9,0x69,0x72,0x3B}};
static guid CCG = {0xF42F7782,0x012E,0x4C12,{0x99,0x56,0x49,0xF9,0x43,0x04,0xF7,0x21}};
static guid DP  = {0x09576E91,0x6D3F,0x11D2,{0x8E,0x39,0x00,0xA0,0xC9,0x69,0x72,0x3B}};
typedef st (API *f1)(void*); typedef st (API *f2)(void*,void*); typedef st (API *f3)(void*,void*,void*);
typedef st (API *fpos)(void*,u64); typedef st (API *frd)(void*,u64*,void*);
typedef st (API *fop)(void*,void*,const u16*,u64,u64);
typedef st (API *fpg)(u64,u64,u64,u64*); typedef st (API *fli)(u64,void*,void*,void*,u64,void**);
static void *bs, *out;
static void say(const u16 *s) { ((f2)F(out,8))(out,(void*)s); }
static void num(u64 v) { u16 b[24]; int i=23; b[i]=0; do b[--i]='0'+v%10; while (v/=10); say(b+i); }
static void hex(u64 v) { u16 b[20]; int i=19; b[i]=0; do { int d=v&15; b[--i]=d<10?'0'+d:'a'+d-10; } while (v>>=4); say(b+i); }
static void fail(const u16 *what, u64 s) { say(u"first: "); say(what); say(u" failed: "); hex(s); say(u"\r\n"); ((f1)F(bs,248))((void*)20000000ULL); }
static u32 sum[1024], nsum, *msum, *csum, mn, cn; static u64 msize, csize;
static u32 block(const u8 *p, u64 n) { u32 s=0x4D4F4455; for (u64 i=0;i+4<=n;i+=4) s=((s<<5)|(s>>27))^*(const u32*)(p+i); for (u64 i=n&~3ULL;i<n;i++) s=((s<<5)|(s>>27))^p[i]; return s; }
/* N bytes at P against the words S: the bad blocks are said */
static u32 check(const u16 *name, const u8 *p, u64 n, const u32 *s, u32 k, u64 want) {
  u32 bad=0, first=0, b=0;
  for (u64 o=0;o<n;o+=MB,b++) { u64 l = n-o<MB ? n-o : MB; if (b>=k || block(p+o,l)!=s[b]) { if (!bad) first=b; bad++; } }
  say(u"first: "); say(name); say(u" "); num(n); say(u" bytes, "); num(b); say(u" blocks, ");
  if (n!=want) { say(u"SIZE SHOULD BE "); num(want); say(u", "); }
  if (bad) { num(bad); say(u" BAD, the first is "); num(first); } else say(u"all good"); say(u"\r\n");
  return bad; }
/* N bytes to P, a megabyte at a time, and never by the firmware to an address past 4 GB: those pieces
   go through a buffer below it.  A ThinkPad T420's BIOS drives its SATA disk (in IDE mode) with 32-bit
   DMA and does not check: a read to 0x100000000, where the stub puts the core when its own address
   is taken, went to address 0, over the firmware itself, and the machine hung.  (Its USB disks are fine.) */
#define G4 0x100000000ULL
static st pieces(frd rd, void *f, u64 *n, u8 *p) {
  static u8 *low; u64 want=*n, got=0; st s=0;
  while (got<want) { u64 l=want-got<MB?want-got:MB; u8 *d=p+got; int up=(u64)d+l>G4;
    if (up && !low) { u64 at=0xFFFFF000ULL; if ((s=((fpg)F(bs,40))(1,2,MB>>12,&at))) break; low=(u8*)at; }
    s=rd(f,&l,up?low:d); if (s||!l) break;
    if (up) { u8 *q=low; u64 c=l; __asm__ volatile("cld; rep movsb":"+D"(d),"+S"(q),"+c"(c)::"memory"); }
    got+=l; }
  *n=got; return s; }
#ifdef LOW32
/* A test's firmware: as that BIOS, a read past 4 GB lands 4 GB lower. */
static frd true_read;
static API st low32_read(void *f, u64 *n, void *p) { if ((u64)p>=G4) say(u"LOW32: a read past 4 GB wraps\r\n"); return true_read(f,n,(void*)((u64)p&(G4-1))); }
#endif
static void *ST; static u8 slot, trying, good;
/* a version being tried that is not whole: start again, which starts the good one */
static void restart(void) { typedef void (API *frs)(u32,st,u64,void*);
  say(u"first: the new version is not whole: starting the old one\r\n"); ((f1)F(bs,248))((void*)3000000ULL);
  ((frs)F(F(ST,88),104))(0,0,0,0); for (;;) ; }
static st (API *real_vol)(void*,void**); static fop real_open; static frd real_read;
static API st my_read(void *f, u64 *n, void *p) {
  u64 want=*n; st s=pieces(real_read,f,n,p);
  if (want>=MB && csize && check(u"\\CORE.BIN",p,*n,csum,cn,csize) && trying) restart();
  return s; }
/* TWO VERSIONS (vessel src/pc-update.lisp): \SLOT.BIN, one sector: "SLOT", the good one (1 or 2), the
   one to try (1, 2 or 0).  Version 2 is \MODUS2.EFI, \MODUS2.SUM and \CORE2.BIN.  A try is cleared
   on the disk BEFORE it starts, so a version that hangs is gone at the next start; one that is not
   whole here is not started.  No \SLOT.BIN: version 1, as ever. */
static void slots(void *root) {
  void *f=0; static u8 b[512]; u64 n=512, z=0;
  if (((fop)F(root,8))(root,&f,u"\\SLOT.BIN",3,0)) return;
  if (!((frd)F(f,32))(f,&n,b) && n==512 && *(u32*)b==0x544F4C53 && b[4]>=1 && b[4]<=2) {
    slot=good=b[4];
    if ((b[5]==1||b[5]==2) && b[5]!=good) { u8 t=b[5]; b[5]=0; n=512;
      if (!((fpos)F(f,56))(f,z) && !((frd)F(f,40))(f,&n,b) && n==512 && !((f1)F(f,80))(f)) { slot=t; trying=1; }
      else say(u"first: \\SLOT.BIN could not be written: the new version is not tried\r\n"); }
    say(u"first: version "); num(slot); say(trying ? u", a try\r\n" : u"\r\n"); }
  ((f1)F(f,16))(f); }
static int same(const u16 *a, const u16 *b) { while (*a && *a==*b) a++,b++; return *a==*b; }
static API st my_open(void *d, void **f, const u16 *name, u64 mode, u64 attr) {
  if (slot==2 && (same(name,u"\\CORE.BIN") || same(name,u"CORE.BIN"))) name=u"\\CORE2.BIN";
  st s=real_open(d,f,name,mode,attr);
  if (!s && *f && F(*f,32)!=(void*)my_read) { real_read=(frd)F(*f,32); F(*f,32)=(void*)my_read;
#ifdef LOW32
    true_read=real_read; real_read=low32_read;
#endif
  }
  return s; }
static API st my_vol(void *sfs, void **root) {
  st s=real_vol(sfs,root);
  if (!s && *root && F(*root,8)!=(void*)my_open) { real_open=(fop)F(*root,8); F(*root,8)=(void*)my_open; }
  return s; }
static u64 room=~0ULL;                 /* what one_file may still take: \MEDIA's files share a budget */
static st slurp(void *root, const u16 *name, u8 **p, u64 *n) {
  void *f=0; st s=((fop)F(root,8))(root,&f,name,1,0); if (s) return s;
  if ((s=((fpos)F(f,56))(f,~0ULL))) return s;
  u64 z=0; if ((s=((f2)F(f,48))(f,&z))) return s;
  if (z>room) { ((f1)F(f,16))(f); return 0x8000000000000009ULL; }
  if ((s=((fpos)F(f,56))(f,0))) return s;
  u64 at=0xFFFFF000ULL; if ((s=((fpg)F(bs,40))(1,2,(z+4095)>>12,&at))) return s;
  *p=(u8*)at; *n=z; s=pieces((frd)F(f,32),f,n,*p); ((f1)F(f,16))(f);
  return s ? s : *n==z ? 0 : 0x8000000000000019ULL; }
/* THE CARD'S OWN FILES, for the desk (vessel src/pc-files.lisp): \CONFIG.TXT, \PEAS\*.PEA and \MEDIA\*
   (Media's folder, up to MEDIA_ROOM bytes in all: the desk drives no disk on most machines), read
   here because the firmware can read the disk it booted from on every machine and the desk on few.
   Each is in pages of its own (EfiLoaderData: the kernel's heap keeps off it).  The table: "MODUSFIL",
   the count (u64), then at +128 an entry of 128 bytes a file -- its address, its size (u64s), its
   path (ASCII, / between the parts, NUL ended).  0x1D280: "FILE", and at +8 the table's address.
   At +16, for a desk that drives the disk it was booted from (vessel src/pc-disk.lisp) and must know
   it from the others: "HDRV" and the boot volume's own hard-drive node of the firmware's device path
   -- the partition's number (u32), first sector and sectors (u64s), the disk's signature (16 bytes),
   at +56 the partition table's kind and the signature's (a byte each: 1 MBR, 2 GPT), and at +58 what
   the disk is on: the subtype of the path's last messaging node (5 USB, 0x12 SATA, 0x17 NVMe, 1 ATAPI).
   At +64, the address of ACPI's root pointer (u64) from the firmware's own table, or 0: a kernel started
   this way has no other way to find it.  At +72, four u16: the screen's width and height in millimetres and
   its own width and height in pixels, from its EDID; 0 when the firmware has none.  At +80, a byte each: the
   version started (1 or 2; 0 without \SLOT.BIN) and whether it is a try. */
#define MAXF 63
#define MEDIA_ROOM (256ULL<<20)
static u8 *tab; static u32 nfiles;
static int lower(int c) { return c>='A'&&c<='Z' ? c+32 : c; }
static void one_file(void *root, const u16 *path) {
  u8 *p=0, *e=tab+128*(nfiles+1); u64 n=0; u32 i=0; st s;
  if (nfiles>=MAXF) { say(u"first: too many files: "); say(path); say(u" left out\r\n"); return; }
  while (path[i]) { if (path[i]>126 || i>110) { say(u"first: name not usable: "); say(path); say(u"\r\n"); return; } i++; }
  if ((s=slurp(root,path,&p,&n))) { if (s!=0x800000000000000EULL) { say(u"first: "); say(path); say(s==0x8000000000000009ULL ? u" left out: no room\r\n" : u" not read: "); if (s!=0x8000000000000009ULL) { hex(s); say(u"\r\n"); } } return; }
  if (room!=~0ULL) room-=n;
  *(u64*)e=(u64)p; *(u64*)(e+8)=n; for (i=1;path[i];i++) e[15+i]=path[i]=='\\'?'/':path[i]; e[15+i]=0; nfiles++;
  say(u"first: "); say(path); say(u" "); num(n); say(u" bytes\r\n"); }
/* The files of directory DIR (\PEAS\ ...) in order of name, those ending in EXT (3 letters, any
   case) or all when EXT is 0; read with one_file. */
static void dir_files(void *root, const u16 *dir, const char *ext) {
  static u16 names[MAXF][112]; static u8 info[1024]; u32 k=0, m=0; void *d=0; u16 dn[16];
  while (dir[m] && m<14) { dn[m]=dir[m]; m++; } dn[m-1]=0;        /* without its last backslash */
  if (((fop)F(root,8))(root,&d,dn,1,0)) return;
  for (;;) { u64 l=sizeof info; st s=((frd)F(d,32))(d,&l,info); if (s||!l) break;
    const u16 *q=(u16*)(info+80); u32 n=0; while (q[n]) n++;
    if ((*(u64*)(info+72)&0x10) || n<1 || n>100 || q[0]=='.' || k>=MAXF) continue;
    if (ext && (n<5 || q[n-4]!='.' || lower(q[n-3])!=ext[0] || lower(q[n-2])!=ext[1] || lower(q[n-1])!=ext[2])) continue;
    u16 nm[112]; u32 i=0,j=k; for (;dir[i];i++) nm[i]=dir[i]; for (u32 x=0;x<=n;x++) nm[i+x]=q[x];
    for (;j;j--) { u32 x=0; while (nm[x] && lower(nm[x])==lower(names[j-1][x])) x++;             /* in order of name */
      if (lower(nm[x])>=lower(names[j-1][x])) break; for (x=0;x<112;x++) names[j][x]=names[j-1][x]; }
    for (u32 x=0;x<=i+n;x++) names[j][x]=nm[x]; k++; }
  ((f1)F(d,16))(d);
  for (u32 i=0;i<k;i++) one_file(root,names[i]); }
static void boot_volume(void *dev) {
  u8 *q=0, *t=tab+16; if (((f3)F(bs,152))(dev,&DP,(void**)&q) || !q) return;
  for (u32 l; q[0]!=0x7F; q+=l) { l=q[2]|(q[3]<<8); if (l<4) return;
    if (q[0]==3 && q[1]!=17) t[42]=q[1];                          /* 17: a unit of the device, not a bus */
    if (q[0]==4 && q[1]==1 && l>=42) { for (u32 i=0;i<4;i++) t[i]="HDRV"[i]; for (u32 i=0;i<38;i++) t[4+i]=q[4+i]; } } }
static void acpi_root(void *systab) {
  static guid A2={0x8868E871,0xE4F1,0x11D3,{0xBC,0x22,0x00,0x80,0xC7,0x3C,0x88,0x81}}; u8 *c=F(systab,112);
  for (u64 n=*(u64*)((u8*)systab+104);n--;c+=24) if (((u64*)c)[0]==((u64*)&A2)[0] && ((u64*)c)[1]==((u64*)&A2)[1]) { *(u64*)(tab+64)=((u64*)c)[2]; return; } }
static void panel(void) {
  static guid E[2]={{0xBD8C1056,0x9F36,0x44EC,{0x92,0xA8,0xA6,0x33,0x7F,0x81,0x79,0x86}},
                    {0x1C0C34F6,0xD380,0x41FA,{0xA0,0x49,0x8A,0xD0,0x6C,0x1A,0x66,0xAA}}};     /* active; discovered */
  for (u32 i=0;i<2;i++) { u32 *p=0; if (((f3)F(bs,320))(&E[i],0,(void**)&p) || !p || p[0]<128) continue;
    const u8 *b=F(p,8); u16 *t=(u16*)(tab+72); if (!b || b[0] || b[1]!=0xFF || b[7]) continue;
    if (b[54]|b[55]) { t[0]=b[66]|(b[68]>>4)<<8; t[1]=b[67]|(b[68]&15)<<8; t[2]=b[56]|(b[58]>>4)<<8; t[3]=b[59]|(b[61]>>4)<<8; }
    if (!t[0] || !t[1]) { t[0]=b[21]*10; t[1]=b[22]*10; }
    return; } }
static void card_files(void *root, void *dev) {
  u64 at=0xFFFFF000ULL;
  if (((fpg)F(bs,40))(1,2,2,&at)) return;
  tab=(u8*)at; for (u32 i=0;i<8192;i++) ((volatile u8*)tab)[i]=0;
  boot_volume(dev); acpi_root(ST); panel(); tab[80]=slot; tab[81]=trying;
  one_file(root,u"\\CONFIG.TXT");
  dir_files(root,u"\\PEAS\\","pea");
  room=MEDIA_ROOM; dir_files(root,u"\\MEDIA\\",0); room=~0ULL;
  *(u64*)tab=0x4C49465355444F4DULL; *(u64*)(tab+8)=nfiles; }
#ifdef DIAG
/* how much of it the firmware's own LoadImage delivers */
static void try_firmware(void *ih, void *dev, const u8 *file, u64 size, u32 va, u32 raw, u32 len) {
  static const u16 N[]=u"\\MODUS.EFI"; void *dp=0,*child=0,*li=0; static u8 np[2048]; u64 l=0;
  if (((f3)F(bs,152))(dev,&DP,&dp)) return;
  u8 *q=dp; while (!(q[l]==0x7F&&q[l+1]==0xFF)) l+=q[l+2]|(q[l+3]<<8);
  if (l+sizeof N+8>sizeof np) return;
  for (u64 i=0;i<l;i++) np[i]=q[i];
  np[l]=4; np[l+1]=4; np[l+2]=(4+sizeof N)&255; np[l+3]=0; for (u64 i=0;i<sizeof N;i++) np[l+4+i]=((const u8*)N)[i];
  l+=4+sizeof N; np[l]=0x7F; np[l+1]=0xFF; np[l+2]=4; np[l+3]=0;
  st s=((fli)F(bs,200))(0,ih,np,0,0,&child);
  say(u"first: the firmware's own load: status "); hex(s);
  if (!s && !((f3)F(bs,152))(child,&LI,&li)) { const u8 *b=F(li,64); u64 i=0, bad=0, firstbad=0;
    for (;i+4096<=len;i+=4096) { const u64 *x=(const u64*)(b+va+i), *y=(const u64*)(file+raw+i); for (u32 k=0;k<512;k++) if (x[k]!=y[k]) { if (!bad) firstbad=i+8*k; bad++; break; } }
    if (bad) { say(u", WRONG from byte "); num(firstbad+raw); say(u" ("); num(bad); say(u" pages of "); num(i>>12); say(u")"); } else say(u", all there");
    say(u", at "); hex((u64)b); }
  say(u"\r\n"); if (child) ((f1)F(bs,224))(child); }
#endif
/* A machine with too little memory stops later with nothing on its screen: it is told here, and tried all the same. */
static void memory(void) {
  static u8 map[65536]; u64 n=sizeof map, key, dn, sum=0; u32 v; typedef st (API *fmm)(u64*,void*,u64*,u64*,u32*);
  if (((fmm)F(bs,56))(&n,map,&key,&dn,&v) || !dn) return;
  for (u8 *d=map;d+dn<=map+n;d+=dn) { u32 t=*(u32*)d; if ((t>=1&&t<=4)||t==7||t==9) sum+=*(u64*)(d+24); }
  if (sum<(1700ULL<<8)) { say(u"first: THIS COMPUTER HAS "); num(sum>>8); say(u" MB OF MEMORY TO USE.  MODUS NEEDS ABOUT 2 GB: IT WILL PROBABLY STOP HERE.\r\n"); ((f1)F(bs,248))((void*)4000000ULL); } }
API st efi_main(void *ih, void *systab) {
  void *li=0,*sfs=0,*root=0,*cc=0; u8 *m=0,*q=0; u64 n=0,k=0; st s;
  ST=systab; bs=F(systab,96); out=F(systab,64);
  if (!((f3)F(bs,320))(&CCG,0,&cc) && cc) ((fpos)F(cc,8))(cc,0);             /* a Mac's screen to text */
  say(u"first: MODUS\r\n"); memory();
  if ((s=((f3)F(bs,152))(ih,&LI,&li))) { fail(u"LoadedImage",s); return s; }
  void *dev=F(li,24);
  if ((s=((f3)F(bs,152))(dev,&SFS,&sfs))) { fail(u"SimpleFileSystem",s); return s; }
  if ((s=((f2)F(sfs,8))(sfs,&root))) { fail(u"OpenVolume",s); return s; }
  slots(root);
again:
  nsum=0; msize=csize=0; mn=cn=0;
  if (!slurp(root,slot==2?u"\\MODUS2.SUM":u"\\MODUS.SUM",&q,&k) && k>=24 && k<=sizeof sum && *(u32*)q==0x314D5553) {
    for (u64 i=0;i<k/4;i++) sum[i]=((u32*)q)[i];
    msize=sum[1]; csize=sum[2]; mn=sum[3]; cn=sum[4]; msum=sum+5; csum=msum+mn; nsum=k/4;
    if (5+(u64)mn+cn>nsum) msize=csize=0; }
  s=slurp(root,slot==2?u"\\MODUS2.EFI":u"\\MODUS.EFI",&m,&n);
  if (trying && (s || !msize || check(u"\\MODUS.EFI",m,n,msum,mn,msize))) {
    say(u"first: the new version is not whole: starting the old one\r\n"); trying=0; slot=good; goto again; }
  if (s) { fail(u"reading \\MODUS.EFI",s); return s; }
  if (msize && check(u"\\MODUS.EFI",m,n,msum,mn,msize)) { fail(u"\\MODUS.EFI's check",0); return 1; }
  u8 *pe=m+*(u32*)(m+0x3C); u32 ns=*(u16*)(pe+6); u8 *sec=pe+24+*(u16*)(pe+20);
  if (n<4096 || *(u16*)m!=0x5A4D || *(u32*)pe!=0x4550 || *(u16*)(pe+24)!=0x20B) { fail(u"\\MODUS.EFI's header",0); return 1; }
#ifdef DIAG
  try_firmware(ih,dev,m,n,*(u32*)(sec+12),*(u32*)(sec+20),*(u32*)(sec+16));
#endif
  u64 isz=*(u32*)(pe+80), start=*(u32*)(pe+40), at=0xFFFFF000ULL;
  if ((s=((fpg)F(bs,40))(1,1,(isz+4095)>>12,&at))) { fail(u"AllocatePages",s); return s; }
  u8 *im=(u8*)at; __asm__ volatile("cld"); for (u64 i=0;i<(isz+7)/8;i++) ((u64*)im)[i]=0;
  for (u64 i=0;i<*(u32*)(pe+84);i++) im[i]=m[i];                              /* headers */
  for (u32 i=0;i<ns;i++,sec+=40) { u32 v=*(u32*)(sec+12), r=*(u32*)(sec+16), o=*(u32*)(sec+20), z=*(u32*)(sec+8); if (z&&z<r) r=z;
    if ((u64)v+r>isz || (u64)o+r>n) { fail(u"a section's range",i); return 1; }
    u8 *d=im+v; const u8 *x=m+o; u64 c=r; __asm__ volatile("rep movsb":"+D"(d),"+S"(x),"+c"(c)::"memory"); }
  ((f2)F(bs,48))(m,(void*)((n+4095)>>12));                                    /* FreePages */
  card_files(root,dev);
#ifdef LOW32
  { u64 a=0x38000000ULL; st t=((fpg)F(bs,40))(2,2,16,&a); say(u"LOW32: the core's address taken: "); hex(t); say(u"\r\n"); }   /* so it goes to 4 GB */
#endif
  *(volatile u32*)0x1D280=tab?0x454C4946:0; *(volatile u64*)0x1D288=(u64)tab;
  real_vol=(void*)F(sfs,8); F(sfs,8)=(void*)my_vol;
  say(u"first: starting it at "); hex(at); say(u"\r\n");
  return ((f2)(im+start))(ih,systab); }
