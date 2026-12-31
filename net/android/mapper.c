/* mapper.c -- how a program of Android's sees a buffer of pixels that Modus gave it.

   Modus allocates the buffers (net/x64-linux-android-screen.lisp): each is one file in memory, the pixels first, then a
   page with what is said about them, then what the program reserved.  This library, which Android loads into every
   program that draws, maps them.  It speaks Android's IMapper, version 5, and needs nothing but its libc:
     gcc -O2 -fPIC -shared -nostdlib -fno-stack-protector -Wl,-soname,mapper.modus.so -o mapper.modus.so mapper.c libc.so
   where libc.so is any library of that name: see build.sh. */
typedef unsigned char u8; typedef int i32; typedef unsigned u32; typedef long i64; typedef unsigned long u64;
void *malloc(u64); void free(void *); void *mmap(void *, u64, i32, i32, i32, i64); i32 munmap(void *, u64); i32 close(i32); i32 fcntl(i32, i32, ...); i32 poll(void *, u64, i32); void *memcpy(void *, const void *, u64); i32 strcmp(const char *, const char *); u64 strlen(const char *);

/* The numbers that go with a buffer's file: what INTS means.  Those from BASE on are only in a program's own copy. */
enum { MAGIC, WIDTH, HEIGHT, LAYERS, FORMAT, USAGE, USAGE2, STRIDE, SIZE, SIZE2, ID, ID2, SPARE, SPARE2, INTS, BASE = INTS, BASE2, ALL };
typedef struct { i32 version, fds, ints, d[]; } handle;                                 /* d: the file, then the numbers */
typedef struct { i32 dataspace, blend; char name[128]; } about;
#define N(h) ((h)->d + 1)
#define PAGE(n) (((n) + 4095) & ~4095UL)
static u64 two(const i32 *p) { return (u32)p[0] | (u64)(u32)p[1] << 32; }
static u64 size(const handle *h) { return two(N(h) + SIZE); }
static u8 *base(const handle *h) { return (u8 *)two(N(h) + BASE); }
static i32 bad(const handle *h, i32 ints) { return !h || h->version != 12 || h->fds != 1 || h->ints < ints || N(h)[MAGIC] != 0x5355444D; }
static i32 mine(const handle *h) { return !bad(h, ALL) && base(h); }

static i32 import(const handle *h, const handle **out) {
  if (bad(h, INTS)) return 2;
  handle *k = malloc(sizeof *k + 4 * (1 + ALL)); if (!k) return 5;
  k->version = 12; k->fds = 1; k->ints = ALL; memcpy(k->d, h->d, 4 * (1 + INTS));
  if ((k->d[0] = fcntl(h->d[0], 1030, 0)) < 0) { free(k); return 5; }
  void *p = mmap(0, PAGE(size(h)) + 4096 + PAGE(two(N(h) + SPARE)), 3, 1, k->d[0], 0);
  if (p == (void *)-1) { close(k->d[0]); free(k); return 5; }
  memcpy(N(k) + BASE, &p, 8); *out = k; return 0;
}
static i32 release(const handle *h) {
  if (!mine(h)) return 2;
  munmap(base(h), PAGE(size(h)) + 4096 + PAGE(two(N(h) + SPARE))); close(h->d[0]); free((void *)h); return 0;
}
static i32 transport(const handle *h, u32 *fds, u32 *ints) { if (!mine(h)) return 2; *fds = 1; *ints = INTS; return 0; }
typedef struct { i32 l, t, r, b; } rect;
static i32 lock(const handle *h, u64 usage, rect r, i32 fence, void **out) {
  if (fence >= 0) { struct { i32 fd; short want, got; } p = { fence, 1, 0 }; poll(&p, 1, 3000); close(fence); }
  if (!mine(h)) return 2;
  *out = base(h); return 0;
}
static i32 unlock(const handle *h, i32 *fence) { if (!mine(h)) return 2; *fence = -1; return 0; }
static i32 nothing(const handle *h) { return mine(h) ? 0 : 2; }
static i32 reserved(const handle *h, void **out, u64 *n) { if (!mine(h)) return 2; *n = two(N(h) + SPARE); *out = *n ? base(h) + PAGE(size(h)) + 4096 : 0; return 0; }

/* What is said about a buffer: a name and a number that say which, then the value. */
#define KIND "android.hardware.graphics.common."
typedef struct { u8 *to; u64 room; i32 n; } writer;
static void put(writer *w, const void *p, u64 n) { w->n += n; if (n > w->room) w->room = 0; else { memcpy(w->to, p, n); w->to += n; w->room -= n; } }
static void put4(writer *w, i32 v) { put(w, &v, 4); }
static void put8(writer *w, i64 v) { put(w, &v, 8); }
static void puts8(writer *w, const char *s) { u64 n = strlen(s); put8(w, n); put(w, s, n); }

typedef struct { i32 n, at[4]; i64 type[4]; } parts;                                     /* the bits of a pixel */
static i32 pixel(i32 f, parts *p) {                                                       /* bytes of a pixel; 0: planes */
  static const parts rgba = { 4, { 0, 8, 16, 24 }, { 1024, 2048, 4096, 1 << 30 } }, bgra = { 4, { 0, 8, 16, 24 }, { 4096, 2048, 1024, 1 << 30 } };
  *p = rgba;
  switch (f) {
    case 1: case 0x22: return 4; case 2: p->n = 3; return 4; case 5: *p = bgra; return 4; case 3: p->n = 3; return 3;
    case 4: p->n = 3; p->at[0] = 11; p->at[1] = 5; p->at[2] = 0; return 2;
    case 0x16: for (i32 i = 0; i < 4; i++) p->at[i] = 16 * i; return 8;
    case 0x2b: for (i32 i = 0; i < 4; i++) p->at[i] = 10 * i; return 4;
    case 0x11: case 0x23: case 0x32315659: return 0;
    default: p->n = 1; return 1;
  }
}
static i32 wide(i32 f, i32 i) { return f == 4 ? (i == 1 ? 6 : 5) : f == 0x16 ? 16 : f == 0x2b ? (i == 3 ? 2 : 10) : 8; }
static u32 fourcc(i32 f) {
  switch (f) {
    case 1: case 0x22: return 0x34324241; case 2: return 0x34324258; case 5: return 0x34325241; case 3: return 0x34324742; case 4: return 0x36314752;
    case 0x16: return 0x48344241; case 0x2b: return 0x30334241; case 0x11: return 0x3132564E; case 0x23: return 0x32315559; case 0x32315659: return 0x32315659; default: return 0x20203852;
  }
}
static void plane(writer *w, i32 n, const i64 *type, const i32 *at, const i32 *bits, i64 off, i64 step, i64 stride, i64 wd, i64 ht, i64 sub) {
  put8(w, n);
  for (i32 i = 0; i < n; i++) { puts8(w, KIND "PlaneLayoutComponentType"); put8(w, type[i]); put8(w, at[i]); put8(w, bits[i]); }
  put8(w, off); put8(w, step); put8(w, stride); put8(w, wd); put8(w, ht); put8(w, stride * ht); put8(w, sub); put8(w, sub);
}
static void planes(writer *w, const i32 *v) {
  parts p; i32 f = v[FORMAT], px = pixel(f, &p), bits[4]; i64 wd = v[WIDTH], ht = v[HEIGHT], st = v[STRIDE], half = (st / 2 + 15) & ~15, y = st * ht; static const i32 none[2] = { 0, 8 }, eight[2] = { 8, 8 };
  if (px) { for (i32 i = 0; i < p.n; i++) bits[i] = p.n == 1 ? 8 * px : wide(f, i); put8(w, 1); plane(w, p.n, p.type, p.at, bits, 0, 8 * px, st * px, wd, ht, 1); return; }
  static const i64 luma = 1, vu[2] = { 4, 2 }, cb = 2, cr = 4;
  put8(w, f == 0x11 ? 2 : 3); plane(w, 1, &luma, none, eight, 0, 8, st, wd, ht, 1);
  if (f == 0x11) { plane(w, 2, vu, none, eight, y, 16, st, wd / 2, ht / 2, 2); return; }
  i32 v_first = f == 0x32315659;
  plane(w, 1, v_first ? &cr : &cb, none, eight, y, 8, half, wd / 2, ht / 2, 2); plane(w, 1, v_first ? &cb : &cr, none, eight, y + half * (ht / 2), 8, half, wd / 2, ht / 2, 2);
}
static i32 get(const handle *h, i64 what, void *to, u64 room) {
  if (!mine(h)) return -2;
  const i32 *v = N(h); about *a = (about *)(base(h) + PAGE(size(h))); writer w = { to, to ? room : 0, 0 };
  if (what >= 19 && what <= 22) return 0;                                                 /* light and colour of films: not known */
  if (what < 1 || what > 23) return -7;
  puts8(&w, KIND "StandardMetadataType"); put8(&w, what);
  switch (what) {
    case 1: put8(&w, two(v + ID)); break; case 2: puts8(&w, a->name); break; case 3: put8(&w, v[WIDTH]); break; case 4: put8(&w, v[HEIGHT]); break; case 5: put8(&w, v[LAYERS]); break;
    case 6: put4(&w, v[FORMAT]); break; case 7: put4(&w, fourcc(v[FORMAT])); break; case 8: put8(&w, 0); break; case 9: put8(&w, two(v + USAGE)); break;
    case 10: put8(&w, PAGE(size(h)) + 4096 + PAGE(two(v + SPARE))); break; case 11: put8(&w, 0); break;
    case 12: puts8(&w, KIND "Compression"); put8(&w, 0); break; case 13: puts8(&w, KIND "Interlaced"); put8(&w, 0); break; case 14: puts8(&w, KIND "ChromaSiting"); put8(&w, 0); break;
    case 15: planes(&w, v); break;
    case 16: { parts p; i32 n = pixel(v[FORMAT], &p) ? 1 : v[FORMAT] == 0x11 ? 2 : 3; put8(&w, n); for (i32 i = 0; i < n; i++) { put4(&w, 0); put4(&w, 0); put4(&w, i ? v[WIDTH] / 2 : v[WIDTH]); put4(&w, i ? v[HEIGHT] / 2 : v[HEIGHT]); } break; }
    case 17: put4(&w, a->dataspace); break; case 18: put4(&w, a->blend); break; case 23: put4(&w, v[STRIDE]); break;
  }
  return w.n;
}
typedef struct { const char *name; i64 value; } type;
static i32 standard(type t) { return t.name && !strcmp(t.name, KIND "StandardMetadataType"); }
static i32 get_any(const handle *h, type t, void *to, u64 room) { return standard(t) ? get(h, t.value, to, room) : -7; }
static i32 set(const handle *h, i64 what, const void *p, u64 n) {
  if (!mine(h)) return 2;
  about *a = (about *)(base(h) + PAGE(size(h)));
  if (what >= 19 && what <= 22) return 0;
  if (what != 17 && what != 18) return 7;
  if (n < 4) return 3;
  memcpy(what == 17 ? &a->dataspace : &a->blend, (const u8 *)p + n - 4, 4); return 0;
}
static i32 set_any(const handle *h, type t, const void *p, u64 n) { return standard(t) ? set(h, t.value, p, n) : 7; }
typedef struct { type t; const char *say; u8 gets, sets, spare[32]; } described;
#define T(n, s) { { KIND "StandardMetadataType", n }, 0, 1, s, { 0 } }
static const described all[] = { T(1, 0), T(2, 0), T(3, 0), T(4, 0), T(5, 0), T(6, 0), T(7, 0), T(8, 0), T(9, 0), T(10, 0), T(11, 0), T(12, 0), T(13, 0), T(14, 0), T(15, 0), T(16, 0), T(17, 1), T(18, 1), T(19, 1), T(20, 1), T(23, 0) };
static i32 list(const described **out, u64 *n) { *out = all; *n = sizeof all / sizeof *all; return 0; }
static i32 dump(const handle *h, void (*say)(void *, type, const void *, u64), void *with) {
  u8 b[1024];
  for (u64 i = 0; i < sizeof all / sizeof *all; i++) { i32 n = get(h, all[i].t.value, b, sizeof b); if (n > 0 && n <= (i32)sizeof b) say(with, all[i].t, b, n); }
  return mine(h) ? 0 : 2;
}
static i32 dump_all(void (*begin)(void *), void (*say)(void *, type, const void *, u64), void *with) { return 0; }
static struct { u32 version; void *f[15]; } __attribute__((aligned(16))) mapper = { 5, { import, release, transport, lock, unlock, nothing, nothing, get_any, get, set_any, set, list, dump, dump_all, reserved } };
__attribute__((visibility("default"))) i32 AIMapper_loadIMapper(void **out) { *out = &mapper; return 0; }
