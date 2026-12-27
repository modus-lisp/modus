/* Test vectors for lean/Mvmproof/Ieee.lean: SSE2 operations on this CPU, MXCSR at its default.
     gcc -O1 -msse2 -o fpvec fpvec.c && ./fpvec SEED N > FILE
   Each line: operation, operands, result, in hex. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u;
static u s = 88172645463325252ull;
static u rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s * 0x9E3779B97F4A7C15ull; }
static u sp[] = {0, 1, 2, 3, 0x000FFFFFFFFFFFFFull, 0x0010000000000000ull, 0x0010000000000001ull, 0x001FFFFFFFFFFFFFull,
  0x3FF0000000000000ull, 0x3FF0000000000001ull, 0x3FEFFFFFFFFFFFFFull, 0x4000000000000000ull, 0x3FE0000000000000ull,
  0x7FEFFFFFFFFFFFFFull, 0x7FF0000000000000ull, 0x7FF0000000000001ull, 0x7FF8000000000000ull, 0x7FFFFFFFFFFFFFFFull,
  0x4340000000000000ull, 0x433FFFFFFFFFFFFFull, 0x3CA0000000000000ull, 0x3CB0000000000000ull, 0x7FE0000000000000ull};
#define NSP (sizeof sp / sizeof *sp)
static u pick(u near) {
  u r = rnd(), k = rnd() % 8, x;
  if (k == 0) x = sp[r % NSP];
  else if (k == 1) x = rnd();
  else if (k == 2) x = rnd() & 0x001FFFFFFFFFFFFFull;                              /* denormals */
  else if (k == 3) x = (near + (rnd() % 7) - 3);                                   /* neighbours */
  else if (k == 4) x = (near & 0x7FF0000000000000ull) ^ (rnd() & 0x003FFFFFFFFFFFFFull); /* near exponents */
  else if (k == 5) x = ((1023 + (rnd() % 120) - 60) << 52) | ((rnd() & 0xFFFFF) << (rnd() % 33));  /* short fractions: ties */
  else if (k == 6) x = ((1023 + (rnd() % 120) - 60) << 52) | (rnd() >> 12);
  else x = ((0x7FE - rnd() % 60) << 52) | (rnd() >> 12);                            /* large */
  return (r >> 60) & 1 ? x ^ (1ull << 63) : x;
}
#define OP(name) static u do_##name(u a, u b) { \
  __asm__("movq %1, %%xmm0\n\tmovq %2, %%xmm1\n\t" #name " %%xmm1, %%xmm0\n\tmovq %%xmm0, %0" : "=r"(a) : "r"(a), "r"(b) : "xmm0", "xmm1"); return a; }
OP(addsd) OP(subsd) OP(mulsd) OP(divsd)
/* the templates' compares: ucomisd B, A; seta / setae */
static u do_lt(u a, u b) { unsigned char c; __asm__("movq %1, %%xmm0\n\tmovq %2, %%xmm1\n\tucomisd %%xmm0, %%xmm1\n\tseta %0" : "=r"(c) : "r"(a), "r"(b) : "xmm0", "xmm1", "cc"); return c; }
static u do_le(u a, u b) { unsigned char c; __asm__("movq %1, %%xmm0\n\tmovq %2, %%xmm1\n\tucomisd %%xmm0, %%xmm1\n\tsetae %0" : "=r"(c) : "r"(a), "r"(b) : "xmm0", "xmm1", "cc"); return c; }
static u do_itof(u a) { __asm__("cvtsi2sdq %1, %%xmm0\n\tmovq %%xmm0, %0" : "=r"(a) : "r"(a) : "xmm0"); return a; }
static u do_toi(u a) { __asm__("movq %1, %%xmm0\n\tcvttsd2siq %%xmm0, %0" : "=r"(a) : "r"(a) : "xmm0"); return a; }
static u do_abs(u a) { __asm__("btrq $63, %0" : "+r"(a) : : "cc"); return a; }
static u do_tos(u a) { __asm__("movq %1, %%xmm0\n\tcvtsd2ss %%xmm0, %%xmm0\n\tmovd %%xmm0, %k0" : "=r"(a) : "r"(a) : "xmm0"); return a & 0xFFFFFFFFull; }
static u do_ofs(u a) { __asm__("movd %k1, %%xmm0\n\tcvtss2sd %%xmm0, %%xmm0\n\tmovq %%xmm0, %0" : "=r"(a) : "r"(a) : "xmm0"); return a; }
static u do_sqrt(u a) { __asm__("movq %1, %%xmm0\n\tsqrtsd %%xmm0, %%xmm0\n\tmovq %%xmm0, %0" : "=r"(a) : "r"(a) : "xmm0"); return a; }
/* a double near the singles: exponents around their range, ties and their neighbours */
static u nears(void) {
  u e = 1023 + rnd() % 290 - 155, f = rnd() >> 12;
  switch (rnd() % 5) {
    case 0: f &= ~0x1FFFFFFFull; break;
    case 1: f = (f & ~0x1FFFFFFFull) | 0x10000000ull; break;
    case 2: f = (f & ~0x1FFFFFFFull) + 0x10000000ull + rnd() % 3 - 1; break;
    case 3: f |= 0xFFFFFFE000000ull; break;
  }
  return (rnd() & (1ull << 63)) | e << 52 | (f & 0xFFFFFFFFFFFFFull);
}
static void put(const char *o, u a, u b, u r) { printf("%s %lx %lx %lx\n", o, a, b, r); }
static void all(u a, u b) {
  put("add", a, b, do_addsd(a, b)); put("sub", a, b, do_subsd(a, b)); put("mul", a, b, do_mulsd(a, b));
  put("div", a, b, do_divsd(a, b)); put("lt", a, b, do_lt(a, b)); put("le", a, b, do_le(a, b));
}
int main(int c, char **v) {
  s ^= strtoull(v[1], 0, 0) * 0x1234567890ABCDEFull; long n = atol(v[2]);
  for (unsigned i = 0; i < 2 * NSP; i++) for (unsigned j = 0; j < 2 * NSP; j++)
    all(sp[i / 2] ^ ((u)(i & 1) << 63), sp[j / 2] ^ ((u)(j & 1) << 63));
  for (unsigned i = 0; i < 2 * NSP; i++) { u a = sp[i / 2] ^ ((u)(i & 1) << 63); put("toi", a, 0, do_toi(a)); put("abs", a, 0, do_abs(a));
    put("tos", a, 0, do_tos(a)); put("sqrt", a, 0, do_sqrt(a)); }
  { u e[] = {0, 1, 2, 0x7FFFFF, 0x800000, 0x800001, 0x3F800000, 0x7F7FFFFF, 0x7F800000, 0x7F800001, 0x7FBFFFFF, 0x7FC00000, 0x7FFFFFFF};
    for (int i = 0; i < 13; i++) { put("ofs", e[i], 0, do_ofs(e[i])); put("ofs", e[i] | 0x80000000, 0, do_ofs(e[i] | 0x80000000)); } }
  { u e[] = {0x43E0000000000000ull, 0x43DFFFFFFFFFFFFFull, 0xC3E0000000000000ull, 0xC3E0000000000001ull, 0xC3DFFFFFFFFFFFFFull};
    for (int i = 0; i < 5; i++) put("toi", e[i], 0, do_toi(e[i])); }
  for (long i = 0; i < n; i++) {
    u a = pick(rnd()), b = pick(a); all(a, b);
    /* a quotient near a tie: a = b * q rounded */
    put("div", do_mulsd(a, b), b, do_divsd(do_mulsd(a, b), b));
    u k = rnd() >> (rnd() % 64); if (rnd() & 1) k = -k; put("itof", k, 0, do_itof(k));
    put("toi", a, 0, do_toi(a)); put("abs", a, 0, do_abs(a));
    /* integers and halves, and the edge of 64 bits */
    u h = ((1023 + rnd() % 70) << 52) | (rnd() >> 12) | (rnd() & (1ull << 63)); if (rnd() & 1) h &= ~0ull << (rnd() % 52);
    put("toi", h, 0, do_toi(h));
    u g = nears(); put("tos", g, 0, do_tos(g)); put("tos", a, 0, do_tos(a));
    u w = rnd() & 0xFFFFFFFF; if (rnd() % 4 == 0) w &= 0x807FFFFF; put("ofs", w, 0, do_ofs(w));
    u p = a & ~(1ull << 63); put("sqrt", p, 0, do_sqrt(p)); put("sqrt", a, 0, do_sqrt(a));
    /* squares and their neighbours */
    u q = do_mulsd(p, p); put("sqrt", q, 0, do_sqrt(q)); put("sqrt", q + 1, 0, do_sqrt(q + 1)); put("sqrt", q - 1, 0, do_sqrt(q - 1));
  }
}
