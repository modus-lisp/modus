/* Test vectors for lean/Mvmproof/Xmm.lean: the vector instructions of the crypto kernels on this CPU.
     gcc -O1 -maes -mpclmul -mssse3 -msse4.1 -o vecvec vecvec.c && ./vecvec SEED N > FILE
   Each line: operation, immediate, destination, source, result; 128 bits as 32 hex digits, the highest first. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <immintrin.h>
typedef uint64_t u; typedef __m128i V;
static u s = 88172645463325252ull;
static u rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s * 0x9E3779B97F4A7C15ull; }
static u word(void) { switch (rnd() % 8) { case 0: return 0; case 1: return ~0ull; case 2: return 1ull << (rnd() % 64);
  case 3: return 0x8000000080000000ull; case 4: return rnd() & rnd() & rnd(); default: return rnd(); } }
static V vec(void) { u a = word(), b = word(); return _mm_set_epi64x(a, b); }
static void pv(V v) { u w[2]; memcpy(w, &v, 16); printf(" %016lx%016lx", w[1], w[0]); }
static void put(const char *o, int n, V a, V b, V r) { printf("%s %d", o, n); pv(a); pv(b); pv(r); puts(""); }
#define D(n) put("slld", n, a, z, _mm_slli_epi32(a, n)); put("srld", n, a, z, _mm_srli_epi32(a, n));
#define Q(n) put("slldq", n, a, z, _mm_slli_si128(a, n)); put("srldq", n, a, z, _mm_srli_si128(a, n));
#define C(n) put("clmul", n, a, b, _mm_clmulepi64_si128(a, b, n));
static void all(V a, V b) {
  V z = _mm_setzero_si128();
  put("aesenc", 0, a, b, _mm_aesenc_si128(a, b)); put("aesenclast", 0, a, b, _mm_aesenclast_si128(a, b));
  put("pshufb", 0, a, b, _mm_shuffle_epi8(a, b)); put("pxor", 0, a, b, _mm_xor_si128(a, b)); put("por", 0, a, b, _mm_or_si128(a, b));
  C(0) C(1) C(16) C(17) D(0) D(1) D(2) D(7) D(25) D(30) D(31) D(32) D(200) Q(0) Q(1) Q(4) Q(8) Q(12) Q(15) Q(16) Q(200)
  unsigned x = _mm_cvtsi128_si32(b), y = x; __asm__("bswap %0" : "+r"(y));
  put("pinsrd", 3, a, b, _mm_insert_epi32(a, x, 3)); put("bswap", 0, b, z, _mm_cvtsi32_si128(y));
}
int main(int c, char **v) {
  s ^= strtoull(v[1], 0, 0) * 0x1234567890ABCDEFull; long n = atol(v[2]);
  for (int i = 0; i < 256; i += 16) { unsigned char t[16]; for (int j = 0; j < 16; j++) t[j] = i + j; all(_mm_loadu_si128((V *)t), vec()); all(vec(), _mm_loadu_si128((V *)t)); }  /* every byte through the S-box */
  while (n--) { V a = vec(); all(a, vec()); }
}
