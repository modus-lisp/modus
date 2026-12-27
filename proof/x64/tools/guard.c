/* The shared-store guard's routine (gen/templates-guard.txt, from the real translator) on this CPU, against
   what the spec says it lets through (Guard.lean, guardLets).  Random windows, targets and values, near the
   ends of the two semispaces.  Every register but RSP must come back as it was, and the two pushed words.
   A refusal ends in `ud2`; here that is two no-ops, and the marker the routine sets before it tells.
   FS is moved for the call only.
   gcc -O1 -no-pie -w -o guard guard.c && ./guard ../gen/templates-guard.txt [TRIALS]   exit 0 = all right */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
typedef uint64_t u64;
u64 in[16], out[16], fsw, fs0, stk[2], sp0; void *codep;
__asm__(".text\n.globl run\nrun:\n push %rbx\n push %rbp\n push %r12\n push %r13\n push %r14\n push %r15\n"
 " mov $158,%eax\n mov $0x1003,%edi\n lea fs0(%rip),%rsi\n syscall\n"          /* arch_prctl GET_FS, SET_FS */
 " mov $158,%eax\n mov $0x1002,%edi\n mov fsw(%rip),%rsi\n syscall\n"
 " mov %rsp,sp0(%rip)\n push stk(%rip)\n push stk+8(%rip)\n"
 " mov in+0(%rip),%rax\n mov in+8(%rip),%rcx\n mov in+16(%rip),%rdx\n mov in+24(%rip),%rbx\n mov in+40(%rip),%rbp\n mov in+48(%rip),%rsi\n mov in+56(%rip),%rdi\n"
 " mov in+64(%rip),%r8\n mov in+72(%rip),%r9\n mov in+80(%rip),%r10\n mov in+88(%rip),%r11\n mov in+96(%rip),%r12\n mov in+104(%rip),%r13\n mov in+112(%rip),%r14\n mov in+120(%rip),%r15\n"
 " call *codep(%rip)\n"
 " mov %rax,out+0(%rip)\n mov %rcx,out+8(%rip)\n mov %rdx,out+16(%rip)\n mov %rbx,out+24(%rip)\n mov %rbp,out+40(%rip)\n mov %rsi,out+48(%rip)\n mov %rdi,out+56(%rip)\n"
 " mov %r8,out+64(%rip)\n mov %r9,out+72(%rip)\n mov %r10,out+80(%rip)\n mov %r11,out+88(%rip)\n mov %r12,out+96(%rip)\n mov %r13,out+104(%rip)\n mov %r14,out+112(%rip)\n mov %r15,out+120(%rip)\n"
 " pop stk+8(%rip)\n pop stk(%rip)\n sub %rsp,sp0(%rip)\n"
 " mov $158,%eax\n mov $0x1002,%edi\n mov fs0(%rip),%rsi\n syscall\n"
 " pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rbp\n pop %rbx\n ret\n");
void run(void);
static u64 s = 88172645463325252ULL;
static u64 rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
#define W(a) (*(u64 *)(win + (a) - 0x10000000))
int main(int c, char **v) {
  FILE *f = fopen(v[1], "r"); char ln[2000]; long n = c > 2 ? atol(v[2]) : 1000000, bad = 0, lets = 0, refs = 0, quick = 0;
  unsigned char *code = mmap(0, 4096, 7, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); int k = 0;
  if (!f || !fgets(ln, sizeof ln, f) || strncmp(ln, "f-guardrt :", 11)) { printf("no routine\n"); return 2; }
  for (char *p = ln + 11, *e;; p = e) { long b = strtol(p, &e, 16); if (e == p) break; code[k++] = b; }
  if (k != 197 || code[192] != 0x0F || code[193] != 0x0B) { printf("not the routine: %d bytes\n", k); return 2; }
  code[192] = code[193] = 0x90; codep = code;
  char *win = mmap(0, 0x8000, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); fsw = (u64)win - 0x10000000;
  for (long t = 0; t < n; t++) {
    u64 r = rnd(), sz = r % 5 ? 16 << (r >> 8) % 20 : 0, a = rnd() >> (r >> 16) % 40 & ~15ULL, b = r >> 60 ? rnd() & ~15ULL : a + sz, x[2];
    W(0x10000C30) = (r >> 32) % 6 ? rnd() | 1 : 0; W(0x10005040) = a; W(0x10005048) = b; W(0x10005050) = sz; W(0x10005058) = 0;
    for (int i = 0; i < 2; i++) { u64 q = rnd(), o = (q >> 8) % 4 < 3 ? (q >> 16) % (sz + 1) : (q >> 16) % 65536 - 32768;
      x[i] = q % 7 ? ((q & 64 ? a : b) + (q & 128 ? sz * (q >> 12 & 1) + (q >> 13) % 65 - 32 : o) & ~15ULL) + (q >> 40) % 16 : rnd(); }
    u64 tg = x[0], vl = x[1], V = vl & ~15ULL, T = tg & ~15ULL; int ptr = ((uint32_t)vl & 5) == 1;
    int own = V - a < sz || V - b < sz, ownt = T - a < sz || T - b < sz, let = !ptr || W(0x10000C30) == 0 || !own || ownt;
    for (int i = 0; i < 16; i++) in[i] = rnd();
    stk[0] = tg; stk[1] = vl; run();
    int d = sp0 != 0 || stk[0] != tg || stk[1] != vl || (W(0x10005058) == 0) != let;
    for (int i = 0; i < 16; i++) d |= i != 4 && in[i] != out[i];
    if (d && bad++ < 5) printf("BAD target %lx value %lx a %lx b %lx size %lx: marker %ld, spec %d\n", tg, vl, a, b, sz, (long)W(0x10005058), let);
    lets += let; refs += !let; quick += !ptr;
  }
  printf("%ld runs, %ld let through (%ld of them no pointer), %ld refused, %ld bad\n", n, lets, quick, refs, bad); return bad != 0;
}
