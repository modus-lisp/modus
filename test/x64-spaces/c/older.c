/* older.c -- MOVBE in all its forms: each must do what a move and a swap do.  "print N": N times one of them. */
#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
static sigjmp_buf j; static void *at; static int bad, done;
static void h(int s, siginfo_t *i, void *u) { at = i->si_addr; siglongjmp(j, s); }
static void is(const char *what, uint64_t got, uint64_t want) { done++; if (got != want) { bad++; printf("%s: %lx, not %lx\n", what, got, want); } }
static unsigned char m[256] __attribute__((aligned(16))); static __thread uint64_t own = 0x0102030405060708;
#define LOADS(r) { uint64_t v; \
  asm volatile("mov $-1, %%" r "; movbeq 8(%1), %%" r "; mov %%" r ", %0" : "=m"(v) : "S"(m) : r, "memory"); is(r " 64", v, __builtin_bswap64(*(uint64_t *)(m + 8))); }
#define STORES(r) { uint64_t v = 0x1122334455667788; \
  asm volatile("mov %0, %%" r "; movbeq %%" r ", 64(%1)" : : "m"(v), "S"(m) : r, "memory"); is(r " to memory", *(uint64_t *)(m + 64), 0x8877665544332211); }
int main(int c, char **a) {
  for (int i = 0; i < 256; i++) m[i] = i * 37 + 129;
  if (c > 1) { uint64_t n = atol(a[1]), s = 0; for (uint64_t i = 0; i < n; i++) { uint32_t v; asm volatile("movbel (%1), %0" : "=r"(v) : "r"(m + (i & 127))); s += v; } printf("%lx\n", s); return 0; }
  LOADS("rax") LOADS("rbx") LOADS("rcx") LOADS("rdx") LOADS("rdi") LOADS("r8") LOADS("r9") LOADS("r10") LOADS("r11") LOADS("r12") LOADS("r13") LOADS("r14") LOADS("r15")
  STORES("rax") STORES("rbx") STORES("rcx") STORES("rdx") STORES("rdi") STORES("r8") STORES("r12") STORES("r13") STORES("r15")
  uint64_t v; uint32_t w; uint16_t x;
  asm volatile("mov $-1, %0; movbel 5(%1), %k0" : "=&r"(v) : "r"(m)); is("32 bits clear the rest", v, __builtin_bswap32(*(uint32_t *)(m + 5)));
  asm volatile("mov $-1, %0; movbew 5(%1), %w0" : "=&r"(v) : "r"(m)); is("16 bits leave the rest", v, 0xFFFFFFFFFFFF0000 | __builtin_bswap16(*(uint16_t *)(m + 5)));
  memset(m + 96, 0x55, 16); asm volatile("movbew %w0, 97(%1)" : : "r"(0x1234), "r"(m) : "memory"); is("16 bits to memory", *(uint32_t *)(m + 96), 0x55341255);
  asm volatile("movbel %k0, 100(%1)" : : "r"(0x12345678), "r"(m) : "memory"); is("32 bits to memory", *(uint64_t *)(m + 100), 0x5555555578563412);
  asm volatile("movbeq (%1,%2,4), %0" : "=r"(v) : "r"(m), "r"(7L)); is("base and index", v, __builtin_bswap64(*(uint64_t *)(m + 28)));
  asm volatile("mov %2, %%r13; mov %1, %%r12; movbeq -3(%%r12,%%r13,8), %0" : "=r"(v) : "r"(m), "r"(3L) : "r12", "r13"); is("r12 and r13", v, __builtin_bswap64(*(uint64_t *)(m + 21)));
  asm volatile("mov %1, %%r13; movbeq (%%r13), %0" : "=r"(v) : "r"(m) : "r13"); is("r13 alone", v, __builtin_bswap64(*(uint64_t *)m));
  asm volatile("mov %1, %%r12; movbeq 0x40(%%r12), %0" : "=r"(v) : "r"(m) : "r12"); is("r12 alone", v, __builtin_bswap64(*(uint64_t *)(m + 64)));
  asm volatile("movbeq -0x1000(%1), %0" : "=r"(v) : "r"(m + 0x1000)); is("a long way back", v, __builtin_bswap64(*(uint64_t *)m));
  asm volatile("movbeq %1, %0" : "=r"(v) : "m"(own)); is("the thread's own", v, 0x0807060504030201);
  asm volatile("movbel %1, %k0" : "=r"(w) : "m"(m[3])); is("from here", w, __builtin_bswap32(*(uint32_t *)(m + 3)));
  asm volatile("push %1; movbeq (%%rsp), %0; pop %1" : "=&r"(v) : "r"(0x0102030405060708L)); is("the stack", v, 0x0807060504030201);
  asm volatile("cmp %1, %1; movbew (%2), %w0; setz %b0" : "=&q"(x) : "r"(1L), "r"(m)); is("the flags stay", x & 255, 1);
  unsigned char *p = mmap(0, 12288, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); munmap(p + 8192, 4096);
  asm volatile("movbeq %0, 4092(%1)" : : "r"(0x0102030405060708L), "r"(p) : "memory"); is("over two new pages", *(uint64_t *)(p + 4092), 0x0807060504030201);
  struct sigaction s = {0}; s.sa_sigaction = h; s.sa_flags = SA_SIGINFO; sigaction(SIGSEGV, &s, 0); sigaction(SIGILL, &s, 0);
  int r = sigsetjmp(j, 1); if (!r) asm volatile("movbeq (%0), %%rax" : : "r"(0x1230L) : "rax"); is("nothing there", r, SIGSEGV); is("where", (long)at, 0x1230);
  mprotect(p, 4096, PROT_READ); r = sigsetjmp(j, 1); if (!r) asm volatile("movbel %%eax, (%0)" : : "r"(p + 16)); is("only to be read", r, SIGSEGV); is("where", (long)at, (long)(p + 16));
  r = sigsetjmp(j, 1); if (!r) asm volatile("ud2"); is("another one", r, SIGILL);
  printf("%d done, %d wrong\n", done, bad); return bad != 0; }
