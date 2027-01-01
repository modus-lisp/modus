/* clock.c -- the time, without a syscall: the page that Linux calls the vDSO, in every program of a space (net/x64-linux.lisp, LX-CLOCK-PAGE).
   It must say what LX-NS does, to the microsecond, since programs compare the two: the same division of the same counter.
   gen-clock.sh puts its bytes there.  Modus writes the numbers, at the page's end: HZ, the counter's rate; AHEAD and START,
   seconds to add, for every clock and for the time of day; TURN, one more before and after they change. */
typedef unsigned long u64;
struct ts { long s, n; };
struct numbers { volatile u64 turn, hz, ahead, start; };
extern const struct numbers numbers __attribute__((visibility("hidden")));
static inline void now(int wall, struct ts *t) {
  u64 turn, hz, n, s; unsigned lo, hi;
  do {
    turn = numbers.turn;
    __asm__ volatile("lfence; rdtsc" : "=a"(lo), "=d"(hi) : : "memory");
    n = lo | (u64)hi << 32; hz = numbers.hz; s = numbers.ahead + (wall ? numbers.start : 0);
    __asm__ volatile("" : : : "memory");
  } while (turn != numbers.turn || (turn & 1));
  t->s = s + n / hz; t->n = n % hz * 1000000 / hz * 1000;
}
int __vdso_clock_gettime(int clock, struct ts *t) {
  if ((unsigned)clock > 11) { long r; __asm__ volatile("syscall" : "=a"(r) : "0"(228), "D"((long)clock), "S"(t) : "rcx", "r11", "memory"); return r; }
  now(0x921 >> clock & 1, t); return 0;                      /* 0, 5, 8 and 11: LX-WALL-P */
}
int __vdso_gettimeofday(struct ts *t, void *zone) { if (t) { now(1, t); t->n /= 1000; } return 0; }
long __vdso_time(long *p) { struct ts t; now(1, &t); if (p) *p = t.s; return t.s; }
int clock_gettime(int, struct ts *) __attribute__((weak, alias("__vdso_clock_gettime")));
int gettimeofday(struct ts *, void *) __attribute__((weak, alias("__vdso_gettimeofday")));
long time(long *) __attribute__((weak, alias("__vdso_time")));
