# Threads on bare x86-64 (MODUS_X64_THREADS)

Status: design, phase 1 in progress (2026-12-10).  Target: the ThinkPad T420 desk
(i5-2520M, 2 cores / 4 threads), so that libraries written for threads -- glass's
admission and DM bot, cl-nostr's relay links, ICE, webrtc-data -- run unchanged.

## Phase 1: preemptive threads on core 0

The Pi's CORE 0 model (vessel `kernel/net/bare-threads.lisp`), on x64:

- The main thread is core 0's scheduler.  `SB-THREAD:MAKE-THREAD` starts a *slot*:
  a stack, a window and a per-CPU block of its own, run as a coroutine of main and
  allocating in REGION 0 with it.  A slot may store anything anywhere.
- A slot runs until it blocks (mutex, condition, sleep, join), yields, ends, or its
  10 ms slice is over; it then switches to main.  Main runs ready slots wherever it
  would otherwise wait (`%bt-main-wait`, `bt-yield`, the desk's frame wait).
- PREEMPTION is at safepoints, never from inside an interrupt: the slice deadline is a
  TSC value in the slot's per-CPU block; the back-edge poll and the allocation entry
  compare it and, past it, call the preempt routine (a switch to main).  A loop that
  neither allocates nor has a back-edge poll keeps the core (as on the Pi).
- Main is not preempted.

What x64 brings already (hosted Linux uses the same contract as the Pi): the thread
page at [#x10000DA8], table +#x13000, records +#x100+#x80*i with the collector words
+#x68 (0 out, 1 parked, 2 safe, 3 running), +#x70 published SP, +#x78 stack top; the
stop flag #x10000FC8; region-0 stop-the-world scanning every SAFE/PARKED record's
stack and window; deep per-thread special binding once the gate (#x10000DB8) opens.

What bare x64 lacks, and phase 1 adds:

1. FS/GS bases.  Per-thread window = FS base (window - #x10000000), per-CPU block =
   GS base (CPU id at GS:[16] = record index).  Set by WRMSR #xC0000100 / #xC0000101
   in the switch stub (x86 bytes in an exec page, like the T420's blit).
2. The image compiled with the window on (`*x64-tls-window*`, `*tls-window*`) and
   stop-the-world on (`*x64-stw*`), with a BARE arm for its waits: PAUSE spins
   instead of FUTEX syscalls, the back-edge clamp emitted without Linux mode, and the
   `%gc-safe-enter/leave` traps live.
3. Preemption: a TSC deadline at per-CPU +#x3F00, checked where the clamp is.
4. `bare-threads-x64.lisp` after `bare-threads.lisp`: the x64 memory map, ticks from
   RDTSC, the x86 stubs, and `%bt-ncores` = 1.

### How it is built (2026-12-10)

- `MODUS_X64_THREADS=1` (build-cl-repl-common, x64 only) compiles the image with
  `*tls-window*`, `*x64-tls-window*`, `*x64-stw*` and `*park-safepoints*`; the JIT
  co-init (build-cli-common) keeps the same flags for bare JIT pages.  No `:stw`
  layout key: that selects hosted's per-thread fault record, which bare x64 does not
  have.
- translate-x64, bare arms (`x64-bare-stw-p`): `x64-stw-futex` is a PAUSE that
  returns 0, so every stop-the-world wait spins; every YIELD back-edge carries the
  clamp; the back-edge poll also tests the PREEMPT word #x10000D40; the collector
  entry, when that word is set, clears it and calls the routine at #x10000D48 with
  R10 = the old R12, then rejoins the reload path (R12/R14 are region 0's again).
- vessel `kernel/net/bare-threads-x64.lisp` (after `bare-threads.lisp`) and its
  native half `test/x64-threads/stubs.s`: SWITCH (all GPRs but R12/R14/R15 and
  XMM0-15 pushed, SP published, SAFE, region 0's frontier stored, WRMSR FS/GS, the
  incoming R12/R14 loaded), PREEMPT, the timer ISR (chains to the PIT ISR it
  replaces at IDT vector 0x20) and INIT.
- Thread memory is one 19 MB block carved from the JIT exec arena with
  `%mmap-exec-page`: the UEFI stub backed that arena with pages of its own, so no
  fixed physical range has to be free.
- A thread's result comes back by pointer (one heap), not by copy.

### Windows and handler frames

The bare image keeps its handler frames FS-relative: 1024 frames at FS:#x0FD00000
(big heap) or 64 at FS:#x10000408.  A slot whose window is at W therefore keeps its
frames at W - #x300000 (+32 KB).  Windows are placed so that range is free.

Main's FS base stays 0: its window is the BSS page [#x10000000, #x10001000).  Window
words above +#x1000 (hosted-only: the shared-store guard +#x5040.., the fault record
+#x5610..) are heap addresses for main on bare x64, so bare keeps the r0-count snapshot
in the window at #x10000300 (x64-r0-count-addr), not at +#x5010.

### The heap

There is no lock arena.  Hosted threads have heaps of their own, so what they make under the
runtime lock goes into an arena, and a collection copies that arena's live objects as well as
region 0's.  Here every thread allocates in region 0: `%RT-ARENA-CARVE` only answers 1, the
arena word (#x10000D98) stays 0, and a collection copies region 0 and nothing else.  That
always fits, so there is no slack above the semispaces (hosted's `%RT-ARENA-SLACK`) and
`GC-TENURE` leaves no gap between the young halves, whether it ran before the threads or after.
Give bare x64 an arena, and it needs both.

The collector looks for the arena's bounds at the thread table's band word (+0x58) + 0xBC00,
band or no band, so the band has to name memory where those words are 0: the thread page.

Vessel `test/x64-threads/gc-room.l` checks all of this, on every heap layout.

### Faults

The boot fault ISR (boot-x64, IDT+0x820, vectors 6/13/14) pops ABSOLUTE handler
state, and it stores the faulting RIP at #x10000C30.  Once the binding gate is open,
that word is main's self slot, so the first hardware fault broke every special
lookup after it.  The symptoms were an uncaught TYPE-ERROR, then a hang, even on main.

%BT-INIT therefore points #GP/#PF/#UD at the stubs' FAULT (stubs.s, S+0x600):
- It runs the same recovery on the interrupted thread's FS-relative handler state.
  Main's FS base is 0, so on main these are the same words.
- It makes no RIP store.
- It sets the pending-fault word #x10000CB0: 11 for #GP/#PF, 4 for #UD.  The handler
  therefore gets a MEMORY-FAULT-ERROR or ILLEGAL-INSTRUCTION-ERROR.  The boot ISR
  leaves the word alone, so there the handler gets a stale *CURRENT-CONDITION*:
  PROGRAM-ERROR on main, NIL in a thread, which escaped.
- With no handler armed, it falls to the boot ISR (rescue or halt).

The frame base is read from the boot ISR's own `add r11, imm32`.  When that byte
pattern is not there, the vectors are left alone.  The pending word is
process-global: right for one core, where nothing switches between the landing and
%TAKE-PENDING-FAULT, but phase 2 needs a per-thread one.

### Coroutines

The same records carry coroutines of the main thread (vessel
`kernel/net/bare-coroutines-x64.lisp`, docs/coroutines.md "Bare x86-64").  A coroutine is
a record in run state 5, which the scheduler never picks.  A transfer re-points record 0
at the target and parks the leaving computation in its own record (main's own in
record 1).

### Known holes (phase 1)

- The JIT exec-page bump at #x10000FB8 is a plain store: one core only.

## Phase 2: the second core

AP trampoline at #x8000 (real mode -> long mode, the BSP's CR0/CR3/CR4/EFER/GDT/IDT),
its own TSS, INIT-SIPI-SIPI to the second core's APIC ID, a per-core heap region and
the SIBLING collection mode, the cross-core stop-the-world (spin) handshake, and the
r0-count word relocated for main.
