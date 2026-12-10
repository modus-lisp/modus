# prof: a sampling profiler for hosted x86-64 and AArch64 Linux modus

A statistical CPU profiler that runs inside the image: no ptrace, no perf, no
rebuild.  Those are often refused (yama `ptrace_scope`, `perf_event_paranoid`,
an Android app's seccomp); a SIGPROF handler in our own process is not.  The
same file runs on x86-64 and AArch64 -- a Pi, an ARM server, and an image
hosted inside an Android app (vessel's `MODUS_ANDROID_INPROC=1`).

    ./modus --load tools/prof/prof.lisp --eval '(modus-int::prof-start "/tmp/run.samples")' \
            --load workload.lisp --eval '(modus-int::prof-stop)'
    python3 tools/prof/prof.py /tmp/run.samples ./modus
    python3 tools/prof/prof.py /tmp/run.samples ./modus --callers '%DYNB-FIND' --depth 4

One thread only -- a game's loop, a server's worker -- with `:thread t`, from
that thread:

    (modus-int::prof-start "/tmp/loop.samples" :thread t :usec 1000)

Where its time goes, waits included -- a blocked read or write is sampled as
its caller chain -- with `:wall t` (real time instead of the thread's CPU time):

    (modus-int::prof-start "/tmp/loop.samples" :thread t :wall t :usec 1000)

## Pieces

* `prof.lisp` -- `(prof-start PATH &key (usec 4000) thread)`, `(prof-stop)`,
  `(prof-write-jit-map PATH)`, in `MODUS-INT`.  `PROF-START` arms
  `ITIMER_PROF`: every `USEC` of process CPU time the kernel interrupts whichever
  thread is running, and the handler appends one record to `PATH`.  With
  `:THREAD T` it arms a POSIX timer on the calling thread's CPU clock that
  signals that thread alone (`CLOCK_THREAD_CPUTIME_ID`, `SIGEV_THREAD_ID`) --
  in an Android app, where most of the process's CPU is ART's and the GPU
  driver's, the one to use.  `PROF-STOP` stops the timer and writes
  `PATH.jitmap`.
* `handler-x64.s`, `handler-aarch64.s` -- the handlers, 292 and 256 bytes,
  which `PROF-START` copies into an executable page.  Each reads the
  interrupted PC and frame pointer from the ucontext and walks the frame
  chain (x64: every compiled function opens `push rbp / mov rbp,rsp`; AArch64:
  every translated function stores a frame record, `[x29]` = the caller's x29,
  `[x29+8]` = its return), reading each frame with `process_vm_readv` on its
  own pid, so a frame pointer that lies ends the walk with an error code
  instead of a fault inside a signal handler.  The AArch64 one also records
  the interrupted LR and uses only x0-x15: under Android's libsigchain it is
  called as a C function, whose caller expects x19-x28 back, and x18 is the
  shadow call stack.  `make-handler.sh x64|aarch64` reassembles one and prints
  the hex and the two offsets `prof.lisp` embeds.
* `prof.py` -- self and inclusive counts, `--callers NAME` (the commonest
  caller chains under NAME), `--tid`, `--folded OUT` for flamegraph.pl.

## Formats

Samples: records of little-endian u64s.  First a header, `[0] [1] [magic]`,
magic = `"MODPROF"` (#x4D4F4450524F46) shifted left 8, ORed with 1 (x86-64) or
2 (AArch64); then one record per sample:

    x86-64:   [tid] [n] [rip] [ret 1] .. [ret n-1]
    AArch64:  [tid] [n] [pc] [lr] [ret 1] .. [ret n-2]

`prof.py` puts the AArch64 LR on the stack only when it names a function other
than the PC's and the first return's: the caller of a function stopped before
its prologue stored the frame record.  A file without the header is read as
x86-64 unless `--arch aarch64` says otherwise.

JIT map: `MODUS_SYMMAP`'s rows (`virtual-addr TAB size TAB native-offset TAB
name`, `#` comments), from `*JIT-CODE-MAP*` -- kept by both JITs, main thread
only.  The image's own functions are named through `nm` on the executable
(`prof.py` tries `nm`, `aarch64-linux-gnu-nm`, `llvm-nm`), or a `MODUS_SYMMAP`
file given as the image argument -- an AArch64 build writes one with
`MODUS_SYMMAP=PATH`.

The runtime's stubs after the last function -- the GC trampoline, the
allocation and collector-bitmap subroutines -- are one x86-64 ELF symbol,
`%RUNTIME-STUBS`.  An image built before it had them inside the last
function's size, so its samples there were charged to that function
(`%STATIC-SYMBOL-REF` on a 2026-12 build: 3.5% of cortez's boot, nearly all
of it the cons-kind bitmap subroutine's `BTS`).

## Limits

* Hosted Linux only (the syscall numbers, the ucontext offsets).  vessel's
  `MODUS_SHIM_PROFILE` covers the macOS shim.
* A function JIT'd off the main thread, or JIT'd and freed before
  `PROF-STOP`, is not in the map; its samples print as `?ADDRESS`.
* Without `:thread`, samples are per process CPU, on whichever thread is
  running; `--tid` splits them.  A coroutine or actor runs on its scheduler's
  thread, so it shares that tid.
* The kernel's tick bounds the rate: a 1000 us timer on a 250 Hz kernel
  fires every 4 ms.
* Everything is raw syscalls: a file stream in a threaded image writes a byte
  per syscall, which would cost seconds and put the profiler in its own
  profile.

## What it found

Cortez's TI Explorer boot (2026-12): `%FIND-SETF-FUNCTION` (8.7%, a linear
alist walk -- now an index) and `%DYNB-FIND` (10-15%: coroutine windows had
no wide bound-key filter, so reads of globals they never bound walked the
binding stack -- see `test/coroutine-binding-filter.lisp`).  Later the same month: the reader's token lists and symbol lookups (now a
reused buffer and `%GETHASH-STRING`), the condition registry walked by
every `TYPEP` (now an index), and the collector bitmaps' `BTS` to memory
(now a load, a register `BTS` and a store).
