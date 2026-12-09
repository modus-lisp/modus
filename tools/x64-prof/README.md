# x64-prof: a sampling profiler for hosted x86-64 Linux modus

A statistical CPU profiler that runs inside the image: no ptrace, no perf, no
rebuild.  Both of those are often refused on shared hosts (yama
`ptrace_scope`, `perf_event_paranoid`); a SIGPROF handler in our own process is
not.

    ./modus --load tools/x64-prof/x64-prof.lisp --eval '(modus-int::prof-start "/tmp/run.samples")' \
            --load workload.lisp --eval '(modus-int::prof-stop)'
    python3 tools/x64-prof/x64prof.py /tmp/run.samples ./modus
    python3 tools/x64-prof/x64prof.py /tmp/run.samples ./modus --callers '%DYNB-FIND' --depth 4

## Pieces

* `x64-prof.lisp` -- `(prof-start PATH &key (usec 4000))`, `(prof-stop)`,
  `(prof-write-jit-map PATH)`, in `MODUS-INT`.  `PROF-START` arms
  `ITIMER_PROF`: every `USEC` of process CPU time the kernel interrupts whichever
  thread is running, and the handler appends one record to `PATH`.
  `PROF-STOP` stops the timer and writes `PATH.jitmap`.
* `handler.s` -- the handler, 292 bytes of x86-64 that `PROF-START` copies into
  an executable page.  It reads the interrupted RIP/RBP/RSP from the
  ucontext and walks the RBP chain (every compiled function opens
  `push rbp / mov rbp,rsp`), reading each frame with `process_vm_readv` on its
  own pid, so a frame pointer that lies ends the walk with an error code
  instead of a fault inside a signal handler.  `make-handler.sh` reassembles it
  and prints the hex and the two offsets `x64-prof.lisp` embeds.
* `x64prof.py` -- self and inclusive counts, `--callers NAME` (the commonest
  caller chains under NAME), `--tid`, `--folded OUT` for flamegraph.pl.

## Formats

Samples: records of little-endian u64s, `[tid] [n] [rip] [ret 1] .. [ret n-1]`.

JIT map: `MODUS_SYMMAP`'s rows (`virtual-addr TAB size TAB native-offset TAB
name`, `#` comments), from `*JIT-CODE-MAP*`.  The image's own functions are
named through `nm` on the executable, or a `MODUS_SYMMAP` file given as the
image argument.

## Limits

* Hosted x86-64 Linux only (the syscall numbers, the ucontext offsets, RBP
  frames).  vessel's `MODUS_SHIM_PROFILE` covers the macOS shim.
* A function JIT'd and freed before `PROF-STOP` is not in the map; its samples
  print as `?ADDRESS`.
* Samples are per process CPU, on whichever thread is running; `--tid` splits
  them.  A coroutine or actor runs on its scheduler's thread, so it shares
  that tid.
* Everything is raw syscalls: a file stream in a threaded image writes a byte
  per syscall, which would cost seconds and put the profiler in its own
  profile.

## What it found

Cortez's TI Explorer boot (2026-12): `%FIND-SETF-FUNCTION` (8.7%, a linear
alist walk -- now an index) and `%DYNB-FIND` (10-15%: coroutine windows had
no wide bound-key filter, so reads of globals they never bound walked the
binding stack -- see `test/coroutine-binding-filter.lisp`).
