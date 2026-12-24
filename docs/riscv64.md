# Hosted RISC-V

`mvm/build-riscv64-cli.lisp` builds the hosted CLI for Linux/riscv64, a static ELF with the same
command line as x64's `./modus`:

```bash
sbcl --dynamic-space-size 12288 --script mvm/build-riscv64-cli.lisp    # MODUS_CLI_OUT=PATH
qemu-riscv64-static /tmp/modus-riscv64-cli --eval '(print (+ 1 2))' --quit
```

It uses the shared 64-bit pea layers (x64, aarch64 and riscv64 are one class). It has native
threads, sockets and `RUN-PROGRAM`. It cannot save a core (`SAVE-AND-DIE` says so), and its heap is
a fixed size: `--dynamic-space-size` does nothing.

## Threads

On by default; `MODUS_NO_THREADS=1` builds without them, with the memory layout of 32-bit RISC-V.
The runtime is the one hosted x86-64 and AArch64 use (`net/hosted-sync.lisp`): each thread has its
own heap region and window, and a collection of the shared region stops the others.

- **The window.** `tp` holds the thread's offset from the main thread's window at `#x10000000`,
  and is 0 on the main thread. Layout and block size (`#x11000`) are AArch64's, so one pea layer
  serves both; only the handler frames differ (42 of 96 bytes, then the extension).
- **The routines** in `mvm/translate-riscv-threads.lisp` (collector, stop-the-world, store guard,
  signal handlers) are emitted once into the image. Code compiled at run time reaches them through
  the export table.
- **The heap** is two semispaces from `#x2000000000`, with the object bitmaps at `#x60000000`.
- **System calls.** `net/` and `lib/` give x86-64 numbers; `mvm/riscv64-syscalls.lisp` translates
  them as the image is built, and an unknown one fails the build.

The native tier's tables belong to the process and change under the runtime lock. A translation's
own memory comes from the calling thread's heap, because the lock's arena is too small for it; what
the tables keep is made in the arena (`%NRV-SHARED`).

As on every hosted port, a `DEFUN`, or an `EVAL` that makes a closure, is refused on a thread other
than the main one.

## The native tier

On by default; `MODUS_RV64_JIT=0` builds without it, and everything loaded or typed is then
interpreted. `mvm/jit-riscv-native.lisp` uses the i386, PowerPC and arm32 tiers' design: the image
carries `translate-riscv.lisp`, and its own copy translates

- a `DEFUN` at its first call;
- `(compile 'f)` at once;
- a top-level form that builds closures: as it runs when one of them captures something, and
  otherwise each lambda's module at the first call (`*LAZY-FORMS*` in `mvm/mvm-eval.lisp`; the
  form itself is interpreted, once).

What it can't translate stays interpreted, with the reason in `MODUS-INT::*NRV-REFUSED*`: the
four-lane vector operations (`V4-*`, `VI-*`), which would need the V extension, are the known case.

| Place | What |
|---|---|
| `#x50000000` | the code area, 256 MB of addresses, mapped at first use and committed as written |
| `#x10000FB8` | the vector of constants and late-bound names, a collector root |
| in front of `%NRV-EXPORT-TABLE` | the export table: the image routines that are not functions |

Everything is within the 2 GB that `AUIPC`+`JALR` reaches, so image functions are called directly.
Unboxed floats use `f2` to `f31`; `f0` and `f1` are the boxed operations' scratch.
`RV-TRANSLATE-RUNTIME-OP` in `translate-riscv.lisp` has the operations that only run-time code uses.

`(fib 24)` under qemu-user: about 5 s interpreted, 6 ms native.

## 32 bits

`mvm/build-riscv32-cli.lisp` has the same tier (`MODUS_RV32_JIT=0` builds without it); it has no
threads. It uses the layers every 32-bit image shares. A 32-bit word can be a bignum there, so
the translator emits an instruction as two 16-bit halves (`RV-EMIT-HALVES`). The code area is 112
MB at `#x08000000`, below `2^29`, where every address is a fixnum.

`(fib 20)` under qemu-user: 1.2 s interpreted, 12 ms native. Loading natrium's pea takes 6 s.

## Tests

`test/run-hosted-threads.sh IMAGE 4 qemu-riscv64-static` (threads, the tier under them),
`test/runtime-ops.lisp` (each run-time operation against SBCL's answer), `test/pea-old.sh IMAGE 64`
and `scripts/allarch-ansi.sh DIR riscv64`. For 32 bits: `test/pea-old.sh IMAGE i386`,
`test/lazy-lambdas.lisp`, `test/gc-big-array-straddle.lisp` and `scripts/allarch-ansi.sh DIR riscv32`.
