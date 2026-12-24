# Hosted RISC-V 64

`mvm/build-riscv64-cli.lisp` builds the hosted CLI for Linux/riscv64, a static ELF with the same
command line as x64's `./modus`:

```bash
sbcl --dynamic-space-size 12288 --script mvm/build-riscv64-cli.lisp    # MODUS_CLI_OUT=PATH
qemu-riscv64-static /tmp/modus-riscv64-cli --eval '(print (+ 1 2))' --quit
```

It uses the shared 64-bit pea layers (x64, aarch64 and riscv64 are one class). It has no threads,
no `RUN-PROGRAM`, and cannot save a core: `SAVE-AND-DIE` says so.

## The native tier

On by default; `MODUS_RV64_JIT=0` builds without it, and everything loaded or typed is then
interpreted. `mvm/jit-riscv-native.lisp` uses the i386, PowerPC and arm32 tiers' design: the image
carries `translate-riscv.lisp`, and its own copy translates

- a `DEFUN` at its first call;
- `(compile 'f)` at once;
- a top-level form that builds closures, as it runs.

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

Tests: `test/runtime-ops.lisp` (each run-time operation against SBCL's answer), `test/pea-old.sh IMAGE 64`
and `scripts/allarch-ansi.sh DIR riscv64`.
