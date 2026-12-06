# The MVM back ends: what is measured, and how

Moved out of the README on 2026-12-06; the README keeps the summary table.

**Eight of the nine run compiled Lisp in QEMU, verified by the ladder below.**
The ninth, AArch64 RPi, shares AArch64's translator and runs the full CL image
on real boards; it is simply not a ladder target.  The ladder measures the code
generator, not the system: the platform tables in the [README](../README.md) say which images run the
full Common Lisp.

### Back end — measured

Every architecture below boots in QEMU, runs compiled Lisp, and returns the
right answer for a 14-rung ladder: a call, add/multiply, a branch, an argument,
recursion, `(factorial 10)`, `cons`/`car`/`cdr`, a loop with an early return,
three live variables, arrays, byte vectors, strings and SAPs. The answer is
read back out of guest memory over QMP and compared to an expected value —
"the image wrote something" is not a pass. **120/120** — eight architectures
x fifteen rungs, with the control answering WRONG first.

| Architecture | Bits | Endian | Translator | QEMU target | Opcodes | Ladder |
|-------------|:----:|:------:|:----------:|-------------|:-------:|:------:|
| x86-64      | 64 | little | translate-x64.lisp     | `qemu-system-x86_64`                  | 137/144 | 15/15 |
| AArch64     | 64 | little | translate-aarch64.lisp | `qemu-system-aarch64 -M virt`         | 138/144 | 15/15 |
| i386        | 32 | little | translate-i386.lisp    | `qemu-system-i386`                    | 102/144 | 15/15 |
| ARM32       | 32 | little | translate-arm32.lisp   | `qemu-system-arm -M raspi2b`          |  92/144 | 15/15 |
| RISC-V 64   | 64 | little | translate-riscv.lisp   | `qemu-system-riscv64 -M virt`         |  92/144 | 15/15 |
| RISC-V 32   | 32 | little | translate-riscv.lisp   | hosted only so far (see below)        | (shared) | 15/15 hosted |
| PPC64       | 64 | big    | translate-ppc.lisp     | `qemu-system-ppc64 -M powernv`        |  92/144 | 15/15 |
| PPC32       | 32 | big    | translate-ppc.lisp     | `qemu-system-ppc -M ppce500`          |  92/144 | 15/15 |
| 68k         | 32 | big    | translate-68k.lisp     | `qemu-system-m68k -M virt`            |  92/144 | 15/15 |
| AArch64 RPi | 64 | little | translate-aarch64.lisp | `qemu-system-aarch64 -M raspi3b`      | (shared) | not in the ladder |

The opcode counts are the honest measure of how much of the ISA each back end
covers, but they are a poor proxy for capability and should not be read as a
ranking: AArch64 carries 138 and was, until 5b187e4, missing two opcodes i386
has. The ten i386 implements that the four 92s do not are the seven float ops,
`:fn-addr`, `:li-const` and `:bvs` — each blocked on something specific rather
than merely unwritten (floats need the FPU enabled in each boot stub, which
i386 itself does not do; `:li-const` is only ever emitted by the in-image
compiler; `:bvs` is a design question on RISC-V, which has no condition flags).

### Payload — one image per platform, everything else loaded

The direction held: one Common Lisp image per platform, and everything else
arriving as source it loads.  x86-64, AArch64, i386 and ARM32 run the full CL
on bare metal, and six architectures run it hosted; SSH, Quicklisp and the
board's desktop are code the image loads or bakes from the same sources.  The
mini-Lisp that the early images ran is retired (docs/mini-lisp-archive.md,
tag `mini-lisp-final`).  RISC-V, PowerPC and 68k bare metal pass the ladder but
have no CL image yet.

### What is and is not gated

The ladder is a gate you can run:

```bash
scripts/arch-ladder-gate.sh                 # every arch, every rung
scripts/arch-ladder-gate.sh riscv64 68k     # just these
```

**It proves it can fail before it claims anything.** The first thing it does is
run one rung with a deliberately wrong expected value and require the harness to
report that the image *built, ran, and answered wrong* — a distinct exit code, so
a control that "fails" merely because nothing compiled is rejected rather than
believed. (That is not a hypothetical: a broken build once printed "the gate can
fail" above fourteen BUILD-FAILs.) If the control passes, or cannot answer at
all, it refuses to run the ladder. A gate nobody has
seen fail is not evidence — which is the lesson this table was built out of.
"All 9 architectures compile and produce correct output (factorial 3628800) in
QEMU" stood in this file for months, and not one of those images had a serial
output path to print with.

It is not yet wired into CI, and an architecture whose `qemu-system-*` is not
installed is reported as SKIP rather than silently dropped.

### Hosted Linux ports — the same rungs in seconds, not ninety minutes

Bare metal needs a boot stub, an FPU enable, a collector bring-up and a UART
driver before an image can say anything. Hosted Linux needs none of it: `mmap`
supplies memory, `write(2)` is the console, and a fault is a signal. So a
hosted port reaches a working image far sooner, and — because it has a console —
the same fourteen rungs can be graded by reading four bytes off stdout instead
of booting a machine and reading guest memory over QMP.

| Port | ELF | Build | Run | Hosted ladder |
|------|-----|-------|-----|:-------------:|
| Linux/RV64  | ELF64-LE, EM_RISCV | `mvm/build-riscv-linux.lisp`   | `qemu-riscv64-static` | 15/15 |
| Linux/RV32  | ELF32-LE, EM_RISCV | `mvm/build-riscv32-linux.lisp` | `qemu-riscv32-static` | 15/15 |
| Linux/ARM32 | ELF32-LE, EM_ARM   | `mvm/build-arm32-linux.lisp`   | `qemu-arm-static`     | 15/15 |
| Linux/PPC64 | ELF64-**BE**, EM_PPC64 | `mvm/build-ppc64-linux.lisp` | `qemu-ppc64-static`  | 15/15 |
| Linux/PPC32 | ELF32-**BE**, EM_PPC   | `mvm/build-ppc32-linux.lisp` | `qemu-ppc-static`    | 15/15 |
| Linux/m68k  | ELF32-**BE**, EM_68K   | `mvm/build-68k-linux.lisp`   | `qemu-m68k-static`   | 15/15 |

```bash
scripts/hosted-ladder.py riscv32            # one port, all rungs
scripts/hosted-ladder.py --all              # every hosted port with a source build
HOSTED_LADDER_JOBS=12 scripts/hosted-ladder.py 68k
```

Cells run in PARALLEL — each has its own temp directory, output path and emulator
process, so the only thing that was ever sequential about this was the loop.  Six
ports x fifteen rungs finishes in minutes; the full-system gate needs about ninety.

**THE BIG-ENDIAN PORTS NEEDED NO NEW ELF WRITER.**  `mvm/cross.lisp` already had
`wrap-in-elf32-be` and `wrap-in-elf64-be` for the bare-metal images, reached by
the GENERIC arm of the wrapper dispatch — so what these ports needed was the
right descriptor, not new code.  Their syscall ABIs are the new part: PowerPC
signals an error in CR0.SO rather than by negating the return, so the "negative
means errno" test every other port here uses cannot work; and m68k passes
arguments in `d1,d2,d3,d4,d5` and then **`a0`**, the only mixed argument bank in
the tree.

It carries the full-system harness's two rules unchanged: the expected value is
mandatory, and one rung runs first with a deliberately wrong expectation and
must FAIL. That is not ceremony — `r13-sap` on RV32 returned a clean, plausible
**0**, because a 4-byte read past a granule boundary landed on zeroed heap. A
harness that accepted "the image printed something" would have called it a pass.

**RV32 is the embedded RISC-V** — GD32VF103, ESP32-C3, CH32V, the SiFive E
cores — and it shares the whole back end with RV64 on the PPC dual-width model:
one translator, `*riscv-64-bit*` set by the installer, everything width-
dependent derived from it. Three things are not merely narrower there, and each
was a bug before it was a comment: `SLLI`'s shift-amount field is **five** bits,
so the RV64 mask-to-24-bits distance of 40 sets bit 25 (funct7) and is a
reserved instruction rather than a shift; `AMOSWAP.D` does not exist, because
funct3 encodes the access width; and `#x80000000` is an ordinary RV32 value that
nonetheless falls outside signed-32, so the 64-bit immediate chain would run and
build a value the register cannot hold.

One hosted trap worth knowing before it costs an afternoon: **`qemu-*-static`
rejects a non-executable file silently, with exit 1 and nothing on stderr** —
indistinguishable from "file not found". The builds write mode 644, so a first
run looks like a broken image. Same shape as the i386 `binfmt_misc` trap
documented in CLAUDE.md.
