# Divergences: where translate-aarch64 and the MVM spec differ

Found by `tmpltest` (words against the translator, then behaviour on random states against
`Mvmproof.step`) and by the proofs.

| # | What | Where it shows | Reached? | Status |
|---|---|---|---|---|
| 1 | `:shl`/`:shr`/`:sar` by an immediate ≥ 64: the UBFM/SBFM fields hold the count mod 64, so `shl`/`shr` by 64 were a move, by 65 a shift by 1; `sar` by 64-126 shifted by n-64.  The spec (and the interpreter, and x64 since modus 9955f56a) gives 0 for `shl`/`shr` and the sign everywhere for `sar`. | 3,992 of 12,000 shift templates (n = 64, 65, 127, 255; `sar` by 127 and 255 happen to be right) | not checked yet | fixed on modus main (84b71a4a, 2026-12-23) |
| 2 | `:array-len` loads the header at `[Vs-9]` with no tag check.  The spec (and x64 and i386) gives 0 for a word that is not an object, or is T. | the `array-len` templates; the merged bounds check uses the same arm | yes: on the hosted CLI `(svref 5 0)` and `(aref t 0)` signal MEMORY-FAULT-ERROR where x64 signals TYPE-ERROR, and a declared `aref` of a cons returned a word (test/bounds-check.lisp) | fixed on modus main (6091a3af, 2026-12-23), for arm32, 68k, ppc and riscv too |
| 3 | `:alloc-cons` returned VA itself, without the cons tag.  The spec and the other ports give VA + 1. | the `alloc-cons` templates | no: nothing emits `:alloc-cons` | fixed on modus main (32c4b5f3, 2026-12-23) |
| 4 | Words of a new object.  `alloc-cons` zeroes both words and `alloc-string` its elements, where the spec leaves what was there; an object with an odd count of slots keeps an old alignment word at its end, where the spec zeroes it (packed vectors likewise). | `Loose` in `Proofs/AllocOps.lean` | yes, harmless: a program writes the first two before it reads them, and the AArch64 collector walks an object by its header, so never reads the last | left as it is |
| 5 | A frame of 121 to 128 slots: the frame was one size for every function, and its last slots lay on V14, V15 and the saved registers. | functions with about 124 to 127 locals (`test/frame-slots-128.lisp`) | yes: the CLI gives wrong values, SBCL and the fixed build right ones | fixed on modus main (a14c5b98, 2026-12-23) |
| 6 | `fn-addr` of a name the build has no function for loaded the fixnum 0.  x64, riscv and arm32 load NIL, so that a `funcall` signals UNDEFINED-FUNCTION and an `if` sees false. | the image check: 16 sites, all in one function of the CLI | yes, the sites are there; no wrong behaviour was looked for | fixed on modus main (10d157ca, 2026-12-23).  A CLI built from it is `PLACED`, and the 16 sites are the proved `mov` from VN |
| 7 | Trap 0x300 (one byte to fd 1) put its byte at one fixed address for all threads, so two threads that print could write each other's bytes. | reading the trap for its proof | yes: `test/serial-char-threads.sh` fails on the old build | fixed on modus main (7fa7ab42, 2026-12-24) |
| 8 | The numbers of system calls.  The source writes x86-64's and the trap turns them into AArch64's; 75 and 77 (`fdatasync`, `ftruncate`) were wrong or missing in the table, so `ftruncate` made another call. The other ports that are not x64 had wrong numbers too. | comparing the table with Linux's | yes: `test/hosted-storage.lisp` fails on the old builds | fixed on modus main (2046f151, 2026-12-24) |
| 9 | Trap 0x503 (`syscall3-raw`) hands the kernel its number as it is: AArch64's, where `syscall3` takes x86-64's and translates it. | writing its spec | only from the interpreter, for a program that calls `syscall3-raw` itself; nothing in modus does | left alone |

## Not divergences, but obligations

- **V0 and VR are both x0.**  A template that writes one changes the other.  The theorems say so (the other
  is in the clobber set afterwards; a move between the two leaves both good).  Code that needs different values in
  V0 and VR at once would be miscompiled.  `imgcheck --flow` finds no such read in the CLI.
- **The slot cache** (`*a64-slot-cache*`) is modelled: `Placed` carries it from instruction to instruction, and
  `Proofs/Cache.lean` proves that a slot read answered from it is right.
- **The merged bounds check** leaves the length in its register where the five instructions it replaces leave
  something else, on the way to the error.  Nobody reads that register there (`--flow`).
- **What else `--flow` reports in the CLI**, none of it a bug:
  - 12 reads of V1 or V2 after a cold `BIGNUM-ASH` call that does not save them.  `%pure-simple-expr-p` allows it
    only where the shift's width is proven, so the call cannot run.  13,095 expressions of this kind, compiled on
    the CLI under qemu, all gave SBCL's answer (the November CLI, before modus 87e43ad1, got 8 wrong).
  - Moves of a register that may hold nothing (4,245: functions that shift all their arguments whatever their number)
    are no longer reported: `Runs.movU` gives them a meaning, and Vd may then hold nothing too.  A real use of the
    value is reported at the use, except as a call's argument, which is not checked.
  - 1,736 slot reads in `&rest` functions, which test the argument count first.
  - 4 about the depth of the stack in one function that pushes a run-time number of arguments.
- **After an allocation the program goes on with the template's memory** (`outS`), which differs from the
  spec's at the `Loose` bytes of row 4.
- **A system call loses V1-V3**, as the trap puts the arguments in their registers; so does trap 0x300 with V0-V2.  The spec's x64 rules lose
  other vregs.  `--flow` finds no read of a lost one in the CLI.
- **`div` and `mod` want fixnum words.**  The templates divide the tagged words (SDIV), where the spec (and x64) untags
  first and so drops the low bit of a word that is not a fixnum.  For two fixnums the results are the same (`sdiv_fix`,
  `msub_fix`).  Whether the compiler ever gives them other words was not checked.  By zero SDIV gives 0; the spec has no result.
- **The argument count of trap 0x530** is compared as a 64-bit word here and as a signed 32-bit one on x64.  From 2^31 up x64 copies
  nothing and AArch64 copies 117 words.  No call has that many arguments; `Runs` asks for a count under 2^31.
- **NaNs and doubles that do not fit an integer** come out as ARM's instructions make them, not x86's.  The spec's `Ieee` is x86's, so `Fp.lean`
  has ARM's rules beside it.  A program can see three differences between the ports.  The NaN of an invalid operation is `7FF8000000000000` on ARM and
  `FFF8000000000000` on x86.  Of two NaN operands ARM takes a signalling one first, x86 the first one.  A double too large for 64 bits
  signed becomes the largest or smallest integer, and a NaN 0, where x86 gives `8000000000000000` for all; after the fixnum shift that is
  -1 or 0 on ARM and 0 on x86.  Whether the CLI ever truncates such a double without a range check was not looked at.
- **Tail calls** are not covered; the CLI is built with them off (`*tail-calls*` NIL), and nothing turns them on at run time, so the JIT does not get one from its compiler or a pea
  of this version either.  The template finds the
  saved registers from SP, so it is right only when nothing is pushed.
- **Trap 0x540's `clone` had `CLONE_SETTLS` in its flags (0x3D0F00) and 0 for the new thread's window**, so the thread started with TPIDR_EL0 at 0.
  Since modus 8c5a6fa7 the flags are 0x350F00 and it starts with its parent's; the proof is of these.  Its first words read its window from memory and set it,
  unless that word is 0.
- **Trap 0x520 does not look at what the kernel answers** to its four `rt_sigaction` and to `sigaltstack`: a handler that was not installed goes unseen.
  It loses V1-V3; `--flow` finds no read of a lost one.
