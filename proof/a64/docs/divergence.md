# Divergences: where translate-aarch64 and the MVM spec differ

Found by `tmpltest` (words against the translator, then behaviour on random states against
`Mvmproof.step`) and by the proofs.

| # | What | Where it shows | Reached? | Status |
|---|---|---|---|---|
| 1 | `:shl`/`:shr`/`:sar` by an immediate ≥ 64: the UBFM/SBFM fields hold the count mod 64, so `shl`/`shr` by 64 were a move, by 65 a shift by 1; `sar` by 64-126 shifted by n-64.  The spec (and the interpreter, and x64 since modus 9955f56a) gives 0 for `shl`/`shr` and the sign everywhere for `sar`. | 3,992 of 12,000 shift templates (n = 64, 65, 127, 255; `sar` by 127 and 255 happen to be right) | not checked yet | fixed on modus main (84b71a4a, 2026-12-23) |
| 2 | `:array-len` loads the header at `[Vs-9]` with no tag check.  The spec (and x64 and i386) gives 0 for a word that is not an object, or is T. | the `array-len` templates; the merged bounds check uses the same arm | yes: on the hosted CLI `(svref 5 0)` and `(aref t 0)` signal MEMORY-FAULT-ERROR where x64 signals TYPE-ERROR, and a declared `aref` of a cons returned a word (test/bounds-check.lisp) | fixed on modus main (6091a3af, 2026-12-23), for arm32, 68k, ppc and riscv too |
| 3 | `:alloc-cons` returned VA itself, without the cons tag.  The spec and the other ports give VA + 1. | the `alloc-cons` templates | no: nothing emits `:alloc-cons` | fixed on modus main (32c4b5f3, 2026-12-23) |
| 4 | Words of a new object.  `alloc-cons` zeroes both words and `alloc-string` its elements, where the spec leaves what was there; an object with an odd count of slots keeps an old alignment word at its end, where the spec zeroes it (packed vectors likewise). | `Loose` in `Proofs/AllocOps.lean` | yes, harmless: a program writes the first two before it reads them, and the AArch64 collector walks an object by its header, so never reads the last | left as it is |
| 5 | A frame of 121 to 128 slots: the frame was one size for every function, and its last slots lay on V14, V15 and the saved registers. | functions with about 124 to 127 locals (`test/frame-slots-128.lisp`) | yes: the CLI gives wrong values, SBCL and the fixed build right ones | fixed on modus's local branch `a64-frame-128` (80c5cfd5), not pushed |

## Not divergences, but obligations

- **V0 and VR are both x0.**  A template that writes one changes the other.  The theorems say
  so (the other is in the clobber set afterwards).  Code that keeps V0 and VR live with
  different values at once would be miscompiled; that's the front end's obligation (not
  checked yet).
- **The slot cache** (`*a64-slot-cache*`): the templates here are cold-cache.  A warm cache
  changes the frame-slot `obj-ref` arm (not in slice 1).
- **Frame slots are cold-cache too.**  In a function the cache may answer a slot read with a `mov`, or with
  nothing.  Those words are not `emitF`'s, so `Placed` does not hold of them (`docs/plan.md` 6).
- **After an allocation the program goes on with the template's memory** (`outS`), which differs from the
  spec's at the `Loose` bytes of row 4.
- **Tail calls** are not covered; the CLI is built with them off (`*tail-calls*` NIL).  The template finds the
  saved registers from SP, so it is right only when nothing is pushed.
