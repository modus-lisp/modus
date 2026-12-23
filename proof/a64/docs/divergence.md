# Divergences: where translate-aarch64 and the MVM spec differ

Found by `tmpltest` (words against the translator, then behaviour on random states against
`Mvmproof.step`) and by the proofs.

| # | What | Where it shows | Reached? | Status |
|---|---|---|---|---|
| 1 | `:shl`/`:shr`/`:sar` by an immediate ≥ 64: the UBFM/SBFM fields hold the count mod 64, so `shl`/`shr` by 64 were a move, by 65 a shift by 1; `sar` by 64-126 shifted by n-64.  The spec (and the interpreter, and x64 since modus 9955f56a) gives 0 for `shl`/`shr` and the sign everywhere for `sar`. | 3,992 of 12,000 shift templates (n = 64, 65, 127, 255; `sar` by 127 and 255 happen to be right) | not checked yet | fixed on modus main (84b71a4a, 2026-12-23) |
| 2 | `:array-len` loads the header at `[Vs-9]` with no tag check.  The spec (and x64 and i386) gives 0 for a word that is not an object, or is T. | the `array-len` templates; the merged bounds check uses the same arm | yes: on the hosted CLI `(svref 5 0)` and `(aref t 0)` signal MEMORY-FAULT-ERROR where x64 signals TYPE-ERROR, and a declared `aref` of a cons returned a word (test/bounds-check.lisp) | fixed on modus branch `a64-array-len-guard` (dc792c3a, and 2032f088 for arm32, 68k, ppc and riscv, which had the same gap; not on main: needs the gate and the user's go) |

## Not divergences, but obligations

- **V0 and VR are both x0.**  A template that writes one changes the other.  The theorems say
  so (the other is in the clobber set afterwards).  Code that keeps V0 and VR live with
  different values at once would be miscompiled; that's the front end's obligation (not
  checked yet).
- **The slot cache** (`*a64-slot-cache*`): the templates here are cold-cache.  A warm cache
  changes the frame-slot `obj-ref` arm (not in slice 1).
