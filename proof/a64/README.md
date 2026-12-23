# a64proof

Lean 4 proofs that Modus's AArch64 translator templates (`mvm/translate-aarch64.lisp`)
implement the MVM opcodes they translate.  This is the sibling of `../x64`, which does the
same for the x64 translator.  It uses mvmproof's MVM spec (`Mvmproof.Spec`) unchanged: one spec,
two targets.

Method (translation validation, as in mvmproof):

1. `gen/templates.lisp` loads the real translator under SBCL with the hosted AArch64 CLI's
   build settings.  It translates one MVM instruction at a time over every register pattern and
   the immediate classes, and writes the native words (`gen/templates.txt`).
2. `lean/A64proof/Emit.lean` is a Lean copy of the template emitter.  `tmpltest` checks that
   it produces those words exactly, word for word.
3. `lean/A64proof/A64.lean` is an AArch64 model: a decoder plus semantics for the instructions
   the templates use.  The proofs show that running the emitted words on a state that represents
   an MVM state gives one that represents `Mvmproof.step`'s result.

Status: **slice 1 (the heap-free core) is proved.**  `A64proof.slice1` (in
`lean/A64proof/Proofs/Slice1.lean`) covers every well-formed op of the slice, and it depends on
the standard axioms only (propext, Classical.choice, Quot.sound).  The emitter matches all
70,388 generated templates word for word.  The decoder agrees with objdump on all 48,279
distinct words.

**Slice 2 (heap reads and type tests) is proved.**  `A64proof.slice2` (`Proofs/Slice2.lean`)
covers `car cdr obj-ref aref load obj-tag consp atom obj-subtag array-len`, with the same axioms.
The emitter matches all 15,200 generated templates (`gen/templates2.txt`), and the decoder agrees
with objdump on their 4,146 distinct words.  The theorems are about reads that do not fault, and
whose addresses are outside the frame's two spill slots (`Readable`).

The work found two translator bugs (`docs/divergence.md`): shifts by 64 or more (fixed on modus
main, 84b71a4a) and `array-len` without a tag check (fixed on the modus branch
`a64-array-len-guard`, not on main yet).  The proofs are about the fixed templates.  See
`docs/plan.md`.
