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

**Slice 3 (heap stores) is proved, without the barriers.**  `A64proof.slice3` (`Proofs/Stores.lean`)
covers `setcar setcdr obj-set aset store`, with the same axioms: the word lands, every vreg and
all other memory stay.  13,200 templates match (`gen/templates3.txt`), and their 3,318 distinct
words decode as objdump says.

**Slice 4 (the write barriers) is proved for a process with one thread.**  Builds with threads put
a shared-store guard before each tagged store and a card mark after it.  `A64proof.barrier_impl`
(`Proofs/BarrierOps.lean`) covers `setcar setcdr obj-set aset` with both, same axioms:

- card table off: neither call is made, and the flags stay;
- card table on: the mark calls the card-marking routine (all 137 words of it, proved in
  `Proofs/Card.lean`), which zeroes exactly the cards of the range it is given and returns.

`slot_marked` says the stored slot's own card is among them.  12,000 templates and the routine
match word for word (`gen/templates4.txt`), and their 2,501 distinct words decode as objdump says.
Assumed, not proved: the guard's gate word is 0 (more than one thread is not covered); the call
offsets the fixup pass fills in point at the routine; and nothing after a tagged store relies on
the flags or x30 (the spec keeps the flags, the routine does not).

The work found two translator bugs (`docs/divergence.md`): shifts by 64 or more (fixed on modus
main, 84b71a4a) and `array-len` without a tag check (fixed on modus main,
6091a3af).  The proofs are about the fixed templates.  See
`docs/plan.md`.
