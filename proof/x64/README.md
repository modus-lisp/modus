# mvmproof: Modus's x64 translator, proved one template at a time

Modus compiles Lisp to MVM bytecode (201 opcodes, `mvm/mvm.lisp`), and one translator
per CPU turns MVM into native code.  The x64 one is `mvm/translate-x64.lisp`, 13 k
lines, covering 190 of the 201 opcodes.  This project proves, in Lean 4, that the bytes that
translator emits for an opcode do what the opcode means.  It starts with the opcodes that never
touch the heap.

It sits next to `../snpfw`, the proved SEV-SNP firmware.  That project proved a compiler of its
own (FWL to x86-64) against a byte-level x86 model, using the same Lean toolchain.  This one
reuses the model and the proof machinery, not the compiler: the translator stays in Lisp, and
what is proved are the templates it emits (translation validation).

Status: nothing built yet.  `docs/plan.md` is the plan; `docs/sources.md` lists what to read
first and where it is.

## The claim (stage 1 of modus's `docs/formal-verification-plan.md`)

> For every opcode in the slice, every register assignment and every immediate class, the
> bytes `translate-single-instruction` emits implement that opcode's specification on the
> mapped registers and spill slots.

The cases are finite (opcode × register pattern × immediate class × build mode), so each one
is checked or proved, and a build-time check makes sure the real translator still emits
exactly the proved bytes.

## Why Lean and not ACL2

The modus plan (written 2026-12-04) names ACL2 and `x86isa`.  Since then snpfw was done in
Lean 4: an x86-64 byte model, a decoder, a verified compiler, and a pattern of "bytes come from
or are checked against Lean" with a differential test on the Lisp side.  The user's aim is
that this work grows into proofs of Modus's foundations, so this
project uses Lean and the snpfw machinery.  The modus plan's stage 1 section is otherwise the
spec for this project.
