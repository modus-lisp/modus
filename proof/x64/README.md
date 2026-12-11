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

Status (2026-12-11): the MVM spec (`lean/Mvmproof/Spec.lean`), the general x64 model
(`X64.lean`), the translator's slice emitter in Lean (`Emit.lean`, byte-identical to the real
translator on all 70,168 enumerated templates), the template generator (`gen/templates.lisp`),
the test (`lean/TmplTest.lean`) and the encoder/decoder lemmas (`Proofs/EncDec.lean`).  The
test found four translator bugs, one of them reached by the real build:
`docs/divergence.md`.  Proved so far: segment triples for each instruction form
(`Proofs/Seg.lean`), memory and spill-slot lemmas (`Mem.lean`, `Rep.lean`), and the first
family, `mov` and `li` (`Proofs/Move.lean`), for every operand pattern: the template ends in a
state that represents `step s op`, with VR clobbered only when the destination is spilled,
the flags kept, and RSP, RBP, R13 and memory outside the spill slots unchanged.  The ALU
family (`add sub adds subs band bor bxor`, `Proofs/Alu.lean`) is proved in the same form
(`Impl`: against `step`, given two free words below RSP), under one precondition that is
exactly the aliasing bug: not (Vb lives in Vd's working register and Va ≠ Vb).  `neg`, `shr`,
`sar`, and `shl` for counts below 64 (the shl bug) are proved (`Proofs/Unary.lean`), and so
are `cmp`/`test` (`Proofs/Cmp.lean`), unless one operand is VR and the other spilled (the
cmp/test bug).  The compare proofs include the flag meaning: ZF is `a == b` and SF ≠ OF is
signed less, for every pair of words.  Next: the immediate compares, inc/dec, branches.  `docs/plan.md` is the plan;
`docs/sources.md` lists what to read first.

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
