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
`docs/divergence.md`.  **Every slice opcode is proved** (`lean/Mvmproof/Proofs/`, standard
axioms only): from a state that represents the MVM state `s`, the template's bytes run on the
x64 model to a state that represents `step s op`, leaving RSP, RBP, R13 and memory outside the
spill slots and the two words below RSP alone.  Branches hold for every patched rel32.  Each
of the four bugs is exactly one theorem's precondition, and VR is listed as clobbered where
the destination is spilled (table in `docs/divergence.md`).  The spec agrees with modus's
interpreter on every fixnum-word case of 4,000 generated programs (`gen/interp.lisp`, run in a
modus CLI; `lean/IntTest.lean`); where they differ on other words is in `docs/divergence.md`.
`bin/build-check MODUS-DIR` (step 6) regenerates the templates from a modus tree and checks
they are the proved bytes: modus main c12f3e12 (2026-12-15) passes, all 70,168 identical.
**`:mul`, `:div`, `:mod` are proved too** (2026-12-15, `Proofs/MulDiv.lean`; the x64 model
gained `imul`, `cqo`, `idiv`): 24,000 more templates, byte-identical, and two more latent
translator bugs (6 and 7 in `docs/divergence.md`), each again exactly a precondition.  The
build check now covers all 94,168.
**2026-12-16: the bugs are fixed on modus main** (9955f56a, gated), and the theorems no longer
need preconditions: every template, every register pattern, proved against the spec.
`gen/templates.txt` is the fix's output (5371f209, the same commit before its rebase onto main);
all 94,168 templates are the proved bytes and `tmpltest` finds none wrong.  
**Slice 2 (2026-12-16): heap reads and type tests are proved** (`Proofs/Heap.lean`): `:car
:cdr :obj-ref :aref :load :obj-tag :consp :atom :obj-subtag :array-len`, 14,400 more templates,
every register pattern.  The spec and model gained byte memory, `movzx` and 32-bit loads; the
theorems (`ImplM`) add that the heap is preserved and assume the addresses read are outside
the frame's spill area.  One more latent translator bug (9: `:aref` with the object in VR),
fixed on modus main (bd838172, gated 2026-12-16); the proofs are about the fixed template.  Details in `docs/divergence.md`, "Slice 2".
**Slice 3 (2026-12-16): heap stores are proved** (`Proofs/Store.lean`): `:setcar :setcdr
:obj-set :aset :store`, 12,400 more templates, every register pattern (`ImplW`: the heap after
the bytes is the spec's heap after the write; the written address must be outside the frame's
spill area).  Two more latent translator bugs (13, 14: a spilled operand loaded over VR; `:aset`
with the object or value in VR), fixed on modus main (62b6456c, gated 2026-12-16); the proofs and `gen/templates.txt` are about the fixed templates.  The card barrier is
not in this slice.  Details in `docs/divergence.md`, "Slice 3".
**Slice 4 (2026-12-16): allocation and GC checks are proved** (`Proofs/Alloc.lean`, `Vec.lean`,
`GcCheck.lean`): `:cons :alloc-cons :alloc-obj`, the vectors with a run-time count
(`:alloc-array :alloc-string :alloc-u8 :alloc-f32`, a loop), `:gc-check` and its sized forms;
9,999 more templates.  Also proved: a check that goes on leaves room for the object, as long as
the count does not wrap, which `make-array` did not ensure (17).  One more latent translator
bug (16: `:cons`).  Not covered: the start and kind bitmaps of a GC-enabled build.  Details in
`docs/divergence.md`, "Slice 4".
`docs/plan.md` is the plan;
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
