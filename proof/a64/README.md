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

Status: slice 1 (the heap-free core) is being set up.  See `docs/plan.md`.
