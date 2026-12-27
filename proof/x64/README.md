# mvmproof: Modus's x64 translator, proved

What is proved, about the hosted x86-64 CLI as built from modus 068ec4f0:

- **Every instruction of the image.**  `imgcheck` reads a build's translation, 3,974,369 MVM instructions, and finds that the
  code of each is a template with a theorem, at its place, and that every branch and call reaches its target.
- **The templates.**  From a state that represents the MVM state, a template's bytes run on the x64 model to a state that represents
  what the spec says, and leave everything else alone.  For the opcodes that were enumerated (221,384 template lines), this holds for every register pattern.
- **Coroutines.**  The switch between stacks, and `%co-entry` and `%co-run` around the user's function, keep a protocol under which each
  coroutine goes on as if it ran alone, also over garbage collections.
- **The collector.**  From the call to the return, for one running thread: what the program can reach is copied and is as it was.

What the theorems ask for, and do not prove, is in `docs/divergence.md`.  The main points:

- The coroutine theorem and the collector's are joined (`co_real`): the machine runs the collector's own code at each call.  It asks that at each call the collector's own words are in order (`Held`: one thread runs, the spaces and tables are where its
  words say, the heap can be gone through).  That they stay in order from one collection to the next is not proved.
- The collector changes a number that equals the tagged address of a live object.  The theorems say so ("Words that look like pointers"); they do not say that no program has such a number.
- The collector's proof is for one thread that runs.  Waiting for others is not covered.
- The layout of the heap when the collector is called (sizes, no two objects in one place, room for what can be reached) is assumed.

The work found bugs in the translator, the interpreter, the allocator and the collector.  `docs/divergence.md` and `docs/collector.md`
say what each was and where it was fixed.

## Layout

- `lean/Mvmproof/Spec.lean`: the MVM spec.  `X64.lean`: the CPU model.  `Emit.lean`: the templates.  `Proofs/`: the theorems.
- `lean/*Test.lean`, `ImgCheck.lean`: programs that compare the Lean side with the translator, the interpreter and an image.
- `gen/`: what makes their input, from a modus tree.  `gen/README.md` has the commands.
- `bin/build-check MODUS-DIR`: regenerates the main templates from a tree and compares them with the proved ones.  30 to 80 minutes.
- `tools/`: small helpers, and C programs that run templates on the CPU.
- `docs/plan.md`: what was done, in order, one item for each step.  `docs/divergence.md`: where spec, interpreter and native code
  differed, and what the proofs ask for.  `docs/collector.md`: the collector, read against what the proofs ask of it.  `docs/sources.md`: what to read first.

## Working on it

- Standard axioms only, and no `sorry` in a commit: check with `#print axioms`.
- When a theorem has a big structure of hypotheses, build a concrete instance of it (the `*Ex.lean` files), to know that it can be met.
- Changing `Kernel.lean` or `Spec.lean` rebuilds nearly everything.
