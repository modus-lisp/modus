# mvmproof: Modus's x64 translator, proved

What is proved, about the hosted x86-64 CLI as built from modus 5d3306ff:

- **Every instruction of the image.**  `imgcheck` reads a build's translation, 3,886,928 MVM instructions, and finds that the
  code of each is a template with a theorem, at its place, and that every branch and call reaches its target.
- **The kernel for SEV-SNP.**  The same for the attested builder's kernel, which runs on bare metal: 4,402,739 instructions, of which 51 have
  no spec (Linux system calls it has no use for, and the stop when the heap is full).  Its collector is proved too, for one collection (`docs/plan.md`, items 98 and 99); the point on coroutines is for the hosted build alone.
- **The templates.**  From a state that represents the MVM state, a template's bytes run on the x64 model to a state that represents
  what the spec says, and leave everything else alone.  For the opcodes that were enumerated (237,384 template lines), this holds for every register pattern.
- **Coroutines.**  The switch between stacks, and `%co-entry` and `%co-run` around the user's function, keep a protocol under which each
  coroutine goes on as if it ran alone, also over garbage collections.
- **The collector.**  From the call to the return, for one running thread: what the program can reach is copied and is as it was.

What the theorems ask for, and do not prove, is in `docs/divergence.md`.  The main points:

- The coroutine theorem and the collector's are joined (`co_real'`): the machine runs the collector's own code at each call.  Where the collector's things are, and what is in its words, is asked once, of the memory the program starts in (`Site`); that the
  heap can be gone through and the words are in order is kept from one collection to the next.  If what can be reached does not fit in the new space, the theorem has the process write so and end.  Nothing is asked of a single call of the collector.  Of the user's functions it is asked that the values they hand over do not look like the mark the collector leaves in a cons it has copied.
- The collector changes a number that equals the tagged address of a live object.  The theorems say so ("Words that look like pointers"); they do not say that no program has such a number.
- The collector's proof is for one thread that runs.  Others may be stopped: what their stacks, values, bindings and regions point to is copied too.  The handshake by which it waits for others is proved as a model (`now_good`), for any number of threads.  The code of each part of it is proved to do the model's steps, whatever the others write: the routine in which a thread waits (`Pk.next_ok`), the way into a safe region and out of it (`Sf.next_ok`), the entry of a thread that finds another collecting (`En.next_ok`), and the collector's taking of the flag, its wait and its release (`Tk.next_ok`, `Wt.next_ok`, `Rl.next_ok`).  Between its wait and its release the collector does the same whatever the others write in the words that are theirs, and touches none of what they look at (`body_among`).  The threads' machines side by side, in one memory, are proved to do the model's steps while they are in these routines (`Sit.piece`), and the collection goes on among them, whatever they do before each of its steps (`Amid.coll`).  From the call to the return this is one run (`call_ret`), for the first thread, the one that collects the shared space: it comes back with a new heap, or stops with the message that the heap is full, and until then always has a step to take.  How long it waits for the others is not said.  What the others have published by then is the user's to show; it is shown for a thread that goes in and out of safe regions and for one that comes to the collector's entry and parks (`Io.Inv.rest`, `Prk.Inv.rest`), the first of which may store in its frames and in the objects of its region until it stops.  From there it goes on to the end of the check that called the collector (`CallT.n`).  Of the program of a thread in a safe region it is asked that it writes nothing during a collection but its own stack below the SP that it has published; threads that begin or end meanwhile are not covered.
- On its own, the collector's proof assumes the layout of the heap at the call (sizes, no two objects in one place).  The coroutine theorem keeps that, for the programs it is about.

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
