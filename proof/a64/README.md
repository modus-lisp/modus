# a64proof: Modus's AArch64 translator, proved

What is proved, about the hosted AArch64 CLI as built from modus a3a12c59:

- **Every instruction of the image.**  `imgcheck` rebuilds the words of all 9,511 functions from the proved emitters and compares them with the
  finished file: each instruction's code is a template with a theorem, at its place, and every branch and call reaches its target.
- **The templates.**  From a state that represents the MVM state, a template's words run on the AArch64 model to a state that represents
  what the spec says, and leave everything else alone.
- **Runs.**  `function_returns`: a function's native code does what its bytecode does, calls, handlers and system calls included, for runs that have a
  meaning (`Runs`, `lean/A64proof/Program.lean`; its head lists what has none).
- **What the JIT makes.**  Pages of code made while the CLI runs are checked the same way (`imgcheck --pages`).
- **The collector.**  From the call to the return, for one thread and no old space, or for one of several threads that collects its own heap while nobody else collects: what it can reach is copied and is as it was
  (`coll_call`, `Proofs/CollMoved.lean`).
- **Runs with collections in them.**  A function goes on after a collection, and so do its callers, each word they hold being what the collector made of it; what that is comes from the collector's own
  code (`settled_returns`, `settled_gc`, `Proofs/Settled.lean`).  `Proofs/Instance15.lean` is a program that fills its space, collects and returns its object, with nothing assumed.
  `settled_returns_homes` is the same for the JIT's code with frame slots in registers, `Proofs/Instance16.lean` its example.  What the function and its callers hold, in
  registers, slots or pushed, the collection reaches; in `Proofs/Instance17.lean` only a caller's frame has the object, in
  `Proofs/Instance19.lean` only a word that a `setjmp` saved for its handler.
  Every collection leaves the heap ready for the next (`st_alive`, `Proofs/ReadyOn.lean`); `Proofs/Instance18.lean` collects twice.
  All of this is for a program without threads, and for a thread that collects its own heap; the examples are of both.
- **Runs in which the first heap is collected while other threads are stopped.**  They go on, too, and what the stopped threads hold is moved as the caller's own is (`stopped_returns`, `stopped_gc`, `Proofs/SettledStop.lean`;
  `Proofs/Instance20.lean`), if `ReadyS` holds at the first such collection.  The heap may be full then: there must be room for the objects that can be got at, not for all (`Proofs/Instance21.lean`).
  After it all is ready for the next, and there is room (`stopped_alv`, `st_alv`, `Proofs/SettledOn.lean`); `Proofs/Instance22.lean` collects twice.
- **The CLI's heap at its start.**  `readycheck` looks at the memory of a real run, where it is about to make its first objects: the heap is ready there.  What yes means is a theorem (`Snap.ok_sound`,
  `Proofs/Start.lean`).  It stays ready while the CLI gives the first thread's bindings their block and binds variables there (`Snap.bind_alive`).
- **And where it first collects with other threads stopped.**  `readycheck --all` looks at a real run's memory there: `ReadyS` and `FitS` hold at the four collections looked at, of two programs (`SnapA.okS_sound`, `Proofs/StartAll.lean`).
  A yes at one collection is enough for all that follow it (`SnapA.okS_lasts`), if the program's steps are such as keep `ReadyS`.
- **The handshake that stops the other threads, as a model.**  As repaired on main (6fcf4e45) it is right for any number of threads, whoever is next (`now_good`, `Proofs/Stw.lean`).  That of a3a12c59 is right while no thread wakes, joins or polls anew during a collection
  (`calm_good`), and not otherwise: `Proofs/StwRuns.lean` has the runs that go wrong.  The model (`Stw.lean`) was written from the source by hand.  That the code does its steps is proved for `park`, where a thread waits until a collection is over; for the way there from the collector's entry and back; for the collector until it has the flag and has waited for all others, and where it gives the flag back; and for going in and out of a safe region: each step is one of the model's or changes nothing it sees, whatever others write meanwhile to words that are not the thread's own (`next_ok`, `did_own`, `Proofs/ParkAll.lean`, `Proofs/TakeAll.lean`, `Proofs/SafsAll.lean` and `Proofs/ComeAll.lean`).  Sixteen threads of which any one makes the next step, in one memory, stay where the model has them (`All.piece`, `Sit.good`, `Proofs/Together.lean`): in these pieces, between them, and in the program's own steps if those write none of the handshake's words and to no other thread's stack.  While one of them collects, it does so one step at a time among the others', and ends as it would alone but for what they have written (`Amid.ends`, `Amid.give`, `Proofs/AmidStep.lean`, `Proofs/AmidColl.lean`); and from its call to there it comes the same way, whoever runs or collects meanwhile (`Solo.start`, `Solo.take`, `Amid.now`, `Proofs/WayAll.lean`), and so it goes back to the program, with the registers that the collection made (`Amid.back`, `Solo.home`, `Proofs/WayOut.lean`).  Or it goes back at once, if there is room after all (`Solo.none`, `Proofs/BackAll.lean`).  And so for a whole run, with any number of calls and collections: at every moment all threads are where the model has them, and every call that has returned has done what it should (`Tour.run`, `Proofs/TourRun.lean`), if each step is as `Asks` lists (`docs/plan.md` 31).  A thread's beginning and end are not proved.
- **What a collection touches.**  First one that stops nobody.  From the call to the return the collector touches its own spaces, the bytes with their marks, the roots, two words under its SP, and some seventy places that are listed, and nothing else (`call_touch`, `Proofs/TouchColl.lean`).  So it does the same whatever others write elsewhere meanwhile, and none of what they write is lost (`call_among`).  That others do keep out of these places is not proved; two threads that collect at once do not, for they share a count and the statistics.  And one of the first thread's space, the others stopped: besides these, some eighty more words, each thread's record, and in the pieces carved out for the others the marks and first words of the objects (`stop_touch`, `stop_among`, `Proofs/TouchStop.lean`).  So the kernel may go on with a stopped thread's system call, as long as that thread does not change its state in its record.

What the theorems ask for, and do not prove:

- That the heap is ready when a run starts, and that the program's own steps keep it so (`Ready`, `Proofs/Ready.lean`): the marks are where the objects are, there is one thread or the thread's CPU has a space of its own, no old space and no lock arena, and the stack, the
  heap and the system's words do not overlap.  Allocations and stores are proved to keep it (`Proofs/ReadyOn.lean`) if a cons's CAR never looks like a forwarded object, stores hit no
  object's header, no bitmap and none of the collector's words, and no sap is made.  That is a condition on the run.  At the start `readycheck` answers for the runs it was given, not for every run.  A word that only looks like a pointer to an object is changed like one.
- That there is room after a collection.
- Where the first heap is collected while there are threads: that the others are stopped by then (for the threads' machine steps that is proved, from the call to the return, `Tour.run`, and `Pth.returnsX` joins it to a run of the first thread's program, `Pth.returnsO` to one of another's, whose words the collection moves while it waits; the program may go into safe regions and out of them; that asks that it uses no exclusives and starts no thread, and it leaves open that the thread waits for ever), and that the program has brought about the rest of `ReadyS` by the first (`Proofs/ReadyStop.lean`; `readycheck --all` answers for the collections it was given).  Its allocations and stores keep it, under conditions like those above
  (`Proofs/ReadyStopOn.lean`), but objects made in the lock arena are not covered.  And that there is room in the other space at the first for what can be got at then (`FitS`, `Proofs/ReadyStopFit.lean`), from the stack and from whatever is in the registers.
- What other threads write while one runs (that its steps look at none of it is asked, `Pth.Alone`) or collects its own heap (that it is none of the collector's words is asked, `Og.Ask`); a run in which threads are started; a signal's arrival, a new thread's own run.
- That `imgcheck` answered `PLACED` and `readycheck` `READY` are runs of compiled Lean programs, not theorems in the kernel.  What the answers mean are (`Img.placedB_sound`, `Snap.ok_sound`, `SnapA.okS_sound`).

The work found bugs in the translator and the collector.  `docs/divergence.md` and `docs/collector.md` say what each was and where it was fixed.
Two of them are still in the version proved here, a3a12c59, and fixed after it: nothing checked that the request fits after a collection, and
more than 17 values were not scanned.
So are races in how the collector stops the other threads, which the theorems assume to be stopped (`docs/plan.md`, section 30); one of these, and a wait that can make starting a thread fail, were on modus main until 2026-12-29 (6fcf4e45).

## The spec it uses

The MVM spec and the bytecode's semantics are those of `../x64`, but **not as they are in this tree**: `lean/lakefile.toml` pins an older commit of them,
c7f2a1c2 in this repo's history, which `lake` fetches.  The x64 proofs have since changed what some opcodes ask for and mean
(`obj-subtag` and `array-len` compare with the word in VN), and these have not followed.

## Layout

- `lean/A64proof/A64.lean`: the CPU model.  `Emit.lean`, `Frame.lean` and others: the templates.  `Program.lean`: what a run is.  `Proofs/`: the theorems.
- `lean/TmplTest.lean`, `DecTest.lean`, `FpTest.lean`, `ImgCheck.lean`, `ReadyCheck.lean`: programs that compare the Lean side with the translator, `objdump`, the CPU's arithmetic, an image and
  a running program's memory.
- `gen/`: what makes their input, from a modus tree.  `gen/README.md` has the commands.
- `bin/dump-image MODUS-DIR OUT`: builds the CLI and writes down what `imgcheck` reads.
- `docs/status.md`: what was proved, slice by slice, with the numbers.  `docs/plan.md`: what was done, in order.  `docs/divergence.md`: where spec and translator
  differed, and what the proofs ask for.  `docs/collector.md`: the collector.  `docs/sources.md`: what to read first.

## Building

```
cd proof/a64/lean && lake build A64proof imgcheck readycheck tmpltest
```

Standard axioms only, and no `sorry`: check with `#print axioms`.
