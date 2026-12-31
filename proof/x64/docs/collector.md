# The x64 collector against what the proofs ask of it

Read 2026-12-25 at modus 154407be.  Plan items 43 to 45 say what the proofs ask (`Coll` in `Path.lean`, `Moved` in `CoHeap.lean`);
this is `emit-gc-trampoline` (`mvm/translate-x64.lisp:11579`) and all it emits, compared with that, field by field.  It is a reading, not a proof.

## What runs

At a heap check with R12 >= R14 the hosted CLI calls one address: a two-space copying collector, with arms for an old space and for stopping other threads.

- **Old space**: used only after a program calls `(gc-tenure)`; nothing in the CLI does.  Without it R12 = R14 = 0 inside, and every survivor goes to to-space.
- **Stopping the world**: used once threads are armed.  Coroutines arm them, so the coroutine theorems are about this path, with one thread.
- **A full slice of the lock arena** (since 7c0fd63b): the entry gives it a new chunk of the arena and goes back; nothing is collected.  Proved: `refill_ok`.
- `gc.lisp`'s `%gc-collect` is another collector.  x64 does not use it.

A word is taken for a pointer if (1) its tag is 1 or 9, (2) its address is in from-space, or in the lock arena when that is being emptied, (3) the object-start bit
of its 16 bytes is set, and (4) the cons bit agrees with its tag.  Then the object is copied once and a forward is left in its first word.

Since 3daf911e the copies are not in the order in which they are found: when a cons is copied, the collector goes on along its CDRs, copies each cons that is not copied yet right behind the one before, and
sets that one's CDR at once.  So a word that the scan has not reached yet may already be what it is to become; the scan then finds a pointer into the new space and leaves it.  Since 3e8db547 the limit after a
collection is budgeted (see `top` below), and the heap-exhausted routine that a check calls when an object does not fit after a collection first looks whether only the budget is in the way: then it moves R14 past the
object, to 512 MB more at most, and goes back to the allocation.  Proved: `raise_ok`, and with the check that calls it `Site.n`, `Site.r`, `Site.v` (plan item 92); while other threads run, `CallT.n`, `CallT.r`, `CallT.v` (item 93).

## Field by field

| asked | what the code does | met? |
|---|---|---|
| `Coll.own`, `ra`: stack and code addresses stay | neither is in from-space or in the arena | yes |
| `Coll.top`, the running stack | scans from RSP after its 12 pushes to the region's stack base; armed, to the thread record's top.  A transfer sets both | yes |
| `Coll.par`, the waiting stacks (proved with the rest of `Coll`: `CollSwept.lean`) | scans each from the RSP its switch saved | yes |
| `Coll.win`, handler frames | never writes the running thread's; of the waiting ones only the saved RBX | yes |
| `fix` | anything that fails (1) to (4) stays | yes |
| `tag` | the new address gets the old tag | yes |
| `slot` | a cons: 16 bytes; a boxed object: header, pad and `count` words, rounded up to 16; each word of the copy scanned | if every reached object has its bits, see below |
| `inj` | the free pointer only grows, by at least the size copied | yes |
| `root` | the three are scanned, and others | yes |
| `rest` | writes the words listed below, and restores two it sets | with a larger `Ch` than the example's |
| `free`, `al` | R12 is the end of the copies; all sizes are multiples of 16 | yes |
| `room` | R12 >= the new R14 prints "heap exhausted" and exits | yes |
| `top`, `hi` | R14 is min(16 MB, size/16) below the end of the space, or where the copies end plus twice what was copied plus 512 MB if that is less | yes, for spaces of 64 KB and up |
| `lo` | the swap writes from_start | yes |

## What a proof has to add to the contract

1. **The bits.**  Every reached object has its start bit, and its cons bit exactly if it is a cons.  All allocating templates set them (read one by one), each collection clears those of the space
   it left, and nothing moves R12 back inside a space.  `Moved` does not mention the bits, so this is a new invariant of the program's side: templates set them, a collection keeps it.  (`Mks` in `Obs.lean`, and since plan item 57 `Moved` does speak of marked objects.)
2. **`Ch`.**  Besides the three roots, the collector writes: the region's block (0x10000048, 0x60, 0x70, 0x78, and 0x40/0x50 that `Moved` reads); the roots 0x10000088, 0x148, 0x170, 0xD88, 0xF00;
   the multiple values from 0x10000098; the counters 0x10000D38 and 0xEE0; the bitmaps; in the running window +0x5010; when armed, the thread table's arena bounds (+0x80, +0x88) and sleep word, and the lock
   arena's frontier and slices.  It sets the stop flag (0x10000FC8) and window +0x5628 and puts back 0.  None is a word that `Stl` wants left alone, but for the stop flag, which is 0 before and after with one thread.
3. **The lock arena** is part of `H`: it is emptied into to-space and used again.
4. **Two more ways out**: "heap exhausted" (proved, plan item 73; the collector compares when all is copied, and nothing stops a copy at the end of the space; so as much must be free above it as the arena holds, item 74), and (armed, another thread collecting) parking and going back 14 bytes to the compare.  With one thread the second does not happen.

Two things the notes presumed are weaker than the truth: a closure's code address is safe whatever its low bits, since code is not in from-space; and what only a waiting coroutine
holds *is* kept (its stack, its bindings, its saved RBX), though not its multiple values.

A saved RBX in the *running* thread's handler frames is not updated, so after a collection and a longjmp V4 is stale.  That is no bug: `%emit-setjmp` (`compiler.lisp:4631`) pushes the live temporaries first
and the landing pops them.  The spec already treats V4 as lost there.

## Bugs found

Measured on the 2026-12-22 binary; the code is the same at 154407be.  Fixed on modus main ca60bbe8 (2026-12-25), one commit each: 0afbcb49 (25), 22517a06 (24), cd33de71 (26), 252756fe and e90422d8 (27).
Since plan item 56 the proofs are about that code: a sap takes 32 bytes, and up to 20 values beyond the first are looked at.

24. **`make-sap` has no heap check.**  A loop of them runs past the limit and out of the space: with 64 MB spaces 4 million end the process with a fault at address 0.  40 million conses, checked, are fine.  In the image only the JIT makes them, one a code page.
25. **A sap is allocated as 16 bytes and measured as 32.**  Harmless when it is copied.  But another thread's own region is walked in place, and the walk then steps over a cons that follows a sap: its
    pointers into the main heap are not updated.  Measured: the worker's cons pointed at an unrelated object after one collection.  With a cons in place of the sap it is right.
26. **More than 17 multiple values are lost when another thread collects.**  The scan of a stopped thread skips its values if there are more than 16 beyond the first; the limit is 20.
    Measured: 18 values, 808 wrong lists in 1.6 million; 20 values, 731 in 1.2 million; 16 and 17, none in 3 million.

27. **`make-thread` faults with a heap of 1500 MB or less.**  A new thread's region has its marks cleared first, and the code for that had the default heap's distance between the two bitmaps written into it.
    With a smaller heap the clearing ran off the end of the map.  With a larger one it cleared start marks of objects 2034 MB further up, without an error: measured at 4100 MB, a running thread's list was broken by its next
    collection, 3 runs of 3.  And with no region left a new thread allocated beside the main one; now `make-thread` says that the heap is too small.

On i386 the collector did not look at the extra values at all; fixed with 26.

None of the four touches the coroutine theorems: those have one thread and no saps.
