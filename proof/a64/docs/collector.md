# The AArch64 collector against what the proofs ask of it

Read 2026-12-25 at modus a3a12c59, with the words of the image `d3.modus`.  A reading, not a proof.
mvmproof's `docs/collector.md` does the same for x64; this one says where AArch64 differs.

## What runs

A heap check whose end is not below x25 does `blr x28`, with the end it wants in x16.  x28 is `emit-aarch64-native-gc-trampoline`
(`mvm/translate-aarch64.lisp:10521`), 3,454 words at 0x2119a08 in the image, 965 of them the "GC: HEAP EXHAUSTED" message:

| words at | what |
|---|---|
| 0x2119a0c | `scan_word`: x9 is the address of a word |
| 0x2119af4 | `copy_object`: x10 is a tagged pointer, and the new one after it |
| 0x2119d10 | the message, and `exit_group(137)` |
| 0x211ac24 | `park`, for a thread that another one stops |
| 0x211ae04 | the entry: 28 registers go to a frame of 240 bytes, then 64 more bytes |
| 0x211b518 | the stack, from SP to the region's stack base |
| 0x211b580 | eight fixed words, the extra values, the bindings |
| 0x211b6a4 | other threads, their heaps, the lock arena, the old space |
| after that | the scan of the copies, the marks cleared, the swap, the counters, the registers back, `ret` |

It is a two-space copying collector, as on x64.  Two arms are not taken in a program with one thread that never calls `(gc-tenure)`:

- **Stopping the world** needs the thread table (0x10000DA8) and its armed word (+0x50).  Starting a thread sets them.  On x64 coroutines set
  them too, but the hosted AArch64 CLI has no coroutines.  So here one thread means: not armed, one stack, nothing waiting.
- **The old space** needs the card vector (0x10000D88).  Without it x2 = x3 = x8 = 0 inside, and every survivor goes to to-space.

A word is taken for a pointer if (1) its tag is 1 or 9, (2) its address is in from-space, (3) the start mark of its 16 bytes is set, and
(4) the cons mark agrees with the tag.  The object is copied once and its first word becomes the new address plus 15.

## Field by field

| asked | what the code does | met? |
|---|---|---|
| stack addresses, code addresses, NIL stay | none is in from-space | yes |
| x18, SP, x29, x30 | x18 is not touched; the others come back from the frame | yes |
| the registers | x0-x17, x19-x23, x26-x30 are saved in the frame, which is below the stack scanned, so they are roots | yes |
| x24, x25 | the end of the copies; min(16 MB, size/16) below the end of the space | yes |
| the floating point registers | not saved, not written | yes |
| the stack | each word from SP to the stack base is scanned | yes |
| a word that is no pointer stays | (1) to (4) | yes |
| the tag stays | the new address gets the old tag | yes |
| the words of an object | 16 bytes for a cons, else `count` words after 16 bytes, or `count` bytes or half words for the 5 packed kinds | if each reached object has its marks |
| two objects do not become one | the free pointer only grows, by the size copied | yes |
| **the request fits afterwards** | **nothing looks** | **no: bug 1** |

## What a proof has to add

1. **The marks**: each reached object has its start mark, and its cons mark exactly if it is a cons.  `alloc_impl` has the setting of them; a
   collection has to keep it so.  Done: `Kept.opM`, `Kept.bM`, `Swept.kept` (`Proofs/Kept.lean`).
2. **A first word that looks like a forward is one.**  The test is: low 4 bits 15 and an address in to-space up to the free pointer, or in from-space.
3. **What it writes** besides the roots: from, to and count of the region's block (0x10000040, 0x48, 0x60); the marks; 0x10000EE0; the times and
   byte counts at 0x1000FF00 and after; the window's +0x5628, set to 1 and back to 0; its own frames below SP, 320 bytes (352 with other threads stopped).
4. **The request.**  At a3a12c59 the theorem can only say where x24 and x25 are.  That the object fits is a condition on the caller's side.

## Smaller than on x64

- Loops where x64 has one `rep movsq` or `rep stosb`: the copying (16 bytes a round) and the clearing of the two bitmaps (8 bytes a round, then 1).
- Calls push nothing: `bl` leaves the address in x30, and `scan_word` keeps x9 and x30 in 16 bytes of stack while it copies.
- The model decodes all of it but `svc`, `clrex` and `mvn`, which are not on the paths proved (`ldar` is, where a thread asks whether all are to stop).  The clock's `mrs x9, cntvct_el0` is a step of `stepK`.

## Bugs found

1. **After a collection nothing checks that the request fits.**  The check's `blr` returns to the allocation, not to the compare, and the collector
   does not compare either.  So with too little room the object goes past the limit: off the end of the heap, or into the space the next collection
   copies into.  Measured on `d3.modus` (896 MB spaces, 672 MB live, then one vector of 272 MB): a memory fault in one arrangement, in another the next
   collection stopped the process.  x64 stops with a message at the check.  Open on modus main ee26efb1 too;
   a fix with a test is on modus main since 2026-12-26 (b9769658, b788130a).

The four bugs mvmproof's reading found on x64 (24 to 27) are in a3a12c59 as well where they apply: a sap takes 16 bytes and is measured as 32, and
more than 17 values are not scanned.  Both are fixed on main for AArch64 (0afbcb49, cd33de71).  The proofs stay at a3a12c59 and ask for at most 17.

**The handshake that stops the other threads** has races in a3a12c59: three fixed on main (788fc779), one more that a search of a model found (0c65c5d9), and a wait that can hold a thread's start up (4767b417).  The handshake as repaired is right, as a model (`Proofs/Stw.lean`); so is a3a12c59's while no thread wakes, joins or polls anew during a collection.  `plan.md`, section 30, says which.
The theorems take it for granted that the others are stopped, so they do not speak of a run where one of these happens.
