# Spaces — an actor with a wall the hardware keeps

*Status: designed 2026-12-28.  Step 1 (below) works on bare x64, one core, as
a file loaded into an image; nothing in the image uses it yet.  Companion to
`docs/actors-on-coroutines.md`: that note says what an actor is, this one adds
a stronger wall to put round one.*

## The idea

An actor is already a process in every way but one: it has a mailbox, links, a
timeout, and values cross to it by copy.  What it lacks is a wall that holds
when the code inside is wrong.  A bad store, an endless loop with no safepoint
or a full heap in one actor is everybody's.

So there is one `spawn`, one `send` / `receive` / `link` / `monitor`, and a
choice of wall:

| wall | what the child is | what it costs |
|---|---|---|
| thread | what an actor is now | nothing new |
| space | a copy of this image at the spawn, on page tables of its own, in ring 3 | 24 MB, about 8 ms |
| clean space | a fresh core, or a Linux program | its own size |

Messages are plain data in all three, so moving an actor behind a stronger
wall does not change its code.  A child reaches only what it was handed.

**The Linux ABI is a personality of the third row**, not the boundary itself:
a table from syscall numbers to what the parent answers.  File descriptors name
handles the parent gave; a number not in the table is ENOSYS and is recorded.

## The primitive

`(sp-enter context)` runs a context until it makes a syscall, faults or is
interrupted, and returns which.  To its caller it is a function call that takes
a while.  So whatever answers a child is ordinary Lisp in an ordinary thread;
none of it runs in an interrupt.  A round trip is 1.4 µs under KVM.

## Copy on write has two sides

After a spawn neither side may see the other's writes, so a write by *either*
must copy.  Step 1 traps only the child's.  With that alone the child would see
the parent's later writes to every page it had not copied yet, so step 1 copies
all that can change at the spawn instead (live heap, stack, collector tables,
JIT code: 24 MB here), shares read-only what cannot, and leaves what is empty
blank until touched.  That is correct, and too dear for a desk (about 190 MB).

The other side, to be built:

- The spawn makes the parent's own mutable pages read-only too.
- When the parent writes one, the CHILD gets the copy of the old contents and
  the parent's page becomes writable again.  The parent's frames never move,
  because the kernel relies on address = frame (page tables, DMA buffers).
- The parent runs in ring 0, where read-only binds only with CR0.WP set.
- Its fault handler cannot be Lisp, and needs a stack of its own (IST): the
  stack in use may be the page that faulted.
- Devices write past the page tables: memory they write is copied at the spawn.
- The parent's next collection writes forwarding words all over its live heap,
  so a child that is still alive then costs the full copy after all.  A child
  that ends sooner costs only the pages touched.  4 KB pages, not 2 MB.

## What works (step 1)

`net/x64-spaces.lisp`, checked by `test/x64-spaces/space.py IMAGE`, which needs
no rebuild: it loads the file over the serial line.

    (space-value (space-spawn (lambda () (* 6 7))))   ; => (:VALUE 42)

- A closure runs in a space with its captured values; globals it sets are its
  own; it collects its own garbage; its errors come back as data.
- A hardware fault in a child is a condition in the child.
- No port, privileged instruction or write to the kernel's memory.
- `:limit` bounds a child's memory; at the limit, or when the pool is empty, it
  ends with `(:exit :out-of-memory)`.  `:ticks` bounds how long it runs before
  the parent has control again.  Ending a child gives everything back.

## Limits, today

- **Not for hostile code.**  A space of the second kind can *read* the image it
  was copied from, low memory included.  Hostile code needs a clean space.
- One core.  NMI, double fault and machine check have no stack of their own.
- Memory is a fixed 128 MB pool in 2 MB pages, so a child cannot be small.
- A child has no AVX: those instructions fault in it.
- Messages cross as printed text, so only what prints readably.
- **A nearly full heap can collect for ever.**  When live data ends within the
  few KB that making the heap-exhausted error needs, each collection frees
  nothing and the next allocation asks for another.  This is the bare x64
  collector's, not a space's: the kernel's own heap did it once in 57 tries.
  In a space the parent can end it by `:ticks`; in the kernel nothing can.
  Hosted x64 stops with a message there (HEAP EXHAUSTED in translate-x64.lisp).

## Next, in order

1. Copy on write for the parent's side, above.
2. `spawn` with a wall as an argument, so the actor API reaches spaces.
3. `modus-linux-x64` as a child: about 10 syscalls, and demand paging, since it
   reserves gigabytes it never touches.
4. SBCL: about 33, with a dynamic loader, futex, clone, signal frames, mprotect.
5. fork and exec.
6. The same on AArch64 (EL0), and hosted.  A board without an MMU refuses.
