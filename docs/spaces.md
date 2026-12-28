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
| space | a view of a frozen template of this image, on page tables of its own, in ring 3 | 16 KB and 0.05 ms, then the pages it writes |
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

## Templates, not copy on write of the live image

`fork` as Unix has it does not suit a Lisp image.  Copy on write must copy when
*either* side writes, and our collector moves the parent's live heap and leaves
forwarding words all over the old one: the parent's first collection would
copy everything a living child still shares.

So a child starts from a **template**: one copy of the image, taken by
`(space-template)`, stopped where it asks for its first message, and never run
again.  Nobody writes it, so only the child's writes need trapping.  All its
children share it, and it goes when it has been replaced and its last child has
ended.

What crosses is what crosses to an actor: a message.  Here that is a function's
name or a lambda expression, and arguments.  A child therefore sees the image
as of the template and what it was sent; a function defined since needs a new
template, and a closure is refused.

Measured (KVM, a template of 22 MB, 2026-12-28):

| | |
|---|---|
| spawn and end | 0.05 ms, 16 KB |
| spawn, call a small function, send the answer, end | 2.6 ms, 0.7 MB |
| the same with a lambda expression to evaluate | 1.4 MB |
| a child that collects once | 2.9 ms, 1 MB |
| each further collection | 0.06 ms |

The first step forked the live image each time, for 24 MB and about 8 ms.

**The template is old space** (`docs/generational-gc.md`).  Before it stops it
calls `gc-tenure`, so all it holds becomes the old space of every child, which
a child's collector leaves where it is; and it collects twice more, which
leaves the cards clean.  Then a child's collection reads only the 512-byte
cards of the template that child has stored into.  Without this the child's
first collection copied the template's live data: 10 MB, and 4 ms a collection.
A child's major collection (`gc-major`, or a full old area) still copies it.

What the freeze finds dead in the heap (all but the old space and the live
young) is unmapped, so a child is given zeroes there.

## What works (step 1)

`net/x64-spaces.lisp`, checked by `test/x64-spaces/space.py IMAGE`, which needs
no rebuild: it loads the file over the serial line.

    (space-value (space-spawn '((lambda (x) (* 6 x)) 7)))   ; => (:VALUE 42)

- A function runs in a space on the arguments it was sent; globals it sets are
  its own, and neither the parent nor the next child sees them; it collects its own garbage; its errors come back as data.
- A hardware fault in a child is a condition in the child.
- No port, privileged instruction or write to the kernel's memory.
- `:limit` bounds a child's memory, in MB; at the limit, or when the pool is empty, it
  ends with `(:exit :out-of-memory)`.  `:ticks` bounds how long it runs before
  the parent has control again.  Ending a child gives everything back.

## Limits, today

- **Not for hostile code.**  A space of the second kind can *read* the image it
  template was taken from, low memory included.  Hostile code needs a clean space.
- One core.  NMI, double fault and machine check have no stack of their own.
- Memory is a fixed 128 MB pool.  Taking a template needs whole free 2 MB pieces
  of it, about as many as the template is large; a desk's would not fit.
- A child has no AVX: those instructions fault in it.
- Messages cross as printed text, so only what prints readably.
- **A nearly full heap can collect for ever.**  When live data ends within the
  few KB that making the heap-exhausted error needs, each collection frees
  nothing and the next allocation asks for another.  This is the bare x64
  collector's, not a space's: the kernel's own heap did it once in 57 tries.
  In a space the parent can end it by `:ticks`; in the kernel nothing can.
  Hosted x64 stops with a message there (HEAP EXHAUSTED in translate-x64.lisp).

## Next, in order

1. `spawn` with a wall as an argument, so the actor API reaches spaces.
2. `modus-linux-x64` as a child: about 10 syscalls, and demand paging, since it
   reserves gigabytes it never touches.
3. SBCL: about 33, with a dynamic loader, futex, clone, signal frames, mprotect.
4. fork and exec.
5. The same on AArch64 (EL0), and hosted.  A board without an MMU refuses.
