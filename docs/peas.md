# Peas: what a loaded library keeps in memory

A pea (`lib/pea.lisp`, whose header describes the format) carries a library's source and its
compiled layers. This is about the size of one once it is loaded, on a 32-bit image.

Loading a library runs almost none of its functions: of natrium's, comb's and json-simple's 594
modules, one. So a layer holds each function *packed*, compressed by itself, and loading it
installs a stub. The first call unpacks the function, defines it as loading its source would have,
and goes on to it (PACKED DEFUNS in `mvm/fasl.lisp`). `COMPILE` unpacks one without calling it.
A function redefined before its first call is never unpacked, unless someone kept the old one.

A `DEFMACRO` is packed the same way: its expander is unpacked when the macro is first used, which
for most is never once the library is loaded. An image from before 2026-12-25 reads those forms
from source, as every image did until then: compiling them was half of the time natrium took to
load on hosted i386 (0.86 s, now 0.41 s), and their expanders 200 KB of the 1010 KB it kept.

A hosted 32-bit image does this always, a bare one when `*PACKED-ON*` is true (`%PACKED-DEFUNS-P`
in `mvm/fasl.lisp`). Others unpack every function as the pea loads: most boards load their libraries
on a big machine, translate them all and save that. An image older than this declines the layer and
reads the source.

The compile cache of a hosted 32-bit image keeps its functions packed too (not
compressed), and leaves them in the cache's file, which stays open, until they are called:
natrium loaded from source a second time takes 0.35 s there, not 1.09, and keeps 4.1 MB, not 5.2.

## Leaving the pea where it is

`(pea-load "x.pea")` reads the file into memory and keeps the packed functions there.
`(pea-load (pea-open "x.pea"))` leaves them in the file, which must then stay as it is.

`PEA-OPEN` also takes a function of a position and a length that returns those octets, with
`:LENGTH`, the pea's. That is what a board gives it for a flash chip or a card.

A pea made for the wire has the functions of one source file compressed together as well. Then
`PEA-OPEN` must read them all to find one, and keeps them. `(pea-for-place "x.pea" "y.pea")`
writes the same pea, same `:ID` and signatures, with them stored. It is about a quarter longer.

## A board that runs them from flash

    (setq modus-int::*packed-on* t)
    (pea-install-in-memory (pea-open #'read-flash :length n))

installs a pea with no files: its compiled layers, and its source one file at a time for whatever
no layer covers. The library's own systems that it depends on are installed first; other peas must
be there already. A core saved then keeps the functions packed, so it needs the same flash at the
same place when it is restored.

On bare arm32 under QEMU, natrium's 25 files install from flash in 71 s with every one from its
pea, and a core restored from that has 709 functions still in flash. An image with a native tier
translates a function at its first call, which takes far longer than unpacking it (about 0.1 ms a
byte of packed code there, against 3 to 7 ms for the unpacking of most functions).

Interpreting a function's first few calls would save that for one called once: SHA-256 of 32 bytes
is 26 ms interpreted on hosted i386, 144 ms and 254 KB of native code translated. But a call that
loops for long cannot change over to native code half way, so only a function with no loop could
wait, and in natrium's hashes, signing and key exchange those called up to eight times are 33 KB
of the 546 KB of bytecode translated (2026-12-25). So the first call still translates.

## The compatibility surfaces

SB-*, ASDF and UIOP, SCL and the stream classes are source text in every image, evaluated when one
of their packages is first asked for. `(pea-surfaces-pack "surfaces.pea")`, in a fresh image, writes
them as a pea; `(pea-preload "surfaces.pea")` (or a `PEA-OPEN` of it) in another makes it replay
that instead. An image whose text differs evaluates its own. The one written on i386, 2026-12-25:

| | from source | from the pea, in its place |
| --- | --- | --- |
| hosted i386 | 2.1 s, keeps 2336 KB | 0.5 s, 749 KB |
| hosted riscv32 (emulated) | 17.6 s, 1352 KB | 2.6 s, 545 KB |
| bare arm32 (QEMU) | 36.7 s, 2197 KB | 8.0 s, 642 KB |

A hosted image needs no pea for this: it records each surface in its compile cache
(`~/.cache/modus/fasl`) the first time it is asked for, and replays it from then on. SCL, SB-* and
ASDF together: 2.8 s, then 0.16 s on hosted i386; 1.7 s, then 0.31 s on x64. The pea is for a
machine with no such directory.

`(pea-preload-clear)` once they are installed: until then the pea's directory is kept too.

## Sizes

Heap kept after loading on hosted riscv32, 2026-12-25, in KB:

| library | not packed | packed, in memory | packed, in its file |
| --- | --- | --- | --- |
| natrium | 4036 | 1762 | 721 |
| cram | 1904 | 993 | 517 |
| comb | 1365 | 852 | 559 |
| json-simple | 486 | 287 | 179 |

What is left is about 1 KB a function: names, stubs, symbols, and the library's own data.

## A release over the one that is running

A desk can take a new release of its libraries while it runs (vessel `src/pc-live.lisp`), because
defining a function again replaces it for every caller. Structures need more care. An accessor is
compiled into its caller, with the number of its slot, and old code stays: the functions an open
window was made with, a thread's loop.

So a structure's slots keep their places from one release to the next, and new ones come after,
wherever its source has them. Whoever makes the new pea gives `PEA-MVM-LAYER` the structures of the
last one (`:STRUCTS`, which every layer lists). Where the order differs from the source's, the pea
says so in an entry `.struct-order` of its source layer, so its `:SOURCE-ID` covers it, and an image
that compiles the source lays the structure out the same.

`PEA-STRUCT-CHANGES` says what a pea would do to the structures here: `:GROWS`, which old code does
not notice, or `:MOVES`, for a pea to install before there is any old code, at a start.
`PEA-DEPENDENTS` names the installed peas built against some; they are installed again with them,
whether or not their own source changed.

`lib/live-structs.lisp` brings the instances there are up to the new slots: `LIVE-STRUCTS-BEGIN`,
the peas, `LIVE-STRUCTS-FINISH`. Every reference to an old instance is one to the new, by a
collection that follows a forward from each. It needs the generational collector of x86-64.

Most functions of a release are the ones the desk has. Where `modus-int::*fn-code*` is a hash table,
the image remembers which packed module each function came from, and leaves a function alone when it is
given the same module again. The other forms of a file run as they always do. This works because a
library whose source did not change compiles to the same octets, unless it reads a structure that grew.
The tags of non-local exits are numbered from the pea's name for that reason. `PEA-INSTALL-IN-MEMORY`
with `:QUIET` prints nothing, which matters on a bare machine: each line scrolls its text screen.

A layer lists the runtime's functions and variables it needs (`:NEEDS`), and an image without one declines it. A
function a file spells in full, `modus-int::name`, is not listed: the source calls it too, usually
behind an `FBOUNDP`.

## Tests

`test/packed-defuns.lisp` (every way to reach a function that is still packed) and
`test/pea-mvm.sh WRITER [READER]` (a pea written by one image and loaded by another, then again
left in its file).
`test/install-entries.lisp` (the in-memory installer: order, and what it reads).
`test/arm32-flash.py IMAGE HOSTED` (bare arm32: a library installed from the board's flash, a core
saved with functions still packed there, and their first call after it is restored).
`test/pea-surfaces.sh WRITER [READER]` (the surfaces from source and from a pea: every definition
the same).
`test/pea-order.sh WRITER [READER]` (a structure's slots from one release to the next, with instances
and old functions alive) and `test/live-structs.lisp`.
`test/pea-same.sh WRITER` (a library that did not change is the same octets in the next release, and
its functions are left alone).
