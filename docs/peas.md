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

## Tests

`test/packed-defuns.lisp` (every way to reach a function that is still packed) and
`test/pea-mvm.sh WRITER [READER]` (a pea written by one image and loaded by another, then again
left in its file).
`test/install-entries.lisp` (the in-memory installer: order, and what it reads).
`test/arm32-flash.py IMAGE HOSTED` (bare arm32: a library installed from the board's flash, a core
saved with functions still packed there, and their first call after it is restored).
`test/pea-surfaces.sh WRITER [READER]` (the surfaces from source and from a pea: every definition
the same).
