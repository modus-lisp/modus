# Peas: what a loaded library keeps in memory

A pea (`lib/pea.lisp`, whose header describes the format) carries a library's source and its
compiled layers. This is about the size of one once it is loaded, on a 32-bit image.

Loading a library runs almost none of its functions: of natrium's, comb's and json-simple's 594
modules, one. So a layer holds each function *packed*, compressed by itself, and loading it
installs a stub. The first call unpacks the function, defines it as loading its source would have,
and goes on to it (PACKED DEFUNS in `mvm/fasl.lisp`). `COMPILE` unpacks one without calling it.
A function redefined before its first call is never unpacked, unless someone kept the old one.

Only 32-bit hosted images do this (`%PACKED-DEFUNS-P`, in `mvm/fasl-hosted.lisp`). Others unpack
every function as the pea loads. An image older than this declines the layer and reads the source.

## Leaving the pea where it is

`(pea-load "x.pea")` reads the file into memory and keeps the packed functions there.
`(pea-load (pea-open "x.pea"))` leaves them in the file, which must then stay as it is.

`PEA-OPEN` also takes a function of a position and a length that returns those octets, with
`:LENGTH`, the pea's. That is what a board gives it for a flash chip or a card.

A pea made for the wire has the functions of one source file compressed together as well. Then
`PEA-OPEN` must read them all to find one, and keeps them. `(pea-for-place "x.pea" "y.pea")`
writes the same pea, same `:ID` and signatures, with them stored. It is about a quarter longer.

## Sizes

Heap kept after loading on hosted riscv32, 2026-12-24, in KB:

| library | before | packed, in memory | packed, in its file |
| --- | --- | --- | --- |
| natrium | 4504 | 1972 | 931 |
| cram | 2192 | 1105 | 629 |
| comb | 1598 | 955 | 662 |
| json-simple | 539 | 300 | 191 |

What is left is about 1 KB a function: names, stubs, symbols, and the library's own data.

## Tests

`test/packed-defuns.lisp` (every way to reach a function that is still packed) and
`test/pea-mvm.sh WRITER [READER]` (a pea written by one image and loaded by another, then again
left in its file).
