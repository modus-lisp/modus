# DIVERGENCE — where Modus differs from ANSI CL (and from SBCL)

Every divergence is debt.  Each entry says what differs and how it shows; when you
fix one, delete its entry in the same commit and say so in the commit message.  Git
history is the record of what was fixed.

**Baseline (2026-12-02).**  All six hosted CLIs pass the pinned upstream ansi-test
suite, 21,681 of 21,681 (`scripts/acceptance-gate.sh` on x86-64,
`scripts/allarch-ansi.sh` for the other five), so everything below is something
that suite does not test.  The Language, CLHS-permitted and SBCL-extension entries
were measured on the 20261128 release's `modus-linux-x64` against SBCL, one probe
per claim.  The previous version of this file listed some fifty items from mid-2026
(`#A`/`#S`/`#P`, `psetf`, `rotatef`, float formats, `assert`/`check-type`,
`compile-file`, `load-time-value`, the pretty printer, the evaluation order of a
call's fifth and later arguments, ...).  Every one of them now agrees with SBCL.

---

## Language

- **A structure accessor passes its argument's extra values through.**
  `(pt-x (values (make-pt :x 5) 9))` returns `5, 9`; SBCL returns `5`.  So
  `(pt-x (read-from-string "#S(PT :X 5)"))` returns `5` and the reader's position.
  `car` and an ordinary one-argument DEFUN do not do this.
- **`EQL` and `EQUAL` say a single-float equals a double-float of the same value.**
  `(eql 1.0 1d0)` and `(eql 0.5 0.5d0)` are T; CLHS requires NIL (different types).
  `(eql 0.1 0.1d0)` is NIL only because the two values differ.
- **Complex results lose their float format.**  `(exp #c(0 1))` is a complex of
  doubles (SBCL: of singles), and its `type-of` is `COMPLEX`, not
  `(COMPLEX SINGLE-FLOAT)`.  `(abs #c(3 4))` is `5`; SBCL gives `5.0`.
- **`*PRINT-READABLY*` does not signal `PRINT-NOT-READABLE`** for an object with no
  readable form: a hash table prints as `#<HASH-TABLE :TEST EQL :COUNT 0>`.  CLHS
  requires the error.
- **`DEFINE-METHOD-COMBINATION`'s long form fails** when a generic function using it
  is called: `invalid number of arguments to "%MVM-EVAL-THUNK$$LAMBDA21": 0`.  The
  short form works.
- **Inside one baked image, the last DEFUN wins.**  Two DEFUNs of a name in image
  source both resolve to the last, and so does a `#'NAME` taken between them.  Such
  a redefinition must be declared `(declaim (overridable NAME))` or the build fails.
  At runtime, redefinition behaves as in CL (CLAUDE.md, "Redefinition is declared").
- **An undeclared free variable is a global, silently.**  SBCL treats it as special
  and warns; the value is the same.
- **`(eq #'f #'f)` is NIL at runtime** (SBCL: T; CLHS does not require it).

## Permitted by CLHS, but not what SBCL does

- **Type declarations are not checked.**  `(declare (type fixnum x))` and
  `(the fixnum x)`, even at `(safety 3)`, accept a string; SBCL signals `TYPE-ERROR`.
  (`(safety 0)` is read: it turns off array bounds checks.)
- **Compiler macros are registered and never applied**: `define-compiler-macro`
  has no effect on compiled calls.

## SBCL extensions a drop-in would need

- `make-hash-table :weakness` and `hash-table-weakness` do not exist.
- `trace` prints `0: TT 1`, not SBCL's `0: (TT 1)` / `0: TT returned 1`.

## Threads (hosted x86-64)

Recorded as open in CLAUDE.md's threading sections; not re-measured for this pass.

- A special bound only in a worker thread's own bindings reads as unbound to
  `BOUNDP` on that thread: `BOUNDP` reads the shared table.
- `SET-SYMBOL-VALUE` of a special the thread has not bound writes the shared table
  with a value from the thread's own region.
- At most 58 nested special bindings per worker thread (an error beyond that).
- `%ATOMIC-CAS` (the Genera-compatibility surface) is not atomic under threads: no
  back end has a compare-exchange.  `%ATOMIC-INCF` and `%ATOMIC-DECF` are.
- A thread's return value crosses regions by pointer through `join-thread`.

## Platforms

- i386 has no runtime JIT: everything evaluated at runtime there is interpreted.
