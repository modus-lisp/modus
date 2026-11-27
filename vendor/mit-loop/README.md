# Vendored MIT LOOP

`loop.lisp` is the M.I.T./Symbolics LOOP, taken from SBCL 1.0.58's
`src/code/loop.lisp`.  Modus uses it as the runtime expander of `CL:LOOP`:
what `(macro-function 'loop)` returns and what `macroexpand-1` of a LOOP form
calls.  Modus's compiler still compiles LOOP itself (`expand-cl-loop`), so
this file only runs when code asks for LOOP's expander directly, as TI
Explorer's interpreter does under cortez.

"MIT" here means the Massachusetts Institute of Technology, not the MIT
License.  The file is under the two permission notices kept in its header.
Modus's own code stays under Modus's license (`LICENSE`).

## Permission notices

Copying and distribution of `loop.lisp` is by permission of M.I.T. and of
Symbolics, Inc., under these notices (also reproduced verbatim in the file):

> Portions of LOOP are Copyright (c) 1986 by the Massachusetts Institute of
> Technology. All Rights Reserved.
>
> Permission to use, copy, modify and distribute this software and its
> documentation for any purpose and without fee is hereby granted, provided
> that the M.I.T. copyright notice appear in all copies and that both that
> copyright notice and this permission notice appear in supporting
> documentation. The names "M.I.T." and "Massachusetts Institute of
> Technology" may not be used in advertising or publicity pertaining to
> distribution of the software without specific, written prior permission.
> Notice must be given in supporting documentation that copying distribution
> is by permission of M.I.T. M.I.T. makes no representations about the
> suitability of this software for any purpose. It is provided "as is"
> without express or implied warranty.

> Portions of LOOP are Copyright (c) 1989, 1990, 1991, 1992 by Symbolics,
> Inc. All Rights Reserved.
>
> Permission to use, copy, modify and distribute this software and its
> documentation for any purpose and without fee is hereby granted, provided
> that the Symbolics copyright notice appear in all copies and that both
> that copyright notice and this permission notice appear in supporting
> documentation. The name "Symbolics" may not be used in advertising or
> publicity pertaining to distribution of the software without specific,
> written prior permission. Notice must be given in supporting documentation
> that copying distribution is by permission of Symbolics. Symbolics makes
> no representations about the suitability of this software for any
> purpose. It is provided "as is" without express or implied warranty.

SBCL's later modifications are in the public domain.  Modus's changes are
under Modus's license.

## Changes from SBCL 1.0.58

The original is `src/code/loop.lisp` at SBCL's git tag `sbcl-1.0.58`.
The changes:

- Package `MODUS-LOOP` (uses `COMMON-LISP`), exporting `EXPAND-LOOP` and
  `LOOP-PROGRAM-ERROR`.  The file defines no `CL:LOOP` macro;
  `(expand-loop form &optional env)` returns the expansion of a whole
  `(loop ...)` form.
- SBCL internals swapped for portable CL: `sb!xc:` type and constant
  predicates become the `CL:` ones, `constant-form-value` becomes `eval`,
  `%macroexpand` becomes `macroexpand`, `def!method` becomes `defmethod`,
  `aver` becomes `assert`, `missing-arg` and `bug` become `error`.  SBCL's
  array-type parsing becomes `(make-array 0 :element-type ...)`, and
  `(info :variable :kind ...)` becomes Modus's special-variable test.
- Errors signal `loop-program-error`, a `simple-error` and `program-error`
  (CLHS 6.1.1.2), instead of SBCL's `simple-program-error`.
- `LOOP-BODY` wraps the loop in `(macrolet ((loop-finish () '(go end-loop))) ...)`,
  so `LOOP-FINISH` works in the expansion without a global macro.

The structural changes carry `MODUS:` comments; the substitutions are
one-for-one and show up in a diff against the original.  A fix for Modus's
own behaviour belongs in Modus, not here.
