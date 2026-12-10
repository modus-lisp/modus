#!/bin/sh
# test/run-u64-tree.sh [MODUS] -- unboxed (unsigned-byte 64) arithmetic trees (test/u64-tree.lisp)
# and FP-resident (unsigned-byte 64) locals (test/u64-locals.lisp):
# digests must equal SBCL's when the functions are JIT'd (--script top level) AND when they
# run in the bytecode interpreter (LOADed), with and without MODUS_NO_JIT.
M=${1:-./modus}
here=$(cd "$(dirname "$0")" && pwd)
tmp=${TMPDIR:-/tmp}/u64-tree.$$
mkdir -p "$tmp" || exit 2
rc=0
for t in u64-tree u64-locals; do
  sbcl --script "$here/$t.lisp" > "$tmp/sbcl" 2>/dev/null || { echo "FAIL: SBCL run of $t"; exit 2; }
  echo "(load \"$here/$t.lisp\")" > "$tmp/ld.lisp"
  "$M" --script "$here/$t.lisp" < /dev/null > "$tmp/jit" 2>&1
  "$M" --script "$tmp/ld.lisp" < /dev/null > "$tmp/load" 2>&1
  MODUS_NO_JIT=1 "$M" --script "$tmp/ld.lisp" < /dev/null > "$tmp/nojit" 2>&1
  for k in jit load nojit; do
    if diff "$tmp/sbcl" "$tmp/$k" > "$tmp/diff"; then echo "$t $k: $(wc -l < "$tmp/sbcl") lines identical to SBCL"
    else echo "FAIL: $t $k differs:"; head -20 "$tmp/diff"; rc=1; fi
  done
done
rm -rf "$tmp"
exit $rc
