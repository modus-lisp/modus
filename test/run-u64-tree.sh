#!/bin/sh
# test/run-u64-tree.sh [MODUS] -- unboxed (unsigned-byte 64) arithmetic trees (test/u64-tree.lisp):
# digests must equal SBCL's when the functions are JIT'd (--script top level) AND when they
# run in the bytecode interpreter (LOADed), with and without MODUS_NO_JIT.
M=${1:-./modus}
here=$(cd "$(dirname "$0")" && pwd)
tmp=${TMPDIR:-/tmp}/u64-tree.$$
mkdir -p "$tmp" || exit 2
sbcl --script "$here/u64-tree.lisp" > "$tmp/sbcl" 2>/dev/null || { echo "FAIL: SBCL run"; exit 2; }
echo "(load \"$here/u64-tree.lisp\")" > "$tmp/ld.lisp"
rc=0
"$M" --script "$here/u64-tree.lisp" < /dev/null > "$tmp/jit" 2>&1
"$M" --script "$tmp/ld.lisp" < /dev/null > "$tmp/load" 2>&1
MODUS_NO_JIT=1 "$M" --script "$tmp/ld.lisp" < /dev/null > "$tmp/nojit" 2>&1
for k in jit load nojit; do
  if diff "$tmp/sbcl" "$tmp/$k" > "$tmp/diff"; then echo "u64-tree $k: $(wc -l < "$tmp/sbcl") digests identical to SBCL"
  else echo "FAIL: u64-tree $k differs:"; head -20 "$tmp/diff"; rc=1; fi
done
rm -rf "$tmp"
exit $rc
