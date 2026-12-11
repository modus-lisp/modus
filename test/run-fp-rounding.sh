#!/bin/sh
# test/run-fp-rounding.sh [MODUS] -- %SET-FP-ROUNDING-MODE (TRAP #x0314) and SB-INT's
# floating-point-modes: / sqrt + * and int->double under all four rounding modes, bit for bit
# against SBCL, JIT'd and LOADed.
M=${1:-./modus}
here=$(cd "$(dirname "$0")" && pwd)
tmp=${TMPDIR:-/tmp}/fp-rounding.$$
mkdir -p "$tmp" || exit 2
sbcl --script "$here/fp-rounding.lisp" > "$tmp/sbcl" 2>/dev/null || { echo "FAIL: SBCL run"; exit 2; }
echo "(load \"$here/fp-rounding.lisp\")" > "$tmp/ld.lisp"
"$M" --script "$here/fp-rounding.lisp" < /dev/null > "$tmp/jit" 2>&1
"$M" --script "$tmp/ld.lisp" < /dev/null > "$tmp/load" 2>&1
rc=0
for k in jit load; do
  if diff "$tmp/sbcl" "$tmp/$k" > "$tmp/diff"; then echo "fp-rounding $k: identical to SBCL"
  else echo "FAIL: fp-rounding $k differs:"; head -20 "$tmp/diff"; rc=1; fi
done
rm -rf "$tmp"
exit $rc
