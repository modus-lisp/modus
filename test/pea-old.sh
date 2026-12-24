#!/bin/sh
# test/pea-old.sh IMAGE [CLASS] -- layers written by OLDER compilers still run on this one.  CLASS (i386: every
# 32-bit image; 64: x64, aarch64 and riscv64; the end of a file name in test/pea-old) reads only those: a slow image spends minutes on each pea.
#
# test/pea-old/*.pea hold one small library (test/pea-old/lib) compiled by past images; its functions
# lean on every convention compiled code has with the runtime (structures, calls, conditions, CLOS,
# arithmetic, arrays ...).  IMAGE replays each layer of its class and compares with test/pea-old/expected,
# which SBCL wrote.  IMAGE is a command: a modus CLI, or e.g. "qemu-aarch64-static ./modus-aarch64".
#
# A FAILURE means this compiler or runtime changed what something MEANS, and peas already published
# would run wrong.  Either keep the old meaning (preferred), or raise %FASL-PORTABLE-ABI (mvm/fasl.lisp),
# which declines every older layer, and replace the peas here:
#   test/pea-old.sh --write IMAGE NAME      write test/pea-old/NAME.pea with IMAGE
#   (NAME ends in the class, i386 or 64; scripts/acceptance-gate.sh runs this on every hosted CLI)
# New peas may be added at any time; do not edit the library, whose text the old layers go with.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
if [ "$1" = --write ]; then
  exec $2 --non-interactive --eval "(defvar *mode* :write)" --eval "(defvar *pea* \"$HERE/pea-old/$3.pea\")" --load "$HERE/pea-old.lisp"
fi
D=$(mktemp -d "${TMPDIR:-/tmp}/pea-old.XXXXXX"); trap 'rm -rf "$D"' EXIT; bad=0; ran=0
for p in "$HERE"/pea-old/*${2:-}.pea; do
  echo "$(basename "$p")"
  $1 --non-interactive --eval "(defvar *mode* :check)" --eval "(defvar *pea* \"$p\")" --eval "(defvar *cache* \"$D/$(basename "$p" .pea)/\")" \
     --load "$HERE/pea-old.lisp" > "$D/log" 2>&1
  grep -E "^  (ok|FAIL|skip)|^        (got|want)|rror" "$D/log"
  if grep -q "^ALL PASS" "$D/log"; then grep -q "^  skip" "$D/log" || ran=$((ran+1)); else bad=1; fi
done
[ $ran -gt 0 ] || { echo "no pea here is of this image's class: FAILED"; exit 1; }
[ $bad = 0 ] && echo "PASS ($ran older layers)" || { echo FAILED; exit 1; }
