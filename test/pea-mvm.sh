#!/bin/sh
# test/pea-mvm.sh WRITER [READER [EXPECT-LAYER-FILES]]
#
# Write a pea with an MVM bytecode layer in one fresh image (WRITER) and load
# it in another (READER, default WRITER).  An image is a command: a modus CLI,
# or e.g. "qemu-arm-static ./modus-arm32-cli".  With EXPECT, the reader also
# checks how many files came from the layer: 5 for an image of the writer's
# class (cond2.lisp reads a #+ only the writer has, so is read from source),
# 0 for another class.
set -u
W=$1; R=${2:-$1}; HERE=$(cd "$(dirname "$0")" && pwd)
D=$(mktemp -d "${TMPDIR:-/tmp}/pea-mvm.XXXXXX"); trap 'rm -rf "$D"' EXIT
EXPECT=${3:+"(defvar *expect-layer* $3)"}
$W --non-interactive --eval "(defvar *pea-mode* :write)" --eval "(defvar *pea-dir* \"$D/\")" \
   --load "$HERE/pea-mvm.lisp" 2>&1 | grep -E "^  (ok|FAIL|wrote)|PASS|FAILED|rror" || exit 1
$R --non-interactive --eval "(defvar *pea-mode* :read)" --eval "(defvar *pea-dir* \"$D/\")" \
   --eval "${EXPECT:-nil}" --load "$HERE/pea-mvm.lisp" 2>&1 | grep -E "^  (ok|FAIL)|PASS|FAILED|rror"
# and once more with the pea left in its file (PEA-OPEN)
rm -rf "$D/cache"
$R --non-interactive --eval "(defvar *pea-mode* :read)" --eval "(defvar *pea-dir* \"$D/\")" \
   --eval "(defvar *pea-in-place* t)" --eval "${EXPECT:-(defvar *expect-layer* 5)}" \
   --load "$HERE/pea-mvm.lisp" 2>&1 | grep -E "^  (ok|FAIL)|PASS|FAILED|rror" | sed 's/^/in place: /'
