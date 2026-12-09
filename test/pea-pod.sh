#!/bin/sh
# test/pea-pod.sh IMAGE -- dependencies between peas and a pod of them: write
# in one fresh image, then install three pods in memory, each in its own:
#   same    both layers used
#   edited  A changed (source only), so B's layer, built against the old A, is not
#   forged  both layers built against another "modus" compiler: neither used
set -u
I=$1; HERE=$(cd "$(dirname "$0")" && pwd)
D=$(mktemp -d "${TMPDIR:-/tmp}/pea-pod.XXXXXX"); trap 'rm -rf "$D"' EXIT
F="^  (ok|FAIL)|PASS|FAILED|rror"
$I --non-interactive --eval "(defvar *pea-mode* :write)" --eval "(defvar *pea-dir* \"$D/\")" \
   --load "$HERE/pea-pod.lisp" 2>&1 | grep -E "$F" || exit 1
for c in "same.pod (1 1)" "edited.pod (0 0)" "forged.pod (0 0)"; do
  set -- $c
  $I --non-interactive --eval "(defvar *pea-mode* :read)" --eval "(defvar *pea-dir* \"$D/\")" \
     --eval "(defvar *pod* \"$1\")" --eval "(defvar *expect* '$2 $3)" \
     --load "$HERE/pea-pod.lisp" 2>&1 | grep -E "$F"
done
