#!/bin/sh
# test/pea-pod.sh IMAGE -- dependencies between peas and a pod of them: write
# in one fresh image, then install these pods in memory, each in its own:
#   same    both layers used
#   edited  A changed (source only), so B's layer, built against the old A, is not
#   compiler  both layers written by another compiler, needing nothing this image lacks: both used
#   lacks   both need a runtime function no image has: neither used
#   old     another compiler's, from before layers listed their needs: neither used
#   same, vouched by its SHA-256 with only signed peas trusted: both used
#   swapped B's bytes replaced, its listing not: refused, vouched or not
set -u
I=$1; HERE=$(cd "$(dirname "$0")" && pwd)
D=$(mktemp -d "${TMPDIR:-/tmp}/pea-pod.XXXXXX"); trap 'rm -rf "$D"' EXIT
F="^  (ok|FAIL)|PASS|FAILED|rror"
$I --non-interactive --eval "(defvar *pea-mode* :write)" --eval "(defvar *pea-dir* \"$D/\")" \
   --load "$HERE/pea-pod.lisp" 2>&1 | grep -E "$F" || exit 1
for c in "same.pod 1 1 nil" "edited.pod 0 0 nil" "compiler.pod 1 1 nil" "lacks.pod 0 0 nil" "old.pod 0 0 nil" "same.pod 1 1 t" \
         "swapped.pod 0 0 nil" "swapped.pod 0 0 t"; do
  set -- $c
  $I --non-interactive --eval "(defvar *pea-mode* :read)" --eval "(defvar *pea-dir* \"$D/\")" \
     --eval "(defvar *pod* \"$1\")" --eval "(defvar *expect* '($2 $3))" --eval "(defvar *vouch* $4)" \
     --load "$HERE/pea-pod.lisp" 2>&1 | grep -E "$F"
done
