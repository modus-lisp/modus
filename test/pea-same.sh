#!/bin/sh
# test/pea-same.sh WRITER -- a library whose source did not change is the same octets in the next release, and a running
# image that takes the release leaves the functions it has alone (mvm/mvm-eval.lisp, *FN-CODE*).  64-bit images.
set -u
W=$1; HERE=$(cd "$(dirname "$0")" && pwd)
D=$(mktemp -d "${TMPDIR:-/tmp}/pea-same.XXXXXX"); trap 'rm -rf "$D"' EXIT
go() { $W --non-interactive --eval "(defvar *mode* $1)" --eval "(defvar *dir* \"$D/\")" --load "$HERE/pea-same.lisp" 2>&1 | grep -E "^  (ok|FAIL)|PASS|FAILED|rror"; }
go :one; go :two; go :live
