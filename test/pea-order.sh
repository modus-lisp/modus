#!/bin/sh
# test/pea-order.sh WRITER [READER] -- structures keep their slots' places from one release to the next (lib/pea.lisp,
# THE ORDER OF SLOTS): release 1 and release 2 written in fresh images of WRITER, then taken by READERs: one that runs
# release 1, and one that compiles release 2's source.
set -u
W=$1; R=${2:-$1}; HERE=$(cd "$(dirname "$0")" && pwd)
D=$(mktemp -d "${TMPDIR:-/tmp}/pea-order.XXXXXX"); trap 'rm -rf "$D"' EXIT
go() { x=$1; shift; $x --non-interactive --eval "(defvar *mode* $1)" --eval "(defvar *dir* \"$D/\")" --load "$HERE/pea-order.lisp" 2>&1 | grep -E "^  (ok|FAIL)|PASS|FAILED|rror"; }
go "$W" :one; go "$W" :two
go "$R" :live & go "$R" :source; wait
