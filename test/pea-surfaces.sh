#!/bin/sh
# test/pea-surfaces.sh WRITER [READER] -- the compatibility surfaces as a pea: WRITER (a command
# that runs an image) writes it, and READER (default WRITER) installs them from source, from the
# pea and from the pea left in its file; every symbol must come to be the same thing each way.
set -u
W=$1; R=${2:-$1}; HERE=$(cd "$(dirname "$0")" && pwd)
D=$(mktemp -d "${TMPDIR:-/tmp}/pea-surf.XXXXXX"); trap 'rm -rf "$D"' EXIT
export MODUS_FASL_DIR="$D/fasl/"
run() { $1 --non-interactive --eval "(defvar *pea-mode* $2)" --eval "(defvar *pea-dir* \"$D/\")" \
          --load "$HERE/pea-surfaces.lisp" 2>&1 < /dev/null | tr -d '\0' | grep -aE "^  (ok|FAIL)|!!|rror:" | sed "s/^/$2/"; }
run "$W" :write > "$D/out"
run "$R" nil > "$D/out.nil"; run "$R" :mem > "$D/out.mem" & run "$R" :place > "$D/out.place" & wait
cat "$D"/out "$D"/out.*
bad=$(grep -c "FAIL\|!!\|rror:" "$D"/out "$D"/out.* | awk -F: '{n+=$2} END {print n}')
n=$(wc -l < "$D/nil.txt")
for m in mem place; do
  if [ "$n" -gt 1000 ] && diff "$D/nil.txt" "$D/$m.txt" > "$D/diff"; then echo "  ok    $n definitions the same (:$m)"
  else echo "  FAIL  :$m differs of $n"; head -20 "$D/diff" | cut -c1-300; bad=$((bad+1)); fi
done
[ "$bad" = 0 ] && echo "PASS pea-surfaces" || { echo "FAILED pea-surfaces: $bad"; exit 1; }
