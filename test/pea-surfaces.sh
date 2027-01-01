#!/bin/sh
# test/pea-surfaces.sh WRITER [READER] -- the compatibility surfaces as a pea: WRITER (a command
# that runs an image) writes it, and READER (default WRITER) installs them from source, from the
# pea, from the pea left in its file and from the compile cache (mvm/fasl.lisp *FASL-SURFACE-CACHE*);
# every symbol must come to be the same thing each way.
set -u
W=$1; R=${2:-$1}; HERE=$(cd "$(dirname "$0")" && pwd)
D=$(mktemp -d "${TMPDIR:-/tmp}/pea-surf.XXXXXX"); trap 'rm -rf "$D"' EXIT
export MODUS_FASL_DIR="$D/fasl/"
run() { $1 --non-interactive --eval "(defvar *pea-mode* $2)" --eval "(defvar *pea-dir* \"$D/\")" \
          --load "$HERE/pea-surfaces.lisp" 2>&1 < /dev/null | tr -d '\0' | grep -aE "^  (ok|FAIL)|!!|rror:" | sed "s/^/$2/"; }
run "$W" :write > "$D/out"
MODUS_FASL=0 run "$R" nil > "$D/out.nil"
# The cache is filled by loading a file that asks for them, whose own record is being made.  One
# that asks as it runs has them recorded at once.  One that asks as it is compiled, from a macro,
# must not: its second load does.  Printed last, since the image started: files replayed, recorded.
cat > "$D/runs.lisp" <<'EOF'
(defun before (x) (+ x 1))
(defvar *found* (mapcar (lambda (n) (package-name (find-package n))) '("SCL" "SB-THREAD" "ASDF")))
(defun after (x) (list (before x) *found*))
EOF
cat > "$D/compiles.lisp" <<'EOF'
(defun before (x) (+ x 1))
(defmacro found () (list 'quote (mapcar (lambda (n) (package-name (find-package n))) '("SCL" "SB-THREAD" "ASDF"))))
(defun after (x) (list (before x) (found)))
EOF
ask() { $R --non-interactive --eval '(defun counts () (let ((s (modus-int::fasl-stats))) (list (getf s :hits) (getf s :misses))))' \
          --eval '(defvar *start* (counts))' --load "$D/$1.lisp" \
          --eval '(format t "~&ASKED ~s ~s~%" (after 1) (mapcar (function -) (counts) *start*))' 2>&1 < /dev/null |
        tr -d '\0' | grep -a "^ASKED\|rror:"; }
(export MODUS_FASL_DIR="$D/cache-r/"; for i in 1 2; do ask runs > "$D/ask.r$i"; done) &
(export MODUS_FASL_DIR="$D/cache/"; for i in 1 2 3; do ask compiles > "$D/ask.c$i"; done; run "$R" :cached > "$D/out.cached") &
run "$R" :mem > "$D/out.mem" & run "$R" :place > "$D/out.place" & wait
# With no native tier to translate them first: what reads the pea in its file may not need the
# stream functions packed in it.
cat > "$D/interpreted.lisp" <<EOF
(dolist (n '("*N386-OFF*" "*NPPC-OFF*" "*NRV-OFF*" "*NARM-OFF*" "*N68-OFF*"))
  (let ((s (find-symbol n "MODUS-INT"))) (when s (set s t))))
(load "$HERE/../lib/pea.lisp")
(setq *pea-trust* :any)
(pea-preload (pea-open "$D/in-place.pea"))
(defun o (s) (map '(vector (unsigned-byte 8)) #'char-code s))
(modus-int::install-from-entries
 (list (cons "q/q.asd" (o "(defsystem \\"q\\" :components ((:file \\"a\\")))")) (cons "q/a.lisp" (o "(defun qq () 41)")))
 '("q"))
(format t "~&INTERPRETED ~d~%" (+ 1 (funcall (intern "QQ" "COMMON-LISP-USER"))))
EOF
$R --non-interactive --load "$D/interpreted.lisp" 2>&1 < /dev/null | tr -d '\0' | grep -a "^INTERPRETED" > "$D/interpreted"
cat "$D"/out "$D"/out.*
bad=$(grep -c "FAIL\|!!\|rror:" "$D"/out "$D"/out.* | awk -F: '{n+=$2} END {print n}')
n=$(wc -l < "$D/nil.txt")
for i in r1 r2 c1 c2 c3; do
  case "$i $(cat "$D/ask.$i")" in
    "r1 ASKED (2 ("*") (0 "[2-9]")"|"r2 ASKED (2 ("*") ("[2-9]" 0)"|\
    "c1 ASKED (2 ("*") (0 1)"|"c2 ASKED (2 ("*") (1 "[1-9]")"|"c3 ASKED (2 ("*") ("[2-9]" 0)")
       echo "  ok    load $i of a file that asks for them" ;;
    *) echo "  FAIL  load $i: $(cat "$D/ask.$i")"; bad=$((bad+1)) ;;
  esac
done
if grep -q "^INTERPRETED 42" "$D/interpreted"; then echo "  ok    installed from the pea in its file, interpreted"
else echo "  FAIL  installing from the pea in its file, interpreted"; bad=$((bad+1)); fi
for m in mem place cached; do
  if [ "$n" -gt 1000 ] && diff "$D/nil.txt" "$D/$m.txt" > "$D/diff"; then echo "  ok    $n definitions the same (:$m)"
  else echo "  FAIL  :$m differs of $n"; head -20 "$D/diff" | cut -c1-300; bad=$((bad+1)); fi
done
[ "$bad" = 0 ] && echo "PASS pea-surfaces" || { echo "FAILED pea-surfaces: $bad"; exit 1; }
