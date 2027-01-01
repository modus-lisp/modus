#!/bin/bash
# libraries.sh IMAGE -- does IMAGE, a hosted CLI, load and run eight libraries other programs are built on?
#
# Each is loaded twice in a process of its own, compiled and then from the cache of that load, and a form
# that uses it is evaluated both times.  They are read from Quicklisp's directory of sources on this machine
# (MODUS_LIBRARIES, by default ~/quicklisp/dists/quicklisp/software); nothing is fetched.
#
# WHY.  A change can pass all of ansi-test and break a library: from 508f04ee a MACROLET at toplevel ran the
# global macro of the name, and bordeaux-threads never finished loading.  A load that does not end is a
# failure here (LIBRARY_TIMEOUT seconds, 150: each takes seconds), as is one that says nothing.
#
# Prints "ok NAME" or "FAIL NAME (...)" for each and a last line with the counts.
# Exit 0: all right; 1: some not; 77: the libraries are not on this machine.
set -u
IMAGE=$(realpath "${1:?usage: libraries.sh IMAGE}") || exit 1
LIBS=${MODUS_LIBRARIES:-$HOME/quicklisp/dists/quicklisp/software}
LIMIT=${LIBRARY_TIMEOUT:-150}
WORK=$(mktemp -d "${TMPDIR:-/var/tmp}/modus-libraries.XXXXXX") || exit 1
trap 'rm -rf "${WORK:?}"' EXIT

NAMES="cl-ppcre alexandria babel iterate split-sequence closer-mop bordeaux-threads trivial-gray-streams"
use_of() { # library: a form, and what it has to print
  case $1 in
    cl-ppcre) echo '(cl-ppcre:regex-replace-all "a(b+)" "xabbz" "<\\1>")'; echo '"x<bb>z"' ;;
    alexandria) echo "(alexandria:flatten '(1 (2 (3))))"; echo '(1 2 3)' ;;
    babel) echo '(coerce (babel:string-to-octets (string (code-char 233)) :encoding :utf-8) (quote list))'; echo '(195 169)' ;;
    iterate) echo '(iterate:iter (iterate:for i from 1 to 4) (iterate:collect (* i i)))'; echo '(1 4 9 16)' ;;
    split-sequence) echo '(split-sequence:split-sequence #\, "a,b,,c" :remove-empty-subseqs t)'; echo '("a" "b" "c")' ;;
    closer-mop) echo '(progn (defclass lib-c () (a b)) (closer-mop:finalize-inheritance (find-class (quote lib-c))) (length (closer-mop:class-slots (find-class (quote lib-c)))))'; echo '2' ;;
    bordeaux-threads) echo '(let ((l (bt2:make-lock))) (list (bt2:with-lock-held (l) 7) (bt2:join-thread (bt2:make-thread (lambda () 42)))))'; echo '(7 42)' ;;
    trivial-gray-streams) echo '(progn (defclass lib-s (trivial-gray-streams:fundamental-character-output-stream) ((n :initform 0 :accessor lib-n))) (defmethod trivial-gray-streams:stream-write-char ((s lib-s) c) (incf (lib-n s)) c) (let ((s (make-instance (quote lib-s)))) (write-char #\a s) (write-char #\b s) (lib-n s)))'; echo '2' ;;
  esac
}
[ -d "$LIBS" ] || { echo "libraries: none at $LIBS"; exit 77; }
for l in $NAMES; do
  ls -d "$LIBS/$l"-* > /dev/null 2>&1 || { echo "libraries: no $l at $LIBS"; exit 77; }
done

one() { # library
  local d="$WORK/$1" form want pass rc why=""
  mkdir -p "$d/fasl"
  { read -r form; read -r want; } < <(use_of "$1")
  printf '%s\n' "$form" > "$d/use.lisp"
  cat > "$d/load.lisp" <<LISP
(require :asdf)
(dolist (d (directory "$LIBS/*/")) (push d asdf:*central-registry*))
(handler-bind ((warning (function muffle-warning))) (asdf:load-system "$1"))
(let ((form (with-open-file (in "$d/use.lisp") (read in)))) (format t "~&USED ~s~%" (eval form)))
LISP
  for pass in compiled cached; do
    HOME=$d XDG_CACHE_HOME=$d/cache MODUS_FASL_DIR=$d/fasl/ timeout -k 5 "$LIMIT" \
      "$IMAGE" --non-interactive --load "$d/load.lisp" < /dev/null > "$d/$pass" 2>&1
    rc=$?
    if [ $rc = 124 ] || [ $rc = 137 ]; then why="$pass: not done in $LIMIT s"; break
    elif ! grep -aqxF "USED $want" "$d/$pass"; then
      why="$pass: rc $rc, want $want, got $(grep -a '^USED' "$d/$pass" | head -1 | cut -c1-80) $(grep -ai 'error' "$d/$pass" | head -1 | cut -c1-120)"; break
    elif grep -aq 'form eval error\|UNHANDLED' "$d/$pass"; then
      why="$pass: $(grep -a 'form eval error\|UNHANDLED' "$d/$pass" | head -1 | cut -c1-120)"; break
    fi
  done
  if [ -z "$why" ]; then echo "ok $1"; else echo "FAIL $1 ($why)"; fi > "$d/verdict"
}
n=0
for l in $NAMES; do one "$l" & n=$((n + 1)); done
wait
good=0
for l in $NAMES; do cat "$WORK/$l/verdict"; grep -q '^ok ' "$WORK/$l/verdict" && good=$((good + 1)); done
echo "libraries: $good of $n"
[ $good = $n ]
