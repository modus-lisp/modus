#!/bin/sh
# Host-side simulation of lib/bare-build-host.lisp's TCP sender, in SBCL, in seconds rather
# than a 10-minute builder build: the server's own TCP/HTTP code (cut out of the file by its
# defun boundaries), a simulated link (bottleneck rate, tail-drop queue, random loss, delay
# and jitter, in milliseconds of simulated time) and a minimal receiver (keeps out-of-order
# segments, ACKs each segment, SACK optional).  Checks the body arrives byte-identical.
#
#   test/ab-tcp-sim/run.sh '(progn (setq *loss* 0.03 *c-sack* t) (run 4000000))'
#
# Knobs (link-and-client.lisp): *loss* *delay* *jitter* *rate-bytes-per-ms* *queue* *c-sack*
# *c-wnd*, (run BYTES :ws T) offers window scaling, *trace* N prints the sender every N ms.
set -e
here=$(cd "$(dirname "$0")" && pwd); tree=$(cd "$here/../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
python3 - "$tree/lib/bare-build-host.lisp" "$work/ab-part.lisp" <<'PY'
import sys
s=open(sys.argv[1]).read()
def sec(a,b): return s[s.index(a):s.index(b)]
out="(in-package \"SIMAB\")\n"+sec('(defvar *ab-port* 80)','(defun %ab-now-ms')+sec('(defun %ab-csum-add','(defun %ab-servable-p')+sec('(defun %ab-response','(defun %ab-handle')+sec('(defvar *ab-served* 0)','(defun %ab-serve ()')+"""
(defun %ab-handle (method path body &optional (head ""))
  (declare (ignore method path body))
  (%ab-file-response "/out/x" head))
"""
open(sys.argv[2],'w').write(out)
PY
sbcl --noinform --non-interactive --load "$here/stubs.lisp" --load "$work/ab-part.lisp" \
     --load "$here/link-and-client.lisp" --eval '(in-package "SIMAB")' --eval "$1" 2>&1 |
  grep -v '^;\|STYLE-WARNING\|^$'
