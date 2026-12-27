#!/bin/bash
# test/run-local-time.sh MODUS [ZONE ...] -- local time agrees with SBCL's (the C library's):
# DECODE- and ENCODE-UNIVERSAL-TIME without a zone, in zones north and south, off the hour,
# with no daylight time, and by rule alone; around every change of 2026, every 40 days to 2037.
set -u
modus=$1; shift; dir=$(mktemp -d); trap 'rm -rf "$dir"' EXIT
[ $# -gt 0 ] || set -- America/New_York Europe/London Europe/Dublin Australia/Sydney Australia/Lord_Howe \
  Asia/Kolkata America/St_Johns America/Sao_Paulo Pacific/Kiritimati Africa/Casablanca UTC \
  EST5EDT,M3.2.0,M11.1.0 "<-03>3<-02>,M3.5.0/-2,M10.5.0/-1" CET-1CEST,J90,J300/3 "" :Asia/Tokyo No/Such none
cat > "$dir/t.lisp" <<'LISP'
(defun show (u)
  (let ((d (multiple-value-list (decode-universal-time u))))
    (format t "~a ~s ~a~%" u d (encode-universal-time (first d) (second d) (third d) (fourth d) (fifth d) (sixth d)))))
(loop for u from 2208988800 below 4323000000 by 3458765 do (show u))
;; every hour that could be a change: 2026 at 30 minutes, by the wall clock too
(let ((last nil))
  (loop for u from 3976214400 below 4007750400 by 1800
        do (let ((d (multiple-value-list (decode-universal-time u))))
             (unless (equal (nthcdr 7 d) last)
               (setq last (nthcdr 7 d))
               (loop for v from (- u 7201) to (+ u 7201) by 1800 do (show v))
               (show u) (show (- u 1))))))
(loop for h from 0 below 24
      do (loop for (m d) in '((3 8) (3 29) (4 5) (10 4) (10 25) (11 1))
               do (format t "~a~%" (encode-universal-time 0 30 h d m 2026))))
(format t "~s~%" (list (encode-universal-time 0 0 0 1 1 2026 0) (multiple-value-list (decode-universal-time 3976214400 0))
                       (multiple-value-list (decode-universal-time 3976214400 -11/2))))
LISP
one() {
  local z=$1 n=$2
  if [ "$z" = none ]; then run() { env -u TZ "$@"; }; else run() { env TZ="$z" "$@"; }; fi
  run sbcl --script "$dir/t.lisp" > "$dir/$n.s" 2>&1
  run "$modus" --script "$dir/t.lisp" </dev/null > "$dir/$n.m" 2>&1
  if [ -s "$dir/$n.s" ] && diff "$dir/$n.s" "$dir/$n.m" > "$dir/$n.d"; then echo "ok    ${z:-(empty)}: $(wc -l < "$dir/$n.s") lines"
  else echo "FAIL  ${z:-(empty)}: $(grep -c '^>' "$dir/$n.d") of $(wc -l < "$dir/$n.s") lines differ"; head -8 "$dir/$n.d" | cut -c1-160; fi
}
n=0
for z in "$@"; do n=$((n+1)); one "$z" $n > "$dir/$n.out" & [ $((n % 8)) = 0 ] && wait; done; wait
for i in $(seq $n); do cat "$dir/$i.out"; done
bad=$(cat "$dir"/*.out | grep -c '^FAIL'); good=$(cat "$dir"/*.out | grep -c '^ok')
[ "$good" = "$n" ] && echo "local-time: PASS ($n zones)" || { echo "local-time: $bad failed of $n"; exit 1; }
