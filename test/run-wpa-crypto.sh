#!/bin/bash
# run-wpa-crypto.sh -- the WPA2-PSK crypto primitives (crypto/sha1.lisp, aes-keywrap.lisp,
# ccm.lisp, wpa.lisp) against test/crypto-wpa-vectors.lisp on the HOST (SBCL) and
# IN-IMAGE (a modus CLI).   usage: test/run-wpa-crypto.sh [modus-cli]
set -uo pipefail; cd "$(dirname "$0")/.."
CLI=${1:-./modus}; fail=0
LOADS="--load crypto/aes.lisp --load crypto/sha1.lisp --load crypto/aes-keywrap.lisp --load crypto/ccm.lisp --load crypto/wpa.lisp --load test/crypto-wpa-vectors.lisp"
run_side() { # name cmd...
  local name=$1; shift; local out
  out=$("$@" --eval '(wpa-crypto-vectors-run)' 2>&1)
  echo "$out" | grep -a '^FAIL\|^TIME\|^wpa crypto vectors' | sed "s/^/[$name] /"
  echo "$out" | grep -aq "vectors: [0-9]* passed, 0 failed" || { echo "FAIL[$name]"; echo "$out" | tail -5; fail=1; }
}
run_side host sbcl --noinform --non-interactive $LOADS
if [ -x "$CLI" ]; then run_side image timeout 1200 "$CLI" $LOADS --quit; else echo "skip[image]: no CLI at $CLI"; fi
[ $fail = 0 ] && echo "PASS" || echo "FAIL"; exit $fail
