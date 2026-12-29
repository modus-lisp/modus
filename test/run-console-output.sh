#!/bin/bash
# run-console-output.sh COMMAND... -- COMMAND --load test/console-output.lisp prints SBCL's bytes, to a file, down a pipe and to a slow reader.
cd "$(dirname "$0")/.." || exit 1; D=$(mktemp -d) || exit 1; trap 'rm -rf "${D:?}"' EXIT
LC_ALL=C.UTF-8 sbcl --noinform --non-interactive --no-userinit --load test/console-output.lisp </dev/null > $D/want 2>/dev/null
[ -s $D/want ] || { echo "console-output: no SBCL to compare with"; exit 1; }
export HOME=$D XDG_CACHE_HOME=$D
"$@" --non-interactive --load test/console-output.lisp </dev/null > $D/file 2>/dev/null
"$@" --non-interactive --load test/console-output.lisp </dev/null 2>/dev/null | cat > $D/pipe
"$@" --non-interactive --load test/console-output.lisp </dev/null 2>/dev/null | (sleep 1; cat) > $D/slow
bad=0; for x in file pipe slow; do cmp $D/want $D/$x || bad=1; done
[ $bad = 0 ] && echo "console-output: PASS ($(wc -c < $D/want) bytes, 3 ways)" || { echo "console-output: FAIL"; diff <(cut -c1-80 $D/want) <(cut -c1-80 $D/file) | head -10; exit 1; }
