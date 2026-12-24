#!/bin/sh
# serial-char-threads.sh MODUS... -- each thread's characters are its own.
# The arguments are a command: "./modus", or "qemu-aarch64-static ./modus-aa64".
out=$("$@" --script "$(dirname "$0")/serial-char-threads.lisp")
a=$(printf %s "$out" | tr -cd a | wc -c)
b=$(printf %s "$out" | tr -cd b | wc -c)
if [ "$a" = 20000 ] && [ "$b" = 20000 ]; then echo "serial-char-threads: PASS"
else echo "serial-char-threads: FAIL ($a a, $b b)"; exit 1; fi
