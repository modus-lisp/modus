#!/bin/sh
# test/pea-net.sh IMAGE -- PEA-GET from a server on this machine: installed with files, then with
# none (as a bare board does).  IMAGE is a modus CLI (or "qemu-aarch64 ./cli").  Needs python3.
set -u
I=$1; HERE=$(cd "$(dirname "$0")" && pwd)
D=$(mktemp -d "${TMPDIR:-/tmp}/pea-net.XXXXXX"); S=; trap '[ -z "$S" ] || kill $S; rm -rf "$D"' EXIT
F="^  (ok|FAIL)|PASS|FAILED|rror"
unset MODUS_PEA_SERVER MODUS_PEA_SET
MODUS_PEA_DIR=$D/c0 $I --non-interactive --eval "(defvar *pea-mode* :write)" --eval "(defvar *pea-dir* \"$D/\")" \
   --load "$HERE/pea-net.lisp" 2>&1 | grep -E "$F" || exit 1
python3 -c '
import functools, http.server, sys
H = functools.partial(http.server.SimpleHTTPRequestHandler, directory=sys.argv[1])
s = http.server.ThreadingHTTPServer(("127.0.0.1", 0), H)
open(sys.argv[2], "w").write(str(s.server_port)); s.serve_forever()' "$D/www" "$D/port" 2> /dev/null & S=$!
n=0; while [ ! -s "$D/port" ] && [ $n -lt 50 ]; do sleep 0.1; n=$((n+1)); done
for mem in nil t; do
  MODUS_PEA_DIR=$D/c$mem $I --non-interactive --eval "(defvar *pea-mode* :read)" --eval "(defvar *pea-dir* \"$D/\")" \
     --eval "(defvar *mem* $mem)" --eval "(defvar *pea-url* \"http://127.0.0.1:$(cat "$D/port")\")" \
     --load "$HERE/pea-net.lisp" 2>&1 | grep -E "$F"
done
