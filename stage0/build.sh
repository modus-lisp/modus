#!/bin/sh
# build.sh BLOB OUT.rom -- stage 0 (rom.lisp) for BLOB: the 64 KB SEV-SNP firmware that runs exactly that file.
# HOST=sbcl (the default), ccl, abcl or modus: the Common Lisp that makes it; the bytes are the same (ddc.sh).
# CCL=... ABCL_JAR=... MODUS=... say where those are.  Nothing else is used: no assembler, no other part of this tree.
set -e
here=$(cd "$(dirname "$0")" && pwd)
blob=${1:?usage: build.sh BLOB OUT.rom}; out=${2:?usage: build.sh BLOB OUT.rom}
hash=$(sha256sum < "$blob" | cut -c1-64)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
echo "(load \"$here/rom.lisp\") (stage0-rom:write-rom \"$tmp/rom\" \"$hash\")" > "$tmp/build.lisp"
case ${HOST:-sbcl} in
  sbcl) sbcl --script "$tmp/build.lisp" ;;
  ccl)  CCL=${CCL:-$HOME/ccl/lx86cl64}; CCL_DEFAULT_DIRECTORY=$(dirname "$CCL") "$CCL" --no-init --batch --load "$tmp/build.lisp" --eval '(ccl:quit 0)' ;;
  abcl) java -Dfile.encoding=UTF-8 -jar "${ABCL_JAR:-$HOME/abcl-bin-1.9.2/abcl.jar}" --noinit --batch --load "$tmp/build.lisp" ;;
  modus) MODUS_FASL=0 "${MODUS:?where is modus?}" --script "$tmp/build.lisp" ;;
  *) echo "build.sh: HOST=$HOST?"; exit 2 ;;
esac > "$tmp/log" 2>&1 < /dev/null || { cat "$tmp/log"; exit 1; }
[ "$(stat -c %s "$tmp/rom" 2>/dev/null)" = 65536 ] || { cat "$tmp/log"; exit 1; }
cp "$tmp/rom" "$out"
echo "$out: sha256 $(sha256sum < "$out" | cut -c1-64), for the blob $hash (${HOST:-sbcl})"
