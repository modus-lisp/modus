#!/bin/sh
# test/compiler-module.sh WRITER IMAGE MODULE -- an image whose compiler is a module (MODUS_COMPILER=module,
# mvm/build-compiler-module.lisp).  IMAGE is that image, MODULE the source its build wrote to
# MODUS_COMPILER_MODULE_OUT, WRITER a whole image of the same tree, which makes peas of MODULE, of a
# small library and of modus's surfaces (ASDF's among them: installing a library asks for it).  IMAGE then installs the library and runs it, and runs definitions that are source,
# all without a compiler; loads the compiler at the first need of it; and compiles.
set -u
W=$1; I=$2; M=$3; HERE=$(cd "$(dirname "$0")" && pwd)
D=$(mktemp -d "${TMPDIR:-/tmp}/cmod.XXXXXX"); trap 'rm -rf "$D"' EXIT
export MODUS_FASL_DIR="$D/fasl/"
mkdir "$D/module" "$D/lib"
cp "$M" "$D/module/compiler-module.lisp"
echo '(asdf:defsystem "modus-compiler" :components ((:file "compiler-module")))' > "$D/module/modus-compiler.asd"
echo '(asdf:defsystem "cmlib" :components ((:file "cmlib")))' > "$D/lib/cmlib.asd"
cp "$HERE/compiler-module-lib.lisp" "$D/lib/cmlib.lisp"
pea() { # directory system file
  $W --non-interactive --load "$HERE/../lib/pea.lisp" --eval '(require "asdf")' --eval '(setq *pea-trust* :any)' \
     --eval "(pea-pack \"$D/$2.pea\" \"$D/$1/\" :systems '(\"$2\") :include '(\"$3\") :layers (list (pea-mvm-layer \"$D/$1/\" '(\"$2\"))))" \
     > "$D/$2.log" 2>&1 < /dev/null
}
pea module modus-compiler compiler-module.lisp & pea lib cmlib cmlib.lisp &
echo "(load \"$HERE/../lib/pea.lisp\") (pea-surfaces-pack \"$D/surfaces.pea\")" > "$D/surfaces.lisp"
MODUS_FASL_DIR="$D/fasl-surfaces/" $W --script "$D/surfaces.lisp" > "$D/surfaces.log" 2>&1 < /dev/null & wait
[ -s "$D/surfaces.pea" ] && [ -s "$D/modus-compiler.pea" ] && [ -s "$D/cmlib.pea" ] ||
  { for l in "$D"/*.log; do tail -n 5 "$l"; done | tr -d '\0' | cut -c1-300; echo "FAILED compiler-module: no peas"; exit 1; }
run() { # directory-of-the-module file
  { echo "(defvar cl-user::*d* \"$D/\")"
    echo "(set 'modus-int::*pea-trust* :any)"
    echo "(set 'modus-int::*compiler-loader* (list 'modus-int::pea-install-in-memory (modus-int::pea-read \"$1/modus-compiler.pea\") :quiet t))"
    echo "(modus-int::pea-preload (modus-int::pea-read \"$D/surfaces.pea\"))"
    # (a file that spells the last one out has the surfaces installed before it is loaded)
    echo "(find-package \"SCL\") (find-package \"SB-THREAD\") (find-package \"ASDF\")"
    echo "(funcall (intern (concatenate 'string \"%ENSURE-GRAY\" \"-STREAMS\") \"COMMON-LISP-USER\")) (modus-int::pea-preload-clear)"
    echo "(modus-int::pea-install-in-memory (modus-int::pea-read \"$D/cmlib.pea\") :quiet t)"
    cat "$HERE/$2.lisp"; } > "$D/$2-run.lisp"
  MODUS_FASL_DIR="$D/fasl-$2/" timeout 120 $I --script "$D/$2-run.lisp" 2>&1 < /dev/null | tr -d '\0' | grep -aE "^ +(ok|FAIL)|!!|rror|DONE" | cut -c1-300
}
run "$D" compiler-module > "$D/out" & run "$D" compiler-module-threads > "$D/out2" & wait
cat "$D/out" "$D/out2"
if [ "$(grep -c DONE "$D/out")$(grep -c DONE "$D/out2")" = 11 ] && ! grep -qE "FAIL|!!|rror" "$D/out" "$D/out2"; then
  echo "PASS compiler-module ($(grep -c '^  ok' "$D/out") and $(grep -c '^  ok' "$D/out2") checks)"
else echo "FAILED compiler-module"; exit 1; fi
