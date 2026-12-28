#!/bin/sh
# cosym.sh DUMP > lean/Mvmproof/CoSymBody.lean   (DUMP: the path of an image dump without its .txt)
# What a FUNCALL calls when it is given no closure and no address: %NATIVE-SYM-RESOLVE for a symbol, with %AREF-SLOW and %AREF-SLOW-1 for the symbol's first word; %FUNCALL-GF-1 for a generic function and %FUNCALL-IC-1
# for a closure of the interpreter's, with the tests they make.
cd "$(dirname "$0")/.." || exit 1
python3 tools/fnlit.py "$1" @Mvmproof.Co.Symb '%NATIVE-SYM-RESOLVE=symRes' '%AREF-SLOW=arefSlow' '%AREF-SLOW-1=arefSlow1' '%FUNCALL-GF-1=gf1' '%GF-P=gfP' '%GF-NAME=gfName' '%FUNCALL-IC-1=ic1' '%INTERP-CLOSURE-P=icP'
