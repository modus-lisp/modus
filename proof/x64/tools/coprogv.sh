#!/bin/sh
# coprogv.sh DUMP > lean/Mvmproof/CoProgvBody.lean   (DUMP: the path of an image dump without its .txt)
# %CO-ENTRY's PROGV of *PER-COMPUTATION-SPECIALS* around the call of %CO-RUN (instructions 13321 to 14073, without its way of an error, 13446 to 14073), and what it calls.
cd "$(dirname "$0")/.." || exit 1
python3 tools/fnlit.py "$1" @Mvmproof.Co.Progv 'LENGTH=len' 'MAKE-LIST=makeList' '%PROGV-SAVE=progvSave' '%PROGV-SET=progvSet' '%PROGV-RESTORE=progvRestore' 'NREVERSE=nrev' 'REVERSE=rev' '%CO-RUN=coRun' '%CO-ENTRY=pre:13321-13332,13362-13378,13408-13436' '%CO-ENTRY=post:13437-13446'
