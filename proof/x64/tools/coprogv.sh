#!/bin/sh
# coprogv.sh DUMP > lean/Mvmproof/CoProgvBody.lean   (DUMP: the path of an image dump without its .txt)
# %CO-ENTRY's PROGV of *PER-COMPUTATION-SPECIALS* around the call of %CO-RUN (instructions 13770 to 14551, without its way of an error, 13924 to 14551), and what it calls.
cd "$(dirname "$0")/.." || exit 1
python3 tools/fnlit.py "$1" @Mvmproof.Co.Progv 'LENGTH=len' 'MAKE-LIST=makeList' '%PROGV-SAVE=progvSave' '%PROGV-SET=progvSet' '%PROGV-RESTORE=progvRestore' 'NREVERSE=nrev' 'REVERSE=rev' '%CO-RUN=coRun' '%CO-ENTRY=pre:13770-13781,13811-13827,13857-13885' '%CO-ENTRY=post:13886-13924'
