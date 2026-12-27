#!/bin/sh
# coprogv.sh DUMP > lean/Mvmproof/CoProgvBody.lean   (DUMP: the path of an image dump without its .txt)
# %CO-ENTRY's PROGV of *PER-COMPUTATION-SPECIALS* around the call of %CO-RUN (instructions 16454 to 17206, without its way of an error, 16579 to 17206), and what it calls.
cd "$(dirname "$0")/.." || exit 1
python3 tools/fnlit.py "$1" @Mvmproof.Co.Progv 'LENGTH=len' 'MAKE-LIST=makeList' '%PROGV-SAVE=progvSave' '%PROGV-SET=progvSet' '%PROGV-RESTORE=progvRestore' 'NREVERSE=nrev' 'REVERSE=rev' '%CO-RUN=coRun' '%CO-ENTRY=pre:16454-16465,16495-16511,16541-16569' '%CO-ENTRY=post:16570-16579'
