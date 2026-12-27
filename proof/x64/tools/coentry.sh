#!/bin/sh
# coentry.sh DUMP > lean/Mvmproof/CoEntryBody.lean   (DUMP: the path of an image dump without its .txt)
# %CO-ENTRY's instructions 107 to 29931 are left out: the bindings of %WITH-COMPUTATION-STATE, HANDLER-CASE, and the call of the user's function.
cd "$(dirname "$0")/.." || exit 1
python3 tools/fnlit.py "$1" @Mvmproof.Co.Entry '%CO-SET-STATE=coSetState' '%CO-ENTRY=coEntry:0-107,29932-30030'
