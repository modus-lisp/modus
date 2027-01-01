#!/bin/sh
# cobind.sh DUMP > lean/Mvmproof/CoBindBody.lean   (DUMP: the path of an image dump without its .txt)
# What a dynamic binding on a coroutine calls.
cd "$(dirname "$0")/.." || exit 1
python3 tools/fnlit.py "$1" @Mvmproof.Co.Bind '%DYNBIND-C=dynbindC' '%DYNBIND=dynbind' '%DYNUNBIND-C=dynunbindC' '%DYNUNBIND=dynunbind' '%GV-SAVE-FILL=gvSaveFill' '%GV-SAVE=gvSave' '%DYNB-BBLK=bblk' '%DYNB-BLOCK=block' '%DYNB-DEPTH=depth' '%DYNB-NEXT=next' '%DYNB-CAPACITY=capacity' '%DYNB-EXT-CAP=extCap' '%DYNB-SET-TOP=setTop' '%DYNB-FILTER=filter' '%DYNB-FILTER-WIDE-P=wideP' '%DYNB-FILTER-COUNT=filterCount' '%DYNB-FILTER-DROP=filterDrop' '%DYNB-CACHE-SLOT=cacheSlot' '%DYNB-UNWIND=unwind' '%DYNB-BASE=base'
