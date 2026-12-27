#!/bin/sh
# cocatch.sh DUMP > lean/Mvmproof/CoCatchBody.lean   (DUMP: the path of an image dump without its .txt)
# What %CO-RUN calls that is not in the other tables: the lookup of a special that is bound, the handler's frame, %CONTAINED.
cd "$(dirname "$0")/.." || exit 1
python3 tools/fnlit.py "$1" @Mvmproof.Co.Catch '%DYNB-LOOKUP=dynbLookup' '%DYNB-FIND=dynbFind' '%DYNB-FILTER-UNBOUND-P=unboundP' '%HC-FRAME-PUSH=framePush' '%HC-BARRIER-POP=barrierPop' '%FAULT-SELF-BASE=selfBase' '%PENDING-FAULT-CODE=faultCode' '%TAKE-PENDING-FAULT=takeFault' '%CONTAINED=contained'
