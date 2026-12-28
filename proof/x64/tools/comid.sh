#!/bin/sh
# comid.sh DUMP > lean/Mvmproof/CoMidBody.lean   (DUMP: the path of an image dump without its .txt)
# %CO-ENTRY's instructions 107 to 32120 that a coroutine runs, without the rows (corows.py), HANDLER-CASE's body and the way of an error: the first values and the shallow
# cells, the setjmp, the way out of the body, the multiple values put back, *CO-FNS*.
cd "$(dirname "$0")/.." || exit 1
python3 tools/fnlit.py "$1" @Mvmproof.Co.Entry.Mid '%CO-ENTRY=head:107-216,246-307,321-325,334-338,347-351,360-364,373-377,386-390,399-403,412-416,425-429,438-442,451-455,464-468,477-481,490-494,503-507,516-520,529-533,542-546,555-559,568-572,581-585,594-598,607-611,620-624,633-637,646-650,659-663,672-676,685-689,698-702,711-715,724-728,737-741,750-754,763-767,776-780,789-793,802-806,815-819,828-832,841-845,854-858,867-871,880-884,893-897,906-910,919-923,932-936,945-949,958-962,971-975,984-988,997-1001,1010-1014,1023-1027,1036-1040,1049-1053,1062-1066,1075-1079,1088-1092,1101-1105,1114-1118,1127-1131,1140-1144,1153-1157,1166-1170,1179-1181' '%CO-ENTRY=arm:4841-4844' '%CO-ENTRY=out:13882-13886' '%CO-ENTRY=mvs:22646-22649' '%CO-ENTRY=fns:32028-32040,32070-32098'
