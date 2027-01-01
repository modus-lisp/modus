#!/bin/sh
# comid.sh DUMP > lean/Mvmproof/CoMidBody.lean   (DUMP: the path of an image dump without its .txt)
# %CO-ENTRY's instructions 107 to 32572 that a coroutine runs, without the rows (corows.py), HANDLER-CASE's body and the way of an error: the first values and the shallow
# cells, the setjmp, the way out of the body, the multiple values put back, *CO-FNS*.
cd "$(dirname "$0")/.." || exit 1
python3 tools/fnlit.py "$1" @Mvmproof.Co.Entry.Mid '%CO-ENTRY=head:107-216,246-309,323-327,336-340,349-353,362-366,375-379,388-392,401-405,414-418,427-431,440-444,453-457,466-470,479-483,492-496,505-509,518-522,531-535,544-548,557-561,570-574,583-587,596-600,609-613,622-626,635-639,648-652,661-665,674-678,687-691,700-704,713-717,726-730,739-743,752-756,765-769,778-782,791-795,804-808,817-821,830-834,843-847,856-860,869-873,882-886,895-899,908-912,921-925,934-938,947-951,960-964,973-977,986-990,999-1003,1012-1016,1025-1029,1038-1042,1051-1055,1064-1068,1077-1081,1090-1094,1103-1107,1116-1120,1129-1133,1142-1146,1155-1159,1168-1172,1181-1185,1194-1196' '%CO-ENTRY=arm:4910-4913' '%CO-ENTRY=out:14074-14078' '%CO-ENTRY=mvs:22968-22971' '%CO-ENTRY=fns:32480-32492,32522-32550'
