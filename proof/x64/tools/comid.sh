#!/bin/sh
# comid.sh DUMP > lean/Mvmproof/CoMidBody.lean   (DUMP: the path of an image dump without its .txt)
# %CO-ENTRY's instructions 107 to 30234 that a coroutine runs, without the rows (corows.py), HANDLER-CASE's body and the way of an error: the first values and the shallow
# cells, the setjmp, the way out of the body, the multiple values put back, *CO-FNS*.
cd "$(dirname "$0")/.." || exit 1
python3 tools/fnlit.py "$1" @Mvmproof.Co.Entry.Mid '%CO-ENTRY=head:107-212,242-285,299-303,312-316,325-329,338-342,351-355,364-368,377-381,390-394,403-407,416-420,429-433,442-446,455-459,468-472,481-485,494-498,507-511,520-524,533-537,546-550,559-563,572-576,585-589,598-602,611-615,624-628,637-641,650-654,663-667,676-680,689-693,702-706,715-719,728-732,741-745,754-758,767-771,780-784,793-797,806-810,819-823,832-836,845-849,858-862,871-875,884-888,897-901,910-914,923-927,936-940,949-953,962-966,975-979,988-992,1001-1005,1019-1021' '%CO-ENTRY=arm:6846-6849' '%CO-ENTRY=out:14855-14874' '%CO-ENTRY=mvs:22187-22204' '%CO-ENTRY=fns:30142-30154,30184-30212'
