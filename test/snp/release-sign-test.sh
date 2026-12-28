#!/bin/bash
# release-sign-test.sh RELEASE-DIR NAME [BEACON-TREE] -- signing, checking and fetching a release, with a key
# made for the test (LISP_WORKSPACE has cl-nostr).  With BEACON-TREE (a beacon that has --blobs), also
# through a Blossom server on 127.0.0.1.  Nothing real is signed or sent.
set -u; R=$(cd "$1" && pwd); NAME=$2; BEACON=${3:-}; M=$(cd "$(dirname "$0")/../.." && pwd); fail=0
W=$(mktemp -d); BP=; trap '[ -n "$BP" ] && { pkill -P $BP; kill $BP; } 2>/dev/null; rm -rf "$W"' EXIT
yes() { local n=$1; shift; "$@" > $W/o 2>&1 && echo "ok   $n" || { echo "FAIL $n"; tail -5 $W/o; fail=1; }; }
no() { local n=$1 why=$2; shift 2; if "$@" > $W/o 2>&1; then echo "FAIL accepted: $n"; fail=1
  elif grep -q -- "$why" $W/o; then echo "ok   refused: $n"; else echo "FAIL $n: refused, but not for \`$why'"; tail -5 $W/o; fail=1; fi; }
# BIP340's own vectors
curl -fsS --retry 5 -o $W/v.csv https://raw.githubusercontent.com/bitcoin/bips/master/bip-0340/test-vectors.csv
yes "BIP340 test vectors" python3 - $M/scripts $W/v.csv <<'PY'
import sys,csv; sys.path.insert(0,sys.argv[1]); import nostr_sig as s
n=0
for r in csv.DictReader(open(sys.argv[2])):
    assert s.schnorr_ok(bytes.fromhex(r['public key']),bytes.fromhex(r['message']),bytes.fromhex(r['signature']))==(r['verification result']=='TRUE'),r['index']; n+=1
assert n>=15; assert s.npub('3bf0c63fcb93463407af97a5e5ee64fa883d107ef9e558472c4eb9aaaefa459d')=='npub180cvv07tjdrrgpa0j7j7tmnyl2yr6yr7l8j4s3evf6u64th6gkwsyjh6w6' and s.key(s.npub(s.SIGNER))==s.SIGNER
PY
# a copy of the scripts, so that the test's list and signature are its own
mkdir -p $W/m/scripts $W/m/test/snp; cp $M/scripts/{release-*,nostr_sig.py} $W/m/scripts/; cp $M/test/snp/verify-report.py $W/m/test/snp/
S=$W/m/scripts; umask 077; for k in a b; do head -c 32 /dev/urandom | od -An -tx1 | tr -d ' \n' > $W/$k.key; done
sign() { sbcl --script $S/release-nostr.lisp "$@"; }
sign pins --key-file $W/a.key > $W/s || { cat $W/s; exit 1; }; export SIGNER=$(awk '{print $NF}' $W/s)
cp -r $R $W/r; rm -f $W/r/release.sig $W/r/release.index
yes "sign a release" sign release $W/r $NAME --key-file $W/a.key
V="sh $S/release-verify.sh"
yes "the signed release" $V $W/r $NAME; grep -q 'files are the ones signed for' $W/o || { echo "FAIL not said"; fail=1; }
echo x >> $W/r/RELEASE.md; no "a changed RELEASE.md" "RELEASE.md is not the file signed for" $V $W/r $NAME; cp $R/RELEASE.md $W/r/
echo x > $W/r/attest/extra; no "a file nobody signed for" "not in the signed index" $V $W/r $NAME; rm $W/r/attest/extra
sed -i.bak 's/RELEASE.md/RELEASE.mx/' $W/r/release.index; no "a changed index" "not the one signed" $V $W/r $NAME; mv $W/r/release.index.bak $W/r/release.index
# caveats: said with the PASS, one about another builder not said, an empty one refused
cp $S/release-pins.txt $W/p; cp $S/release-pins.sig $W/ps; M=$(awk -v n=$NAME '$1 == "release" && $2 == n {print $4}' $W/p); Z=$(printf '0%.0s' $(seq 96))
{ grep -v '^caveat' $W/p; echo "caveat not against the owner"; echo "caveat $M this builder leaks"; echo "caveat $Z another builder"; } > $S/release-pins.txt; sign pins --key-file $W/a.key > /dev/null
yes "a list with caveats" $V $W/r $NAME; [ "$(grep '^CAVEAT' $W/o)" = "CAVEAT: not against the owner
CAVEAT: this builder leaks" ] && tail -1 $W/o | grep -q '^PASS.*caveats above' && echo "ok   the two that apply are said, with the PASS" || { echo "FAIL the caveats"; cat $W/o; fail=1; }
{ cat $W/p; echo "caveat $M"; } > $S/release-pins.txt; sign pins --key-file $W/a.key > /dev/null; no "a caveat that says nothing" "says nothing" $V $W/r $NAME
cp $W/p $S/release-pins.txt; cp $W/ps $S/release-pins.sig
cp $S/release-pins.txt $W/p; echo "# x" >> $S/release-pins.txt; no "a changed trusted list" "for another version of the list" $V $W/r $NAME; cp $W/p $S/release-pins.txt
no "another signer" "signed by another key" env -u SIGNER $V $W/r $NAME
cp $S/release-pins.sig $W/ps; python3 - $S/release-pins.sig <<'PY'
import sys,json; e=json.load(open(sys.argv[1])); s=e['sig']; e['sig']=s[:-1]+('0' if s[-1]!='0' else '1'); json.dump(e,open(sys.argv[1],'w'))
PY
no "a changed signature" "BAD SIGNATURE" $V $W/r $NAME; rm $S/release-pins.sig; no "no signature" "is not signed" $V $W/r $NAME; cp $W/ps $S/release-pins.sig
cp $W/r/release.sig $S/release-pins.sig; no "a release's signature on the list" "it is about" $V $W/r $NAME; cp $W/ps $S/release-pins.sig
chmod 644 $W/b.key; no "a key others can read" "can be read by others" sign pins --key-file $W/b.key
if [ -n "$BEACON" ]; then
  PORT=$(python3 -c "import socket;s=socket.socket();s.bind(('127.0.0.1',0));print(s.getsockname()[1])"); mkdir $W/blobs $W/relay
  CL_SOURCE_REGISTRY="(:source-registry (:exclude \".git\" \".claude\" \"worktrees\") (:tree \"$LISP_WORKSPACE/\") :inherit-configuration)" $BEACON/bin/beacon --host 127.0.0.1 --port $PORT --dir $W/relay/ --blobs $W/blobs/ --blob-max-mb 160 > $W/beacon.log 2>&1 & BP=$!
  for i in $(seq 90); do curl -s -o /dev/null -m 2 http://127.0.0.1:$PORT/ && break; sleep 1; done; U=http://127.0.0.1:$PORT
  yes "publish to a Blossom server and a relay" sign release $W/r $NAME --key-file $W/a.key --server $U --relay ws://127.0.0.1:$PORT --publish
  SIG=$(awk '$1 == "UP" && $3 == "release.sig" {print $2}' $W/o)
  yes "fetch it back" python3 $S/release-fetch.py $U $NAME $SIG $W/got
  yes "and verify what was fetched" $V $W/got $NAME; diff -r $W/r $W/got > /dev/null || { echo "FAIL what was fetched differs"; fail=1; }
  B=$(sha256sum < $W/r/RELEASE.md | cut -c1-64); F=$(ls $W/blobs/$B* 2>/dev/null | head -1); [ -n "$F" ] && { printf y | dd of=$F conv=notrunc bs=1 2>/dev/null; no "a server that changed a file" "gave something else" python3 $S/release-fetch.py $U $NAME $SIG $W/got2; } || { echo "FAIL no blob to change"; fail=1; }
fi
[ $fail = 0 ] && echo PASS || { echo FAIL; tail -5 $W/beacon.log 2>/dev/null; exit 1; }
