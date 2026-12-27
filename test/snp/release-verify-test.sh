#!/bin/bash
# release-verify-test.sh RELEASE-DIR NAME [WITHDRAWN-ATTEST-DIR] -- scripts/release-verify.sh and
# test/snp/verify-report.py accept a real release and refuse altered ones, each for its own reason.
# WITHDRAWN-ATTEST-DIR: the attest/ of a release with a revoked builder (dist bin/20261222/attest).
set -u; R=$(cd "$1" && pwd); NAME=$2; OLD=${3:+$(cd "$3" && pwd)}; M=$(cd "$(dirname "$0")/../.." && pwd)
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT; fail=0
V=$M/scripts/release-verify.sh; P="python3 $M/test/snp/verify-report.py"
yes() { local n=$1; shift; "$@" > $W/o 2>&1 && echo "ok   $n" || { echo "FAIL $n"; cat $W/o; fail=1; }; }
no() { local n=$1 why=$2; shift 2; if "$@" > $W/o 2>&1; then echo "FAIL accepted: $n"; fail=1
  elif grep -q -- "$why" $W/o; then echo "ok   refused: $n"; else echo "FAIL $n: refused, but not for \`$why'"; cat $W/o; fail=1; fi; }
N=$(ls $R | grep -c '^modus')            # its programs, the zip with them
copy() { rm -rf $W/r; cp -r $R $W/r; }
yes "the release" sh $V $R $NAME
no "an unknown name" "no release" sh $V $R 19990101
copy; f=$(ls $W/r | grep linux-x64 | head -1); printf x >> $W/r/$f
no "a changed program" "is not the file in the manifest" sh $V $W/r $NAME
copy; echo hi > $W/r/extra-program
no "a program no manifest names" "no attested manifest names it" sh $V $W/r $NAME
copy; echo hi > $W/r/.hidden
no "a hidden file" "no attested manifest names it" sh $V $W/r $NAME
copy; rm -rf $W/r/attest/web $W/r/modus.mvmw
no "a release with a target missing" "web: attest/web/manifest.txt: No such file" sh $V $W/r $NAME
if [ -d $R/attest/zip ]; then
  Z=$(cd $R && ls modus-*.zip); no "the zip checked without its target in the pins" "a target the pins do not name\|no attested manifest names it" env \
    H=$(cat $R/attest/release-sha256.txt) MEASUREMENT=$(cat $R/attest/expected-measurement.hex) sh $V $R -
  copy; rm -rf $W/r/attest/zip $W/r/$Z; no "a release with the zip taken out" "zip: attest/zip/manifest.txt: No such file" sh $V $W/r $NAME
  copy; printf x >> $W/r/$Z; no "a changed zip" "is not the file in the manifest" sh $V $W/r $NAME
  yes "the zip's programs are the ones beside it" python3 $M/scripts/release-verify.py --zip $R/$Z $R
  copy; printf x >> $W/r/modus-linux-x64; no "a zip with another program than the one beside it" "is not the one beside it" python3 $M/scripts/release-verify.py --zip $R/$Z $W/r
fi
copy; printf x >> $W/r/attest/release.tar
no "a changed archive" "release.tar is not H" sh $V $W/r $NAME
grep -q '^ok   modus' $W/o && { echo "FAIL a changed archive did not stop the check"; fail=1; }
# names in a release never reach another program, nor the terminal raw
copy; for n in --help -s "a b;c" $'e\033[31mred' '$(x)'; do mkdir -p -- "$W/r/attest/$n"; cp $W/r/attest/web/manifest.txt "$W/r/attest/$n/"; done
no "directories with hostile names" "a target the pins do not name" sh $V $W/r $NAME
grep -q $'\033\|unrecognized\|invalid option' $W/o && { echo "FAIL a hostile name got through"; cat $W/o; fail=1; }
[ $(grep -c '^ok   modus' $W/o) = $N ] || { echo "FAIL hostile names stopped the real checks"; fail=1; }
copy; f=$(ls $W/r | grep linux-x64 | head -1); mv $W/r/$f $W/moved; ln -s $W/moved $W/r/$f
no "a program that is a symlink" "$f" sh $V $W/r $NAME
copy; mv $W/r/attest/web $W/web; ln -s $W/web $W/r/attest/web
no "a target directory that is a symlink" "web" sh $V $W/r $NAME
copy; rm $W/r/attest/web/report.bin; mkfifo $W/r/attest/web/report.bin
no "a pipe where a file should be" "not a regular file" timeout 60 sh $V $W/r $NAME
copy; sed -i 's/^result ok/result ok\nresult ok/' $W/r/attest/web/manifest.txt
no "a manifest not in the builder's format" "not a successful build in the expected format" sh $V $W/r $NAME
# the anchors a release carries are not believed: change them, and nothing changes
# (of a signed release these are signed files too: here the signature is taken away first)
copy; rm -f $W/r/release.sig $W/r/release.index; echo 00 > $W/r/attest/expected-measurement.hex; echo 00 > $W/r/attest/CHIP_ID; echo 00 > $W/r/attest/MIN_TCB; echo 00 > $W/r/attest/release-sha256.txt
yes "the release with its own anchor files overwritten (they are not read)" sh $V $W/r $NAME
if [ -n "$OLD" ]; then
  MEAS=$(cat $OLD/linux-x64/expected-measurement.hex)
  copy; cp $OLD/linux-x64/report.bin $W/r/attest/linux-x64/; cp $OLD/linux-x64/stage0.rom $W/r/attest/; cp $OLD/linux-x64/expected-measurement.hex $W/r/attest/
  no "a release altered to name a withdrawn builder" "does not measure to\|measurement matches: False" sh $V $W/r $NAME
  no "a withdrawn builder's report, its measurement asked for" "measurement not revoked: False" $P $OLD/linux-x64/report.bin --measurement $MEAS
fi
# a key of our own as the VCEK, with extensions we choose
python3 - $R/attest/linux-x64/report.bin $W <<'PY'
import sys,struct,datetime
from cryptography import x509
from cryptography.x509.oid import NameOID
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.asymmetric.utils import decode_dss_signature
rep=bytearray(open(sys.argv[1],'rb').read()); W=sys.argv[2]; O='1.3.6.1.4.1.3704.1.'
k=ec.generate_private_key(ec.SECP384R1()); nm=x509.Name([x509.NameAttribute(NameOID.COMMON_NAME,'test')])
from cryptography.hazmat.primitives.asymmetric import rsa, padding
rk=[rsa.generate_private_key(65537,2048) for _ in range(2)]; rn=[x509.Name([x509.NameAttribute(NameOID.COMMON_NAME,n)]) for n in ('ark','ask')]
pss=padding.PSS(mgf=padding.MGF1(hashes.SHA384()),salt_length=48)
def ca(sub,iss):
    t=datetime.datetime(2026,1,1); return x509.CertificateBuilder().subject_name(rn[sub]).issuer_name(rn[iss]).public_key(rk[sub].public_key()).serial_number(1).not_valid_before(t).not_valid_after(t+datetime.timedelta(3650)).sign(rk[iss],hashes.SHA384(),rsa_padding=pss)
open(f'{W}/ours-chain.pem','wb').write(b''.join(c.public_bytes(serialization.Encoding.PEM) for c in (ca(1,0),ca(0,0))))
t=datetime.datetime.now(datetime.timezone.utc); d=datetime.timedelta(1)
crl=x509.CertificateRevocationListBuilder().issuer_name(rn[0]).last_update(t-d).next_update(t+d).add_revoked_certificate(x509.RevokedCertificateBuilder().serial_number(7).revocation_date(t-d).build())
open(f'{W}/ours.crl','wb').write(crl.sign(rk[0],hashes.SHA384(),rsa_padding=pss).public_bytes(serialization.Encoding.DER))
def der(v): b=v.to_bytes(v.bit_length()//8+1,'big'); return bytes([2,len(b)])+b
def cert(name,chip,tcb):
    t=datetime.datetime(2026,1,1); b=x509.CertificateBuilder().subject_name(nm).issuer_name(rn[1]).public_key(k.public_key()).serial_number(7).not_valid_before(t).not_valid_after(t+datetime.timedelta(3650))
    if chip:
        for o,v in ((O+'4',chip),(O+'3.1',der(tcb[0])),(O+'3.2',der(tcb[1])),(O+'3.3',der(tcb[6])),(O+'3.8',der(tcb[7]))):
            b=b.add_extension(x509.UnrecognizedExtension(x509.ObjectIdentifier(o),v),False)
    open(f'{W}/{name}.pem','wb').write(b.sign(rk[1],hashes.SHA384(),rsa_padding=pss).public_bytes(serialization.Encoding.PEM))
def report(name,r):
    a,b=decode_dss_signature(k.sign(bytes(r[:0x2A0]),ec.ECDSA(hashes.SHA384())))
    r=bytearray(r); r[0x2A0:0x2E8]=a.to_bytes(72,'little'); r[0x2E8:0x330]=b.to_bytes(72,'little'); open(f'{W}/{name}.bin','wb').write(r)
chip=bytes(rep[0x1A0:0x1E0]); tcb=bytes(rep[0x180:0x188])
cert('ours',chip,tcb); cert('otherchip',bytes([chip[0]^1])+chip[1:],tcb); cert('oldtcb',chip,tcb[:7]+bytes([tcb[7]-1])); cert('plain',None,None)
report('good',rep)
r=bytearray(rep); r[10]|=4; report('migrate',r)
r=bytearray(rep); r[0x160]=0; report('ma',r)
r=bytearray(rep); r[10]|=8; report('debug',r)
r=bytearray(rep); r[0x1F6]=1; report('oldlaunch',r)
PY
# these signers are our own, under a root of our own (allowed only because no root is pinned here)
K="--chain $W/ours-chain.pem --vcek"
yes "a VCEK bound to the report's chip and TCB" $P $W/good.bin $K $W/ours.pem
no "another chip's VCEK" "at this TCB: False the certificate is chip" $P $W/good.bin $K $W/otherchip.pem
no "this chip's VCEK at another TCB" "microcode SPL" $P $W/good.bin $K $W/oldtcb.pem
no "a VCEK with no extensions" "no hwID extension" $P $W/good.bin $K $W/plain.pem
no "a policy that allows migration" "no migration agent: False" $P $W/migrate.bin $K $W/ours.pem
no "a report naming a migration agent" "no migration agent: False" $P $W/ma.bin $K $W/ours.pem
no "a debug guest" "policy debug off: False" $P $W/debug.bin $K $W/ours.pem
cp $R/attest/linux-x64/report.bin $W/real.bin; C="--vcek $R/attest/vcek.pem --chain $R/attest/chain.pem"
ARK=$(awk '$1 == "ark" { print $2 }' $M/scripts/release-pins.txt)
yes "a real report, AMD's root pinned" $P $W/real.bin $C --ark-sha256 $ARK
no "our own signer with no chain" "chain to AMD's root: not checked" $P $W/good.bin --vcek $W/ours.pem
no "our own root where AMD's is pinned" "the pinned ARK: False" $P $W/good.bin $K $W/ours.pem --ark-sha256 $ARK
no "a pinned root and no chain" "chain to AMD's root: not checked" $P $W/real.bin --vcek $R/attest/vcek.pem --ark-sha256 $ARK
no "another root" "the pinned ARK: False" $P $W/real.bin $C --ark-sha256 $(printf '00%.0s' $(seq 32))
no "no signature check asked for" "not checked" $P $W/real.bin
no "another policy" "policy is 0x20000: False" $P $W/real.bin $C --policy 0x20000
no "a platform bit missing" "has bits 0x2: False" $P $W/real.bin $C --platform-bits 2
curl -fsS --retry 5 -o $W/crl https://kdsintf.amd.com/vcek/v1/Milan/crl
yes "AMD's revocation list" $P $W/real.bin $C --crl $W/crl
no "a list our own root signed for" "revocation list: BAD" $P $W/good.bin $K $W/ours.pem --crl $W/crl
no "a revoked VCEK" "not on AMD's revocation list: False" $P $W/good.bin $K $W/ours.pem --crl $W/ours.crl
no "a misspelled option" "bad, repeated or valueless" $P $W/real.bin $C --measurment 00
no "launch firmware below the minimum" "launch_tcb >= min_tcb: False" $P $W/oldlaunch.bin $K $W/ours.pem --min-tcb d517000000000004
[ $fail = 0 ] && echo PASS || { echo FAIL; exit 1; }
