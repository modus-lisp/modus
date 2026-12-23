#!/bin/sh
# verify.sh MODUS -- check this release's attestations (scripts/release-verify.sh in modus; a release
# ships it as attest/verify.sh).  MODUS is a checkout of https://github.com/modus-lisp/modus (for
# test/snp/verify-report.py).  Run it from anywhere.  Needs sha256sum, sha512sum, curl, python3 with
# `cryptography'; with sev-snp-measure installed it also works the launch measurement out of
# stage0.rom.
#
# One builder serves every release: stage0.rom, builder.blob and the measurement are the same for
# all of them.  The release is release.tar, and H = its SHA-256 is what the reports' HOST_DATA must
# be.  For every artifact: its hash is the one in its manifest; the manifest says `result ok', names
# this directory's target and H; the report's REPORT_DATA is the manifest's SHA-512, its HOST_DATA
# is H, its MEASUREMENT the builder's, debug is off, VMPL 0, chip_id CHIP_ID, TCB >= MIN_TCB, and it
# is signed by a key that chains to the root AMD serves today.
M=${1:?usage: verify.sh MODUS}; M=$(cd "$M" && pwd) || exit 2
cd "$(dirname "$0")" || exit 2
T=$(mktemp -d) || exit 2; trap 'rm -rf "$T"' EXIT
curl -fsS --retry 5 -o "$T/amd.pem" https://kdsintf.amd.com/vcek/v1/Milan/cert_chain || { echo "cannot fetch AMD's certificates"; exit 2; }
fail=0; n=0
H=$(cat release-sha256.txt); MEAS=$(cat expected-measurement.hex); MIN_TCB=$(cat MIN_TCB)
[ "$(sha256sum < release.tar | cut -c1-64)" = "$H" ] && echo "ok   release.tar is H $H" || { echo "FAIL release.tar is not H"; fail=1; }
[ "$(tar -xOf release.tar build/recipe.sexp | sha256sum)" = "$(sha256sum < recipe.sexp)" ] || { echo "FAIL recipe.sexp is not release.tar's"; fail=1; }
if command -v sev-snp-measure > /dev/null; then
  [ "$(sev-snp-measure --mode snp --vcpus 1 --vcpu-type EPYC-Milan --ovmf stage0.rom)" = "$MEAS" ] \
    && echo "ok   stage0.rom measures to $MEAS" || { echo "FAIL stage0.rom does not measure to expected-measurement.hex"; fail=1; }
else echo "note: no sev-snp-measure here; trusting expected-measurement.hex"; fi
for d in */manifest.txt; do
  t=$(dirname "$d"); n=$((n + 1)); ok=1; bad() { echo "  $t: $*"; ok=0; }
  f=$(sed -n 's/^output \/out\/\([^ ]*\) .*/\1/p' "$d"); want=$(sed -n 's/^output .* sha256:\([0-9a-f]*\)$/\1/p' "$d")
  [ -n "$want" ] && [ "$(sha256sum < "../$f" | cut -c1-64)" = "$want" ] || bad "$f is not the file in the manifest"
  grep -qx 'result ok' "$d" || bad "the manifest does not say result ok"
  grep -qx "target $t" "$d" || bad "the manifest names another target"
  grep -qx "host-data $H" "$d" || bad "the manifest's host-data is not H"
  grep -qx "inputs $(stat -c %s release.tar) sha256:$H" "$d" || bad "the manifest's inputs are not release.tar"
  python3 "$M/test/snp/verify-report.py" "$t/report.bin" --vcek vcek.pem --chain "$T/amd.pem" \
    --measurement "$MEAS" --host-data "$H" --min-tcb "$MIN_TCB" \
    --report-data "$(sha512sum < "$d" | cut -c1-128)" --chip-id "$(cat CHIP_ID)" \
    > "$T/out" 2>&1 && grep -q '^VERDICT PASS' "$T/out" || { bad "the report"; sed 's/^/    /' "$T/out"; }
  [ $ok = 1 ] && echo "ok   $f" || { echo "FAIL $f"; fail=1; }
done
[ $n -gt 0 ] && [ $fail = 0 ] && echo "PASS: $n artifacts" || { echo FAIL; exit 1; }
