#!/bin/sh
# release-verify.sh DIR NAME -- check a modus release's attestations.  DIR is the release as
# downloaded (the programs, and attest/); NAME is which release you mean, e.g. 20261223b.
#
#   git clone https://github.com/modus-lisp/modus; modus/scripts/release-verify.sh DIR 20261223b
#
# RUN IT FROM A MODUS CHECKOUT, NOT FROM THE RELEASE.  What is trusted -- the builder's launch
# MEASUREMENT, the release archive's hash H, the chip and the minimum TCB, and the measurements
# that are revoked -- comes from scripts/release-pins.txt beside this script.  Nothing in DIR is
# taken as an anchor: until 2026-12-24 this script read them from DIR, so a release altered to
# name a withdrawn builder (whose reports anyone with an SNP machine can make) passed.
#
# A release that has no line there yet: H=HEX MEASUREMENT=HEX release-verify.sh DIR - ; also
# CHIP_ID= and MIN_TCB=.  Take them from somewhere you trust (scripts/make-release-archive.py
# makes H from git, scripts/ddc-builder.sh the ROM), not from DIR.
#
# For every program: its hash is the one in its manifest; the manifest says `result ok', names its
# target and H; the report's REPORT_DATA is the manifest's SHA-512, its HOST_DATA is H, its
# MEASUREMENT the builder's, debug and migration are off, VMPL 0, chip_id and TCB as pinned; and it
# is signed by that chip's VCEK at that TCB, which chains to the root AMD serves today.  Needs
# sha256sum, sha512sum, curl, python3 with `cryptography'; with sev-snp-measure installed it also
# works the measurement out of stage0.rom.
usage() { echo "usage: release-verify.sh DIR NAME   (NAME a release in scripts/release-pins.txt)" >&2; exit 2; }
[ $# = 2 ] || usage
M=$(cd "$(dirname "$0")/.." && pwd) || exit 2
R=$(cd "$1" && pwd) || exit 2; NAME=$2; PINS=$M/scripts/release-pins.txt
[ -f "$PINS" ] && [ -f "$M/test/snp/verify-report.py" ] || { echo "run this from a modus checkout (scripts/release-verify.sh), not from a release"; exit 2; }
if [ "$NAME" != - ]; then
  set -- $(awk -v n="$NAME" '$1 == "release" && $2 == n { print $3, $4 }' "$PINS")
  [ $# = 2 ] || { echo "no release $NAME in $PINS (is the checkout current? was it withdrawn?)"; exit 1; }
  H=$1; MEASUREMENT=$2
fi
[ -n "${H:-}" ] && [ -n "${MEASUREMENT:-}" ] || { echo "with NAME -, set H and MEASUREMENT"; exit 2; }
CHIP_ID=${CHIP_ID:-$(awk '$1 == "chip" { print $2 }' "$PINS")}
MIN_TCB=${MIN_TCB:-$(awk '$1 == "min-tcb" { print $2 }' "$PINS")}
ARK=$(awk '$1 == "ark" { print $2 }' "$PINS"); TARGETS=$(awk '$1 == "targets" { $1 = ""; print }' "$PINS")
[ -n "$CHIP_ID" ] && [ -n "$MIN_TCB" ] && [ -n "$ARK" ] && [ -n "$TARGETS" ] || { echo "$PINS is incomplete"; exit 2; }
cd "$R/attest" || exit 2
T=$(mktemp -d) || exit 2; trap 'rm -rf "$T"' EXIT
curl -fsS --retry 5 -o "$T/amd.pem" https://kdsintf.amd.com/vcek/v1/Milan/cert_chain || { echo "cannot fetch AMD's certificates"; exit 2; }
fail=0; n=0
[ "$(sha256sum < release.tar | cut -c1-64)" = "$H" ] && echo "ok   release.tar is H $H" || { echo "FAIL release.tar is not H $H"; fail=1; }
if command -v sev-snp-measure > /dev/null; then
  [ "$(sev-snp-measure --mode snp --vcpus 1 --vcpu-type EPYC-Milan --ovmf stage0.rom)" = "$MEASUREMENT" ] \
    && echo "ok   stage0.rom measures to $MEASUREMENT" || { echo "FAIL stage0.rom does not measure to $MEASUREMENT"; fail=1; }
else echo "note: no sev-snp-measure here, so stage0.rom is not checked (the reports are)"; fi
# the programs: every file beside attest/ must be one an attested manifest names
: > "$T/seen"
for d in */manifest.txt; do
  t=$(dirname "$d"); n=$((n + 1)); ok=1; bad() { echo "  $t: $*"; ok=0; }
  f=$(sed -n 's/^output \/out\/\([^ /]*\) .*/\1/p' "$d"); want=$(sed -n 's/^output .* sha256:\([0-9a-f]*\)$/\1/p' "$d")
  echo "$f" >> "$T/seen"
  [ -n "$want" ] && [ "$(sha256sum < "../$f" | cut -c1-64)" = "$want" ] || bad "$f is not the file in the manifest"
  grep -qx 'result ok' "$d" || bad "the manifest does not say result ok"
  grep -qxF "target $t" "$d" || bad "the manifest names another target"
  grep -qxF "host-data $H" "$d" || bad "the manifest's host-data is not H"
  grep -qxF "inputs $(stat -c %s release.tar) sha256:$H" "$d" || bad "the manifest's inputs are not release.tar"
  python3 "$M/test/snp/verify-report.py" "$t/report.bin" --vcek vcek.pem --chain "$T/amd.pem" \
    --measurement "$MEASUREMENT" --host-data "$H" --min-tcb "$MIN_TCB" --ark-sha256 "$ARK" \
    --report-data "$(sha512sum < "$d" | cut -c1-128)" --chip-id "$CHIP_ID" \
    > "$T/out" 2>&1 && grep -q '^VERDICT PASS' "$T/out" || { bad "the report"; sed 's/^/    /' "$T/out"; }
  [ $ok = 1 ] && echo "ok   $f" || { echo "FAIL $f"; fail=1; }
done
for t in $TARGETS; do [ -f "$t/manifest.txt" ] || { echo "FAIL $t: missing from this release"; fail=1; }; done
for f in ../* ../.[!.]* ../..?*; do
  [ -e "$f" ] || [ -L "$f" ] || continue
  f=${f#../}; case $f in attest|RELEASE.md|SHA256SUMS) continue;; esac
  grep -qxF "$f" "$T/seen" || { echo "FAIL $f: no attested manifest names it"; fail=1; }
done
[ $n -gt 0 ] && [ $fail = 0 ] && echo "PASS: $n programs, release $NAME" || { echo FAIL; exit 1; }
