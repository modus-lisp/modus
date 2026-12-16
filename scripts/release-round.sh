#!/bin/bash
# release-round.sh WORKSPACE OUTDIR [TARGET ...] -- one attested release round: every core
# release artifact built at ONE modus commit by ONE attested builder image, each as its own
# SEV-SNP guest under stage 0 on this host (scripts/stage0-attested-build.sh), each output
# compared byte for byte with SBCL's build of the same tree, each with an AMD-signed report.
#
# WORKSPACE holds the checkouts a round reads, side by side (the layout every build script
# assumes: vessel, kiln and natrium beside modus):
#   modus/         the release commit (MODUS_COMMIT, default: modus/'s HEAD)
#   vessel/        the commit modus/vessel.pin names (build-macos-cli's Mach-O wrapper)
#   kiln/          KILN_COMMIT (kiln's boot/bundle.lisp and the files it bundles)
#   cairn/ seal/ conch/ cram/ natrium/ cl-transport/
#                  the commits kiln's repos.lock names (bundle.lisp's *CLOSURE*; natrium is
#                  also build-macos-cli's SHA-256 for the code signature)
# A missing checkout is cloned from github.com/modus-lisp; every one is checked out at its
# commit and must be clean.  The stage-0 round runs from WORKSPACE/modus, so the inputs archive
# is exactly that commit's tree (plus the --repo checkouts a target names).
#
# OUTDIR gets work/ (the builder, SBCL's references, one stage-0 work directory per target),
# one directory per target with what a verifier needs, SHA256SUMS and README.
#
#   BUILDER=path.efi   reuse a builder image (with path.efi.layout); else built once into
#                      OUTDIR/work/builder/ and shared by every target
#   REF_JOBS=8         SBCL reference builds run in parallel (16 GB heap each); the SNP guests
#                      run one at a time
#   KILN_COMMIT=...    kiln's commit (default below: kiln master whose repos.lock pins a modus
#                      ancestor of the release commit)
#   SNP_CPUS=96-127,224-255   the host CPUs every guest runs on (taskset).  This does NOT choose
#                      the chip that signs: Linux sends every SEV command to one master PSP, so
#                      on a two-socket host all reports carry socket 0's chip_id whichever socket
#                      ran the guest (measured 2026-12-16; docs/snp-stage0.md)
#   CHIP_ID=HEX        the signing chip's chip_id (report offset 0x1A0, 64 bytes); every report
#                      must carry it or its round FAILs.  Written to OUTDIR/CHIP_ID.
#   QEMU, CPU, MEM, TIMEOUT, SNP_STAGE0_CACHE, VCEK_CACHE   passed through to stage0-attested-build.sh
#
# The host-side tools (stage0-attested-build.sh, test/snp/*.py) are this script's tree's; the
# tree that is built, archived and measured is WORKSPACE/modus (TREE=).
#
# Targets (all when none are named):
#   linux-x64 windows-x64 macos-arm64 linux-arm64 web builder-linux-x64 builder-windows-x64
#   kiln-windows-x64
set -u
WS=${1:?usage: release-round.sh WORKSPACE OUTDIR [TARGET ...]}; OUT=${2:?usage: release-round.sh WORKSPACE OUTDIR [TARGET ...]}
shift 2
mkdir -p "$WS" "$OUT"; WS=$(cd "$WS" && pwd); OUT=$(cd "$OUT" && pwd)
KILN_COMMIT=${KILN_COMMIT:-23d2d5cbdef46cbeb92e059144993c911ac23d5b}
# This host: CPUs of socket 1 (what this container has), and the master PSP's chip, socket 0.
SNP_CPUS=${SNP_CPUS:-96-127,224-255}
CHIP_ID=${CHIP_ID:-b081501a3d2844f1b52bbfed551b50f29704af6feebd05183ccebaefe404d7706ab3060432cf176ba33a2632eb74272ff92f64c47289f113052658472f4d96d6}
TOOLS=$(cd "$(dirname "$0")/.." && pwd)
export SNP_CPUS CHIP_ID
say(){ echo "== $(date -u +%H:%M:%S) $*"; }

# ---- the table: NAME | SCRIPT | OUTPUT | OUT_VAR ('-' = make-builder-input.py's choice) | ENV | REPOS
TARGETS="
linux-x64|mvm/build-generic-cli.lisp|modus-linux-x64|-||
windows-x64|mvm/build-win64-cli.lisp|modus-windows-x64.exe|MODUS_WIN64_OUT||
macos-arm64|../vessel/host/build/build-macos-cli.lisp|modus-macos-arm64|MODUS_MACOS_OUT||vessel natrium
linux-arm64|mvm/build-aarch64-cli.lisp|modus-linux-arm64|MODUS_CLI_OUT||
web|mvm/build-web.lisp|modus.mvmw|MODUS_WEB_OUT|MODUS_NO_JIT=1|
builder-linux-x64|mvm/build-generic-cli.lisp|modus-builder-linux-x64|MODUS_CLI_OUT|MODUS_BUILDER=1 MODUS_NARROW_STRINGS=1|
builder-windows-x64|mvm/build-win64-cli.lisp|modus-builder-windows-x64.exe|MODUS_WIN64_OUT|MODUS_BUILDER=1 MODUS_NARROW_STRINGS=1|
kiln-windows-x64|mvm/build-kiln-windows.lisp|modus-kiln-windows-x64.exe|MODUS_KILN_OUT|MODUS_BUILDER=1 MODUS_NARROW_STRINGS=1|kiln cairn seal conch cram natrium cl-transport
"
row(){ echo "$TARGETS" | grep "^$1|"; }
field(){ row "$1" | cut -d'|' -f$2; }
SEL=${*:-$(echo "$TARGETS" | grep '|' | cut -d'|' -f1)}
for t in $SEL; do [ -n "$(row $t)" ] || { echo "unknown target $t"; exit 2; }; done

# ---- 0. the workspace
checkout(){ # NAME COMMIT
  [ -d "$WS/$1/.git" ] || git clone -q "https://github.com/modus-lisp/$1" "$WS/$1" || exit 2
  [ "$(git -C "$WS/$1" rev-parse HEAD)" = "$2" ] || git -C "$WS/$1" checkout -q --detach "$2" || exit 2
  [ "$(git -C "$WS/$1" rev-parse HEAD)" = "$2" ] && [ -z "$(git -C "$WS/$1" status --porcelain)" ] \
    || { echo "$WS/$1 is not a clean checkout of $2"; exit 2; }
  echo "$1 $2" >> "$OUT/work/repos.txt"
}
mkdir -p "$OUT/work"; : > "$OUT/work/repos.txt"
[ -d "$WS/modus/.git" ] || git clone -q https://github.com/modus-lisp/modus "$WS/modus" || exit 2
MODUS_COMMIT=$(git -C "$WS/modus" rev-parse "${MODUS_COMMIT:-HEAD}") || exit 2
checkout modus $MODUS_COMMIT
checkout vessel $(cat "$WS/modus/vessel.pin")
checkout kiln $KILN_COMMIT
for r in cairn seal conch cram natrium cl-transport; do
  checkout $r $(awk -v r=$r '$1 == r { print $3 }' "$WS/kiln/repos.lock")
done
BUILD_ID=$((16#${MODUS_COMMIT:0:7}))
export MODUS_SOURCE_COMMIT=$MODUS_COMMIT MODUS_BUILD_ID=$BUILD_ID
say "modus $MODUS_COMMIT (build id $BUILD_ID); workspace:"; sed 's/^/   /' "$OUT/work/repos.txt"
cd "$WS/modus"

# ---- 1. the builder image, once (in the background, beside the references)
BPID=
if [ -z "${BUILDER:-}" ]; then
  BUILDER=$OUT/work/builder/builder.efi; mkdir -p "$OUT/work/builder"
  if [ ! -s "$BUILDER" ] || [ ! -s "$BUILDER.layout" ]; then
    say "building the builder image"
    ( TMPDIR=$OUT/work/builder MODUS_FASL=0 MODUS_CL_REPL_OUT=$BUILDER \
        sbcl --dynamic-space-size 16384 --script mvm/build-uefi-builder.lisp > "$OUT/work/builder/build.log" 2>&1 ) &
    BPID=$!
  fi
fi

# ---- 2. SBCL's references, in the background (one per target)
mkdir -p "$OUT/work/refs"; declare -A REFPID
running=0
for t in $SEL; do
  S=$(field $t 2); O=$(field $t 3); V=$(field $t 4); E=$(field $t 5)
  [ "$V" = - ] && V=$(python3 scripts/make-builder-input.py - --script $S --print-out-var)
  if [ -f "$OUT/work/refs/$t/ok" ]; then say "SBCL reference $O exists"; continue; fi
  ( rm -rf "$OUT/work/refs/$t"; mkdir -p "$OUT/work/refs/$t/tmp"
    env TMPDIR="$OUT/work/refs/$t/tmp" MODUS_FASL=0 $E "$V=$OUT/work/refs/$t/$O" \
      sbcl --dynamic-space-size 16384 --script $S > "$OUT/work/refs/$t.log" 2>&1 \
      && [ -s "$OUT/work/refs/$t/$O" ] && touch "$OUT/work/refs/$t/ok"
    rm -rf "$OUT/work/refs/$t/tmp" ) &
  REFPID[$t]=$!; say "SBCL reference $O: pid ${REFPID[$t]}"
  running=$((running + 1))
  if [ $running -ge ${REF_JOBS:-8} ]; then wait -n; running=$((running - 1)); fi
done

[ -n "$BPID" ] && { wait $BPID || { tail -20 "$OUT/work/builder/build.log"; exit 2; }; }
BUILDER_SHA=$(sha256sum < "$BUILDER" | cut -c1-64)
say "builder $BUILDER $BUILDER_SHA"

# ---- 3. the rounds, one SNP guest at a time
declare -A VERDICT
for t in $SEL; do
  S=$(field $t 2); O=$(field $t 3); V=$(field $t 4); E=$(field $t 5); R=$(field $t 6)
  [ "$V" = - ] && V=$(python3 scripts/make-builder-input.py - --script $S --print-out-var)
  IA=""; for r in $R; do IA="$IA --repo $r=$WS/$r"; done
  [ $t = kiln-windows-x64 ] && IA="$IA --also scripts/ape-segments.lisp"
  [ -n "${REFPID[$t]:-}" ] && { say "$t: waiting for SBCL's reference"; wait ${REFPID[$t]}; }
  [ -f "$OUT/work/refs/$t/ok" ] || { say "$t: SBCL's reference build failed ($OUT/work/refs/$t.log)"; VERDICT[$t]="FAIL (SBCL reference)"; continue; }
  W=$OUT/work/$t
  say "$t: SCRIPT=$S OUTPUT=$O OUT_VAR=$V ENV='$E' INPUT_ARGS='$IA'"
  SCRIPT=$S OUTPUT=$O OUT_VAR=$V ENV="$E" INPUT_ARGS="$IA" BUILDER=$BUILDER REF=$OUT/work/refs/$t/$O \
    TREE=$WS/modus bash $TOOLS/scripts/stage0-attested-build.sh "$W" > "$OUT/work/$t.log" 2>&1
  rc=$?; tail -3 "$OUT/work/$t.log"
  # ---- 4. collect
  D=$OUT/$t; rm -rf "$D"; mkdir -p "$D"
  cp "$W/got/$O" "$D/" 2>/dev/null
  for f in manifest.txt report.bin report-status.txt log.txt; do cp "$W/got/$f" "$D/" 2>/dev/null; done
  cp "$W/kds/vcek.pem" "$W/kds/chain.pem" "$D/" 2>/dev/null
  cp "$W/verify.txt" "$W/expected-measurement.hex" "$D/" 2>/dev/null
  cp "$W/m1.hex" "$D/measurement-sev-snp-measure.hex" 2>/dev/null
  cp "$W/m2.hex" "$D/measurement-snp-stage0-measure.hex" 2>/dev/null
  cp "$W/stage0.rom" "$D/" 2>/dev/null
  cp "$OUT/work/$t.log" "$D/round.log"
  { echo "script $S"; echo "env $E"; echo "out-var $V"; echo "input-args $IA"
    echo "inputs $(stat -c %s $W/inputs.tar 2>/dev/null) sha256:$(sha256sum < $W/inputs.tar | cut -c1-64)"
    echo "builder sha256:$BUILDER_SHA"
    echo "blob sha256:$(sha256sum < $W/builder.blob | cut -c1-64)"
    for x in "$OUT/work/refs/$t"/*; do [ -f "$x" ] && [ "$(basename $x)" != ok ] && echo "sbcl-reference $(basename $x) $(stat -c %s $x) sha256:$(sha256sum < $x | cut -c1-64)"; done
  } > "$D/round.txt"
  if [ $rc = 0 ] && grep -q '^PASS$' "$OUT/work/$t.log" && grep -q 'VERDICT PASS' "$W/verify.txt"; then
    VERDICT[$t]=PASS; grep -q '^chip_id matches: True' "$W/verify.txt" || VERDICT[$t]="FAIL (chip_id not checked)"
  else
    VERDICT[$t]="FAIL (rc $rc; $(grep -m3 '^FAIL' $OUT/work/$t.log | tr '\n' ' '))"
  fi
  say "$t: ${VERDICT[$t]}"
done

# ---- 5. the summary
echo $CHIP_ID > "$OUT/CHIP_ID"
( cd "$OUT" && for t in $SEL; do O=$(field $t 3); [ -f "$t/$O" ] && sha256sum "$t/$O"; done ) > "$OUT/SHA256SUMS"
{ echo "release round at modus $MODUS_COMMIT, builder $BUILDER_SHA"
  for t in $SEL; do printf '%-22s %s\n' $t "${VERDICT[$t]:-not run}"; done; } | tee "$OUT/verdicts.txt"
{ echo "# Attested release round, modus $MODUS_COMMIT"
  echo
  echo "Every artifact below was built by ONE builder image (sha256 $BUILDER_SHA) running as an"
  echo "AMD SEV-SNP guest under stage 0 (scripts/snp-stage0.lisp), one guest per artifact, on host"
  echo "CPUs $SNP_CPUS.  For each, verified (TARGET/verify.txt, TARGET/round.log):"
  echo "the report's signature chains VCEK <- ASK <- ARK (TARGET/vcek.pem, chain.pem, from AMD KDS);"
  echo "MEASUREMENT == the launch measurement predicted offline twice (sev-snp-measure and"
  echo "snp-stage0-measure.py, TARGET/expected-measurement.hex) from the ROM, which names the blob"
  echo "(entry shim + builder + inputs archive); REPORT_DATA == SHA-512(TARGET/manifest.txt); the"
  echo "manifest's inputs == the archive in the blob; the artifact == the manifest's hash == SBCL's"
  echo "build of the same tree (TARGET/round.txt); chip_id == CHIP_ID:"
  echo
  echo "    chip_id $CHIP_ID"
  echo
  echo "Workspace (WORKSPACE/NAME at COMMIT; modus is the tree measured, the rest go in by --repo):"
  echo; sed 's/^/    /' "$OUT/work/repos.txt"; echo
  echo "| target | artifact | sha256 | == SBCL | verdict |"
  echo "|---|---|---|---|---|"
  for t in $SEL; do O=$(field $t 3)
    h=$( [ -f "$OUT/$t/$O" ] && sha256sum < "$OUT/$t/$O" | cut -c1-64 )
    sb=$(grep -q "== SBCL's build" "$OUT/work/$t.log" 2>/dev/null && echo yes || echo no)
    echo "| $t | $O | ${h:-none} | $sb | ${VERDICT[$t]:-not run} |"
  done
  echo
  echo "Made by: scripts/release-round.sh WORKSPACE OUTDIR (modus $(git -C "$TOOLS" rev-parse --short HEAD))."
  echo "Nothing here is published."
} > "$OUT/README.md"
for t in $SEL; do [ "${VERDICT[$t]:-}" = PASS ] || exit 1; done
exit 0
