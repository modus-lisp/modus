#!/bin/bash
# release-round.sh REPOS OUTDIR [TARGET ...] -- one attested release round.
#
#   REPOS   lines "NAME GITDIR COMMIT": every checkout the targets read (modus, vessel, kiln, cairn,
#           seal, conch, cram, natrium, cl-transport); GITDIR is any git repository holding COMMIT
#   B=DIR   the attested builder (scripts/make-attested-builder.sh DIR): ONE builder, ROM and launch
#           measurement for every release.  Required: a release round does not make its builder.
#   SRC=FILE  the other repositories whose source the release zip carries, lines as in REPOS: all the org's but
#           dist (the releases) and modus-lisp.github.io (the website).  With it the zip is one more target
#   RELEASE=NAME  names it, modus-NAME.zip; the name is inside the archive and the zip, so another name is
#           another round (default: modus's commit, 8 digits)
#
# 1. the release archive from the git objects (scripts/make-release-archive.py): all the checkouts,
#    build/recipe.sexp naming each target's script, environment and output; H = its SHA-256;
# 2. SBCL's build of each target, from a clean extraction of the same commits (OUTDIR/work/ws);
# 3. one SEV-SNP guest per target (scripts/stage0-attested-build.sh): the same ROM and blob, HOST_DATA
#    = H, the archive and the target's name over fw_cfg; fetch, verify twice, compare with SBCL;
# 4. OUTDIR laid out as the dist's bin/RELEASE: the artifacts, SHA256SUMS, attest/ (CHIP_ID, chain,
#    VCEK, the builder's layout and ROM, release.tar's hash, per-target manifest/report/verify).
#   JOBS=8 (guests and SBCL builds at once)  SNP_CPUS=96-127,224-255  CHIP_ID=HEX  MIN_TCB=HEX
set -u
REPOS=${1:?usage: release-round.sh REPOS OUTDIR [TARGET ...]}; OUT=${2:?usage}; shift 2
B=$(cd "${B:?B=the attested builder dir (scripts/make-attested-builder.sh)}" && pwd)
mkdir -p "$OUT/work"; OUT=$(cd "$OUT" && pwd); W=$OUT/work
TOOLS=$(cd "$(dirname "$0")/.." && pwd)
python3 $TOOLS/scripts/snp-stage0-blob.py release-rom $B/stage0.rom $B/builder.blob || exit 2
SNP_CPUS=${SNP_CPUS:-96-127,224-255}; JOBS=${JOBS:-8}
CHIP_ID=${CHIP_ID:-b081501a3d2844f1b52bbfed551b50f29704af6feebd05183ccebaefe404d7706ab3060432cf176ba33a2632eb74272ff92f64c47289f113052658472f4d96d6}
MIN_TCB=${MIN_TCB:-d517000000000004}
export SNP_CPUS CHIP_ID MIN_TCB
say(){ echo "== $(date -u +%H:%M:%S) $*"; }
ALL="linux-x64 windows-x64 macos-arm64 linux-arm64 web builder-linux-x64 builder-windows-x64 kiln-windows-x64"
SEL=${*:-$ALL${SRC:+ zip}}

# ---- 1. the release archive
RA=(); while read -r n g c; do [ -n "$n" ] && RA+=(--repo "$n=$g@$c"); done < "$REPOS"
[ -n "${SRC:-}" ] && while read -r n g c; do [ -n "$n" ] && RA+=(--src "$n=$g@$c"); done < "$SRC"
[ -n "${RELEASE:-}" ] && RA+=(--release "$RELEASE")
H=$(TMPDIR=$W python3 $TOOLS/scripts/make-release-archive.py $W/release.tar "${RA[@]}") || exit 2
tar -xOf $W/release.tar build/repos.txt > $W/repos.txt
MODUS_COMMIT=$(awk '$1 == "modus" { print $2 }' $W/repos.txt)
say "release archive $(stat -c %s $W/release.tar) bytes, H $H (modus $MODUS_COMMIT)"
tar -xOf $W/release.tar build/recipe.sexp > $W/recipe.sexp
# the recipe, as shell: target|script|output|env (env NAME=VALUE ...), read back from the archive itself
python3 - $W/recipe.sexp > $W/recipe.tsv <<'EOF'
import re, sys
t = open(sys.argv[1]).read()
for m in re.finditer(r'\("([^"]+)" :script "([^"]+)" :root "/modus/"\s+:env \((.*?)\)\s+:outputs \("([^"]+)"\)\)', t, re.S):
    env = " ".join("%s=%s" % kv for kv in re.findall(r'\("([^"]+)" \. "([^"]*)"\)', m.group(3)))
    print("%s|%s|%s|%s" % (m.group(1), m.group(2), m.group(4), env))
EOF
field(){ awk -F'|' -v t=$1 -v k=$2 '$1 == t { print $k }' $W/recipe.tsv; }
for t in $SEL; do [ -n "$(field $t 1)" ] || { echo "the recipe has no target $t"; exit 2; }; done

# ---- 2. SBCL's builds, from a clean extraction of the same commits
if [ ! -f $W/ws/.done ]; then
  rm -rf $W/ws; mkdir -p $W/ws
  while read -r n g c; do [ -n "$n" ] || continue; mkdir -p $W/ws/$n
    git -C "$g" archive "$c" | tar -x -C $W/ws/$n || exit 2; done < "$REPOS"
  [ -n "${SRC:-}" ] && { tar -xf $W/release.tar -C $W/ws build/src.tar.lzma build/src-repos.txt || exit 2; }
  touch $W/ws/.done
fi
mkdir -p $W/refs; running=0; declare -A REFPID
for t in $SEL; do
  [ -f $W/refs/$t/ok ] && continue
  S=$(field $t 2); O=$(basename $(field $t 3)); E=$(field $t 4)
  E=$(echo "$E" | sed "s|=/out/$O|=$W/refs/$t/$O|")
  ( rm -rf $W/refs/$t; mkdir -p $W/refs/$t/tmp; cd $W/ws/modus
    env TMPDIR=$W/refs/$t/tmp MODUS_FASL=0 $E taskset -c $SNP_CPUS sbcl --dynamic-space-size 16384 --script $S \
      > $W/refs/$t.log 2>&1 && [ -s $W/refs/$t/$O ] && touch $W/refs/$t/ok
    rm -rf $W/refs/$t/tmp ) &
  REFPID[$t]=$!; say "SBCL reference $t: pid ${REFPID[$t]}"
  running=$((running + 1)); if [ $running -ge $JOBS ]; then wait -n; running=$((running - 1)); fi
done
wait
for t in $SEL; do [ -f $W/refs/$t/ok ] || { say "SBCL reference $t failed: $W/refs/$t.log"; exit 2; }; done

# ---- 3. one guest per target
running=0
for t in $SEL; do
  O=$(basename $(field $t 3))
  # the zip's guest builds three programs, one after another
  ( [ $t = zip ] && export TIMEOUT=${ZIP_TIMEOUT:-5400}
    B=$B ARCHIVE=$W/release.tar TARGET=$t REF=$W/refs/$t/$O \
      bash $TOOLS/scripts/stage0-attested-build.sh $W/$t > $W/$t.log 2>&1 ) &
  say "$t: guest round pid $!"
  running=$((running + 1)); if [ $running -ge $JOBS ]; then wait -n; running=$((running - 1)); fi
done
wait

# ---- 4. the release directory
A=$OUT/attest; mkdir -p $A; declare -A VERDICT
echo $CHIP_ID > $A/CHIP_ID; echo $H > $A/release-sha256.txt
cp $B/builder.efi $A/modus-uefi-builder.efi; cp $B/builder.efi.layout $A/modus-uefi-builder.efi.layout
cp $B/stage0.rom $B/builder.blob $B/expected-measurement.hex $A/
cp $W/repos.txt $A/repos.txt; cp $W/recipe.sexp $A/recipe.sexp
cp $W/release.tar $A/release.tar; echo $MIN_TCB > $A/MIN_TCB
# the verifier is not shipped: one that came with the release would be as altered as the release
cat > $A/verify.sh <<'EOS'
#!/bin/sh
echo "Check a release with a verifier that did not come with it, from a modus checkout:"
echo "  git clone https://github.com/modus-lisp/modus"
echo "  modus/scripts/release-verify.sh RELEASE-DIR RELEASE-NAME"
exit 2
EOS
chmod +x $A/verify.sh
: > $OUT/SHA256SUMS
for t in $SEL; do
  O=$(basename $(field $t 3)); D=$A/$t; mkdir -p $D
  for f in manifest.txt report.bin report-status.txt log.txt; do cp $W/$t/got/$f $D/ 2>/dev/null; done
  cp $W/$t/verify.txt $W/$t/verify-cl.txt $D/ 2>/dev/null
  cp $W/$t.log $D/round.log
  [ -f $A/chain.pem ] || cp $W/$t/kds/chain.pem $A/chain.pem 2>/dev/null
  [ -f $A/vcek.pem ] || cp $W/$t/kds/vcek.pem $A/vcek.pem 2>/dev/null
  if grep -q '^PASS$' $W/$t.log && grep -q "== SBCL's build" $W/$t.log; then
    VERDICT[$t]=PASS; cp $W/$t/got/$O $OUT/$O; ( cd $OUT && sha256sum $O >> SHA256SUMS )
  else VERDICT[$t]="FAIL ($(grep -m3 '^FAIL' $W/$t.log | tr '\n' ' '))"; fi
  echo "sbcl-reference $O $(stat -c %s $W/refs/$t/$O 2>/dev/null) sha256:$(sha256sum < $W/refs/$t/$O 2>/dev/null | cut -c1-64)" > $D/sbcl-reference.txt
done
# the zip: its three programs are the attested ones, and make-release-zip.lisp makes the same zip
# from them and a fresh `git archive' of every repository
if [ "${VERDICT[zip]:-}" = PASS ]; then
  cp $W/ws/build/src-repos.txt $A/; Z=$(basename $(field zip 3)); T=$W/ziptree; rm -rf $T; mkdir -p $T/tree
  python3 $TOOLS/scripts/release-verify.py --zip $OUT/$Z $OUT > $W/zip-programs.log 2>&1 || VERDICT[zip]="FAIL (its programs)"
  cat "$REPOS" "$SRC" | while read -r n g c; do [ -n "$n" ] || continue
    mkdir -p $T/tree/$n; git -C "$g" archive "$c" | tar -x -C $T/tree/$n; done
  XDG_CACHE_HOME=$T/cache sbcl --dynamic-space-size 8192 --script $W/ws/modus/scripts/make-release-zip.lisp \
    --release "$(sed -n 's/.*"RELEASE_NAME" . "\(.*\)").*/\1/p' $W/recipe.sexp)" --tree $T/tree/ --bin $OUT/ --out $T/$Z > $W/zip-again.log 2>&1
  cmp $T/$Z $OUT/$Z >> $W/zip-again.log 2>&1 || VERDICT[zip]="FAIL (make-release-zip.lisp makes another zip)"
  rm -rf $T
fi
{ echo "release round: modus $MODUS_COMMIT, archive H $H, measurement $(cat $B/expected-measurement.hex)"
  for t in $SEL; do printf '%-22s %s\n' $t "${VERDICT[$t]:-not run}"; done; } | tee $OUT/verdicts.txt
BIG=$(find $OUT -path $W -prune -o -type f -size +100000000c -print)
[ -z "$BIG" ] || { echo "FAIL: over 100,000,000 bytes, and GitHub refuses a file over 104,857,600:"; ls -l $BIG; exit 1; }
for t in $SEL; do [ "${VERDICT[$t]:-}" = PASS ] || exit 1; done
echo "before publishing, scripts/release-pins.txt needs: release NAME $H $(cat $B/expected-measurement.hex)$([ -n "${SRC:-}" ] && echo " $ALL zip")"
echo "then sign the list (release-nostr.lisp pins) and the release (release-nostr.lisp release)"
exit 0
