#!/bin/bash
# ddc-builder.sh WORKDIR [HOST ...] -- diverse double-compiling of the attested release's trusted
# images: the builder (mvm/build-uefi-builder.lisp), its entry shim (scripts/snp-stage0-builder.lisp)
# and stage 0 (stage0/), each made by SBCL, CCL and ABCL (default: all three) and compared.
#
# A release's attestation says WHICH builder ran.  This says the builder is its source's
# compiler: unless all three host compilers carry the same backdoor, equal bytes from all three
# mean none of them put anything in.  (It does not say the source is benign.)
#
# FROM SOURCE TO MEASUREMENT, per compiler: its builder.efi and its entry shim are put together as
# the stage-0 blob, its stage 0 is built for THAT blob's hash, and the ROM's launch measurement is
# worked out twice (sev-snp-measure, snp-stage0-measure.py) and must be the one expected.  So a PASS
# is about the bytes a report's MEASUREMENT stands for, not about hashes someone supplied.  What all
# three share is the source, and the small Python tools that cut out the kernel and join the blob.
#
#   TREE=DIR            the source to build (default: the tree this script is in).  To check a
#                       release: a clean `git archive' of its builder's commit, with vessel and
#                       natrium beside it, and this script from a current checkout.  (The builders up to
#                       20261227's have another stage 0: check those with this script as commit 84aa7f30 has it)
#   SOURCE_COMMIT=HEX   the commit the images name (default: TREE's HEAD)
#   MEASUREMENT=HEX     what the ROM must measure to.  Default: the `builder' line for SOURCE_COMMIT
#                       in release-pins.txt beside this script; with none, it is printed and
#                       the result says nothing was compared with it
#   EXPECT=SHA256       (optional) the builder.efi every host must make
#   CPU=EPYC-Milan      the vCPU type the measurement is for
#   MODUS_NATRIUM=DIR/  natrium (default: ../natrium beside this tree)
#   CCL=... ABCL_JAR=... JAVA_XMX=24g
#
# The hosts run one after another (each build writes scratch/ in the tree): SBCL about 6
# minutes, CCL 2, ABCL 11.  ABCL wants about 24 GB of RAM allowed.
set -u
W=${1:?usage: ddc-builder.sh WORKDIR [sbcl ccl abcl]}; shift
mkdir -p "$W"; W=$(cd "$W" && pwd); HERE=$(cd "$(dirname "$0")" && pwd)
cd "${TREE:-$HERE/..}" || exit 2; TREE=$PWD; CPU=${CPU:-EPYC-Milan}
command -v sev-snp-measure > /dev/null || { echo "needs sev-snp-measure (pip install sev-snp-measure)"; exit 2; }
HOSTS=${*:-sbcl ccl abcl}
CCL=${CCL:-$HOME/ccl/lx86cl64}; ABCL_JAR=${ABCL_JAR:-$HOME/abcl-bin-1.9.2/abcl.jar}; export CCL ABCL_JAR
export JAVA_XMX=${JAVA_XMX:-24g} MODUS_FASL=0
MODUS_SOURCE_COMMIT=${SOURCE_COMMIT:-$(git rev-parse HEAD)}
[[ $MODUS_SOURCE_COMMIT =~ ^[0-9a-f]{40}$ ]] || { echo "SOURCE_COMMIT must be a full commit hash"; exit 2; }
MODUS_BUILD_ID=$((16#${MODUS_SOURCE_COMMIT:0:7}))
export MODUS_SOURCE_COMMIT MODUS_BUILD_ID
fail=0; bad(){ echo "FAIL: $*"; fail=1; }
MEASUREMENT=${MEASUREMENT:-$(awk -v c="$MODUS_SOURCE_COMMIT" '$1 == "builder" && $3 == c { print $2 }' "$HERE/release-pins.txt")}

[ -f stage0/rom.lisp ] || { echo "$TREE has the stage 0 of before stage0/: use scripts/ddc-builder.sh of commit 84aa7f30"; exit 2; }

shim(){ # HOST: the builder's entry shim, assembled by HOST
  local h=$1 d=$W/$1 k; k=$(python3 "$HERE/snp-stage0-blob.py" kernel "$d/builder.efi" | awk '{print $2}')
  { [ $h = sbcl ] || echo "(load \"lib/$h-host-compat.lisp\")"
    echo '(handler-bind ((warning (function muffle-warning))) (load "lib/load-mvm.lisp"))'
    echo "(setq sb-ext:*posix-argv* (list \"x\" \"builder\" \"$d/shim.bin\")) (load \"scripts/snp-asm-build.lisp\")"
  } > "$d/shim.lisp"
  export SNP_STAGE0_LAYOUT=$d/builder.efi.layout SNP_STAGE0_KSIZE=$k
  case $h in
    sbcl) sbcl --dynamic-space-size 4096 --non-interactive --load "$d/shim.lisp" ;;
    ccl)  CCL_DEFAULT_DIRECTORY=$(dirname "$CCL") "$CCL" --no-init --batch --load "$d/shim.lisp" --eval '(ccl:quit 0)' ;;
    abcl) java -Xmx8g -Dfile.encoding=UTF-8 -jar "$ABCL_JAR" --batch --load "$d/shim.lisp" ;;
  esac > "$d/shim.log" 2>&1 < /dev/null
}

for h in $HOSTS; do
  d=$W/$h; mkdir -p "$d"; rm -f "$d"/*.efi "$d"/*.layout "$d"/*.rom "$d"/shim.bin* "$d"/*.blob "$d"/m1 "$d"/m2 "$d"/vmsa*.bin
  export TMPDIR=$d MODUS_CL_REPL_OUT=$d/builder.efi; T0=$(date +%s)
  case $h in
    sbcl) sbcl --dynamic-space-size 16384 --script mvm/build-uefi-builder.lisp ;;
    ccl|abcl) bash scripts/build-$h.sh mvm/build-uefi-builder.lisp ;;
    *) echo "unknown host $h"; exit 2 ;;
  esac > "$d/build.log" 2>&1 < /dev/null || { bad "$h: the build failed ($d/build.log)"; continue; }
  shim $h
  python3 "$HERE/snp-stage0-blob.py" assemble "$d/shim.bin" "$d/builder.efi" "$d/builder.blob" > "$d/blob.log" 2>&1 || { bad "$h: no blob ($d/blob.log)"; continue; }
  HOST=$h sh stage0/build.sh "$d/builder.blob" "$d/stage0.rom" > "$d/rom.log" 2>&1 || { bad "$h: no ROM ($d/rom.log)"; continue; }
  python3 "$HERE/snp-stage0-blob.py" release-rom "$d/stage0.rom" "$d/builder.blob" || bad "$h: not a release ROM"
  ( cd "$d" && sev-snp-measure --mode snp --vcpus 1 --vcpu-type $CPU --ovmf stage0.rom --dump-vmsa > m1
    python3 "$HERE/snp-stage0-measure.py" stage0.rom vmsa0.bin | tail -1 > m2 ) 2> "$d/measure.log"
  m=$(cat "$d/m1"); [ -n "$m" ] && [ "$m" = "$(cat "$d/m2")" ] || bad "$h: the two measurements differ or are missing ($d/measure.log)"
  [ -z "$MEASUREMENT" ] || [ "$m" = "$MEASUREMENT" ] || bad "$h: measures to $m, expected $MEASUREMENT"
  echo "$h: measurement $m"
  echo "$h: builder $(sha256sum < "$d/builder.efi" | cut -c1-64) ($(( $(date +%s) - T0 )) s)"
done

first=
for h in $HOSTS; do
  d=$W/$h; [ -s "$d/builder.efi" ] && [ -s "$d/builder.efi.layout" ] || { bad "$h: no builder"; continue; }
  [ -z "${EXPECT:-}" ] || [ "$(sha256sum < "$d/builder.efi" | cut -c1-64)" = "$EXPECT" ] || bad "$h: the builder is not EXPECT"
  for f in shim.bin shim.bin.s stage0.rom; do [ -s "$d/$f" ] || bad "$h: no $f ($d/shim.log, rom.log)"; done
  [ -n "$first" ] || { first=$h; continue; }
  # the layout is printed by the host's pretty printer: same data, its own line breaks
  cmp <(tr -s ' \n' '  ' < "$W/$first/builder.efi.layout") <(tr -s ' \n' '  ' < "$d/builder.efi.layout") || bad "$h: layout"
  for f in builder.efi shim.bin shim.bin.s builder.blob stage0.rom m1; do
    cmp "$W/$first/$f" "$d/$f" || bad "$h: $f differs from $first's"; done
done
set -- $HOSTS; [ $# -ge 2 ] || echo "(one host: nothing was compared between compilers)"
[ -n "$MEASUREMENT" ] || echo "(no expected measurement for $MODUS_SOURCE_COMMIT: compare the one above yourself)"
[ $fail = 0 ] && echo "PASS: $HOSTS" || { echo FAIL; exit 1; }
