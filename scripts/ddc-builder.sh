#!/bin/bash
# ddc-builder.sh WORKDIR [HOST ...] -- diverse double-compiling of the attested release's trusted
# images: the builder (mvm/build-uefi-builder.lisp), and stage 0 with the builder's entry shim
# (scripts/snp-stage0*.lisp), each made by SBCL, CCL and ABCL (default: all three) and compared.
#
# A release's attestation says WHICH builder ran.  This says the builder is its source's
# compiler: unless all three host compilers carry the same backdoor, equal bytes from all three
# mean none of them put anything in.  (It does not say the source is benign.)
#
#   SOURCE_COMMIT=HEX   the commit the images name (default: HEAD).  To reproduce a release,
#                       the release's commit: the image holds a hash of its whole source, so this
#                       tree must have that commit's image source.
#   EXPECT=SHA256       the builder every host must make (a release's `builder sha256:')
#   BLOBS="F ..."       the stage-0 blobs (or their SHA-256s) to make ROMs for (default: one
#                       all-zero hash)
#   MODUS_NATRIUM=DIR/  natrium (default: ../natrium beside this tree)
#   CCL=... ABCL_JAR=... JAVA_XMX=24g
#
# The hosts run one after another (each build writes scratch/ in the tree): SBCL about 6
# minutes, CCL 2, ABCL 11.  ABCL wants about 24 GB of RAM allowed.
set -u
W=${1:?usage: ddc-builder.sh WORKDIR [sbcl ccl abcl]}; shift
mkdir -p "$W"; W=$(cd "$W" && pwd); cd "$(dirname "$0")/.." || exit 2; TREE=$PWD
HOSTS=${*:-sbcl ccl abcl}
CCL=${CCL:-$HOME/ccl/lx86cl64}; ABCL_JAR=${ABCL_JAR:-$HOME/abcl-bin-1.9.2/abcl.jar}; export CCL ABCL_JAR
export JAVA_XMX=${JAVA_XMX:-24g} MODUS_FASL=0
MODUS_SOURCE_COMMIT=${SOURCE_COMMIT:-$(git rev-parse HEAD)}; MODUS_BUILD_ID=$((16#${MODUS_SOURCE_COMMIT:0:7}))
export MODUS_SOURCE_COMMIT MODUS_BUILD_ID
fail=0; bad(){ echo "FAIL: $*"; fail=1; }
HASHES=; for b in ${BLOBS:-$(printf '0%.0s' $(seq 64))}; do
  if [ -f "$b" ]; then HASHES="$HASHES $(sha256sum < "$b" | cut -c1-64)"; else HASHES="$HASHES $b"; fi; done

stage0(){ # HOST: the shim for this host's builder, and a ROM per hash
  local h=$1 d=$W/$1 k x; k=$(python3 scripts/snp-stage0-blob.py kernel "$d/builder.efi" | awk '{print $2}')
  { [ $h = sbcl ] || echo "(load \"lib/$h-host-compat.lisp\")"
    echo '(handler-bind ((warning (function muffle-warning))) (load "lib/load-mvm.lisp"))'
    for x in "builder - $d/shim.bin" $(for y in $HASHES; do echo "rom@$y@$d/$y.rom"; done); do
      set -- $(echo "$x" | tr '@' ' ')
      echo "(setq sb-ext:*posix-argv* (list \"x\" \"$1\" \"$2\" \"$3\")) (load \"scripts/snp-stage0-build.lisp\")"
    done; } > "$d/stage0.lisp"
  export SNP_STAGE0_LAYOUT=$d/builder.efi.layout SNP_STAGE0_KSIZE=$k
  case $h in
    sbcl) sbcl --dynamic-space-size 4096 --non-interactive --load "$d/stage0.lisp" ;;
    ccl)  CCL_DEFAULT_DIRECTORY=$(dirname "$CCL") "$CCL" --no-init --batch --load "$d/stage0.lisp" --eval '(ccl:quit 0)' ;;
    abcl) java -Xmx8g -Dfile.encoding=UTF-8 -jar "$ABCL_JAR" --batch --load "$d/stage0.lisp" ;;
  esac > "$d/stage0.log" 2>&1 < /dev/null
}

for h in $HOSTS; do
  d=$W/$h; mkdir -p "$d"; rm -f "$d"/*.efi "$d"/*.layout "$d"/*.rom "$d"/*.s "$d"/shim.bin
  export TMPDIR=$d MODUS_CL_REPL_OUT=$d/builder.efi; T0=$(date +%s)
  case $h in
    sbcl) sbcl --dynamic-space-size 16384 --script mvm/build-uefi-builder.lisp ;;
    ccl|abcl) bash scripts/build-$h.sh mvm/build-uefi-builder.lisp ;;
    *) echo "unknown host $h"; exit 2 ;;
  esac > "$d/build.log" 2>&1 < /dev/null || { bad "$h: the build failed ($d/build.log)"; continue; }
  stage0 $h
  echo "$h: builder $(sha256sum < "$d/builder.efi" | cut -c1-64) ($(( $(date +%s) - T0 )) s)"
done

first=
for h in $HOSTS; do
  d=$W/$h; [ -s "$d/builder.efi" ] && [ -s "$d/builder.efi.layout" ] || { bad "$h: no builder"; continue; }
  [ -z "${EXPECT:-}" ] || [ "$(sha256sum < "$d/builder.efi" | cut -c1-64)" = "$EXPECT" ] || bad "$h: the builder is not EXPECT"
  for f in shim.bin $(for y in $HASHES; do echo $y.rom; done); do
    [ -s "$d/$f" ] && [ -s "$d/$f.s" ] || bad "$h: no $f ($d/stage0.log)"; done
  [ -n "$first" ] || { first=$h; continue; }
  # the layout is printed by the host's pretty printer: same data, its own line breaks
  cmp <(tr -s ' \n' '  ' < "$W/$first/builder.efi.layout") <(tr -s ' \n' '  ' < "$d/builder.efi.layout") || bad "$h: layout"
  for f in builder.efi shim.bin shim.bin.s $(for y in $HASHES; do echo $y.rom $y.rom.s; done); do
    cmp "$W/$first/$f" "$d/$f" || bad "$h: $f differs from $first's"; done
done
set -- $HOSTS; [ $# -ge 2 ] || echo "(one host: nothing was compared between compilers)"
[ $fail = 0 ] && echo "PASS: $HOSTS" || { echo FAIL; exit 1; }
