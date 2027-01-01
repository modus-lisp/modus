#!/bin/bash
# builder-refusal-test.sh BUILDER_DIR ARCHIVE WORKDIR -- on SEV-SNP: what the attested builder must refuse, one guest
# each (scripts/stage0-attested-build.sh EXPECT=refuse: it says so, stops for good, builds, reports and publishes nothing).
# ARCHIVE is a release's release.tar with a linux-x64 target.  JOBS=4 guests at once.
set -u
B=$(cd "$1" && pwd); ARCHIVE=$(realpath "$2"); mkdir -p "$3"; W=$(cd "$3" && pwd); T=$(cd "$(dirname "$0")/../.." && pwd)
export B ARCHIVE EXPECT=refuse
cp "$ARCHIVE" "$W/changed.tar"; printf '\377' | dd of="$W/changed.tar" bs=1 seek=1000000 conv=notrunc 2> /dev/null
cmp -s "$ARCHIVE" "$W/changed.tar" && { echo "the archive was not changed"; exit 2; }
truncate -s $((0x8000000 + 512)) "$W/oversize.tar"
one(){ # NAME WHY VARIABLE=VALUE...
  local n=$1 why=$2 said; shift 2
  env TARGET=linux-x64 "$@" bash "$T/scripts/stage0-attested-build.sh" "$W/$n" > "$W/$n.log" 2>&1
  said=$(grep -a -m1 "^== refused" "$W/$n.log")
  if [ "$(tail -1 "$W/$n.log")" = PASS ] && echo "$said" | grep -q "$why" \
     && grep -aq "VMPCK0 in RAM: 2 before the erase, 0 after" "$W/$n/serial.txt"; then echo "ok   $n: ${said#== refused: }"
  else echo "FAIL $n ($W/$n.log)"; touch "$W/failed"; fi
}
run(){ while [ "$(jobs -rp | wc -l)" -ge "${JOBS:-4}" ]; do sleep 1; done; one "$@" & }
rm -f "$W/failed"
run changed-archive "not the one HOST_DATA names" FWCFG_INPUTS="$W/changed.tar"
run wrong-host-data "not the one HOST_DATA names" HOST_DATA_HEX="$(printf '11%.0s' {1..32})"
run zero-host-data "HOST_DATA is zero" NO_HOST_DATA=1
run unknown-target "has no target" TARGET=nonesuch
run no-target "names no target" NO_TARGET=1
run long-target "1 to 64 are allowed" TARGET="$(printf 'x%.0s' {1..65})"
run no-archive "offers no opt/modus/inputs" NO_INPUTS=1
run oversize-archive "the slot holds" FWCFG_INPUTS="$W/oversize.tar"
wait
rm -f "$W/changed.tar" "$W/oversize.tar"
[ ! -e "$W/failed" ] && echo PASS || { echo FAIL; exit 1; }
