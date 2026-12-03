#!/bin/bash
# vpsbg-attested-build.sh WORKDIR -- one attested-builder round on VPSBG server 27029 (SEV-SNP,
# 1 vCPU, 1 GB), measured boot.  scripts/attested-build-local.sh is the same round under QEMU;
# run it first: it makes WORKDIR/inputs.tar (here with the VPS's static address) and the UKI.
#   1. stage WORKDIR/inputs.tar as /boot/efi/modus/inputs.tar from Ubuntu (scp);
#   2. upload WORKDIR/builder-uki.efi (POST /measured-boot-images) and attach it
#      (POST /servers/27029/measured-boot): the server restarts into it;
#   3. wait for the image's HTTP server (it serves once the build, manifest and report are done);
#   4. fetch /attest/manifest.txt, report-status.txt, report.bin, log.txt, memmap.txt and the
#      outputs the manifest names;
#   5. verify: every output against the manifest (and REF, SBCL's build, when given), the
#      inputs line against the archive staged, report_data == SHA-512(manifest), the report's
#      signature with the VCEK from AMD KDS chained to ARK-Milan (test/snp/kds-fetch.py,
#      verify-report.py), and the measurement against sev-snp-measure's offline value
#      (WORKDIR/expected-measurement.hex, from the local round);
#   6. detach (kernel_image_id null), wait until Ubuntu answers (uname -s = Linux: Modus would
#      answer SSH too), delete the uploaded image.
#
#   IP=87.120.37.135 GW=172.16.0.1 (VPSBG runs no DHCP)  PORT=22 (proven reachable)
#   SCRIPT OUTPUT OUT_VAR ENV INPUT_ARGS: what the round builds, as attested-build-local.sh takes them
#   REF=path  WAIT=s (default 3600)  KEEP=1: leave the image attached (no detach/delete)
#   LIVE=1: the image serves during the build too (build.conf :live); its status, log and
#           console are fetched every 20 s into WORKDIR/vps/live/.  HOLD=s: it waits (up to s)
#           for GET /go before building, which this script sends once it has the early log.
# Needs ~/.ssh/id_ed25519 (root on the VM's Ubuntu) and ~/.config/vpsbg/{read-write,read-only}.token.
set -u
W=${1:?usage: vpsbg-attested-build.sh WORKDIR}; W=$(cd "$W" && pwd)
TREE=$(cd "$(dirname "$0")/.." && pwd); cd "$TREE"
IP=${IP:-87.120.37.135}; GW=${GW:-172.16.0.1}; PORT=${PORT:-22}; ID=27029
API=https://api.vpsbg.eu/v1
RTOK=$(tr -d '\n' < ~/.config/vpsbg/read-only.token); TOK=$(tr -d '\n' < ~/.config/vpsbg/read-write.token)
SSHO="-o BatchMode=yes -o StrictHostKeyChecking=no -o UserKnownHostsFile=/dev/null -o LogLevel=ERROR -o ConnectTimeout=15 -i $HOME/.ssh/id_ed25519 -o IdentitiesOnly=yes"
FAIL=0; say(){ echo "== $(date -u +%H:%M:%S) $*"; }; bad(){ echo "FAIL: $*"; FAIL=1; }
ubuntu_up(){ for i in $(seq 1 40); do timeout 30 ssh $SSHO root@$IP 'uname -s' 2>/dev/null | grep -q '^Linux$' && return 0; sleep 10; done; return 1; }
attach(){ curl -sS -m 120 -X POST -H "Authorization: Bearer $TOK" -H 'Content-Type: application/json' \
            -H 'Accept: application/json' -d "{\"kernel_image_id\": $1}" $API/servers/$ID/measured-boot; echo; }
state(){ curl -s -m 20 -H "Authorization: Bearer $RTOK" $API/servers/$ID | python3 -c \
           "import json,sys;d=json.load(sys.stdin);s=d['state'];print(int(bool(s['running'])), s['cpu']['used'])"; }

# the read-write token must authenticate before anything is staged (GET with it: 200, not 401)
[ "$(curl -s -o /dev/null -w '%{http_code}' -m 20 -H "Authorization: Bearer $TOK" -H 'Accept: application/json' $API/measured-boot-images)" = 200 ] \
  || { echo "the read-write token in ~/.config/vpsbg/read-write.token does not authenticate"; exit 2; }
[ -f $W/builder-uki.efi ] && [ -f $W/expected-measurement.hex ] || { echo "run scripts/attested-build-local.sh $W first (it makes the UKI and the expected measurement before it boots)"; exit 2; }
COMMIT=${MODUS_SOURCE_COMMIT:-$(git rev-parse HEAD)}; BUILD_ID=${MODUS_BUILD_ID:-$((16#${COMMIT:0:7}))}
# the archive the VPS gets names ITS address; the local round's names slirp's
# SCRIPT, OUTPUT, OUT_VAR, ENV and INPUT_ARGS as the local round takes them: the same build
SCRIPT=${SCRIPT:-mvm/build-generic-cli.lisp}; OUTPUT=${OUTPUT:-modus-linux-x64}
OUT_VAR=${OUT_VAR:-$(python3 scripts/make-builder-input.py - --script $SCRIPT --print-out-var)} || exit 2
case $SCRIPT in mvm/build-web.lisp) ENV=${ENV-MODUS_NO_JIT=1} ;; *) ENV=${ENV-} ;; esac
ENV_ARGS=(); for e in $ENV; do ENV_ARGS+=(--env "$e"); done
python3 scripts/make-builder-input.py $W/inputs-vps.tar --script $SCRIPT --output $OUTPUT --out-var $OUT_VAR \
  --env MODUS_SOURCE_COMMIT=$COMMIT --env MODUS_BUILD_ID=$BUILD_ID "${ENV_ARGS[@]}" \
  --ip $IP --gw $GW --port $PORT ${LIVE:+--live} ${HOLD:+--hold-s $HOLD} ${INPUT_ARGS:-} || exit 2
say "inputs $(sha256sum < $W/inputs-vps.tar | cut -c1-64)  uki $(sha256sum < $W/builder-uki.efi | cut -c1-64)"

# ---- 1. stage
ubuntu_up || { echo "Ubuntu not reachable before the round"; exit 2; }
ssh $SSHO root@$IP 'mkdir -p /boot/efi/modus && df -h /boot/efi | tail -1' || exit 2
scp -q $SSHO $W/inputs-vps.tar root@$IP:/boot/efi/modus/inputs.tar || exit 2
ssh $SSHO root@$IP 'sync; sha256sum /boot/efi/modus/inputs.tar' | tee $W/staged.txt

# ---- 2. upload and attach
curl -sS -m 600 -X POST -H "Authorization: Bearer $TOK" -H 'Accept: application/json' \
  -F "file=@$W/builder-uki.efi;filename=modus-builder-$(sha256sum < $W/builder-uki.efi | cut -c1-12).efi" \
  $API/measured-boot-images > $W/upload.json; cat $W/upload.json; echo
IMG=$(python3 -c "import json,sys;d=json.load(open(sys.argv[1]));d=d.get('data',d);print(d['id'])" $W/upload.json) \
  || { echo "upload failed"; exit 2; }
say "uploaded image $IMG; attaching"
attach $IMG | tee $W/attach.json; T0=$(date +%s)

# ---- 3. wait for the server
mkdir -p $W/vps
up=""; went=""; tick=0; mkdir -p $W/vps/live
while (( $(date +%s) - T0 < ${WAIT:-3600} )); do
  curl -s -f -m 20 -o $W/vps/report-status.txt http://$IP:$PORT/attest/report-status.txt && { up=1; break; }
  if [ -n "${LIVE:-}" ]; then
    # a live image answers during the build: keep its latest log, console and status
    if curl -s -f -m 20 -o $W/vps/live/status.txt http://$IP:$PORT/attest/status.txt; then
      echo "$(( $(date +%s) - T0 )) s: $(cat $W/vps/live/status.txt)" | tee -a $W/vps/live/status-history.txt
      curl -s -f -m 60 -o $W/vps/live/log.txt http://$IP:$PORT/attest/log.txt
      curl -s -f -m 120 -o $W/vps/live/console.txt http://$IP:$PORT/attest/console.txt
      if [ -n "${HOLD:-}" ] && [ -z "$went" ]; then
        curl -s -f -m 60 -o $W/vps/live/memmap.txt http://$IP:$PORT/attest/memmap.txt
        cp $W/vps/live/log.txt $W/vps/live/log-before-build.txt
        curl -s -f -m 20 http://$IP:$PORT/go && went=1 && say "sent /go after $(( $(date +%s) - T0 )) s"
      fi
    fi
  fi
  tick=$((tick+1)); (( tick % 6 == 0 )) && echo "$(( $(date +%s) - T0 )) s: api $(state)" | tee -a $W/vps/live/api-history.txt
  sleep 20
done
if [ -n "$up" ]; then
  say "serving after $(( $(date +%s) - T0 )) s; report status $(cat $W/vps/report-status.txt)"
  # a long transfer from the image can stall (36 MB of the builder CLI timed out twice in 4
  # tries, 2026-12-02; the macOS CLI's 36 MB 11 times in 12, 2026-12-03, each try restarting
  # from byte 0).  The image serves HTTP Range now (lib/bare-build-host.lisp), so a try that
  # moves under 20 KB/s for 60 s is abandoned and the next one RESUMES where it stopped
  # (curl -C -) on a fresh connection.  Every try is logged -- bytes before and after, seconds,
  # curl's exit code -- in WORKDIR/vps/downloads.txt.
  : > $W/vps/downloads.txt
  get(){ local t0=$(date +%s) try b0 b1 t1 rc; rm -f "$2"
    for try in $(seq 1 ${GET_TRIES:-25}); do
      b0=$(stat -c %s "$2" 2>/dev/null || echo 0); t1=$(date +%s)
      curl -sS -f -C - --connect-timeout 20 -m 1200 --speed-limit 20000 --speed-time 60 -o "$2" "http://$IP:$PORT$1"; rc=$?
      b1=$(stat -c %s "$2" 2>/dev/null || echo 0)
      echo "$1 try $try rc $rc bytes $b0 -> $b1 (+$((b1-b0))) $(( $(date +%s) - t1 )) s" | tee -a $W/vps/downloads.txt
      [ $rc = 0 ] && { echo "$1 done: $try tries, $b1 bytes, $(( $(date +%s) - t0 )) s" | tee -a $W/vps/downloads.txt; return 0; }
      [ $rc = 33 ] && rm -f "$2"   # the server refused the range: start again from byte 0
      sleep 10; done
    echo "$1 FAILED after ${GET_TRIES:-25} tries, $(( $(date +%s) - t0 )) s" | tee -a $W/vps/downloads.txt; return 1; }
  for f in manifest.txt log.txt memmap.txt; do get /attest/$f $W/vps/$f || bad "GET $f"; done
  [ "$(cat $W/vps/report-status.txt)" = ok ] && { get /attest/report.bin $W/vps/report.bin || bad "GET report.bin"; }
  while read -r kind path size hash; do
    [ "$kind" = output ] || continue
    t1=$(date +%s); get "$path" "$W/vps/$(basename $path)" || bad "GET $path"
    say "fetched $path in $(( $(date +%s) - t1 )) s"
  done < $W/vps/manifest.txt
else
  read rr cc <<<"$(state)"; bad "no HTTP answer after ${WAIT:-3600} s (running=$rr cpu=$cc)"
fi

# ---- 6 (first, so the server is back whatever the verdict). detach, Ubuntu, delete
if [ -z "${KEEP:-}" ]; then
  say "detaching"; attach null | tee $W/detach.json
  sleep 60; ubuntu_up && say "back on Ubuntu" || { read rr cc <<<"$(state)"; [ "$rr" = 0 ] && \
    curl -s -o /dev/null -m 60 -X POST -H "Authorization: Bearer $TOK" $API/servers/$ID/start; ubuntu_up && say "back on Ubuntu" || bad "Ubuntu NOT back"; }
  curl -sS -m 60 -X DELETE -H "Authorization: Bearer $TOK" -H 'Accept: application/json' $API/measured-boot-images/$IMG; echo
  say "deleted image $IMG"
fi
[ -n "$up" ] || exit 1

# ---- 5. verify
cat $W/vps/manifest.txt
grep -q "^result ok$" $W/vps/manifest.txt || bad "manifest: $(grep ^result $W/vps/manifest.txt)"
grep -q "^inputs $(stat -c %s $W/inputs-vps.tar) sha256:$(sha256sum < $W/inputs-vps.tar | cut -c1-64)$" $W/vps/manifest.txt \
  && say "manifest inputs == the archive staged" || bad "manifest inputs != the archive staged"
while read -r kind path size hash; do
  [ "$kind" = output ] || continue; f=$W/vps/$(basename $path)
  [ "sha256:$(sha256sum < $f | cut -c1-64)" = "$hash" ] && say "$path matches the manifest" || bad "$path != manifest"
  # REF is SBCL's OUTPUT; another output (build-macos-cli's -darwin.elf) is compared with
  # the file of its name beside REF, when SBCL's build left one there
  r=""; [ -n "${REF:-}" ] && { [ "$(basename $path)" = "$OUTPUT" ] && r=$REF || r=$(dirname $REF)/$(basename $path); }
  [ -n "$r" ] && [ -f "$r" ] && { cmp -s $r $f && say "$path == SBCL's build" || bad "$path != SBCL's build"; }
  [ -f $W/got/$(basename $path) ] && { cmp -s $W/got/$(basename $path) $f && say "$path == the local round's" || bad "$path != the local round's"; }
done < $W/vps/manifest.txt
if [ -f $W/vps/report.bin ]; then
  RD=$(python3 -c "import hashlib,sys;print(hashlib.sha512(open(sys.argv[1],'rb').read()).hexdigest())" $W/vps/manifest.txt)
  mkdir -p $W/vps/kds; python3 test/snp/kds-fetch.py $W/vps/report.bin $W/vps/kds > $W/vps/kds.txt 2>&1 || { bad "KDS fetch"; cat $W/vps/kds.txt; }
  python3 test/snp/verify-report.py $W/vps/report.bin --report-data $RD --vcek $W/vps/kds/vcek.pem \
    --chain $W/vps/kds/chain.pem --measurement $(cat $W/expected-measurement.hex) | tee $W/vps/verify.txt \
    || bad "report verification"
else bad "no report: $(cat $W/vps/report-status.txt)"; fi
[ $FAIL = 0 ] && echo PASS || echo FAIL; exit $FAIL
