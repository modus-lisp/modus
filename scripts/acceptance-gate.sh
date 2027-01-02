#!/bin/bash
# acceptance-gate.sh — may FIX merge?  Compares it against BASE.
#
#   scripts/acceptance-gate.sh BASE-REF FIX-REF [WORKDIR]
#
# 1. BUILDS.  scripts/build-matrix.sh builds every image at both refs.  A
#    build that succeeds at BASE and fails at FIX fails the gate.  (Images
#    are expected to change; their bytes are not compared here — use
#    build-matrix-compare.sh for a change that claims to be byte-identical.)
# 2. WEB.  FIX's JS-MVM image must boot under node and evaluate (* 6 7).
#    2b: the hosted threading and actor tests on FIX's x64 and AArch64 CLIs
#    (test/run-hosted-threads.sh), and starting a thread on AArch64, twenty
#    times (test/run-thread-start.sh).  2c: layers
#    written by OLDER compilers must still run on each of FIX's eight hosted
#    CLIs (test/pea-old.sh: one 64-bit layer class and one 32-bit one), with a
#    few short tests of what compiled code shares with each back end.
#    2d: the bare-metal ladder (scripts/arch-ladder-gate.sh): 36 small programs
#    booted in QEMU on each of the eight bare architectures, answers read from
#    memory.  Started with the DDCs.  MODUS_GATE_NO_LADDER=1 skips it.
#    2e: eight libraries loaded and used on both refs' x64 CLI
#    (test/libraries.sh): one that works at BASE and not at FIX fails the gate.
#    They are read from this machine's Quicklisp; without one it is not checked.
# 3. CONFORMANCE.  scripts/ansi-sweep.sh runs the upstream ansi-test suite
#    on both refs' x64 CLI.  Pass sets are compared BY TEST NAME.  Every test
#    lost is re-run alone on both binaries: one that passes on FIX the second
#    time is reported as a flake; one that passes on BASE and fails on FIX
#    again fails the gate.  A shard that does not finish at FIX but did at
#    BASE fails it too.
# 4. DDC -- x64, AArch64 and RV32 -- at both refs, in the background from the
#    start (about 14 minutes, so it overlaps 1-3): the self-hosted compiler
#    must rebuild the UEFI x64 image byte-for-byte as SBCL built it
#    (test/run-uefi-ddc.sh), and emit the same Linux/AArch64 image as SBCL
#    from that source (test/run-aarch64-ddc.sh, reusing its modus-sh), and
#    the same Linux/RISC-V 32 image (test/run-riscv32-ddc.sh: a 30-bit target,
#    so a compiler decision taken from the self-hosted compiler's OWN width is
#    visible).  Any failing at FIX fails the gate unless it also fails at BASE
#    (reported, as a build that fails at both refs is).  MODUS_GATE_NO_DDC=1
#    skips all three.
#
# Worktrees, images and transcripts go in WORKDIR (default /var/tmp/modus-gate),
# which is left in place for inspection.  Exit 0 = PASS.  A check that could not
# run (no node, no qemu, a MODUS_GATE_NO_x) does not fail the gate; the verdict
# line names it: "VERDICT: PASS -- NOT CHECKED: web, aarch64 threads".
set -u
BASE_REF=${1:?usage: acceptance-gate.sh BASE-REF FIX-REF [WORKDIR]}
FIX_REF=${2:?usage: acceptance-gate.sh BASE-REF FIX-REF [WORKDIR]}
WORKDIR=${3:-/var/tmp/modus-gate}
# NOT UNDER /tmp: build-matrix.sh runs each build in a namespace that
# bind-mounts a private /tmp, which hides a worktree that lives under /tmp --
# every build then fails in 0 s with "can't cd", at both refs, and the gate
# reports "no x64 CLI at fix".
case "$WORKDIR" in /tmp|/tmp/*)
  echo "acceptance-gate: WORKDIR must not be under /tmp (build-matrix hides it); got $WORKDIR" >&2
  exit 2 ;;
esac
REPO=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$WORKDIR" || exit 2
WORKDIR=$(cd "$WORKDIR" && pwd)
JOBS=${GATE_JOBS:-48}

wt_for() { # ref -> worktree dir (idempotent)
  local dir="$WORKDIR/wt-$(git -C "$REPO" rev-parse --short "$1")"
  [ -d "$dir" ] || git -C "$REPO" worktree add -q --detach "$dir" "$1" >/dev/null || return 1
  # a ref that pins vessel builds its bare-metal images from vessel at THAT commit
  if [ -f "$dir/vessel.pin" ] && [ -x "$dir/scripts/vessel-checkout.sh" ]; then
    "$dir/scripts/vessel-checkout.sh" "$dir" >&2 || return 1
  fi
  echo "$dir"
}

echo "== acceptance gate: base=$BASE_REF fix=$FIX_REF workdir=$WORKDIR =="
# Two image matrices and two sweeps need several GB; a full disk shows up as
# shards dying mid-test (write failed, -28), not as a clear error.
# A run peaks around 4 GB (two image matrices before trimming, then two
# sweeps' trees); GATE_MIN_FREE_GB lowers the 8 GB floor on a tight disk.
free_kb=$(df -Pk "$WORKDIR" | awk 'NR==2 {print $4}')
need_gb=${GATE_MIN_FREE_GB:-8}
if [ "$free_kb" -lt $((need_gb * 1024 * 1024)) ]; then
  echo "VERDICT: NOT RUN (only $((free_kb / 1024)) MB free under $WORKDIR; need $need_gb GB)"; exit 2
fi
BASE_WT=$(wt_for "$BASE_REF") || exit 2
FIX_WT=$(wt_for "$FIX_REF") || exit 2
FAIL=0
# A check that could not run is not a check that passed: the verdict names each one.
SKIPPED=""
skip() { # name reason
  echo "$1: skipped ($2)"; SKIPPED="$SKIPPED${SKIPPED:+, }$1"
}

# ---- 4. DDC, started first: it needs only the two trees --------------------
ddc_start() { # side worktree
  if [ -n "${MODUS_GATE_NO_DDC:-}" ] || [ ! -x "$2/test/run-uefi-ddc.sh" ]; then
    for k in ddc aa64 rv32; do echo "skipped" > "$WORKDIR/$k-$1.verdict"; done; return
  fi
  ( MODUS_DDC_WORK=$WORKDIR/ddc-$1 "$2/test/run-uefi-ddc.sh" > "$WORKDIR/ddc-$1.log" 2>&1
    echo $? > "$WORKDIR/ddc-$1.verdict"
    # The AArch64 and RV32 DDCs reuse that run's modus-sh and dump, and write
    # different files, so they run side by side.
    ( if [ -x "$2/test/run-aarch64-ddc.sh" ]; then
        "$2/test/run-aarch64-ddc.sh" "$WORKDIR/ddc-$1" > "$WORKDIR/aa64-$1.log" 2>&1
        echo $? > "$WORKDIR/aa64-$1.verdict"
      else
        echo "skipped" > "$WORKDIR/aa64-$1.verdict"
      fi ) &
    ( if [ -x "$2/test/run-riscv32-ddc.sh" ]; then
        "$2/test/run-riscv32-ddc.sh" "$WORKDIR/ddc-$1" > "$WORKDIR/rv32-$1.log" 2>&1
        echo $? > "$WORKDIR/rv32-$1.verdict"
      else
        echo "skipped" > "$WORKDIR/rv32-$1.verdict"
      fi ) &
    wait ) &
  echo $! > "$WORKDIR/ddc-$1.pid"
}
rm -f "$WORKDIR"/ddc-*.verdict "$WORKDIR"/aa64-*.verdict "$WORKDIR"/rv32-*.verdict
ddc_start base "$BASE_WT"
ddc_start fix "$FIX_WT"

# ---- 2d. the bare ladder, started here: it too needs only the tree ---------
ladder=
if [ -z "${MODUS_GATE_NO_LADDER:-}" ] && [ -x "$FIX_WT/scripts/arch-ladder-gate.sh" ]; then
  ARCH_LADDER_JOBS=${ARCH_LADDER_JOBS:-16} "$FIX_WT/scripts/arch-ladder-gate.sh" > "$WORKDIR/ladder.log" 2>&1 & ladder=$!
fi

# ---- 1. builds --------------------------------------------------------------
# FIX's harness and list drive both sides: the list names what must build.
echo "-- building every image at both refs --"
"$FIX_WT/scripts/build-matrix.sh" -j "$JOBS" -t "$BASE_WT" "$WORKDIR/mx-base" > "$WORKDIR/mx-base.log" 2>&1 & w1=$!
"$FIX_WT/scripts/build-matrix.sh" -j "$JOBS" -t "$FIX_WT" "$WORKDIR/mx-fix" > "$WORKDIR/mx-fix.log" 2>&1 & w2=$!
wait $w1 $w2
nb=0 nbad=0
for d in "$WORKDIR"/mx-fix/*/; do
  n=$(basename "$d"); rf=$(cat "$d/rc" 2>/dev/null || echo X)
  rb=$(cat "$WORKDIR/mx-base/$n/rc" 2>/dev/null || echo X)
  nb=$((nb + 1))
  if [ "$rf" != 0 ]; then
    if [ "$rb" = 0 ]; then
      echo "  BUILD BROKEN: $n (rc $rf; see $d/build.log)"; nbad=$((nbad + 1)); FAIL=1
    else
      echo "  build fails at both refs: $n (rc base $rb / fix $rf)"
    fi
  fi
done
echo "builds: $nb at fix, $nbad newly broken"

# Keep the build logs and the images the gate still needs; the rest is
# about a gigabyte per side.
for side in mx-base mx-fix; do
  for d in "$WORKDIR/$side"/*/; do
    case $(basename "$d") in x64-cli|x64-cli-module|i386-cli|aarch64-cli|riscv64-cli|arm32-cli|ppc32-cli|riscv32-cli|68k-cli|web) ;; *) rm -rf "$d/tmp" ;; esac
  done
done

CLI_BASE=$WORKDIR/mx-base/x64-cli/tmp/modus
CLI_FIX=$WORKDIR/mx-fix/x64-cli/tmp/modus
if [ ! -x "$CLI_FIX" ]; then echo "VERDICT: FAIL (no x64 CLI at fix)"; exit 1; fi
if [ ! -x "$CLI_BASE" ]; then echo "VERDICT: FAIL (no x64 CLI at base; cannot compare)"; exit 2; fi

# ---- 2. web -------------------------------------------------------------------
WEB=$WORKDIR/mx-fix/web/tmp/modus-web
if [ -z "${MODUS_GATE_NO_WEB:-}" ] && command -v node > /dev/null 2>&1 && [ -s "$WEB" ]; then
  WEBOUT=$( cd "$FIX_WT" && timeout 900 node web/run-node.js --mvmw "$WEB" \
              --no-compile --eval '(print (* 6 7))' --quit 2>&1 )
  if echo "$WEBOUT" | grep -q '^42'; then
    echo "web: BOOT-OK (JS MVM evaluated (* 6 7))"
  else
    echo "web: FAIL — the JS-MVM image did not boot"; FAIL=1
    echo "$WEBOUT" | grep -aE 'FAULT|Error|unknown opcode|relocation' | head -3
  fi
else
  skip web "MODUS_GATE_NO_WEB, no node, or no web image"
fi

# ---- 2e. libraries --------------------------------------------------------------
# ansi-test loads none: bordeaux-threads never finished loading from 508f04ee on, and every
# check here passed.  Seconds, so it comes before the long ones.
if [ -x "$FIX_WT/test/libraries.sh" ]; then
  TMPDIR=$WORKDIR "$FIX_WT/test/libraries.sh" "$CLI_BASE" > "$WORKDIR/libraries-base.log" 2>&1 & l1=$!
  TMPDIR=$WORKDIR "$FIX_WT/test/libraries.sh" "$CLI_FIX" > "$WORKDIR/libraries-fix.log" 2>&1; lrc=$?
  wait $l1
  lbad=$(sed -n 's/^FAIL \([^ ]*\).*/\1/p' "$WORKDIR/libraries-fix.log")
  lnew=""; for l in $lbad; do grep -q "^FAIL $l " "$WORKDIR/libraries-base.log" || lnew="$lnew $l"; done
  if [ $lrc = 77 ]; then skip libraries "$(tail -1 "$WORKDIR/libraries-fix.log")"
  elif [ $lrc = 0 ]; then echo "libraries: PASS ($(tail -1 "$WORKDIR/libraries-fix.log"))"
  elif [ -n "$lbad" ] && [ -z "$lnew" ]; then
    echo "libraries: fail at both refs:" $lbad "(see $WORKDIR/libraries-fix.log)"
  else
    echo "libraries: FAIL:${lnew:- no result} (see $WORKDIR/libraries-fix.log)"; FAIL=1
    grep '^FAIL ' "$WORKDIR/libraries-fix.log" | cut -c1-300
  fi
else
  skip libraries "no test/libraries.sh at fix"
fi

# ---- 2b. threads --------------------------------------------------------------
# ansi-test starts no thread: 96278f52 and 3587e5da each broke actors or the two-thread
# path at every run, on x64 and AArch64, and both passed this gate.  And an AArch64
# release once shipped with MAKE-THREAD crashing two times in three, hence twenty fresh
# processes that start one thread each.  These and 2c run side by side.
threads_check() { # name log command...
  local name=$1 log=$WORKDIR/$2; shift; shift
  if "$@" > "$log" 2>&1; then echo "$name: PASS ($(tail -1 "$log"))"
  else echo "$name: FAIL ($(tail -1 "$log"); see $log)"; fi
}
rm -f "$WORKDIR"/threads-*.verdict
threads_check "x64 threads" x64-threads.log "$FIX_WT/test/run-hosted-threads.sh" "$CLI_FIX" 4 \
  > "$WORKDIR/threads-x64.verdict" & t1=$!
threads_check "x64 console output" x64-console.log "$FIX_WT/test/run-console-output.sh" "$CLI_FIX" \
  > "$WORKDIR/threads-console.verdict" & t4=$!
A64=$(find "$WORKDIR/mx-fix/aarch64-cli/tmp" -maxdepth 1 -type f -name 'modus*' -perm -u+x 2>/dev/null | head -1)
t2= t3=
if [ -n "$A64" ] && command -v qemu-aarch64-static > /dev/null 2>&1; then
  threads_check "aarch64 thread start" a64-start.log "$FIX_WT/test/run-thread-start.sh" "$A64" 20 qemu-aarch64-static \
    > "$WORKDIR/threads-a64-start.verdict" & t2=$!
  threads_check "aarch64 threads" a64-threads.log "$FIX_WT/test/run-hosted-threads.sh" "$A64" 2 qemu-aarch64-static \
    > "$WORKDIR/threads-a64.verdict" & t3=$!
else
  skip "aarch64 threads" "no aarch64 CLI, or no qemu-aarch64-static"
fi

# ---- 2c. layers from older compilers --------------------------------------------
# A published pea is used by every later compiler that has what it names, so a change
# of what compiled code MEANS must show here (test/pea-old.sh says what to do then).
old_tests() { # command class
  local t tests="division-by-zero loop-rotation fp-region-portable vector-locals shared-constants string-hash static-vector interp-lambda-in-list interp-closure-identity runtime-ops condition-survives-signalling undefined-names lazy-lambdas fasl-progn packed-defuns setq-cons-self gc-in-flight gc-cards return-from-argument narrow-strings install-entries mv-extras-gc values-limit unwind-protect-values interp-marker-arg big-alloc-after-gc lazy-lambdas-threads closure-many-captures sha256-blocks toplevel-loops translate-in-translate big-module setf-undefined cl-generic-methods adjust-array-displaced reader-runs item-scan inplace-gc-stress room-census let-unwind let-star-width slow-ops uninterned-globals dynb-unbound class-of-common function-identity let-special-calls generic-function-identity class-of-class generic-function-class hash-function-tables custom-hash-table-test funcallable-instance-dispatch setf-expander-once bit-raster-apply shared-name-lists redefine-kernel-callers defun-over-macro struct-ctor-order gc-file-pages progn-in-order far-labels special-by-name thread-specials subtypep-widths condition-ancestry apply-spread return-crosses gf-cache-refill gf-worker-cache errors-in-threads macro-function-names position-eq-list find-package-memo gc-budget function-arity-index gc-lists-packed struct-accessor-tables char-compare-calls known-calls array-past-2-24 read-after-package-change lazy-lambdas-coroutines typep-classes optimize-speed key-declarations declared-parameters table-iterators apply-shapes table-keys declared-variables value-counts macroexpand-places local-macros float-types many-functions redefine-eql-method method-combination-order clos-caches vr-spilled-temps bignum-kernel list-search-and-streams"
  [ "$2" = 64 ] && tests="$tests u32-vector f64-vector"
  tests="$tests bytecode-dropped"
  tests="$tests load-peak"
  tests="$tests scratch-outside-heap"
  # each compiled, then replayed from a compile cache that was empty: in the account's own, which
  # of the two was tested depended on what had run before
  # and a TMPDIR of its own: (RANDOM n) starts out the same in every process, so the file names
  # tests make with it are the same on all the images that run here side by side
  local cache r=0 pass; cache=$(mktemp -d "$WORKDIR/fasl.XXXXXX")
  for t in $tests; do
    [ -f "$FIX_WT/test/$t.lisp" ] || continue
    for pass in compiled replayed; do
      echo "-- $t, $pass"
      TMPDIR=$cache MODUS_FASL_DIR=$cache/ timeout 300 $1 --non-interactive --load "$FIX_WT/test/$t.lisp" < /dev/null ||
        { echo "FAILED: $t, $pass"; r=1; break 2; }
    done
  done
  rm -rf "$cache"; return $r
}
heap_sizes() { # image command: an in-place heap of no round size is compacted to its end
  local s
  [ -f "$FIX_WT/test/ppc-inplace-heap-sizes.lisp" ] || return 0
  for s in 8 10 12 20; do
    HEAP_MB=$s timeout 300 $1 --dynamic-space-size $s --non-interactive \
      --load "$FIX_WT/test/ppc-inplace-heap-sizes.lisp" < /dev/null 2>&1 | grep "vectors: PASS" ||
      { echo "FAILED: ppc-inplace-heap-sizes, $s MB"; return 1; }
  done
}
old_peas() { # name image-dir runner class
  local img; img=$(find "$WORKDIR/mx-fix/$2/tmp" -maxdepth 1 -type f -name 'modus*' -perm -u+x 2>/dev/null | head -1)
  if [ -z "$img" ] || { [ -n "$3" ] && ! command -v "$3" > /dev/null 2>&1; }; then
    echo "old peas $1: skipped (no $2, or no $3)" > "$WORKDIR/old-$1.verdict"; return
  fi
  if TMPDIR=$WORKDIR timeout 900 "$FIX_WT/test/pea-old.sh" "$3 $img" "$4" > "$WORKDIR/old-$1.log" 2>&1 < /dev/null &&
     old_tests "$3 $img" "$4" >> "$WORKDIR/old-$1.log" 2>&1 &&
     { [[ "$1" != ppc32 && "$1" != arm32 && "$1" != riscv32 && "$1" != i386 && "$1" != 68k ]] || heap_sizes "$3 $img" >> "$WORKDIR/old-$1.log" 2>&1; } &&
     { [ ! -f "$FIX_WT/test/heap-exhausted.sh" ] ||
       "$FIX_WT/test/heap-exhausted.sh" "$3 $img" >> "$WORKDIR/old-$1.log" 2>&1; } &&
     # the surfaces from a pea, on the images that need no emulator
     { [ -n "$3" ] || [ ! -f "$FIX_WT/test/pea-surfaces.sh" ] ||
       TMPDIR=$WORKDIR timeout 300 "$FIX_WT/test/pea-surfaces.sh" "$img" >> "$WORKDIR/old-$1.log" 2>&1; }; then
    echo "old peas $1: $(grep '^PASS (' "$WORKDIR/old-$1.log")" > "$WORKDIR/old-$1.verdict"
  else
    echo "old peas $1: FAIL (see $WORKDIR/old-$1.log)" > "$WORKDIR/old-$1.verdict"
  fi
}
rm -f "$WORKDIR"/old-*.verdict
if [ -x "$FIX_WT/test/pea-old.sh" ]; then
  ps=
  while read -r n q c; do
    [ "$q" = - ] && q=
    old_peas "$n" "$n-cli" "$q" "$c" & ps="$ps $!"
  done <<'EOF'
x64 - 64
aarch64 qemu-aarch64-static 64
riscv64 qemu-riscv64-static 64
i386 - i386
arm32 qemu-arm-static i386
ppc32 qemu-ppc-static i386
riscv32 qemu-riscv32-static i386
68k qemu-m68k-static i386
EOF
  wait $ps
  for v in "$WORKDIR"/old-*.verdict; do
    case $(cat "$v") in
      *": skipped ("*) l=$(cat "$v"); l2=${l#*: skipped (}; skip "${l%%: skipped*}" "${l2%)}" ;;
      *) cat "$v" ;;
    esac
  done
  ! grep -q FAIL "$WORKDIR"/old-*.verdict || FAIL=1
else
  skip "old peas" "no test/pea-old.sh at fix"
fi
# the image whose compiler is a module: what it runs without it, and with it once it is loaded
MOD=$WORKDIR/mx-fix/x64-cli-module/tmp
if [ -x "$MOD/modus" ] && [ -x "$FIX_WT/test/compiler-module.sh" ]; then
  TMPDIR=$WORKDIR threads_check "x64 compiler module" x64-module.log "$FIX_WT/test/compiler-module.sh" "$CLI_FIX" "$MOD/modus" "$MOD/compiler.lisp" \
    > "$WORKDIR/threads-module.verdict"
fi
wait $t1 $t4 $t2 $t3
cat "$WORKDIR"/threads-*.verdict
! grep -q FAIL "$WORKDIR"/threads-*.verdict || FAIL=1

# ---- 2d. the ladder's verdict -------------------------------------------------
if [ -z "$ladder" ]; then
  skip "bare ladder" "MODUS_GATE_NO_LADDER, or no script for it at fix"
elif wait "$ladder"; then
  echo "bare ladder: PASS ($(grep '^ladder: ' "$WORKDIR/ladder.log"))"
  # a cell that did not run (no qemu-system-*) is not one that passed
  la=$(awk '$3 == "SKIP" {print $2}' "$WORKDIR/ladder.log" | sort -u | tr '\n' ' ')
  [ -z "$la" ] || skip "bare ladder on ${la% }" "see $WORKDIR/ladder.log"
else
  echo "bare ladder: FAIL (see $WORKDIR/ladder.log)"; FAIL=1
  awk '/^GATE BROKEN/ || ($1 ~ /^[a-z][0-9]+-/ && $3 != "PASS" && $3 != "SKIP")' "$WORKDIR/ladder.log" | head -8
fi

# ---- 3. conformance -----------------------------------------------------------
echo "-- upstream ansi-test sweep on both CLIs --"
SWEEP=$FIX_WT/scripts/ansi-sweep.sh
"$SWEEP" "$CLI_BASE" "$WORKDIR/sw-base" > /dev/null 2>&1 & w1=$!
"$SWEEP" "$CLI_FIX" "$WORKDIR/sw-fix" > /dev/null 2>&1 & w2=$!
wait $w1 $w2
for side in base fix; do
  if [ ! -s "$WORKDIR/sw-$side/summary" ] || [ ! -s "$WORKDIR/sw-$side/pass" ]; then
    echo "VERDICT: FAIL (the $side sweep produced no results; see $WORKDIR/sw-$side)"; exit 1
  fi
done
echo "base: $(head -1 "$WORKDIR/sw-base/summary")"
echo "fix:  $(head -1 "$WORKDIR/sw-fix/summary")"
# A base that did not run most of the suite is no baseline: the comparison
# would only see the tests both sides happened to reach.
floor=${GATE_MIN_PASSED:-20000}
for side in base fix; do
  np=$(wc -l < "$WORKDIR/sw-$side/pass")
  if [ "$np" -lt "$floor" ]; then
    echo "VERDICT: FAIL ($side passed only $np tests, below $floor; see $WORKDIR/sw-$side/summary)"; exit 1
  fi
done
inc_b=$(grep -c "^INCOMPLETE" "$WORKDIR/sw-base/summary")
inc_f=$(grep -c "^INCOMPLETE" "$WORKDIR/sw-fix/summary")
if [ "$inc_f" -gt "$inc_b" ]; then
  echo "unfinished shards: $inc_b -> $inc_f"; grep "^INCOMPLETE" "$WORKDIR/sw-fix/summary"; FAIL=1
fi
comm -23 "$WORKDIR/sw-base/pass" "$WORKDIR/sw-fix/pass" > "$WORKDIR/lost"
comm -13 "$WORKDIR/sw-base/pass" "$WORKDIR/sw-fix/pass" > "$WORKDIR/gained"
echo "lost=$(wc -l < "$WORKDIR/lost") gained=$(wc -l < "$WORKDIR/gained")"
if [ -s "$WORKDIR/lost" ]; then
  echo "-- re-running the lost tests alone on both CLIs --"
  "$SWEEP" "$CLI_BASE" "$WORKDIR/re-base" "$WORKDIR/lost" > /dev/null 2>&1 & w1=$!
  "$SWEEP" "$CLI_FIX" "$WORKDIR/re-fix" "$WORKDIR/lost" > /dev/null 2>&1 & w2=$!
  wait $w1 $w2
  # lost for real: passes on base again and fails on fix again
  comm -12 "$WORKDIR/re-base/pass" "$WORKDIR/re-fix/fail" > "$WORKDIR/lost-real"
  comm -23 "$WORKDIR/lost" "$WORKDIR/lost-real" > "$WORKDIR/lost-flaky"
  [ -s "$WORKDIR/lost-flaky" ] && echo "flaky (passed on re-run): $(tr '\n' ' ' < "$WORKDIR/lost-flaky")"
  if [ -s "$WORKDIR/lost-real" ]; then
    echo "LOST: $(tr '\n' ' ' < "$WORKDIR/lost-real")"; FAIL=1
  fi
fi
[ -s "$WORKDIR/gained" ] && echo "gained: $(tr '\n' ' ' < "$WORKDIR/gained" | cut -c1-600)"

# ---- 4. DDC verdicts --------------------------------------------------------
for side in base fix; do
  [ -s "$WORKDIR/ddc-$side.pid" ] && while kill -0 "$(cat "$WORKDIR/ddc-$side.pid")" 2>/dev/null; do sleep 5; done
done
ddc_verdict() { # kind label
  local b f
  b=$(cat "$WORKDIR/$1-base.verdict" 2>/dev/null || echo X)
  f=$(cat "$WORKDIR/$1-fix.verdict" 2>/dev/null || echo X)
  if [ "$f" = skipped ]; then
    skip "$2" "MODUS_GATE_NO_DDC, or no script for it at fix"
  elif [ "$f" = 0 ]; then
    echo "$2: PASS"
  elif [ "$b" = 0 ] || [ "$b" = skipped ]; then
    echo "$2: FAIL at fix, $([ "$b" = 0 ] && echo PASS || echo not run) at base (see $WORKDIR/$1-fix.log)"; FAIL=1
    grep -a "DIFF\|FAIL" "$WORKDIR/$1-fix.log" | head -3
  else
    echo "$2: fails at both refs (base $b / fix $f; see $WORKDIR/$1-fix.log)"
  fi
}
ddc_verdict ddc "ddc x64 (UEFI image)"
ddc_verdict aa64 "ddc aarch64 (Linux image)"
ddc_verdict rv32 "ddc riscv32 (Linux image, 30-bit target)"

NOTRUN=${SKIPPED:+ -- NOT CHECKED: $SKIPPED}
if [ $FAIL -eq 0 ]; then echo "VERDICT: PASS$NOTRUN"; exit 0; else echo "VERDICT: FAIL$NOTRUN"; exit 1; fi
