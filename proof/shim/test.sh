#!/bin/bash
# test.sh WORKDIR [BUILDER_DIR] -- is the claim about the entry shim (proof/shim/) a claim about the released bytes, true of their
# ordinary runs, and false of changed ones?  The proof is not written: this checks the statement.  Needs elan's lake on PATH (Lean
# 4.36), GNU objdump and gcc, Python 3, and about 3 GB of RAM for each of the simulations, thirteen of which run at once (about 70
# minutes; stoptail about 120).  Works on a copy of proof/ in WORKDIR.  BUILDER_DIR: where release 20261228's builder.blob, builder.blob.shim.lst and
# stage0.rom are.
#   SIM=0  skip the simulations;  CPUN=2000  random cases a form for cpucheck.py
set -u
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "${1:?usage: test.sh WORKDIR [BUILDER_DIR]}"; W=$(cd "$1" && pwd); B=${2:-/mnt/data-fast/claude/round-next2/builder}
fail=0; ok(){ echo "PASS $*"; }; no(){ echo "FAIL $*"; fail=1; }
python3 "$here/mkbytes.py" "$B/builder.blob" "$B/builder.blob.shim.lst" "$here/../keyproof/lean/Keyproof/Block.lean" "$W/Bytes.lean" \
  && cmp "$W/Bytes.lean" "$here/lean/Shim/Bytes.lean" && ok "Bytes.lean is the released blob's [0, 0xB000)" || no "Bytes.lean"
rm -rf "$W/proof"; mkdir -p "$W/proof" && for d in stage0 keyproof shim; do mkdir -p "$W/proof/$d"; cp -r "$here/../$d/lean" "$W/proof/$d/"; done
find "$W/proof" -name .lake -prune -exec rm -rf {} +
L=$W/proof/shim/lean
start=$(date +%s)
(cd "$L" && lake build) > "$W/lake.log" 2>&1 && ok "Lean checks the statement, the model and the programs ($(( $(date +%s) - start )) s)" \
  || no "lake build ($W/lake.log)"
n=$(grep -c "^warning: Shim/.*declaration uses .sorry." "$W/lake.log")
[ "$n" = 5 ] && grep -q "Shim/Proved.lean:13:8: declaration uses .sorry." "$W/lake.log" && [ "$(grep "declaration uses .sorry." "$W/lake.log" | grep -vc "Shim/Proved.lean")" = 0 ] \
  && ok "the proof is missing, and only there: the five parts of Proved.lean use sorry" || no "sorry outside Proved.lean ($W/lake.log)"
! grep -rqwE "native_decide|bv_decide|axiom" "$L/Shim" && ok "no native_decide, bv_decide or axiom in Shim/" || no "native_decide, bv_decide or axiom in Shim/"
printf '%s\n' 'import Shim' 'open Shim' '#print axioms block_is_keyproofs' '#print axioms gates_in_image' > "$L/Axioms.lean"
(cd "$L" && lake env lean Axioms.lean) > "$W/axioms" 2>&1
grep -q "'Shim.block_is_keyproofs' depends on axioms: \[propext\(, Classical.choice\)\?, Quot.sound\]\|'Shim.block_is_keyproofs' does not depend on any axioms" "$W/axioms" \
  && grep -q "'Shim.gates_in_image' depends on axioms: \[propext\(, Classical.choice\)\?, Quot.sound\]\|'Shim.gates_in_image' does not depend on any axioms" "$W/axioms" \
  && ok "Possible.lean's facts are proved, from Lean's standard axioms at most" || no "axioms ($W/axioms)"
bin=$L/.lake/build/bin
python3 "$here/mkdecoded.py" "$bin/decodecheck" "$B/builder.blob" "$W/Decoded.lean" > /dev/null && cmp "$W/Decoded.lean" "$here/lean/Shim/Proof/Decoded.lean" \
  && ok "Proof/Decoded.lean is the decoder's reading of the released bytes, both copies" || no "Proof/Decoded.lean"
python3 "$here/decodecheck.py" "$bin/decodecheck" "$B/builder.blob" > "$W/decodecheck.log" 2>&1 && ok "$(tail -1 "$W/decodecheck.log" | cut -d" " -f2-)" || no "decodecheck ($W/decodecheck.log)"
python3 "$here/cpucheck.py" "$W/cpu" "$bin/cpucheck" "${CPUN:-2000}" > "$W/cpucheck.log" 2>&1 && ok "$(tail -1 "$W/cpucheck.log" | cut -d" " -f2-)" || no "cpucheck ($W/cpucheck.log)"
if [ "${SIM:-1}" != 0 ]; then
  sim(){ "$bin/simulate" "$B/builder.blob" "$B/stage0.rom" "$@" > "$W/sim-$(echo "$*" | tr ' ' -).log" 2>&1; echo "exit $?" >> "$W/sim-$(echo "$*" | tr ' ' -).log"; }
  sim run & sim run-b & sim stop & sim stoptail & sim refuse & sim runmut nozero & sim runmut copy-msg & sim runmut smash &
  for m in twice returns shared orig nosse; do sim mutant $m & done
  wait
  r(){ tail -1 "$W/sim-$1.log"; }
  [ "$(r run)" = "exit 0" ] && ok "simulate run: $(grep -c '^ok' "$W/sim-run.log") checks of the run to the kernel ($(head -1 "$W/sim-run.log"))" || no "simulate run ($W/sim-run.log)"
  [ "$(r run-b)" = "exit 0" ] && [ "$(grep ^digest "$W/sim-run.log")" = "$(grep ^digest "$W/sim-run-b.log")" ] && [ -n "$(grep ^digest "$W/sim-run.log")" ] \
    && ok "simulate run-b: other keys, the same run but for the two secret pages (the twins' digest)" || no "the twins ($W/sim-run-b.log)"
  for c in stop stoptail refuse; do [ "$(r $c)" = "exit 0" ] && ok "simulate $c: $(grep -c '^ok' "$W/sim-$c.log") checks" || no "simulate $c ($W/sim-$c.log)"; done
  for m in runmut-nozero runmut-copy-msg runmut-smash mutant-twice mutant-returns mutant-shared mutant-orig mutant-nosse; do
    [ "$(r $m)" = "exit 0" ] && ok "$m breaks the claim: $(grep -E '^(FAIL|stuck|[0-9]+ steps;|event)' "$W/sim-$m.log" | head -2 | tr '\n' ' ')" \
      || no "$m does not break the claim ($W/sim-$m.log)"
  done
fi
[ $fail = 0 ] && echo PASS || { echo FAIL; exit 1; }
