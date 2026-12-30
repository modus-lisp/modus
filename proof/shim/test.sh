#!/bin/bash
# test.sh WORKDIR [BUILDER_DIR] -- is the claim about the entry shim (proof/shim/) a claim about the released bytes, proved (but
# HostIndependent), true of their ordinary runs, and false of changed ones?  Needs elan's lake on PATH (Lean 4.36; leanexport and
# nanoda_bin come with the toolchain), GNU objdump and gcc, Python 3, and about 3 GB of RAM for each of the simulations, thirteen of
# which run at once (about 70 minutes; stoptail about 120).  Works on a copy of proof/ in WORKDIR.  BUILDER_DIR: where release
# 20261228's builder.blob, builder.blob.shim.lst and stage0.rom are.
#   SIM=0  skip the simulations;  CPUN=2000  random cases a form for cpucheck.py
#   MUTANTS=0  skip the eight rebuilds of the proof on the mutants' bytes (they run at once, each about as long as the proof's build)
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
hl=$(grep -n "^theorem hostIndependent : HostIndependent := sorry" "$L/Shim/Proved.lean" | cut -d: -f1)
[ "$(grep -c "declaration uses .sorry." "$W/lake.log")" = 1 ] && grep -q "Shim/Proved.lean:$hl:8: declaration uses .sorry." "$W/lake.log" \
  && ok "only HostIndependent is not proved: the one sorry, in Proved.lean" || no "sorry other than HostIndependent's ($W/lake.log)"
! grep -rqwE "native_decide|bv_decide|axiom" "$L/Shim" && ok "no native_decide, bv_decide or axiom in Shim/" || no "native_decide, bv_decide or axiom in Shim/"
printf '%s\n' 'import Shim' 'open Shim' '#print axioms block_is_keyproofs' '#print axioms gates_in_image' \
  '#print axioms reaches' '#print axioms stops' '#print axioms keysStay' '#print axioms hands' > "$L/Axioms.lean"
(cd "$L" && lake env lean Axioms.lean) > "$W/axioms" 2>&1
grep -q "'Shim.block_is_keyproofs' depends on axioms: \[propext\(, Classical.choice\)\?, Quot.sound\]\|'Shim.block_is_keyproofs' does not depend on any axioms" "$W/axioms" \
  && grep -q "'Shim.gates_in_image' depends on axioms: \[propext\(, Classical.choice\)\?, Quot.sound\]\|'Shim.gates_in_image' does not depend on any axioms" "$W/axioms" \
  && ok "Possible.lean's facts are proved, from Lean's standard axioms at most" || no "axioms ($W/axioms)"
for t in reaches stops keysStay hands; do
  grep -qx "'Shim.$t' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$W/axioms" \
    && ok "Shim.$t rests on Lean's three standard axioms and nothing else" || no "axioms of Shim.$t ($W/axioms)"
done
# nanoda, a checker of Lean's proofs written by others (github.com/ammkrn/nanoda_lib), as proof/stage0/test/proof.sh runs it: the
# four theorems and everything they rest on, written out by leanexport and checked again from nothing, the three axioms allowed
lbin=$(cd "$L" && lake env lean --print-prefix)/bin
(cd "$L" && lake env "${LEANEXPORT:-$lbin/leanexport}" Shim.Proved -- Shim.reaches Shim.stops Shim.keysStay Shim.hands) > "$W/shim.export" 2> "$W/export.log"
nanoda(){ # AXIOMS LOG.  num_threads 0: in the main thread, whose stack `ulimit' sets
  printf '{"export_file_path": "%s", "permitted_axioms": [%s], "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "num_threads": 0, "pp_declars": ["Shim.reaches", "Shim.stops", "Shim.keysStay", "Shim.hands"], "pp_to_stdout": true, "print_success_message": true}\n' \
    "$W/shim.export" "$1" > "$W/nanoda.json"
  ( ulimit -s unlimited && "${NANODA:-$lbin/nanoda_bin}" "$W/nanoda.json" ) > "$2" 2>&1
}
[ -s "$W/shim.export" ] && nanoda '"propext", "Classical.choice", "Quot.sound"' "$W/nanoda.log" \
  && grep -q "theorem Shim.reaches : Shim.Reaches" "$W/nanoda.log" && grep -q "theorem Shim.stops : Shim.Stops" "$W/nanoda.log" \
  && grep -q "theorem Shim.keysStay : Shim.KeysStay" "$W/nanoda.log" && grep -q "theorem Shim.hands : Shim.Hands" "$W/nanoda.log" \
  && ok "nanoda checks reaches, stops, keysStay, hands ($(grep -i "checked" "$W/nanoda.log" | tail -1))" || no "nanoda ($W/nanoda.log)"
nanoda '"propext", "Quot.sound"' "$W/nanoda-control.log" && no "nanoda took an axiom it was not allowed" \
  || ok "nanoda refuses it with Classical.choice not allowed"
rm -f "$W/shim.export"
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
if [ "${MUTANTS:-1}" != 0 ]; then
  # the proof rebuilt on each mutant's bytes must fail, and where the change is.  stopgen/mkmut.py makes Bytes.lean the mutant's, and
  # Decoded.lean is made again from them (the decoder's reading of the mutant's own instructions), so what fails is the lemma whose
  # claim the change breaks: the step of the changed instruction, in the file the list below names
  mut(){ d=$W/mut-$1; rm -rf "$d"; mkdir -p "$d"; for p in stage0 keyproof shim; do mkdir -p "$d/$p"; cp -r "$W/proof/$p/lean" "$d/$p/"; done
    python3 "$here/stopgen/mkmut.py" "$d" "$1" "$B/builder.blob" > "$W/mut-$1.log" 2>&1
    (cd "$d/shim/lean" && lake build decodecheck) >> "$W/mut-$1.log" 2>&1
    python3 "$here/mkdecoded.py" "$d/shim/lean/.lake/build/bin/decodecheck" "$d/blob" "$d/shim/lean/Shim/Proof/Decoded.lean" >> "$W/mut-$1.log" 2>&1
    (cd "$d/shim/lean" && lake build Shim.Proved) >> "$W/mut-$1.log" 2>&1; echo "exit $?" >> "$W/mut-$1.log"; }
  for m in twice returns shared nozero orig copy-msg nosse smash; do mut $m & done
  wait
  while read -r m where; do
    [ "$(tail -1 "$W/mut-$m.log")" != "exit 0" ] && grep -q "^error: $where:" "$W/mut-$m.log" \
      && ok "the proof fails on mutant $m, in $where" || no "mutant $m: the proof does not fail in $where ($W/mut-$m.log)"
    rm -rf "$W/mut-$m"
  done <<'MUT'
twice Shim/Proof/A3a.lean
returns Shim/Proof/Stop/Stub.lean
shared Shim/Proof/A1f.lean
nozero Shim/Proof/A3b.lean
orig Shim/Proof/A1b.lean
copy-msg Shim/Proof/A1b.lean
nosse Shim/Proof/A1.lean
smash Shim/Proof/A3a.lean
MUT
fi
[ $fail = 0 ] && echo PASS || { echo FAIL; exit 1; }
