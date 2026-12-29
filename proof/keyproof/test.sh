#!/bin/bash
# test.sh WORKDIR [BUILDER_DIR] -- is the claim about the crypto block of proof/keyproof/ proved, of the released bytes, and about
# something?  Needs elan's lake on PATH (Lean 4.36, no Mathlib; leanexport and nanoda_bin come with the toolchain), GNU objdump and
# gcc, a CPU with AES-NI, PCLMULQDQ and SSE4.1, and Python's `cryptography'.  Works on copies of proof/keyproof/lean in WORKDIR.
# BUILDER_DIR: where release 20261228's builder.blob and builder.blob.shim.lst are.
#   N=40       messages for sim.py;  CPUN=2000   random cases a form for cpucheck.py
#   MUTANTS=0  skip the five rebuilds of the proof on the controls' bytes (they run at once, each about as long as the proof's build)
set -u
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "${1:?usage: test.sh WORKDIR [BUILDER_DIR]}"; W=$(cd "$1" && pwd); B=${2:-/mnt/data-fast/claude/round-next2/builder}
fail=0; ok(){ echo "PASS $*"; }; no(){ echo "FAIL $*"; fail=1; }
python3 "$here/mkblock.py" "$B/builder.blob" "$B/builder.blob.shim.lst" "$W/Block.lean" && cmp "$W/Block.lean" "$here/lean/Keyproof/Block.lean" \
  && ok "Block.lean is the released blob's bytes [0xA000, 0xA5C0)" || no "Block.lean"
rm -rf "$W/lean"; mkdir -p "$W/lean" && cp -r "$here/lean"/. "$W/lean/" && rm -rf "$W/lean/.lake"
start=$(date +%s)
(cd "$W/lean" && lake build) > "$W/lake.log" 2>&1 && ok "Lean checks the proof, the model and Possible.lean ($(( $(date +%s) - start )) s)" \
  || no "lake build ($W/lake.log)"
[ "$(grep -c "declaration uses .sorry." "$W/lake.log")" = 0 ] && ok "no declaration uses sorry" || no "sorry ($W/lake.log)"
! grep -rqwE "native_decide|bv_decide|axiom|sorry" "$W/lean/Keyproof" && ok "no native_decide, bv_decide, axiom or sorry in Keyproof/" \
  || no "native_decide, bv_decide, axiom or sorry in $W/lean/Keyproof"
printf '%s\n' 'import Keyproof' 'open Keyproof' '#print axioms entry_possible' '#print axioms twins_possible' '#print axioms keyproof' > "$W/lean/Axioms.lean"
(cd "$W/lean" && lake env lean Axioms.lean) > "$W/axioms" 2>&1
grep -q "'Keyproof.entry_possible' depends on axioms: \[propext\(, Classical.choice\)\?, Quot.sound\]" "$W/axioms" \
  && grep -q "'Keyproof.twins_possible' depends on axioms: \[propext\(, Classical.choice\)\?, Quot.sound\]" "$W/axioms" \
  && grep -qx "'Keyproof.keyproof' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$W/axioms" \
  && ok "keyproof, entry_possible, twins_possible rest on Lean's three standard axioms and nothing else" || no "axioms ($W/axioms)"
# nanoda, a checker of Lean's proofs written by others (github.com/ammkrn/nanoda_lib), as proof/stage0/test/proof.sh runs it: the
# theorem and everything it rests on, written out by leanexport and checked again from nothing, the three axioms allowed and no other
lbin=$(cd "$W/lean" && lake env lean --print-prefix)/bin
(cd "$W/lean" && lake env "${LEANEXPORT:-$lbin/leanexport}" Keyproof.Proved -- Keyproof.keyproof) > "$W/keyproof.export" 2> "$W/export.log"
nanoda(){ # AXIOMS LOG.  num_threads 0: in the main thread, whose stack `ulimit' sets
  printf '{"export_file_path": "%s", "permitted_axioms": [%s], "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "num_threads": 0, "pp_declars": ["Keyproof.keyproof"], "pp_to_stdout": true, "print_success_message": true}\n' \
    "$W/keyproof.export" "$1" > "$W/nanoda.json"
  ( ulimit -s unlimited && "${NANODA:-$lbin/nanoda_bin}" "$W/nanoda.json" ) > "$2" 2>&1
}
[ -s "$W/keyproof.export" ] && nanoda '"propext", "Classical.choice", "Quot.sound"' "$W/nanoda.log" \
  && grep -q "theorem Keyproof.keyproof : Keyproof.Claim Keyproof.Block.bytes" "$W/nanoda.log" \
  && ok "nanoda checks keyproof : Claim Block.bytes ($(grep -i "checked" "$W/nanoda.log" | tail -1))" || no "nanoda ($W/nanoda.log)"
nanoda '"propext", "Quot.sound"' "$W/nanoda-control.log" && no "nanoda took an axiom it was not allowed" \
  || ok "nanoda refuses it with Classical.choice not allowed"
rm -f "$W/keyproof.export"
bin=$W/lean/.lake/build/bin
python3 "$here/decodecheck.py" "$bin/decodecheck" "$here/lean/Keyproof/Block.lean" > "$W/decodecheck.log" 2>&1 && ok "$(tail -1 "$W/decodecheck.log" | cut -d" " -f2-)" || no "decodecheck ($W/decodecheck.log)"
python3 "$here/cpucheck.py" "$W/cpu" "$bin/cpucheck" "${CPUN:-2000}" > "$W/cpucheck.log" 2>&1 && ok "$(tail -1 "$W/cpucheck.log" | cut -d" " -f2-)" || no "cpucheck ($W/cpucheck.log)"
python3 "$here/sim.py" "$bin/simulate" "${N:-40}" > "$W/sim.log" 2>&1 && ok "$(tail -1 "$W/sim.log" | cut -d" " -f2-)" || no "sim ($W/sim.log)"
"$bin/controls" > "$W/controls.log" 2>&1 && ok "controls: $(grep -c ^PASS "$W/controls.log") checks ($W/controls.log)" || no "controls ($W/controls.log)"
# The proof on each control's bytes must fail, and where the change is.  mkmutant.py makes the bytes and `starts', mkdecoded.py the
# decoding lemmas for them, so that what fails is the proof of what the code does, not merely the lemma that reads the old bytes.
if [ "${MUTANTS:-1}" != 0 ]; then
  mut(){ # NAME
    local D=$W/mut-$1; rm -rf "$D"; mkdir -p "$D"; cp -r "$here/lean"/. "$D/"; rm -rf "$D/.lake"
    python3 "$here/mkmutant.py" "$1" "$here/lean/Keyproof/Block.lean" "$D/Keyproof/Block.lean" &&
      (cd "$D" && lake build decodecheck && python3 "$here/mkdecoded.py" .lake/build/bin/decodecheck Keyproof/Block.lean Keyproof/Proof/Decoded.lean \
        && lake build Keyproof.Proved) > "$D/build.log" 2>&1
  }
  for m in old-count h-to-stack erase-half no-wipe short-scan; do mut "$m" & done; wait
  while read -r m where; do
    first=$(grep -E "^error: Keyproof/" "$W/mut-$m/build.log" | head -1 | cut -c8-)
    if [ -z "$first" ]; then no "$m: the proof does not fail ($W/mut-$m/build.log)"
    elif echo "$first" | grep -qE "^Keyproof/Proof/$where"; then ok "$m: the proof fails at $(echo "$first" | cut -d: -f1-2)"
    else no "$m: the proof fails, but not in $where: $first"; fi
  done < "$here/mutants.txt"
fi
[ $fail = 0 ] && echo PASS || { echo FAIL; exit 1; }
