#!/bin/bash
# test.sh WORKDIR [BUILDER_DIR] -- is the statement about the crypto block of proof/keyproof/ about the released bytes, and about
# something?  (Not: is it proved.  It is not yet: Keyproof/Proved.lean says `sorry'.)  Needs elan's lake on PATH (Lean 4.36, no
# Mathlib), GNU objdump and gcc, a CPU with AES-NI, PCLMULQDQ and SSE4.1, and Python's `cryptography'.  Works on a copy of
# proof/keyproof/lean in WORKDIR.  BUILDER_DIR: where release 20261228's builder.blob and builder.blob.shim.lst are.
#   N=40       messages for sim.py;  CPUN=2000   random cases a form for cpucheck.py
set -u
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "${1:?usage: test.sh WORKDIR [BUILDER_DIR]}"; W=$(cd "$1" && pwd); B=${2:-/mnt/data-fast/claude/round-next2/builder}
fail=0; ok(){ echo "PASS $*"; }; no(){ echo "FAIL $*"; fail=1; }
python3 "$here/mkblock.py" "$B/builder.blob" "$B/builder.blob.shim.lst" "$W/Block.lean" && cmp "$W/Block.lean" "$here/lean/Keyproof/Block.lean" \
  && ok "Block.lean is the released blob's bytes [0xA000, 0xA5C0)" || no "Block.lean"
rm -rf "$W/lean/Keyproof"; mkdir -p "$W/lean" && cp -r "$here/lean"/. "$W/lean/"
(cd "$W/lean" && lake build) > "$W/lake.log" 2>&1 && ok "Lean checks the statement, the model and Possible.lean" || no "lake build ($W/lake.log)"
# the one `sorry' is the claim's, in Proved.lean
[ "$(grep -c "declaration uses .sorry." "$W/lake.log")" = 1 ] && grep -q "Proved.lean:.*declaration uses .sorry." "$W/lake.log" \
  && ok "the only sorry is the claim's (Proved.lean)" || no "sorry elsewhere ($W/lake.log)"
printf '%s\n' 'import Keyproof' 'open Keyproof' '#print axioms entry_possible' '#print axioms twins_possible' '#print axioms keyproof' > "$W/lean/Axioms.lean"
(cd "$W/lean" && lake env lean Axioms.lean) > "$W/axioms" 2>&1
grep -q "'Keyproof.entry_possible' depends on axioms: \[propext\(, Classical.choice\)\?, Quot.sound\]" "$W/axioms" \
  && grep -q "'Keyproof.twins_possible' depends on axioms: \[propext\(, Classical.choice\)\?, Quot.sound\]" "$W/axioms" \
  && grep -q "'Keyproof.keyproof' depends on axioms: .*sorryAx" "$W/axioms" \
  && ok "entry_possible, twins_possible from the standard axioms; keyproof on sorryAx (not proved)" || no "axioms ($W/axioms)"
bin=$W/lean/.lake/build/bin
python3 "$here/decodecheck.py" "$bin/decodecheck" "$here/lean/Keyproof/Block.lean" > "$W/decodecheck.log" 2>&1 && ok "$(tail -1 "$W/decodecheck.log" | cut -d" " -f2-)" || no "decodecheck ($W/decodecheck.log)"
python3 "$here/cpucheck.py" "$W/cpu" "$bin/cpucheck" "${CPUN:-2000}" > "$W/cpucheck.log" 2>&1 && ok "$(tail -1 "$W/cpucheck.log" | cut -d" " -f2-)" || no "cpucheck ($W/cpucheck.log)"
python3 "$here/sim.py" "$bin/simulate" "${N:-40}" > "$W/sim.log" 2>&1 && ok "$(tail -1 "$W/sim.log" | cut -d" " -f2-)" || no "sim ($W/sim.log)"
"$bin/controls" > "$W/controls.log" 2>&1 && ok "controls: $(grep -c ^PASS "$W/controls.log") checks ($W/controls.log)" || no "controls ($W/controls.log)"
[ $fail = 0 ] && echo PASS || { echo FAIL; exit 1; }
