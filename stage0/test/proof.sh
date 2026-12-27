#!/bin/bash
# proof.sh WORKDIR -- is the proof of stage 0 good?  Two checkers, and PASS for each:
#   1. lean.sh: Lean's own, and that the ROM stage0/ makes is the one the proof is about (SNPFW=DIR as there);
#   2. nanoda, a separate checker for Lean's proofs, written by others in Rust (github.com/ammkrn/nanoda_lib): the two
#      theorems, and every definition and lemma they rest on, written out by leanexport and checked again from nothing.
#      It is allowed Lean's three standard axioms, propext, Classical.choice and Quot.sound, and any other stops it.
# When: after any change under stage0/ or proof/stage0/, and before a release whose builder is new.  It is not part of
# modus's build or of its gate: nobody needs Lean to build modus.
# Needs elan's lake on PATH; leanexport and nanoda_bin come with the toolchain (LEANEXPORT, NANODA: others).
set -u
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "${1:?usage: proof.sh WORKDIR}"; W=$(cd "$1" && pwd)
bash "$here/lean.sh" "$W" || { echo "FAIL lean.sh"; exit 1; }
echo "PASS lean.sh"
cd "$W/lean" || exit 1
bin=$(lake env lean --print-prefix)/bin
lake env "${LEANEXPORT:-$bin/leanexport}" Stage0 -- Stage0.stage0 Stage0.stage0_secrets > "$W/stage0.export" 2> "$W/export.log" \
  && [ -s "$W/stage0.export" ] || { cat "$W/export.log"; echo "FAIL leanexport"; exit 1; }
# num_threads 0: in the main thread, whose stack `ulimit' sets.  The stacks of its own threads overflow on this proof
nanoda(){ # AXIOMS LOG: check the export with these axioms permitted
  printf '{"export_file_path": "%s", "permitted_axioms": [%s], "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "num_threads": 0, "pp_declars": ["Stage0.stage0", "Stage0.stage0_secrets"], "pp_to_stdout": true, "print_success_message": true}\n' \
    "$W/stage0.export" "$1" > "$W/nanoda.json"
  ( ulimit -s unlimited && "${NANODA:-$bin/nanoda_bin}" "$W/nanoda.json" ) > "$2" 2>&1
}
nanoda '"propext", "Classical.choice", "Quot.sound"' "$W/nanoda.log" || { tail -20 "$W/nanoda.log"; echo "FAIL nanoda"; exit 1; }
# what it checked says what Statement.lean says
grep -q "stage0 : .*OnlyTheBlob" "$W/nanoda.log" && grep -q "stage0_secrets : .*NoSecretLoads" "$W/nanoda.log" \
  || { tail -20 "$W/nanoda.log"; echo "FAIL nanoda: not the two theorems"; exit 1; }
# and it can refuse: with one of the three axioms not permitted, it stops
nanoda '"propext", "Quot.sound"' "$W/nanoda-control.log" && { echo "FAIL nanoda: it took an axiom it was not permitted"; exit 1; }
rm -f "$W/stage0.export"
echo "PASS nanoda ($(grep -i "checked" "$W/nanoda.log" | tail -1))"
