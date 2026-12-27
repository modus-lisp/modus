#!/bin/bash
# lean.sh WORKDIR -- Lean checks the proof of stage 0, and the ROM that stage0/ makes is the one it is about.  Needs
# elan's lake on PATH; nothing in modus's build does.  It works in WORKDIR, on a copy of proof/stage0/lean.
#   SNPFW=DIR   a checkout of snpfw at ebc5b6c, lean/ built: then also that the Lean program is stage0/*.fw as
#               snpfw's front end reads it, and that stage0/fwl.lisp compiles snpfw's own program to the bytes of
#               its proved compiler
set -u
here=$(cd "$(dirname "$0")" && pwd); tree=$(cd "$here/../.." && pwd); lean=$tree/proof/stage0/lean
mkdir -p "${1:?usage: lean.sh WORKDIR}"; W=$(cd "$1" && pwd); fail=0
ok(){ echo "PASS $*"; }; no(){ echo "FAIL $*"; fail=1; }
sbcl --script "$here/lean.lisp" "$W/Rom.lean" && cmp "$W/Rom.lean" "$lean/Stage0/Rom.lean" && ok "Rom.lean is what stage0/ makes" || no Rom.lean
if [ -n "${SNPFW:-}" ]; then
  for u in Validate Sha256 Stage0; do
    sbcl --script "$SNPFW/fwl.lisp" deep "$tree/stage0/$(echo $u | tr A-Z a-z).fw" Snpfw.Deep.$u "$W/$u.lean" \
      && cmp "$W/$u.lean" "$lean/Snpfw/Deep/$u.lean" && ok "Deep/$u.lean is snpfw's reading of the source" || no $u
    sbcl --script "$SNPFW/fwl.lisp" lean "$tree/stage0/$(echo $u | tr A-Z a-z).fw" Snpfw.Gen.$u "$W/$u.lean" \
      && cmp "$W/$u.lean" "$lean/Snpfw/Gen/$u.lean" && ok "Gen/$u.lean too" || no "Gen $u"; done
  "$SNPFW/lean/.lake/build/bin/fwlc" "$W/snpfw.rom" --image && sbcl --script "$here/snpfw-rom.lisp" "$SNPFW" "$W/snpfw.rom" || no "snpfw's program"
fi
rm -rf "$W/lean/Stage0" "$W/lean/Snpfw"; mkdir -p "$W/lean" && cp -r "$lean"/. "$W/lean/"
(cd "$W/lean" && lake build) > "$W/lake.log" 2>&1 && ok "Lean checks it all, program_compiled too: the program is the proved compiler's" || no "lake build ($W/lake.log)"
grep -q "uses .sorry." "$W/lake.log" && no "something is not proved ($W/lake.log)"
# the two theorems, and the axioms Lean says they rest on: its three standard ones, and no other
printf '%s\n' 'import Stage0' 'open Stage0' 'example : OnlyTheBlob := stage0' 'example : NoSecretLoads := stage0_secrets' \
  '#print axioms stage0' '#print axioms stage0_secrets' > "$W/lean/Axioms.lean"
(cd "$W/lean" && lake env lean Axioms.lean) > "$W/axioms" 2>&1
printf "'Stage0.%s' depends on axioms: [propext, Classical.choice, Quot.sound]\n" stage0 stage0_secrets | cmp - "$W/axioms" \
  && ok "both theorems, from Lean's three standard axioms" || no "axioms ($W/axioms)"
echo "any blob" > "$W/blob"; h=$(sha256sum < "$W/blob" | cut -c1-64)
"$here/../build.sh" "$W/blob" "$W/lisp.rom" > /dev/null; "$W/lean/.lake/build/bin/writerom" "$h" "$W/lean.rom"
cmp "$W/lisp.rom" "$W/lean.rom" && ok "Stage0.Rom.file is the ROM" || no "the file"
for a in honest changed last; do
  "$W/lean/.lake/build/bin/simulate" $a > "$W/simulate-$a.log" && ok "simulate, $a: $(tail -1 "$W/simulate-$a.log")" || no "simulate $a ($W/simulate-$a.log)"; done
[ $fail = 0 ] && echo PASS || { echo FAIL; exit 1; }
