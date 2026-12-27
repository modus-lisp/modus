#!/bin/bash
# controls.sh WORKDIR [NAME ...] -- does the proof notice?  Each control breaks stage 0's source in one place, makes the ROM
# and all that Lean gets from the source again, and lets Lean check: the proof must fail, and this says where.  Where the
# simulation can show it (proof/stage0/lean/Simulate.lean), it also says how the broken ROM breaks the claim on the model.  "same" and
# "tag" are the other way round: nothing changed, and a change that does no harm (the name in the ROM); the proof must pass.
# The proof about the start code names each instruction, so there it is made to follow the change (follow, below): what fails
# is then what the instruction must do, not that it is another one.
# WORKDIR is one that lean.sh has passed in; SNPFW as there, and needed.
set -u
here=$(cd "$(dirname "$0")" && pwd); tree=$(cd "$here/../.." && pwd); W=$(cd "${1:?usage: controls.sh WORKDIR [NAME ...]}" && pwd); shift
: "${SNPFW:?where is snpfw?}"; bad=0
C=$W/controls; rm -rf "$C"; mkdir -p "$C/proof"; cp -r "$W/lean" "$C/lean"; L=$C/lean

edit(){ replace "$C/stage0/$1" "$2" "$3"; }
follow(){ sed -i "s/$1/$2/g" "$L"/Stage0/Proofs/{Start32,Memory,Whole}.lean; }
replace(){ # FILE OLD NEW: once, or it is an error
  python3 - "$@" <<'EOF'
import sys
p, old, new = sys.argv[1:]; s = open(p).read()
if s.count(old) != 1: sys.exit("%s: %d times: %s" % (p, s.count(old), old))
open(p, "w").write(s.replace(old, new))
EOF
}
mutate(){ case $1 in
  same) ;;
  tag) edit rom.lisp '"snp-stage0 release"' '"snp-stage0 RELEASE"' ;;
  skip-the-hash) edit stage0.fw '(unless (= (load8 (+ digest k)) (load8 (+ rom-hash k))) (fail 4))' '(when (= size 0) (fail 4))' ;;
  31-bytes) edit stage0.fw '(for (k 0 32)' '(for (k 0 31)' ;;
  validate-twice) edit stage0.fw '(validate-pages blob (shl chunks 4))' '(validate-pages blob (shl chunks 4)) (validate-pages blob (shl chunks 4))' ;;
  secrets) edit stage0.fw '(when (= size 0) (fail 5))' '(when (= (+ size (load8 secrets-page)) 0) (fail 5))' ;;
  secrets-32) edit rom.lisp '(mov ecx (mem #x810000))' '(mov ecx (mem #x811000))'
    follow '(a := 0x810000)' '(a := 0x811000)' ;;
  shared-blob) edit rom.lisp '(mov (mem #x80201C) 0) ' '(mov (mem #x802044) 0) '  # the entry of 0x1000000
    follow 0x80201C 0x802044 ;;
  c-bit) edit rom.lisp '(and eax 63)' '(and eax 31)'; follow '(v := 63)' '(v := 31)' ;;
  c-bit-range) edit rom.lisp '(cmp eax 32)' '(cmp eax 31)'; follow '(v := 32)' '(v := 31)' ;;
  # what the blob is promised at the jump
  read-only) edit rom.lisp '(mov eax #xE3)' '(mov eax #xE1)'; follow 0xE3 0xE1 ;;
  no-code-segment) edit rom.lisp '(dq #x00AF9B000000FFFF)' '(dq #x00CF93000000FFFF)' ;;         # the third in the GDT, a data segment
  cr4) edit rom.lisp '(or eax #x20) ' '(or eax #x30) '; follow '(v := 0x20)' '(v := 0x30)' ;;
  sti) edit rom.lisp '(ljmp #x10 entry)' '(dw #xFBFB) (ljmp #x10 entry)' ;;                     # sti, twice
  stack) edit rom.lisp '(fwl::*stack-top* #x810000)' '(fwl::*stack-top* #x610000)' ;;
  more-pages) edit stage0.fw '(validate-pages blob (shl chunks 4))' '(validate-pages blob (+ (shl chunks 4) 1))' ;;
  launched-page) edit stage0.fw '(validate-pages blob (shl chunks 4))' '(validate-pages work 1) (validate-pages blob (shl chunks 4))' ;;
  # the two reads of each page after its PVALIDATE.  The claim does not speak of them, for the model has no caches; that they are in the ROM is
  # the byte comparison's: program_compiled fails if a compiler drops them.  Out of the source as well, the proof that follows it fails
  reads-dropped) source=$tree/stage0; edit validate.fw "$reads" '' ;;
  no-reads) edit validate.fw "$reads" '' ;;
  *) echo "no control $1"; exit 2 ;; esac; }
reads=$'\n      (load8 gpa)\n      (load8 (+ gpa (- page-size 1)))'

[ $# -gt 0 ] || set -- same tag skip-the-hash 31-bytes validate-twice secrets secrets-32 shared-blob c-bit c-bit-range \
  read-only no-code-segment cr4 sti stack more-pages launched-page \
  reads-dropped no-reads
for m in "$@"; do
  rm -rf "$C/stage0"; mkdir "$C/stage0"; cp "$tree"/stage0/*.fw "$tree"/stage0/*.lisp "$C/stage0/"; mkdir "$C/stage0/test"; cp "$here/lean.lisp" "$C/stage0/test/"
  cp "$tree"/proof/stage0/lean/Stage0/Proofs/*.lean "$L/Stage0/Proofs/"
  source=$C/stage0                        # what Lean is told the program is
  mutate "$m" || exit 1
  sbcl --script "$C/stage0/test/lean.lisp" "$L/Stage0/Rom.lean" || exit 1
  for u in Validate Sha256 Stage0; do f=$source/$(echo $u | tr A-Z a-z).fw
    sbcl --script "$SNPFW/fwl.lisp" deep "$f" Snpfw.Deep.$u "$L/Snpfw/Deep/$u.lean" && sbcl --script "$SNPFW/fwl.lisp" lean "$f" Snpfw.Gen.$u "$L/Snpfw/Gen/$u.lean" || exit 1; done
  (cd "$L" && python3 mkequiv.py && python3 mklinked.py && lake build) > "$C/$m.log" 2>&1; r=$?
  case $m in
    same|tag) [ $r = 0 ] && echo "PASS $m: the proof holds" || { echo "FAIL $m: the proof should hold ($C/$m.log)"; bad=1; } ;;
    *) if [ $r = 0 ]; then echo "FAIL $m: the proof holds, and should not"; bad=1; continue; fi
       (cd "$L" && lake build simulate) >> "$C/$m.log" 2>&1
       echo "PASS $m: the proof fails, at"
       grep -h "^error: Stage0/.*\.lean:[0-9]*" "$C/$m.log" | sort -u | sed 's/^error: //' | while IFS=: read -r f l c _; do
         printf '       %s:%s, in %s\n' "$f" "$l" "$(head -n "$l" "$L/$f" | grep -oE '^(theorem|def|example) [^ ]+' | tail -1)"; done | sort -u | head -4
       for a in honest changed last; do "$L/.lake/build/bin/simulate" $a > "$C/$m.$a" 2>&1 || echo "       simulate $a: $(grep -m1 "FAIL\|uncaught" "$C/$m.$a" | sed 's/uncaught exception: //')"; done ;;
  esac
done
[ $bad = 0 ] && echo PASS || { echo FAIL; exit 1; }
