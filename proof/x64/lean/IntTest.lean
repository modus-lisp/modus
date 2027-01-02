import Mvmproof.Spec
import Std.Data.HashMap

/-!
# `inttest VECTORS`

Checks the spec `step` against modus's MVM interpreter (`mvm/interp.lisp`), the other
executable meaning of the bytecode.  `VECTORS` comes from `gen/interp.lisp`, run inside a modus
CLI; each line is one small program's operands and the word (or branch outcomes) the
interpreter produced.  The spec state has the loaded registers and every other register 0; only
registers the op reads are loaded, and only the destination (or the branches) is compared.

Counts are per op and per operand domain: `fix` when every operand word is even (a fixnum's
word, tag 0), `any` otherwise.  The first few differences of each kind are printed.
-/

open Mvmproof

/-- No call here is of the collector. -/
local instance : Gca := ⟨2 ^ 64, false⟩

def nums (ws : List String) : Option (List Nat) := ws.mapM String.toNat?

def st (l : List (Nat × Nat)) : S :=
  { reg := fun r => match l.find? (·.1 == r) with
      | some (_, w) => UInt64.ofNat w
      | none => 0,
    cc := none, v := none, mem := fun _ => 0 }

def binOp : String → Option (Nat → Nat → Nat → Op)
  | "add" => some .add | "sub" => some .sub | "band" => some .band
  | "bor" => some .bor | "bxor" => some .bxor | _ => none

def unOp (op : String) (d s n : Nat) : Option Op :=
  match op with
  | "mov" => some (.mov d s) | "neg" => some (.neg d s)
  | "shl" => some (.shl d s n) | "shr" => some (.shr d s n) | "sar" => some (.sar d s n)
  | "inc" => some (.inc d) | "dec" => some (.dec d) | _ => none

def regOf (d : Nat) : Res → Option UInt64
  | .next s | .jump s => some (s.reg d)
  | .gc _ | .undef => none

def brs : List Op := [.beq, .bne, .blt, .bge, .ble, .bgt]

/-- After `op` on `s`, the six branches' outcomes as a 0/1 string ("?" = undefined). -/
def bits (s : S) (op : Op) : String :=
  match step s op with
  | .next s' => String.join (brs.map fun b => match step s' b with
      | .jump _ => "1" | .next _ => "0" | .gc _ | .undef => "?")
  | _ => "??????"

/-- A line's op, domain, and (spec, interpreter) outcome as strings. -/
def check (ws : List String) : Option (String × String × String × String) := do
  match ws with
  | "bin" :: op :: rest =>
    let [d, a, b, wa, wb, wd] ← nums rest | none
    let f ← binOp op
    let s := st [(a, wa), (b, wb)]
    let r ← regOf d (step s (f d a b))
    some (op, (if wa % 2 == 0 && wb % 2 == 0 then "fix" else "any"), toString r.toNat, toString wd)
  | "un" :: op :: rest =>
    let [d, s, n, ws', wd] ← nums rest | none
    let o ← unOp op d s n
    let r ← regOf d (step (st [(s, ws')]) o)
    let nm := if op == "shl" || op == "shr" || op == "sar" then
      op ++ (if n < 64 then "" else "≥64") else op
    some (nm, (if ws' % 2 == 0 then "fix" else "any"), toString r.toNat, toString wd)
  | ["li", d, imm, wd] =>
    let [d, imm, wd] ← nums [d, imm, wd] | none
    let r ← regOf d (step (st []) (.li d (UInt64.ofNat imm)))
    some ("li", (if imm % 2 == 0 then "fix" else "any"), toString r.toNat, toString wd)
  | ["cc", op, a, b, wa, wb, bs] =>
    let [a, b, wa, wb] ← nums [a, b, wa, wb] | none
    let o := if op == "cmp" then Op.cmp a b else Op.test a b
    some (op, (if wa % 2 == 0 && wb % 2 == 0 then "fix" else "any"), bits (st [(a, wa), (b, wb)]) o, bs)
  | ["cci", op, a, imm, wa, bs] =>
    let [a, imm, wa] ← nums [a, imm, wa] | none
    let o := if op == "cmpimm" then Op.cmpImm a (UInt32.ofNat imm) else Op.testImm a (UInt32.ofNat imm)
    some (op, (if wa % 2 == 0 && imm % 2 == 0 then "fix" else "any"), bits (st [(a, wa)]) o, bs)
  | ["nl", op, r, wr, wnil, t] =>
    let [r, wr, wnil] ← nums [r, wr, wnil] | none
    let o := if op == "bnull" then Op.bnull r else Op.bnnull r
    let s := st (if r == 19 then [(19, wnil)] else [(r, wr), (19, wnil)])
    let sp := match step s o with | .jump _ => "1" | .next _ => "0" | .gc _ | .undef => "?"
    some (op, (if wr == wnil then "nil" else "word"), sp, t)
  | _ => none

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: inttest VECTORS"; return 2
  let lines := (← IO.FS.lines path).toList.filter (· ≠ "")
  let mut tally : Std.HashMap String (Nat × Nat) := {}
  let mut shown : Std.HashMap String Nat := {}
  let mut errs := 0
  let mut bad := 0
  for l in lines do
    let ws := (l.splitOn " ").filter (· ≠ "")
    if ws.head? == some "err" then
      errs := errs + 1
      IO.println s!"interp error: {l}"
      continue
    match check ws with
    | none => bad := bad + 1; IO.println s!"unparsed: {l}"
    | some (op, dom, sp, it) =>
      let k := op ++ " " ++ dom
      let (ok, no) := tally.getD k (0, 0)
      if sp == it then tally := tally.insert k (ok + 1, no)
      else
        tally := tally.insert k (ok, no + 1)
        let n := shown.getD k 0
        if n < 3 then
          IO.println s!"DIFF {k}: spec {sp} interp {it} | {l}"
          shown := shown.insert k (n + 1)
  IO.println "\nop domain: agree / differ"
  let rows := tally.toList.toArray.qsort (fun a b => a.1 < b.1)
  for (k, (ok, no)) in rows do
    IO.println s!"  {k}: {ok} / {no}"
  IO.println s!"{lines.length} lines, {errs} interpreter errors, {bad} unparsed"
  return 0
