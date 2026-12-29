import Sim

/-! # cpucheck: cases the CPU ran (cpucheck.py), run again by the model.  A line a case:
`FORM UNDEF INSN IN OUT`: the form's number, the flags the manual leaves undefined for it (a mask of RFLAGS bits), the
instruction's bytes, and XMM0, XMM1, RAX, RCX, RFLAGS before and after, as the CPU stored them (56 bytes each, hex).  Prints a
`FAIL` line for each case where the model differs, and `checked N`. -/

open Keyproof Sim

def num (l : List UInt8) (p n : Nat) : Nat := (List.range n).foldr (fun i acc => (l.getD (p + i) 0).toNat + 256 * acc) 0

def flagsOf (v : Nat) : Flags := ⟨v % 2 = 1, v / 4 % 2 = 1, v / 16 % 2 = 1, v / 64 % 2 = 1, v / 128 % 2 = 1, v / 2048 % 2 = 1⟩
def flagBits (f : Flags) : Nat :=
  (if f.cf then 1 else 0) + (if f.pf then 4 else 0) + (if f.af then 16 else 0) + (if f.zf then 64 else 0) +
  (if f.sf then 128 else 0) + (if f.of then 2048 else 0)

def check1 (insn inp out : List UInt8) (undef : Nat) : Option String :=
  let c : C := ⟨0x1000, fun r => if r = 0 then .ofNat (num inp 32 8) else if r = 1 then .ofNat (num inp 40 8) else 0,
    fun x => if x = 0 then BitVec.ofNat 128 (num inp 0 16) else if x = 1 then BitVec.ofNat 128 (num inp 16 16) else 0,
    flagsOf (num inp 48 8), fun a => if 0x1000 ≤ a.toNat ∧ a.toNat < 0x1000 + insn.length then insn.getD (a.toNat - 0x1000) 0 else 0,
    fun _ => true⟩
  match decode c.rip c.fetch with
  | none => some "the model decodes nothing"
  | some (ins, len) =>
    if len ≠ insn.length then some s!"length {len}, not {insn.length}" else
    match exec intel (c.rip + .ofNat len) c ins with
    | none => some "no rule"
    | some (c', _) =>
      let want := [num out 0 16, num out 16 16, num out 32 8, num out 40 8, num out 48 8 % 0x1000 &&& (0x8D5 - undef)]
      let got := [(c'.xmm 0).toNat, (c'.xmm 1).toNat, (c'.reg 0).toNat, (c'.reg 1).toNat, flagBits c'.fl &&& (0x8D5 - undef)]
      if want = got then none else some s!"{(repr ins).pretty 1000}: CPU {want}, model {got}"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut n := 0
  let mut bad := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match (String.ofList (line.toList.filter (· ≠ '\n'))).splitOn " " |>.filter (· ≠ "") with
    | [k, u, insn, inp, out] =>
      n := n + 1
      match check1 (unhex insn) (unhex inp) (unhex out) u.toNat! with
      | some why => bad := bad + 1; IO.println s!"FAIL {k} {inp}: {why}"
      | none => pure ()
    | _ => IO.println s!"FAIL ? bad line"
  IO.println s!"checked {n}, {bad} differ"
  if bad > 0 then IO.Process.exit 1
