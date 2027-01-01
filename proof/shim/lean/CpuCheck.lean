import Shim.Cpu

/-! # cpucheck: cases the CPU ran (cpucheck.py), run again by this model's `decode` and `exec`.  A line a case:
`FORM UNDEF INSN IN OUT`: the form's number, the flags the manual leaves undefined for it (a mask of RFLAGS bits), the
instruction's bytes, and XMM0, XMM1, RAX, RCX, RFLAGS before and after, as the CPU stored them (56 bytes each, hex; keyproof's
harness).  Prints a `FAIL` line for each case where the model differs, and `checked N`. -/

open Shim Snpfw

def unhex (s : String) : List UInt8 :=
  let v := fun (ch : Char) => if ch.isDigit then ch.toNat - 48 else if 'a' ≤ ch ∧ ch ≤ 'f' then ch.toNat - 87 else ch.toNat - 55
  let rec go : List Char → List UInt8
    | a :: b :: r => UInt8.ofNat (16 * v a + v b) :: go r
    | _ => []
  go s.toList

def num (l : List UInt8) (p n : Nat) : Nat := (List.range n).foldr (fun i acc => (l.getD (p + i) 0).toNat + 256 * acc) 0

def flagsOf (v : Nat) : Keyproof.Flags := ⟨v % 2 = 1, v / 4 % 2 = 1, v / 16 % 2 = 1, v / 64 % 2 = 1, v / 128 % 2 = 1, v / 2048 % 2 = 1⟩
def flagBits (f : Keyproof.Flags) : Nat :=
  (if f.cf then 1 else 0) + (if f.pf then 4 else 0) + (if f.af then 16 else 0) + (if f.zf then 64 else 0) +
  (if f.sf then 128 else 0) + (if f.of then 2048 else 0)

def hw : Hw := ⟨51, fun _ => 0, fun _ _ _ => false, Keyproof.Ops.intel⟩

def check1 (insn inp out : List UInt8) (undef : Nat) : Option String :=
  let st : St := { host := fun _ => 0, nexit := 0, rmp := fun _ => true, trace := [],
                   mem := fun a => if 0x1000 ≤ a.toNat ∧ a.toNat < 0x1000 + insn.length then insn.getD (a.toNat - 0x1000) 0 else 0 }
  let s : S := ⟨0x1000, fun r => if r = 0 then .ofNat (num inp 32 8) else if r = 1 then .ofNat (num inp 40 8) else 0,
    fun x => if x = 0 then BitVec.ofNat 128 (num inp 0 16) else if x = 1 then BitVec.ofNat 128 (num inp 16 16) else 0,
    flagsOf (num inp 48 8), false, false, false, 0x80000011, 0, 0, 0x620, 0x500, (⟨0x10, 0, 0xFFFFFFFF, 0x9B, false⟩, true),
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0, 0, 0, false⟩, 0, st, [], 0⟩
  match decode s.rip s.fetch with
  | none => some "the model decodes nothing"
  | some (ins, len) =>
    if len ≠ insn.length then some s!"length {len}, not {insn.length}" else
    if let .k _ := ins then some s!"keyproof's {(repr ins).pretty 1000}, not one of this model's" else
    match exec hw (s.rip + .ofNat len) s ins with
    | none => some "no rule"
    | some s' =>
      let want := [num out 0 16, num out 16 16, num out 32 8, num out 40 8, num out 48 8 % 0x1000 &&& (0x8D5 - undef)]
      let got := [(s'.xmm 0).toNat, (s'.xmm 1).toNat, (s'.reg 0).toNat, (s'.reg 1).toNat, flagBits s'.fl &&& (0x8D5 - undef)]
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
