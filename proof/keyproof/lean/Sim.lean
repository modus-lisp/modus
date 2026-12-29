import Keyproof
import Std.Data.HashMap

/-! # Running the model (for the checks, not the proof)

`run` takes the model's steps (`decode`, then `exec`) one at a time, as `Known` has them.  Between steps it puts the state's
registers and memory into arrays and a hash map, which changes nothing but the time: the model's `C.set` and `C.st` make each state's
functions out of the last one's, and after 20,000 steps those chains are long. -/

namespace Sim

open Keyproof

/-- Memory: what was stored, over a base. -/
structure Mem where
  base : UInt64 → UInt8
  w : Std.HashMap UInt64 UInt8 := {}

def Mem.get (m : Mem) (a : UInt64) : UInt8 := m.w.getD a (m.base a)

/-- One step of the model, or why there is none. -/
def step (H : Hw) (c : C) : Except String (List Acc × C) :=
  match decode c.rip c.fetch with
  | none => .error s!"no rule: nothing decodes at {c.rip}"
  | some (ins, len) =>
    if (List.range len).all fun i => c.ok (c.rip + .ofNat i) then
      match exec H (c.rip + .ofNat len) c ins with
      | some (c', e) => .ok (e, c')
      | none => .error s!"no rule for {repr ins} at {c.rip}"
    else .error s!"code not accessible at {c.rip}"

/-- The state again, with arrays for its functions. -/
def compact (m : Mem) (c : C) : C :=
  let r := (List.range 16).toArray.map c.reg
  let x := (List.range 16).toArray.map c.xmm
  { c with reg := fun i => r.getD i 0, xmm := fun i => x.getD i 0, mem := m.get }

structure Out where
  steps : Nat
  states : Array C
  effs : Array (List Acc)
  err : Option String

/-- Run from `c` while it is in the block, for at most `limit` steps.  `keep`: keep every state (for comparing runs). -/
def run (H : Hw) (c : C) (limit : Nat) (keep : Bool := false) : Out × C :=
  let m0 : Mem := ⟨c.mem, {}⟩
  let rec go (fuel n : Nat) (m : Mem) (c : C) (sts : Array C) (es : Array (List Acc)) : Out × C :=
    match fuel with
    | 0 => (⟨n, sts, es, none⟩, c)
    | fuel + 1 =>
      if ¬ Inside c then (⟨n, sts, es, none⟩, c) else
      match step H c with
      | .error e => (⟨n, sts, es, some e⟩, c)
      | .ok (e, c') =>
        let m := e.foldl (fun m a => if a.write then { m with w := m.w.insert a.addr a.val } else m) m
        let c' := compact m c'
        go fuel (n + 1) m c' (if keep then sts.push c' else sts) (if keep then es.push e else es)
  go limit 0 m0 (compact m0 c) (if keep then #[compact m0 c] else #[]) #[]

/-- Hex. -/
def hexByte (b : UInt8) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d.getD (b.toNat / 16) '0', d.getD (b.toNat % 16) '0']
def hex (l : List UInt8) : String := String.join (l.map hexByte)
def unhex (s : String) : List UInt8 :=
  let v := fun (ch : Char) => if ch.isDigit then ch.toNat - 48 else if 'a' ≤ ch ∧ ch ≤ 'f' then ch.toNat - 87 else ch.toNat - 55
  let rec go : List Char → List UInt8
    | a :: b :: r => UInt8.ofNat (16 * v a + v b) :: go r
    | _ => []
  go s.toList

def hexV (v : V) : String := hex ((List.range 16).map v.byte)

/-- A CPU at `rip` with memory `m` (bytes not given are zero), RSP at 0x8000000 (the return address there, 0x7FFF000, is outside
the block), all of the low 4 GB accessible. -/
def cpu (rip : UInt64) (m : UInt64 → UInt8) : C :=
  ⟨rip, fun r => if r = 4 then 0x8000000 else 0, fun _ => 0, ⟨false, false, false, false, false, false⟩,
   fun a => if a.toNat ≥ 0x8000000 ∧ a.toNat < 0x8000008 then UInt8.ofNat (0x7FFF000 / 256 ^ (a.toNat - 0x8000000)) else m a,
   fun a => decide (a.toNat < 2 ^ 32)⟩

/-- Memory: the block at 0x21000 (with `patch` over it: offset, bytes), the four keys at 0x1C020, the message page, and `extra`. -/
def memOf (code : List UInt8) (keys : List UInt8) (page : List UInt8) (extra : List (Nat × List UInt8)) : UInt64 → UInt8 :=
  let codeA := code.toArray; let keysA := keys.toArray; let pageA := page.toArray
  fun a =>
    let n := a.toNat
    if 0x21000 ≤ n ∧ n < 0x21000 + codeA.size then codeA.getD (n - 0x21000) 0
    else if keysLo ≤ n ∧ n < keysLo + 128 then keysA.getD (n - keysLo) 0
    else if msgPage ≤ n ∧ n < msgPage + 4096 then pageA.getD (n - msgPage) 0
    else match extra.find? (fun (p, bs) => p ≤ n ∧ n < p + bs.length) with
      | some (p, bs) => bs.getD (n - p) 0
      | none => 0

def intel : Hw := ⟨Ops.intel, fun _ _ _ => false⟩

/-- Some code with `bytes` written at `off`. -/
def patch (code : List UInt8) (off : Nat) (bytes : List UInt8) : List UInt8 :=
  (List.range code.length).map fun i => if off ≤ i ∧ i < off + bytes.length then bytes.getD (i - off) 0 else code.getD i 0

/-- The little-endian bytes of `v`. -/
def le (v n : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i)

/-- The block with its scan table replaced by these rows (first, end, step), for runs that do not scan 3 GB. -/
def withTable (code : List UInt8) (rows : List (Nat × Nat × Nat)) : List UInt8 :=
  patch code 0x160 ((rows ++ [(0, 0, 0)]).flatMap fun (a, b, s) => le a 8 ++ le b 8 ++ le s 8)

end Sim
