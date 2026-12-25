import Mvmproof.Ieee

/-!
# `fptest FILE`

Each line of `FILE` (`tools/fpvec.c` makes it, on the CPU) is an operation, its operands and the
CPU's result, in hex: `Mvmproof.Ieee` must give the same.
-/
open Mvmproof

/-- No call here is of the collector. -/
local instance : Gca := ⟨2 ^ 64⟩

def hexN (s : String) : Option UInt64 := do
  let mut n := 0
  for c in s.toList do
    let d ← if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48) else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87) else none
    n := 16 * n + d
  pure (UInt64.ofNat n)

def b2w (b : Bool) : UInt64 := if b then 1 else 0

def fpOp : String → Option (UInt64 → UInt64 → UInt64)
  | "add" => some Ieee.add
  | "sub" => some Ieee.sub
  | "mul" => some Ieee.mul
  | "div" => some Ieee.div
  | "lt" => some fun a b => b2w (Ieee.lt a b)
  | "le" => some fun a b => b2w (Ieee.le a b)
  | "toi" => some fun a _ => Ieee.toInt a
  | "abs" => some fun a _ => Ieee.abs a
  | "tos" => some fun a _ => (Ieee.toSingle a).toUInt64
  | "ofs" => some fun a _ => Ieee.ofSingle a.toUInt32
  | "sqrt" => some fun a _ => Ieee.sqrt a
  | "itof" => some fun a _ => Ieee.ofInt a.toInt64.toInt
  | _ => none

def main (args : List String) : IO UInt32 := do
  let mut n := 0
  let mut bad := 0
  for l in (← IO.FS.lines (args.headD "")) do
    let r : Option (UInt64 × UInt64) := do
      let [o, a, b, w] := l.splitOn " " | none
      pure ((← fpOp o) (← hexN a) (← hexN b), ← hexN w)
    n := n + 1
    match r with
    | some (x, w) => if x != w then
        bad := bad + 1
        if bad ≤ 20 then IO.println s!"{l}: {Nat.toDigits 16 x.toNat |> String.ofList}"
    | none => bad := bad + 1; if bad ≤ 20 then IO.println s!"unparsed: {l}"
  IO.println s!"{n} cases, {bad} wrong"
  return if bad = 0 then 0 else 1
