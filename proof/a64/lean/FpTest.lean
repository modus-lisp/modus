import A64proof.Fp

/-!
# `fptest PAIRS RESULTS`

`arA`, `cmpF`, `toIntA`, `Ieee.abs`, `Ieee.ofInt`, `sqrtA`, `dToS`, `sToD` against what an AArch64 CPU made of the same operands
(`gen/fpin.py`, `gen/fprun.s`).
-/
open A64proof Mvmproof

def main (args : List String) : IO UInt32 := do
  let i ← IO.FS.readBinFile (args.getD 0 "")
  let o ← IO.FS.readBinFile (args.getD 1 "")
  let w (b : ByteArray) (k : Nat) : UInt64 := (List.range 8).foldr (fun j x => x <<< 8 ||| (b.get! (8 * k + j)).toUInt64) 0
  let n := i.size / 16
  if n = 0 ∨ o.size ≠ 88 * n then IO.println s!"{n} pairs, {o.size} bytes of results"; return 1
  let bit (b : Bool) (k : Nat) : UInt64 := if b then 1 <<< UInt64.ofNat k else 0
  let mut bad := 0
  let mut nan := 0
  for k in [0:n] do
    let a := w i (2 * k); let b := w i (2 * k + 1)
    let (N, Z, C, V) := cmpF a b
    let ours := [arA .add a b, arA .sub a b, arA .mul a b, arA .div a b, bit N 3 ||| bit Z 2 ||| bit C 1 ||| bit V 0, toIntA a, Ieee.abs a, Ieee.ofInt (ival a), sqrtA a, dToS a, sToD a]
    if ours.any Ieee.isNaN then nan := nan + 1
    for (x, j) in ours.zipIdx do
      let y := w o (11 * k + j)
      if x ≠ y then
        bad := bad + 1
        if bad ≤ 20 then IO.println s!"{["add", "sub", "mul", "div", "cmp", "toint", "abs", "ofint", "sqrt", "tosingle", "todouble"].getD j ""} {a} {b}: ours {x} the CPU's {y}"
  IO.println s!"{n} pairs, 11 results each ({nan} pairs with a NaN among them): {bad} differ"
  return if bad = 0 then 0 else 1
