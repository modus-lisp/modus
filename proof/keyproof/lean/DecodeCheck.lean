import Keyproof.Cpu
import Keyproof.Block

/-! # decodecheck: the model's decoder at each instruction of the block's listing.  One line each, `OFFSET LENGTH INSTRUCTION`, or
`OFFSET none`; decodecheck.py compares the lengths with GNU objdump's and the operands with its, and that the instructions tile the
code. -/

open Keyproof

def main : IO Unit := do
  let code := Block.bytes.toArray
  for s in Block.starts do
    let f : Nat → UInt8 := fun i => code.getD (s + i) 0
    match decode (blockLo + .ofNat s) f with
    | some (ins, len) => IO.println s!"{s} {len} {(repr ins).pretty 100000}"
    | none => IO.println s!"{s} none"
