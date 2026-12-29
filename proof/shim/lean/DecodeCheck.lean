import Shim.Cpu
import Shim.Bytes

/-! # decodecheck: the model's decoder (`Shim.decode`) at each instruction the shim's listing has in the parts the shim runs.  One
line each, `OFFSET LENGTH INSTRUCTION`, or `OFFSET none`, the instruction at its place in the blob (0x1000000 + OFFSET);
decodecheck.py compares the lengths and the operands with GNU objdump's, and that the instructions tile the code. -/

open Shim

def main : IO Unit := do
  let code := (List.range 0xB000).toArray.map Bytes.byte
  for s in Bytes.starts do
    let f : Nat → UInt8 := fun i => code.getD (s + i) 0
    match decode (.ofNat (0x1000000 + s)) f with
    | some (ins, len) => IO.println s!"{s} {len} {(repr ins).pretty 100000}"
    | none => IO.println s!"{s} none"
