import Shim.Cpu
import Shim.Bytes

/-! # decodecheck: the model's decoder (`Shim.decode`) at each instruction the shim's listing has in the parts the shim runs.  One
line each, `OFFSET LENGTH INSTRUCTION`, or `OFFSET none`, the instruction at its place in the blob (0x1000000 + OFFSET); with the
argument `low`, at its place in low RAM (0x17000 + OFFSET), for the instructions of LOW-IMAGE.  decodecheck.py compares the lengths
and the operands with GNU objdump's, and that the instructions tile the code; mkdecoded.py makes the decoding lemmas of both. -/

open Shim

def main (args : List String) : IO Unit := do
  let code := (List.range 0xB000).toArray.map Bytes.byte
  let low := args.contains "low"
  for s in Bytes.starts do
    if low ∧ s < 0x1000 then continue
    let f : Nat → UInt8 := fun i => code.getD (s + i) 0
    match decode (.ofNat ((if low then 0x17000 else 0x1000000) + s)) f with
    | some (ins, len) => IO.println s!"{s} {len} {(repr ins).pretty 100000}"
    | none => IO.println s!"{s} none"
