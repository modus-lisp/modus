import Shim.Cpu
import Shim.Bytes
open Shim

def main : IO Unit := do
  let code := (List.range 0xB000).toArray.map Bytes.byte
  for s in Bytes.starts do
    if 0x2000 ≤ s ∧ s < 0x2A10 then
      let f : Nat → UInt8 := fun i => code.getD (s + i) 0
      match decode (.ofNat (0x17000 + s)) f with
      | some (ins, len) => IO.println s!"{s} {len} {(repr ins).pretty 100000}"
      | none => IO.println s!"{s} none"
