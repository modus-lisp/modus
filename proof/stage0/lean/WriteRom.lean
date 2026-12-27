import Stage0.Rom

/-- `writerom HASH OUT`: the ROM as Lean has it (`Stage0.Rom.file`), for stage0/test/lean.sh to compare. -/
def main (args : List String) : IO UInt32 := do
  let [hash, out] := args | IO.eprintln "usage: writerom HASH OUT"; return 1
  let digit := fun c : Char => if c.isDigit then c.toNat - 48 else c.toNat - 87
  let cs := hash.toList.toArray
  let bytes := (List.range 32).map fun i => UInt8.ofNat (16 * digit cs[2 * i]! + digit cs[2 * i + 1]!)
  IO.FS.writeBinFile out ⟨(Stage0.Rom.file bytes).toArray⟩
  return 0
