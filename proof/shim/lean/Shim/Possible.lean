import Shim.Statement

/-!
# Proved: facts that tie the statement's pieces to the released bytes

Not the claim (`Shim/Proved.lean` has that, unproved): small facts, each proved by evaluation in Lean's kernel.

* `block_is_keyproofs`: the shim's bytes at the crypto block's place, 0xA000 (pieces 17 and 18 of `Bytes.pieces`, with the 16 zeros
  between them), are keyproof's `Block.bytes`; so `Hands` is about the block keyproof proved.  (mkbytes.py checks the same of the
  files.)
* `gates_in_image`: LOW-IMAGE's first 4 KB (pieces 1 to 4) are the 256 gates `Gates` names; so `AtKernel.mem` and
  `AtKernel.gates` say the same of the interrupt table.
-/

namespace Shim

theorem block_is_keyproofs :
    Bytes.pieces.lookup 0xA000 = some Bytes.p17 ∧ Bytes.pieces.lookup 0xA1F0 = some Bytes.p18 ∧
    Bytes.p17.length = 0x1E0 ∧ Bytes.p17 ++ List.replicate 16 0 ++ Bytes.p18 = Keyproof.Block.bytes := by
  decide +kernel

theorem gates_in_image :
    Bytes.pieces.take 5 = [(0x0000, Bytes.p0), (0x1000, Bytes.p1), (0x1400, Bytes.p2), (0x1800, Bytes.p3), (0x1C00, Bytes.p4)] ∧
    Bytes.p1 ++ Bytes.p2 ++ Bytes.p3 ++ Bytes.p4 =
      (List.range 256).flatMap fun v => (List.range 8).map (fun i => UInt8.ofNat (gateLo v / 256 ^ i)) ++ List.replicate 8 0 := by
  decide +kernel

end Shim
