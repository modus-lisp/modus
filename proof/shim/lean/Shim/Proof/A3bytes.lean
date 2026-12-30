import Shim.Statement
import Shim.Proof.Points

/-! # The released bytes the last step relies on: the gates, their stubs, the crypto block (by evaluation) -/

namespace Shim.Proof
open Shim

theorem gate_bytes : ∀ v < 256, ∀ i < 16, Bytes.byte (0x1000 + 16 * v + i) = if i < 8 then wb (gateLo v) i else 0 := by
  decide +kernel
theorem stub_bytes : ∀ v < 256, ∀ i < 7, Bytes.byte (0x2000 + 7 * v + i) =
    ([0xB0, UInt8.ofNat v, 0xE9] ++ (List.range 4).map fun i => UInt8.ofNat ((stopAt - (0x19007 + 7 * v)) / 256 ^ i)).getD i 0 := by
  decide +kernel
theorem gateLo_lt : ∀ v < 256, gateLo v < 2 ^ 64 := by decide +kernel


theorem block_bytes : ∀ i < Keyproof.Block.bytes.length, Bytes.byte (0xA000 + i) = Keyproof.Block.bytes.getD i 0 := by
  decide +kernel

end Shim.Proof
