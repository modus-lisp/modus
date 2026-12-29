import Keyproof.Statement
import Keyproof.Block

namespace Keyproof.Proof
open Keyproof

/-- The 16 bytes of the block at `off`. -/
def bytesAt (off : Nat) : List UInt8 := (List.range 16).map fun i => Block.bytes.getD (off + i) 0

/-- `f` with its first 16 values replaced: what the decoder reads of an instruction. -/
def ov (f : Nat → UInt8) (l : List UInt8) : Nat → UInt8 := fun i => if i < 16 then l.getD i 0 else f i

theorem ov_eq (f : Nat → UInt8) (l : List UInt8) (h : ∀ i < 16, f i = l.getD i 0) : ov f l = f := by
  funext i; unfold ov; split
  · exact (h i ‹_›).symm
  · rfl

theorem le_one (f : Nat → UInt8) (i : Nat) : le f i 1 = (f i).toNat := by simp [le, List.range, List.range.loop]
theorem le_four (f : Nat → UInt8) (i : Nat) :
    le f i 4 = (f i).toNat + 256 * ((f (i+1)).toNat + 256 * ((f (i+2)).toNat + 256 * (f (i+3)).toNat)) := by
  simp [le, List.range, List.range.loop]

end Keyproof.Proof
