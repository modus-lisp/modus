import Shim.Proof.Decoded
import Shim.Proof.Stop.Base

/-!
# C: what the decoder reads of an instruction

`DecL a L r`: at `a`, with the bytes `L` first, the decoder answers `r` whatever follows.  So two fetches that agree on `L`'s
bytes decode the same.
-/

namespace Shim.Proof.C
open Shim

set_option autoImplicit false

def DecL (a : UInt64) (L : List UInt8) (r : Option (I × Nat)) : Prop := ∀ f, decode a (Shim.Stop.ov f L) = r

/-- An answer of the decoder that is a MOV CR3 or an LTR (whose rules read memory outside the record). -/
def spec : Option (I × Nat) → Bool
  | some (.wrcr 3 _, _) => true
  | some (.ltr _, _) => true
  | _ => false

theorem spec_wrcr {r : Option (I × Nat)} (h : spec r = false) (q len : Nat) : r ≠ some (.wrcr 3 q, len) := by
  intro e; rw [e] at h; simp [spec] at h

theorem spec_ltr {r : Option (I × Nat)} (h : spec r = false) (q len : Nat) : r ≠ some (.ltr q, len) := by
  intro e; rw [e] at h; simp [spec] at h

/-- The bytes of the listing at `pc` in low RAM are its 16 at `pc - 0x17000`. -/
theorem codeL_eq {pc o : Nat} (h : pc = 0x17000 + o) : Shim.Stop.codeL pc 16 = codeAt o := by
  unfold Shim.Stop.codeL codeAt Shim.Stop.codeAt
  apply List.map_congr_left; intro i _; rw [show pc + i - 0x17000 = o + i by omega]

end Shim.Proof.C
