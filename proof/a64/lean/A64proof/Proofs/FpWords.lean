import A64proof.Proofs.Kernel

/-!
# The float templates' words, decoded

By running the decoder on every choice of registers.
-/
namespace A64proof
open Mvmproof

theorem f_movDX : ∀ d < 12, IsF (eMovDX (vf d) 9) (.movDX (vf d) 9) := by decide +kernel
theorem f_scvtf : ∀ d < 12, IsF (eScvtf (vf d) 9) (.scvtf (vf d) 9) := by decide +kernel
theorem f_fcvtzs : ∀ d < 12, IsF (eFcvtzs 9 (vf d)) (.fcvtzs 9 (vf d)) := by decide +kernel
theorem f_movDX0 : IsF (eMovDX 0 9) (.movDX 0 9) := by decide +kernel
theorem f_fcvtzs0 : IsF (eFcvtzs 9 0) (.fcvtzs 9 0) := by decide +kernel
theorem f_abs : ∀ d < 12, ∀ s < 12, IsF (eFabs (vf d) (vf s)) (.abs (vf d) (vf s)) := by decide +kernel
theorem f_cmp : ∀ a < 12, ∀ b < 12, IsF (eFcmp (vf a) (vf b)) (.cmp (vf a) (vf b)) := by decide +kernel
theorem f_orrV : ∀ d < 12, ∀ s < 12, IsF (eOrrV (vf d) (vf s) (vf s)) (.orrV (vf d) (vf s) (vf s)) := by decide +kernel
theorem f_mul0 : ∀ d < 12, IsF (eAr .mul (vf d) (vf d) 0) (.ar .mul (vf d) (vf d) 0) := by decide +kernel
theorem f_add : ∀ d < 12, ∀ a < 12, ∀ b < 12, IsF (eAr .add (vf d) (vf a) (vf b)) (.ar .add (vf d) (vf a) (vf b)) := by decide +kernel
theorem f_sub : ∀ d < 12, ∀ a < 12, ∀ b < 12, IsF (eAr .sub (vf d) (vf a) (vf b)) (.ar .sub (vf d) (vf a) (vf b)) := by decide +kernel
theorem f_mul : ∀ d < 12, ∀ a < 12, ∀ b < 12, IsF (eAr .mul (vf d) (vf a) (vf b)) (.ar .mul (vf d) (vf a) (vf b)) := by decide +kernel
theorem f_div : ∀ d < 12, ∀ a < 12, ∀ b < 12, IsF (eAr .div (vf d) (vf a) (vf b)) (.ar .div (vf d) (vf a) (vf b)) := by decide +kernel
theorem f_ar (o : FAr) {d a b : Nat} (hd : d < 12) (ha : a < 12) (hb : b < 12) :
    IsF (eAr o (vf d) (vf a) (vf b)) (.ar o (vf d) (vf a) (vf b)) := by
  cases o
  · exact f_add d hd a ha b hb
  · exact f_sub d hd a ha b hb
  · exact f_mul d hd a ha b hb
  · exact f_div d hd a ha b hb

theorem dec_cset9 (le : Bool) : decode (eCset9 le).toNat = some (.csinc 9 31 31 (if le then 8 else 5)) := by
  cases le <;> decide +kernel

end A64proof
