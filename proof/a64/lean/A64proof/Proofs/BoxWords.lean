import A64proof.Proofs.Kernel
import A64proof.Box

/-! # The boxes' float words, decoded -/
namespace A64proof
open Mvmproof

theorem f_movXD : ∀ d < 12, IsF (eMovXD 9 (vf d)) (.movXD 9 (vf d)) := by decide +kernel
theorem f_movXD0 : IsF (eMovXD 9 0) (.movXD 9 0) := by decide +kernel
theorem f_movDX1 : IsF (eMovDX 1 9) (.movDX 1 9) := by decide +kernel
theorem f_scvtf0 : IsF (eScvtf 0 9) (.scvtf 0 9) := by decide +kernel
theorem f_ar01 (o : FAr) : IsF (eAr o 0 0 1) (.ar o 0 0 1) := by cases o <;> decide +kernel
theorem f_sqrt0 : IsF (eFsqrt 0 0) (.sqrt 0 0) := by decide +kernel
theorem f_cvtSD0 : IsF (eCvtSD 0 0) (.cvtSD 0 0) := by decide +kernel
theorem f_cvtDS0 : IsF (eCvtDS 0 0) (.cvtDS 0 0) := by decide +kernel
theorem f_movSW0 : IsF (eMovSW 0 10) (.movSW 0 10) := by decide +kernel

end A64proof
