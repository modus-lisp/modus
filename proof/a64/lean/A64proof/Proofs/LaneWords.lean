import A64proof.Proofs.Kernel
import A64proof.Lane

/-! # The lanes' float words, decoded -/
namespace A64proof
open Mvmproof

theorem f_cvtSD : ∀ d < 12, IsF (eCvtSD (vf d) 0) (.cvtSD (vf d) 0) := by decide +kernel
theorem f_movWS11 : IsF (eMovWS 11 0) (.movWS 11 0) := by decide +kernel
theorem f_ldurD : ∀ d < 12, IsF (eLdurF true (vf d) 9) (.ldur true (vf d) 9 7) := by decide +kernel
theorem f_sturD : ∀ d < 12, IsF (eSturF true (vf d) 10) (.stur true (vf d) 10 7) := by decide +kernel
theorem f_sturS : ∀ d < 12, IsF (eSturF false (vf d) 10) (.stur false (vf d) 10 7) := by decide +kernel

end A64proof
