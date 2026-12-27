import A64proof.Proofs.CollExBase

/-!
# The collector's words are in the example's code
-/
namespace A64proof.Gcr.Use
open Mvmproof A64proof A64proof.Gcr
attribute [local instance] anyLoc

/-! ## The words are there -/

theorem tab {n : Nat} {W : List UInt32} {T : List I} (h : (code.drop (n + 1)).take W.length = W) (hd : decAll W = some T) (hn : n < 5000) (hw : W.length < 5000) : RtAt C.code C.base (C.A + 4 * n) W T := by
  have e : C.A + 4 * n - C.base = 4 * (n + 1) := by show A + 4 * n - (A - 4) = _; unfold A; omega
  refine ⟨by show A - 4 ≤ A + 4 * n; omega, by rw [e]; omega, fun i hi => ?_, by show A + 4 * n + 4 * W.length < _; unfold A; omega, hd⟩
  rw [e, Nat.mul_div_cancel_left _ (by decide)]
  show code[n + 1 + i]? = _
  conv => rhs; rw [← h]
  rw [List.getElem?_take, ite_eq_left hi, List.getElem?_drop]

theorem cod : C.Code where
  s := tab (n := 0) (by decide +kernel) scan_dec (by decide) (by decide +kernel)
  r := tab (by decide +kernel) root_dec (by decide) (by decide +kernel)
  g := tab (by decide +kernel) gap_dec (by decide) (by decide +kernel)
  l := tab (by decide +kernel) loop_dec (by decide) (by decide +kernel)
theorem codE : C.EntC where
  a := tab (by decide +kernel) entA_dec (by decide) (by decide +kernel)
  b := tab (by decide +kernel) entB_dec (by decide) (by decide +kernel)
  t := by decide +kernel
  c := tab (by decide +kernel) entC_dec (by decide) (by decide +kernel)
  d := tab (by decide +kernel) entD_dec (by decide) (by decide +kernel)
theorem codF : C.FinC where
  z := tab (by decide +kernel) finZ_dec (by decide) (by decide +kernel)
  a := tab (by decide +kernel) finA_dec (by decide) (by decide +kernel)
  b := tab (by decide +kernel) finB_dec (by decide) (by decide +kernel)
  c := tab (by decide +kernel) finC_dec (by decide) (by decide +kernel)
  d := tab (by decide +kernel) finD_dec (by decide) (by decide +kernel)
  t := by decide +kernel
  e := tab (by decide +kernel) finE_dec (by decide) (by decide +kernel)
  f := tab (by decide +kernel) finF_dec (by decide) (by decide +kernel)

end A64proof.Gcr.Use
