import A64proof.Proofs.CollExBase

/-!
# The collector's words are in the example's code
-/
namespace A64proof.Gcr.Use
open Mvmproof A64proof A64proof.Gcr
attribute [local instance] anyLoc
variable [Md]

/-! ## The words are there -/

theorem tabX {n : Nat} {W : List UInt32} {T : List I} (h : (code.drop (n + 1)).take W.length = W) (hd : decAll W = some T) (hn : n < 5000) (hw : W.length < 5000) : RtAx C.code C.base (C.A + 4 * n) W T := by
  have e : C.A + 4 * n - C.base = 4 * (n + 1) := by show A + 4 * n - (A - 4) = _; unfold A; omega
  refine ⟨by show A - 4 ≤ A + 4 * n; omega, by rw [e]; omega, fun i hi => ?_, by show A + 4 * n + 4 * W.length < _; unfold A; omega, hd⟩
  rw [e, Nat.mul_div_cancel_left _ (by dk)]
  show code[n + 1 + i]? = _
  conv => rhs; rw [← h]
  rw [List.getElem?_take, ite_eq_left hi, List.getElem?_drop]
theorem tab {n : Nat} {W : List UInt32} {T : List I} (h : (code.drop (n + 1)).take W.length = W) (hd : decAll W = some T) (hn : n < 5000) (hw : W.length < 5000) (hx : T.any isEx = false := by dk) : RtAt C.code C.base (C.A + 4 * n) W T := ⟨tabX h hd hn hw, hx⟩

theorem cod : C.Code where
  s := tab (n := 0) (by dk) scan_dec (by dk) (by dk)
  r := tab (by dk) root_dec (by dk) (by dk)
  g := tab (by dk) gap_dec (by dk) (by dk)
  l := tab (by dk) loop_dec (by dk) (by dk)
theorem codE : C.EntC where
  a := tab (by dk) entA_dec (by dk) (by dk)
  h := tab (by dk) entH_dec (by dk) (by dk)
  i := tab (by dk) entI_dec (by dk) (by dk)
  b := tabX (by dk) entB_dec (by dk) (by dk)
  t := by dk
  c := tab (by dk) entC_dec (by dk) (by dk)
  d := tab (by dk) entD_dec (by dk) (by dk)
theorem codF : C.FinC where
  z := tab (by dk) finZ_dec (by dk) (by dk)
  a := tab (by dk) finA_dec (by dk) (by dk)
  b := tab (by dk) finB_dec (by dk) (by dk)
  c := tab (by dk) finC_dec (by dk) (by dk)
  d := tab (by dk) finD_dec (by dk) (by dk)
  t := by dk
  e := tab (by dk) finE_dec (by dk) (by dk)
  f := tabX (by dk) finF_dec (by dk) (by dk)

end A64proof.Gcr.Use
