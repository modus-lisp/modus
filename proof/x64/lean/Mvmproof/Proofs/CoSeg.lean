import Mvmproof.Proofs.CoSet
import Lean.Elab.Tactic

/-!
# From the middle of a function

`Sy.run` can begin at any instruction: `syAt` is what is known there, `seg_goes` says a run goes the way it says,
up to an instruction the evaluator does not do (a context switch, a system call, a call it has no summary of).
-/
namespace Mvmproof
variable [Gca] [Hosted]
open Lean Elab Term Meta in
unsafe def evalSegU (e : Expr) : MetaM (Nat × Sy × List C × Nat) :=
  evalExpr (Nat × Sy × List C × Nat) (mkApp2 (.const ``Prod [0, 0]) (.const ``Nat []) (mkApp2 (.const ``Prod [0, 0]) (.const ``Sy [])
    (mkApp2 (.const ``Prod [0, 0]) (mkApp (.const ``List [0]) (.const ``C [])) (.const ``Nat [])))) e
open Lean Elab Term Meta in
@[implemented_by evalSegU] opaque evalSeg (e : Expr) : MetaM (Nat × Sy × List C × Nat)

open Lean Elab Term Meta in
/-- `sym_lit%` for `Sy.run`. -/
elab "seg_lit% " t:term : term => do
  let e ← elabTerm t (mkApp2 (.const ``Prod [0, 0]) (.const ``Nat []) (mkApp2 (.const ``Prod [0, 0]) (.const ``Sy [])
    (mkApp2 (.const ``Prod [0, 0]) (mkApp (.const ``List [0]) (.const ``C [])) (.const ``Nat []))))
  synthesizeSyntheticMVarsNoPostponing
  return toExpr (← evalSeg (← instantiateMVars e))

/-- What is known at an instruction: the vregs of `l`, VA, VL and NIL, and the first `k` slots (variables 0 to k-1). -/
def syAt (F : Fn) (l : List (Nat × T)) (k : Nat) : Sy where
  r := (List.range 20).map fun v => if v = 17 ∨ v = 18 then some (.x v) else if v = 19 then some (.k nilWord) else (l.find? (·.1 == v)).map (·.2)
  sl := (List.range F.n).map fun i => if i < k then some (.x i) else none
  st := []
  cc := none
  na := none
  m := .mem 0

section
variable {E : Env} {gc : Bool} {P : Prog} {Λ : Amb} {ρ : Val} {A : Act} {K : Nat → Bool} {F : Fn} {f z : Nat}

/-- VA, VL and VN known, VN NIL. -/
def Kv (ρ : Val) (A : Act) (K : Nat → Bool) : Prop :=
  (K 17 = false ∧ A.s.reg 17 = (ρ.x 17).1) ∧ (K 18 = false ∧ A.s.reg 18 = (ρ.x 18).1) ∧ K 19 = false ∧ A.s.reg 19 = nilWord

theorem Rep1.mid {l : List (Nat × T)} {k : Nat} (h0 : A.stack = []) (hl : ∀ p ∈ l, K p.1 = false ∧ A.s.reg p.1 = p.2.w ρ) (hv : Kv ρ A K)
    (hs : ∀ i, i < k → A.slot i = some (ρ.x i).1) (hM : ∀ y : UInt64, ¬ CcW A.sb.fs y → A.s.mem y.toNat = (ρ.m 0).2 y.toNat) :
    Rep1 ρ A F.n (syAt F l k) A K where
  r := fun v e h => by
    simp only [syAt, gr, List.getElem?_map] at h
    by_cases hv' : v < 20
    · rw [List.getElem?_range hv'] at h
      simp only [Option.map_some, Option.join_some] at h
      split at h
      · cases h
        rename_i h; rcases h with rfl | rfl
        · exact hv.1
        · exact hv.2.1
      · split at h
        · cases h; subst v; exact hv.2.2
        · obtain ⟨q, h1, h2⟩ := Option.map_eq_some_iff.mp h
          have h3 := List.find?_some h1
          have h4 := hl q (List.mem_of_find?_eq_some h1)
          rw [show q.1 = v from by simpa using h3, h2] at h4; exact h4
    · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
  len := by simp [syAt]
  sl := fun i e h => by
    simp only [syAt, gr, List.getElem?_map] at h
    by_cases hv' : i < F.n
    · rw [List.getElem?_range hv'] at h
      simp only [Option.map_some, Option.join_some] at h
      split at h
      · cases h; exact hs i ‹_›
      · cases h
    · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
  st := by rw [h0]; trivial
  cc := fun _ _ _ h => by cases h
  na := fun e h => by cases h
  m := hM
  up := rfl
  hd := rfl
  hd0 := rfl
  w := rfl
  sb := rfl

/-- A stretch of `f` from `pc` to `pc'`. -/
theorem seg_goes (hF : P.fn f = some F) {sum : Nat → Option Summ} (SU : ∀ g S, sum g = some S → SumOk E P gc Λ g S) (Gs : Λ.Ok ρ A.sb)
    (W : ∀ y, CcW A.sb.fs y → E.O y) {pc fuel : Nat} {s : Sy} {or : List Bool} {r : Nat × Sy × List C × Nat} (H : Rep1 ρ A F.n s A K)
    (hr : Sy.run [] sum F fuel pc s or = r) (hz : r.2.2.2 ≤ z) (hc : ∀ c ∈ r.2.2.1, c.holds ρ E gc A.sb.fs) :
    ∃ A' K', Rep1 ρ A F.n r.2.1 A' K' ∧ Fits F.n A'.stack.length z ∧ ∀ R, Runs E P gc f r.1 z A' K' R → Runs E P gc f pc z A K R := by
  obtain ⟨pc', s', cs, w⟩ := r
  obtain ⟨⟨A', K', H', r'⟩, h⟩ := run_goes hF Gs W SU fuel H hr hz hc
  exact ⟨A', K', H', by unfold Fits; rw [H'.st.len]; exact h, r'⟩
end
end Mvmproof
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof
/-- Variables for a stretch: `x` the first 19, the memory `m`. -/
def Λv (Λ : Amb) (b : Bases) (x : Nat → UInt64) (m : Nat → UInt8) : Val where
  x := fun i => (if i < 19 then x i else if i = gsV then b.gs else if i = fsV then b.fs else Λ.X i, fun _ => 0)
  m := fun _ => (0, m)
  I := Λ.I
  F := Λ.F
theorem Λv.ok {Λ : Amb} {b : Bases} {x : Nat → UInt64} {m : Nat → UInt8} : Λ.Ok (Λv Λ b x m) b where
  I := rfl
  F := rfl
  X := fun i h1 h2 h3 => by simp only [Λv]; rw [ite_eq_right (by omega), ite_eq_right h2, ite_eq_right h3]
  gs := rfl
  fs := rfl
end Mvmproof.Co
