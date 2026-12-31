import A64proof.Proofs.CollFin

/-!
# A collection, from the call to the return

`coll_ok`: called by the only thread, or by one of several for its own heap, where there is no old space, the collector returns, and `Ended` and `Ret` say what it leaves.  It asks the outside world two
things, the time at the start and at the end.  On the way it touches nothing of what is the others' (`Oth.D`).
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- **A collection.**  `M1` is memory at the end of the scan loop; `Ret` says how memory at the return differs from it. -/
theorem coll_ok [Oth] [Oth.Nr] {C : Rcx} {κ : Nat → Ans} {l : List KEv} {m0 : A64proof.A} (E : Ent C m0 (κ l.length).ret) (hC : C.All) (hA : C.G.At C.M0) (hf : C.Fin) (h1 : C.EntC) (h2 : C.Code) (h3 : C.FinC)
    (hp : m0.pc = UInt64.ofNat (C.A + 4 * 1278)) (o : C.Oe := by exact .none) :
    RchK κ C.code C.base m0 l (fun m' l' => (∃ N1 N2, l' = ⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l) ∧ ∃ L S p M1, Ended C L S p M1 ∧ Ret C p M1 m') := by
  refine (ent_ok E h1 hp o).bind fun m1 l1 ⟨⟨N1, e1⟩, R1, a, b, c, d, e, H⟩ => ?_
  subst e1
  refine (roots_ok hC h2 a hA b c d e H).kt.bind fun m2 l2 ⟨⟨L, S, p, R2, he, cx, r31, r21, r26, _, r18, H2⟩, e2⟩ => ?_
  subst e2
  exact (fin_ok he hC hf h3 ⟨cx.rg, of_n r31, r21, r18⟩ r26 H2 o).mono fun m3 l3 ⟨⟨N2, e3⟩, r⟩ => ⟨⟨N1, N2, e3⟩, L, S, p, _, he, r⟩
end A64proof.Gcr
