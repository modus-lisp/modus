import Mvmproof.Proofs.CoHelp3

/-!
# Writing `*co-value*` on a coroutine

A coroutine's write of a global goes through `%gv-set-c` and `%gv-set`, and from there to `gv-cell`: a walk of a
hash bucket, a loop.  What `gv-cell` answers (`cellHS`, proved in CoCell): the cell of `*co-value*`.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof

/-- `(gv-cell '*co-value*)`: the cell the globals cache has. -/
def cellHS : Summ := { n := 1, res := .x 22, cs := [.eq (.x 0) (.k kv), .inv 0 (.mem 0) (.k 0)], need := 3000 }
/-- `(%gv-set '*co-value* v)` on a coroutine. -/
def gsetS : Summ where
  n := 2
  res := .x 1
  m := .wr (.mem 0) (.add (.x 22) (.k 7)) (.x 1) 8
  cs := [.eq (.x 0) (.k kv), .inv 0 (.mem 0) (.k 0), .inv 4 (.mem 0) (.k 0)]
  need := 4000
/-- `(%gv-set-c '*co-value* v slot)`. -/
def gsetCS : Summ := { gsetS with n := 3, na := 3, need := 5000 }

def lg1 : List (Nat × Summ) := [(dynbAddr, dynbS), (gvCell, cellHS)]
def lg2 : List (Nat × Summ) := [(gvSet, gsetS)]
def gsetR : Summ := sym_lit% Sy.summ [] (sumOf lg1) gvSetF 2 3000 [true, false]
def gsetCR : Summ := sym_lit% Sy.summ [] (sumOf lg2) gvSetCF 3 3000 [false, true]
def gsetCR2 : Summ := sym_lit% Sy.summ [] (sumOf lg2) gvSetCF 3 3000 [false, false, true]

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {fs : UInt64} {M : Nat → UInt8} {P : Prog}

/-- The word of `*co-value*`'s cell may be written, whatever goes in. -/
theorem GI.cval (g : GI E gc W G p fs M) (v : UInt64) :
    (∀ i : Nat, i < 8 → E.O (p.c2 + 7 + i.toUInt64) ∧ ¬ CcW fs (p.c2 + 7 + i.toUInt64) ∧ (gc = true → ∀ c ∈ cfgWords, 8 ≤ (p.c2 + 7 + i.toUInt64 - c).toNat)) ∧
    (gc = true → ∀ M' : Nat → UInt8, (∀ y : UInt64, ¬ CcW fs y → M' y.toNat = M y.toNat) →
      CardIn E.G M' (p.c2 + 7) ∧ Guarded E M' fs (guardLets M' fs p.c2 v = true)) :=
  ⟨fun i hi => g.w _ (g.v2 i hi), fun h M' hM => g.st h M' (fun y _ h1 _ => hM y h1) v⟩

theorem gset_ok (hc : SumOk E P gc (Lam E gc W G p) gvCell cellHS) (h1 : P.fn dynbAddr = some dynbAddrF) (h : P.fn gvSet = some gvSetF) :
    SumOk E P gc (Lam E gc W G p) gvSet gsetS := by
  have hs : ∀ g S, sumOf lg1 g = some S → SumOk E P gc (Lam E gc W G p) g S := sumOf_ok (by
    simp only [lg1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨dynb_ok h1, hc⟩)
  have r := SumOk.of_run h hs (h := []) (m := 2) (fuel := 3000) (or := [true, false]) (S := gsetR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [gsetR, gsetS]
  obtain ⟨x0, g, c⟩ := hc
  have g : GI E gc W G p fs (ρ.m 0).2 := g
  have cl := g.s2
  obtain ⟨g1, g2, g3⟩ := g.armed
  obtain ⟨v1, v2⟩ := g.cval (ρ.x 1).1
  rw [show (ρ.x 22).1 = p.c2 from ok.X 22 (by decide) (by decide) (by decide)]
  exact ⟨⟨g1, by rw [g3]; rfl, .inr x0, g, c, x0, g, cl.hit.1, v1, v2⟩, trivial, fun _ _ => trivial⟩

theorem gsetC_ok (h1 : SumOk E P gc (Lam E gc W G p) gvSet gsetS) (h : P.fn gvSetC = some gvSetCF) :
    SumOk E P gc (Lam E gc W G p) gvSetC gsetCS := by
  have hs : ∀ g S, sumOf lg2 g = some S → SumOk E P gc (Lam E gc W G p) g S := sumOf_ok (by
    simp only [lg2, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact h1)
  have r1 := SumOk.of_run h hs (h := []) (m := 3) (fuel := 3000) (or := [false, true]) (S := gsetCR) (by kernel_rfl)
  have r2 := SumOk.of_run h hs (h := []) (m := 3) (fuel := 3000) (or := [false, false, true]) (S := gsetCR2) (by kernel_rfl)
  refine SumOk.cases (fun ρ b => (CC.cmp (shlW (readZ (ρ.m 0).2 (b.fs + 268438576) 4) 1) 0).eq = false) r1 r2 ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ?_ ?_
  all_goals
    intro ρ b ok hp hc
    have hI := ok.I; have hF := ok.fs
    obtain ⟨fs, gs⟩ := b
    dsimp only at hc hF hp
    simp only [gsetCR, gsetCR2, gsetCS, gsetS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, ite_true, ite_false, hI, show (ρ.x 51).1 = fs from hF] at hc ⊢
    obtain ⟨x0, g', c'⟩ := hc
    have g : GI E gc W G p fs (ρ.m 0).2 := g'
    have c : GCo E W p fs (ρ.m 0).2 := c'
    obtain ⟨g1, g2, g3⟩ := g.armed
    obtain ⟨s1, s2, s3, s4⟩ := c.self.half
  · exact ⟨⟨g1, g3, s1, by rw [hp]; rfl, x0, g', c'⟩, trivial, fun _ _ => trivial⟩
  · have hp : (CC.cmp (shlW (readZ (ρ.m 0).2 (fs + 268438576) 4) 1) 0).eq = true := by revert hp; cases (CC.cmp (shlW (readZ (ρ.m 0).2 (fs + 268438576) 4) 1) 0).eq <;> simp
    have e2 : fs + 268438576 + 4 = fs + 268438580 := by rw [UInt64.add_assoc]; rfl
    rw [e2] at s2 s4
    have lo := c.lo; have hi := c.hi
    have h := nt_shl1 (a := readZ (ρ.m 0).2 (fs + 268438580) 4) (by omega)
    exact ⟨⟨g1, g3, s1, by rw [hp]; rfl, s2, cmp_ne (by rw [h]; simp only [UInt64.reduceToNat]; omega), x0, g', c'⟩, trivial, fun _ _ => trivial⟩
end
end Mvmproof.Co
