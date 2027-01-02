import Mvmproof.Proofs.CoGlob

/-!
# The coroutine code's own small functions
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof

/-- The three ways an inline read of a global goes: main without a binding stack, main with one, a coroutine. -/
def rd0 : List Bool := [false, false, true, false, false, false, false, false, false]
def rd1 : List Bool := [false, false, false, false, false, false, false, false, false, false]
def rd2 : List Bool := [false, true]

/-- The functions `%co-get` and its like call. -/
def sGet (g : Nat) : Option Summ := if g = gvRefFill then some (refS kc 866 21) else if g = Co.read64 then some read64S else if g = Co.write64 then some write64S else none
def get0 : Summ := sym_lit% Sy.summ [] sGet coGetF 1 3000 (rd0 ++ [false])
def get1 : Summ := sym_lit% Sy.summ [] sGet coGetF 1 3000 (rd1 ++ [false])
def get2 : Summ := sym_lit% Sy.summ [] sGet coGetF 1 3000 (rd2 ++ [false])

/-- The functions below these are the image's. -/
structure Base (P : Prog) : Prop where
  r64 : P.fn Co.read64 = some read64F
  w64 : P.fn Co.write64 = some write64F
  ref : P.fn gvRefFill = some gvRefFillF
  dyn : P.fn dynbAddr = some dynbAddrF

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {fs : UInt64} {M : Nat → UInt8} {P : Prog}

theorem sGet_ok (B : Base P) : ∀ g S, sGet g = some S → SumOk E P gc (Lam E gc W G p) g S := by
  intro g S h
  unfold sGet at h
  split at h
  · rename_i hg; cases h; subst hg; exact ref_kc B.ref B.dyn
  split at h
  · rename_i hg; cases h; subst hg; exact read64_ok B.r64
  split at h
  · rename_i hg; cases h; subst hg; exact write64_ok B.w64
  · cases h

theorem T.sm {ρ : Val} {t : T} {l : List C} {E : Env} (h : ∀ c ∈ isSm t ++ l, c.holds ρ E gc fs) :
    ((t.w ρ).toNat % 2 = 0 ∧ (t.w ρ).toNat < 2 ^ 48) ∧ ∀ c ∈ l, c.holds ρ E gc fs :=
  ⟨isSm_iff.mp fun c hc => h c (List.mem_append_left _ hc), fun c hc => h c (List.mem_append_right _ hc)⟩

/-- A summary of a function that reads `*co-ctl*`: shown for main without a binding stack, for main with one, and for a coroutine. -/
theorem SumOk.three {g : Nat} {S S0 S1 S2 : Summ} (h0 : SumOk E P gc (Lam E gc W G p) g S0) (h1 : SumOk E P gc (Lam E gc W G p) g S1)
    (h2 : SumOk E P gc (Lam E gc W G p) g S2) (n0 : S.n = S0.n ∧ S0.need ≤ S.need) (n1 : S.n = S1.n ∧ S1.need ≤ S.need) (n2 : S.n = S2.n ∧ S2.need ≤ S.need)
    (hi : C.inv 0 (.mem 0) (.k 0) ∈ S.cs)
    (c0 : ∀ ρ b, (Lam E gc W G p).Ok ρ b → GI E gc W G p b.fs (ρ.m 0).2 → Wd E W b.fs (ρ.m 0).2 (b.fs + 268438576) 8 0 → Wd E W b.fs (ρ.m 0).2 268438880 8 0 →
      (∀ c ∈ S.cs, c.holds ρ E gc b.fs) → (∀ c ∈ S0.cs, c.holds ρ E gc b.fs) ∧ S0.res.w ρ = S.res.w ρ ∧ ∀ y : UInt64, ¬ CcW b.fs y → S0.m.mm ρ y.toNat = S.m.mm ρ y.toNat)
    (c1 : ∀ ρ b v, (Lam E gc W G p).Ok ρ b → GI E gc W G p b.fs (ρ.m 0).2 → Wd E W b.fs (ρ.m 0).2 (b.fs + 268438576) 8 0 → v ≠ 0 → Wd E W b.fs (ρ.m 0).2 268438880 8 v →
      Wd E W b.fs (ρ.m 0).2 268588933 1 0 → Wd E W b.fs (ρ.m 0).2 268587077 1 0 →
      (∀ c ∈ S.cs, c.holds ρ E gc b.fs) → (∀ c ∈ S1.cs, c.holds ρ E gc b.fs) ∧ S1.res.w ρ = S.res.w ρ ∧ ∀ y : UInt64, ¬ CcW b.fs y → S1.m.mm ρ y.toNat = S.m.mm ρ y.toNat)
    (c2 : ∀ ρ b, (Lam E gc W G p).Ok ρ b → GI E gc W G p b.fs (ρ.m 0).2 → GCo E W p b.fs (ρ.m 0).2 →
      (∀ c ∈ S.cs, c.holds ρ E gc b.fs) → (∀ c ∈ S2.cs, c.holds ρ E gc b.fs) ∧ S2.res.w ρ = S.res.w ρ ∧ ∀ y : UInt64, ¬ CcW b.fs y → S2.m.mm ρ y.toNat = S.m.mm ρ y.toNat)
    (k0 : S.na = S0.na := by rfl) (k1 : S.na = S1.na := by rfl) (k2 : S.na = S2.na := by rfl) : SumOk E P gc (Lam E gc W G p) g S := by
  intro ρ A K z s0 hhd hz' hr k19 r19 Gs hna hM Wc hcs
  have hg : GI E gc W G p A.sb.fs (ρ.m 0).2 := by
    have := hcs _ hi
    simp only [C.holds, Gs.I] at this
    exact this
  have fin : ∀ {S' : Summ}, SumOk E P gc (Lam E gc W G p) g S' → S.n = S'.n ∧ S'.need ≤ S.need → S.na = S'.na →
      ((∀ c ∈ S'.cs, c.holds ρ E gc A.sb.fs) ∧ S'.res.w ρ = S.res.w ρ ∧ ∀ y : UInt64, ¬ CcW A.sb.fs y → S'.m.mm ρ y.toNat = S.m.mm ρ y.toNat) →
      ∃ s1 K1, Runs E P gc g 0 z A K (.ret s1 K1 A.sb A.w) ∧ K1 16 = false ∧ s1.reg 16 = S.res.w ρ ∧
        (∀ v, v = 17 ∨ v = 18 ∨ v = 19 → K1 v = false ∧ s1.reg v = A.s.reg v) ∧
        ∀ y : UInt64, ¬ CcW A.sb.fs y → s1.mem y.toNat = S.m.mm ρ y.toNat := by
    intro S' h e k ⟨d1, d2, d3⟩
    obtain ⟨s1, K1, a, b, c, d, e⟩ := h ρ A K z s0 hhd (by omega) (e.1 ▸ hr) k19 r19 Gs (k ▸ hna) hM Wc d1
    exact ⟨s1, K1, a, b, c.trans d2, d, fun y hy => (e y hy).trans (d3 y hy)⟩
  rcases hg.me with ⟨h3, h4⟩ | h3
  · rcases h4 with ⟨_, h5⟩ | ⟨_, ⟨v, h5, h6⟩, h7, h8⟩
    · exact fin h0 n0 k0 (c0 ρ _ Gs hg h3 h5 hcs)
    · exact fin h1 n1 k1 (c1 ρ _ v Gs hg h3 h5 h6 h7 h8 hcs)
  · exact fin h2 n2 k2 (c2 ρ _ Gs hg h3 hcs)

/-- `*co-ctl*` is bound, a fixnum, and so is its sum with a small one. -/
theorem GI.plus (g : GI E gc W G p fs M) {x : UInt64} (h1 : x.toNat % 2 = 0) (h2 : x.toNat < 2 ^ 48) :
    (CC.cmp G.c 195932341).eq = false ∧ (!(CC.test (G.c ||| x) 1).eq) = false ∧ addOv G.c x = false ∧ G.c + x &&& 1 = 0 ∧ shrW (G.c + x) 62 = 0 := by
  obtain ⟨c1, c2, c3⟩ := g.ctl
  have a := nt_add (a := G.c) (b := x) (by omega)
  refine ⟨cmp_f (by simp only [UInt64.reduceToNat]; omega), even_bne (or_even c1 h1), no_addOv (by omega), u64_eq ?_, u64_eq ?_⟩
  · rw [nt_even, a]; simp only [UInt64.reduceToNat]; omega
  · rw [nt_shr62, a]; simp only [UInt64.reduceToNat]; omega

theorem coGet_ok (B : Base P) (h : P.fn coGet = some coGetF) : SumOk E P gc (Lam E gc W G p) coGet coGetS := by
  have r0 := SumOk.of_run h (sGet_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) B) (h := []) (m := 1) (fuel := 3000) (or := rd0 ++ [false]) (S := get0) (by kernel_rfl)
  have r1 := SumOk.of_run h (sGet_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) B) (h := []) (m := 1) (fuel := 3000) (or := rd1 ++ [false]) (S := get1) (by kernel_rfl)
  have r2 := SumOk.of_run h (sGet_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) B) (h := []) (m := 1) (fuel := 3000) (or := rd2 ++ [false]) (S := get2) (by kernel_rfl)
  refine SumOk.three r0 r1 r2 ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ (List.mem_cons_self ..) ?_ ?_ ?_
  intro ρ b ok g hs hb hc; rotate_left
  intro ρ b v ok g hs v0 hb f1 f2 hc; rotate_left
  intro ρ b ok g hs hc; rotate_left
  all_goals
    have hI := ok.I; have hF := ok.fs; have hX : (ρ.x 20).1 = G.c := ok.X 20 (by decide) (by decide) (by decide)
    have hX1 : (ρ.x 21).1 = p.c1 := ok.X 21 (by decide) (by decide) (by decide)
    obtain ⟨fs, gs⟩ := b
    dsimp only at hc hF g hs ⊢
    simp only [coGetS] at hc
    have h2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨⟨h3, h3'⟩, h4⟩ := T.sm (fun c hc' => hc c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc')))
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at h4
    simp only [get0, get1, get2, coGetS, adr, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, hX, hX1, show (ρ.x 51).1 = fs from hF, g.cv.eq,
      show p.cv + 3464 + 7 = p.cv + 3471 by rw [UInt64.add_assoc]; rfl, g.s1.at_.eq, g.v1.eq, g.s1.car.eq] at h2 h3 h3' h4 ⊢
  all_goals obtain ⟨t1, t2, t3, t4, t5⟩ := g.plus h3 h3'
  · exact ⟨pre0 g hs hb (hit_ g g.s1 ⟨g.v1.rd, t1, t2, t3, h2, t4, t5, h4⟩), trivial, fun _ _ => trivial⟩
  · exact ⟨pre1 g hs v0 hb f1 (hit_ g g.s1 ⟨g.v1.rd, t1, t2, t3, h2, t4, t5, h4⟩), trivial, fun _ _ => trivial⟩
  · exact ⟨pre2 g hs ⟨trivial, trivial, g, hs, g.v1.rd, by rw [t1]; rfl, t2, t3, h2, t4, t5, h4⟩, trivial, fun _ _ => trivial⟩
end
end Mvmproof.Co
