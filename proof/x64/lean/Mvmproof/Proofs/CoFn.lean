import Mvmproof.Proofs.CoSym

/-!
# The tests of `%funcall-gf-1` and `%funcall-ic-1`

`%gf-p` of a generic function and `%interp-closure-p` of a closure the interpreter made are T, `%gf-name` is the generic function's second slot; nothing is written.  Each compares the object's first word with a
constant of the image's.
-/
namespace Mvmproof.Co.Symb
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Entry

/-- Where the image keeps the vector of its constants. -/
def cvA : UInt64 := 268439472
/-- Its constants 20 and 409, the marks of the two. -/
def mk1 : T := .ld (.mem 0) (.add (.ld (.mem 0) (.k cvA) 8) (.k 167)) 8
def mk2 : T := .ld (.mem 0) (.add (.add (.ld (.mem 0) (.k cvA) 8) (.k 3272)) (.k 7)) 8
def hd0 : T := .ld (.mem 0) (.sub (.x 0) (.k 9)) 8
def gfPS : Summ where
  n := 1
  res := .k tWord
  cs := [.eq (.and (.x 0) (.k 15)) (.k 9), .rd (.sub (.x 0) (.k 9)) 8, .ob (.x 0), .eq (.and hd0 (.k 255)) (.k 50), .jc .bge true (.k 2) (.shl (.shr hd0 8) 1) false,
    .rd (.add (.x 0) (.k 7)) 8, .rd (.k cvA) 8, .jc .beq false (.ld (.mem 0) (.k cvA) 8) (.k 1) false, .rd (.add (.ld (.mem 0) (.k cvA) 8) (.k 167)) 8, .jc .beq true mk1 (.k 0) false,
    .jc .beq true (.ld (.mem 0) (.add (.x 0) (.k 7)) 8) mk1 true]
  need := 300
def gfNameS : Summ where
  n := 1
  res := .ld (.mem 0) (.add (.x 0) (.k 15)) 8
  cs := [.eq (.and (.x 0) (.k 15)) (.k 9), .rd (.sub (.x 0) (.k 9)) 8, .ob (.x 0), .eq (.and hd0 (.k 255)) (.k 50), .jc .bge true (.k 2) (.shl (.shr hd0 8) 1) false, .rd (.add (.x 0) (.k 15)) 8]
  need := 300
def icPS : Summ where
  n := 1
  res := .k tWord
  cs := [.nl (.x 0) (.k nilWord) false, .eq (.and (.x 0) (.k 15)) (.k 1), .rd (.sub (.x 0) (.k 1)) 8, .rd (.k cvA) 8, .jc .beq false (.ld (.mem 0) (.k cvA) 8) (.k 1) false,
    .rd (.add (.add (.ld (.mem 0) (.k cvA) 8) (.k 3272)) (.k 7)) 8, .jc .beq true mk2 (.k 0) false, .jc .beq true (.ld (.mem 0) (.sub (.x 0) (.k 1)) 8) mk2 true]
  need := 300

def gp1 : Run := seg_lit% Sy.run [] (fun _ => none) gfPF 3000 0 (Sy.enter gfPF 1) [false, false, true, false, false, false]
/-- The state after the question whether it is a cons, the answer being no. -/
def noCons (s : Sy) : Sy := { s with r := s.r.set 16 (some (.k nilWord)), cc := none }
def gp2 : Run := seg_lit% Sy.run [] (fun _ => none) gfPF 3000 37 (noCons gp1.2.1) [false, true, false, false, true, true, false, false, false, false, true]
def gnR : Summ := sym_lit% Sy.summ [] (fun _ => none) gfNameF 1 3000 [false, true, true, false, false]
def icR : Summ := sym_lit% Sy.summ [] (fun _ => none) icPF 1 3000 [false, false, false, false, false, false, true]
theorem gp1_ : gp1.1 = 36 ∧ gp1.2.2.2 ≤ 300 ∧ gr gp1.2.1.r 4 = some (.x 0) ∧ gr gp1.2.1.r 19 = some (.k nilWord) := by decide +kernel
theorem gp2_ : gp2.1 = 190 ∧ gp2.2.1.st = [] ∧ gp2.2.1.m = .mem 0 ∧ gp2.2.2.2 ≤ 300 ∧ gr gp2.2.1.r 16 = some (.k tWord) ∧ gr gp2.2.1.r 17 = some (.x 17) ∧ gr gp2.2.1.r 18 = some (.x 18) ∧ gr gp2.2.1.r 19 = some (.k nilWord) := by
  decide +kernel

section
variable {E : Env} {gc : Bool} {P : Prog} {Λ : Amb} {ρ : Val} {A0 A : Act} {K : Nat → Bool} {F : Fn} {f z pc : Nat} {s : Sy}

theorem noCons_goes (hF : P.fn f = some F) (H : Rep1 ρ A0 F.n s A K) (hz : Fits F.n A.stack.length z) {a : Nat} (hb : F.body[pc]? = some (.op (.consp 16 a))) (ia : inReg a = true) {e : T} (ha : gr s.r a = some e)
    (nc : e.w ρ &&& 15 = 9) (h19 : gr s.r 19 = some (.k nilWord)) : Goes E P gc f z ρ A0 F.n pc A K (pc + 1) (noCons s) := by
  have ga := H.r a _ ha
  have g19 := H.r 19 _ h19
  have n0 : isCons (A.s.reg a) (A.s.reg 19) = false := by unfold isCons; rw [ga.2, nc, Bool.and_eq_false_iff]; exact .inr (by decide)
  have kk : ∀ v, v = 16 ∨ K v = false → kAfter (.consp 16 a) K v = false := fun v h => by
    unfold kAfter kdef; rcases h with rfl | h <;> simp [defs, kO, clob, spilled, *]
  refine ⟨{ A with s := (A.s.set 16 nilWord).clobber }, kAfter (.consp 16 a) K, { H with r := fun v x h => ?_, cc := fun _ _ _ h => nomatch h }, fun R hR =>
    .op (o := .consp 16 a) hF hz hb rfl ⟨⟨by decide, (inReg_ok ia).1, by decide⟩, fun v hv => by
        obtain rfl | rfl : v = a ∨ v = 19 := by simpa [uses] using hv
        · exact ga.1
        · exact g19.1, nofun, nofun, fun _ => nofun, fun _ => trivial⟩ (fun _ _ _ _ h => nomatch h)
      (by show Mvmproof.step A.s _ = _; unfold Mvmproof.step; dsimp only; rw [n0, g19.2]; rfl) hR⟩
  rcases gr_set h with ⟨rfl, h'⟩ | ⟨hne, h'⟩
  · cases h'; exact ⟨kk _ (.inl rfl), rfl⟩
  · have := H.r _ _ h'
    exact ⟨kk _ (.inr this.1), by show (if v = 16 then _ else A.s.reg v) = _; rw [if_neg hne]; exact this.2⟩

theorem gfP_ok (hF : P.fn gfP = some gfPF) : SumOk E P gc Λ gfP gfPS := by
  intro ρ A K z h0 hhd hz hr k19 r19 Gs hna hM CO hcs
  simp only [gfPS, hd0, mk1, cvA, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true] at hcs
  obtain ⟨tg, h1, ob, sb, ln, s0, c0, c1, c2, c3, c4⟩ := hcs
  have hz : 300 ≤ z := hz
  have nn : ((ρ.x 0).1 == 3735879681) = false := beq_eq_false_iff_ne.mpr fun e => by rw [e] at tg; revert tg; decide
  have nT : (!(CC.cmp (ρ.x 0).1 3735883785).eq) = true := by
    have : (ρ.x 0).1 ≠ nilWord + 0x1008 := by unfold isObj at ob; simp only [Bool.and_eq_true, bne_iff_ne] at ob; exact ob.2
    rw [CC.cmp_eq]; simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact this
  have od : (CC.test (ρ.x 0).1 1).eq = false := by
    rw [CC.test_eq, beq_eq_false_iff_ne]
    intro e
    have : (ρ.x 0).1 &&& 1 = (ρ.x 0).1 &&& 15 &&& 1 := by rw [UInt64.and_assoc]; rfl
    rw [e, tg] at this; exact absurd this (by decide)
  have l2 : 2 < (shlW (shrW (readZ (ρ.m 0).2 ((ρ.x 0).1 - 9) 8) 8) 1).toNat := by
    have a := nt_shr (a := readZ (ρ.m 0).2 ((ρ.x 0).1 - 9) 8) (n := 8) (by decide)
    have b := toNat_lt64 (readZ (ρ.m 0).2 ((ρ.x 0).1 - 9) 8)
    have e := nt_shl1 (a := shrW (readZ (ρ.m 0).2 ((ρ.x 0).1 - 9) 8) 8) (by omega)
    refine Nat.lt_of_not_le fun q => ?_
    rw [cmp_ge (by decide) (by omega) q] at ln; exact absurd ln (by decide)
  have l3 : (shlW (shrW (readZ (ρ.m 0).2 ((ρ.x 0).1 - 9) 8) 8) 1).toNat < 2 ^ 63 := by
    have a := nt_shr (a := readZ (ρ.m 0).2 ((ρ.x 0).1 - 9) 8) (n := 8) (by decide)
    have b := toNat_lt64 (readZ (ρ.m 0).2 ((ρ.x 0).1 - 9) 8)
    rw [nt_shl1 (by omega)]; omega
  obtain ⟨a1, a2, a3, a4⟩ := gp1_
  obtain ⟨⟨A1, K1, R1, r1⟩, f1⟩ := run_goes (z := z) (gc := gc) (E := E) hF Gs CO (sum := fun _ => none) (fun _ _ h => nomatch h) (h := []) 3000 (Rep1.enter (F := gfPF) (m := 1) (by decide) h0 hr k19 r19 hna hM)
    (pc := 0) (or := [false, false, true, false, false, false]) (pc' := gp1.1) (s' := gp1.2.1) (cs := gp1.2.2.1) (w := gp1.2.2.2) (by kernel_rfl) (by omega) (by
      simp only [gp1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true, tg, sb]
      exact ⟨od, nn, by decide, nn, h1, ob, by decide, by decide⟩)
  rw [a1] at r1
  obtain ⟨A2, K2, R2, r2⟩ := noCons_goes (E := E) (P := P) (gc := gc) (z := z) hF R1 (by unfold Fits; rw [R1.st.len]; exact f1) (pc := 36) (a := 4) rfl rfl a3 tg a4
  obtain ⟨b1, b2, b3, b4, b16, b17, b18, b19⟩ := gp2_
  obtain ⟨⟨A3, K3, R3, r3⟩, f3⟩ := run_goes (z := z) (gc := gc) (E := E) hF Gs CO (sum := fun _ => none) (fun _ _ h => nomatch h) (h := []) 3000 R2
    (pc := 37) (or := [false, true, false, false, true, true, false, false, false, false, true]) (pc' := gp2.1) (s' := gp2.2.1) (cs := gp2.2.2.1) (w := gp2.2.2.2) (by kernel_rfl) (by omega) (by
      simp only [gp2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true, tg, sb, UInt64.add_zero]
      exact ⟨by decide, h1, ob, by decide, h1, ob, cmp_ge l3 (by decide) (Nat.le_of_lt l2), by decide, nT, h1, ob, by decide, by decide, h1, ob,
        by rw [cmp_lt (by decide) l3 (by show 0 < _; omega)]; rfl, s0, c0, c1, c2, c3, c4⟩)
  rw [b1] at r3
  have st3 : A3.stack = [] := List.length_eq_zero_iff.mp (R3.st.len.trans (congrArg List.length b2))
  refine ⟨A3.s, K3, ?_, (R3.r 16 _ b16).1, (R3.r 16 _ b16).2, fun v hv => ?_, fun y hy => (R3.m y hy).trans (by rw [b3]; rfl)⟩
  · rw [← R3.sb, ← R3.w]
    exact r1 _ (r2 _ (r3 _ (.ret hF (by unfold Fits; rw [R3.st.len]; exact f3) (by kernel_rfl) (R3.hd.trans (hhd.trans R3.hd0.symm)))))
  · rcases hv with rfl | rfl | rfl
    · exact ⟨(R3.r 17 _ b17).1, (R3.r 17 _ b17).2.trans (hr 17 (by simp)).2.symm⟩
    · exact ⟨(R3.r 18 _ b18).1, (R3.r 18 _ b18).2.trans (hr 18 (by simp)).2.symm⟩
    · exact ⟨(R3.r 19 _ b19).1, (R3.r 19 _ b19).2.trans r19.symm⟩

theorem gfName_ok (hF : P.fn gfName = some gfNameF) : SumOk E P gc Λ gfName gfNameS := by
  refine (SumOk.of_run (E := E) (gc := gc) (Λ := Λ) hF (sum := fun _ => none) nofun (h := []) (m := 1) (fuel := 3000) (S := gnR) (or := [false, true, true, false, false]) (by kernel_rfl)).of_eq rfl (by decide) fun ρ b _ hcs => ?_
  simp only [gfNameS, hd0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true] at hcs
  obtain ⟨tg, h1, ob, sb, ln, s1⟩ := hcs
  have e : (ρ.x 0).1 + 8 + 7 = (ρ.x 0).1 + 15 := by rw [UInt64.add_assoc]; rfl
  have nT : (!(CC.cmp (ρ.x 0).1 3735883785).eq) = true := by
    have : (ρ.x 0).1 ≠ nilWord + 0x1008 := by unfold isObj at ob; simp only [Bool.and_eq_true, bne_iff_ne] at ob; exact ob.2
    rw [CC.cmp_eq]; simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact this
  simp only [gnR, gfNameS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, tg, sb, e]
  exact ⟨⟨by decide, nT, h1, ob, by decide, by decide, h1, ob, ln, s1⟩, trivial, fun _ _ => trivial⟩

theorem icP_ok (hF : P.fn icP = some icPF) : SumOk E P gc Λ icP icPS := by
  refine (SumOk.of_run (E := E) (gc := gc) (Λ := Λ) hF (sum := fun _ => none) nofun (h := []) (m := 1) (fuel := 3000) (S := icR) (or := [false, false, false, false, false, false, true]) (by kernel_rfl)).of_eq rfl (by decide) fun ρ b _ hcs => ?_
  simp only [icPS, mk2, cvA, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true] at hcs
  obtain ⟨nn, tg, s0, c0, c1, c2, c3, c4⟩ := hcs
  simp only [icR, icPS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true, tg]
  exact ⟨⟨nn, by decide, nn, by decide, s0, c0, c1, c2, c3, c4⟩, rfl, fun _ _ => trivial⟩
end
end Mvmproof.Co.Symb
