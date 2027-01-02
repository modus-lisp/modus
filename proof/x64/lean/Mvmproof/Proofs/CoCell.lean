import Mvmproof.Proofs.CoSeg

/-!
# `%gv-cell`

It finds the cell of `*co-value*`: down the globals table to its buckets, `%ht-hash` for the bucket, and along that
bucket's chain, a loop with the stop flag's poll in it.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof

/-- `(%ht-hash '*co-value* nil mask)`. -/
def hashS : Summ := { n := 3, res := .and (.k kvMix) (.x 2), cs := [.eq (.x 0) (.k kv), .eq (.x 1) (.k nilWord), .eq (.and (.x 2) (.k 1)) (.k 0)], need := 400 }
def hashR : Summ := sym_lit% Sy.summ [] (fun _ => none) htHashF 3 3000 [true, false, false, true, true, false, true, false, false]

def pOr : List Bool := List.replicate 23 false ++ [true] ++ List.replicate 5 false
def lc : List (Nat × Summ) := [(htHash, hashS)]
/-- To the loop; round it, to the poll; from there back to its head; and out of it. -/
def cP := seg_lit% Sy.run [] (sumOf lc) gvCellF 103 0 (Sy.enter gvCellF 1) pOr
def cT := seg_lit% Sy.run [] (sumOf lc) gvCellF 3000 220 (syAt gvCellF [] 7) [false, false, false, false, true, false, false]
def cY := seg_lit% Sy.run [] (sumOf lc) gvCellF 2 311 (syAt gvCellF [] 7) [false]
def cX := seg_lit% Sy.run [] (sumOf lc) gvCellF 3000 220 (syAt gvCellF [] 7) [false, false, false, false, false]

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {fs : UInt64} {M : Nat → UInt8} {P : Prog} {Λ : Amb}

theorem hash_ok (h : P.fn htHash = some htHashF) : SumOk E P gc Λ htHash hashS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Λ) h (sum := fun _ => none) (fun _ _ h => nomatch h) (h := []) (m := 3) (fuel := 3000)
    (or := [true, false, false, true, true, false, true, false, false]) (S := hashR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) fun ρ b _ hc => ?_
  simp only [hashS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev] at hc
  obtain ⟨h0, h1, h2⟩ := hc
  have h2' : (ρ.x 2).1.toNat % 2 = 0 := by rw [← nt_even, h2]; rfl
  refine ⟨?_, ?_, fun _ _ => rfl⟩
  · simp only [hashR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true]
    rw [h0, h1]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, even_bne (or_even (by decide) h2')⟩
  · simp only [hashR, hashS, T.w, T.ev]; rw [h0]; rfl

theorem lc_ok (h : P.fn htHash = some htHashF) : ∀ g S, sumOf lc g = some S → SumOk E P gc Λ g S := sumOf_ok (by
  simp only [lc, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact hash_ok h)

/-- What the loop knows of the activation. -/
structure InLoop (A : Act) (K : Nat → Bool) (M : Nat → UInt8) (x : Nat → UInt64) (va vl : UInt64) : Prop where
  st : A.stack = []
  hd : A.hd = A.hd0
  sl : ∀ i, i < 7 → A.slot i = some (x i)
  k17 : K 17 = false ∧ A.s.reg 17 = va
  k18 : K 18 = false ∧ A.s.reg 18 = vl
  k19 : K 19 = false ∧ A.s.reg 19 = nilWord
  m : ∀ y : UInt64, ¬ CcW A.sb.fs y → A.s.mem y.toNat = M y.toNat

def xs (x : Nat → UInt64) (va vl : UInt64) : Nat → UInt64 := fun i => if i = 17 then va else if i = 18 then vl else x i

theorem InLoop.rep {A : Act} {K : Nat → Bool} {x : Nat → UInt64} {va vl : UInt64} (h : InLoop A K M x va vl) :
    Rep1 (Λv Λ A.sb (xs x va vl) M) A gvCellF.n (syAt gvCellF [] 7) A K :=
  Rep1.mid h.st (fun _ h => nomatch h) ⟨h.k17, h.k18, h.k19⟩ (fun i hi => by
    rw [h.sl i hi]; have : i ≠ 17 := by omega
    have : i ≠ 18 := by omega
    have : i < 19 := by omega
    simp [Λv, xs, *]) h.m

theorem InLoop.of {A A' : Act} {K K' : Nat → Bool} {x x' : Nat → UInt64} {va vl : UInt64} {s : Sy} (h : InLoop A K M x va vl) (H : Rep1 (Λv Λ A.sb (xs x va vl) M) A gvCellF.n s A' K')
    (hst : s.st = []) (h17 : gr s.r 17 = some (.x 17)) (h18 : gr s.r 18 = some (.x 18)) (h19 : gr s.r 19 = some (.k nilWord)) (hm : s.m = .mem 0)
    (hs : ∀ i, i < 7 → ∃ e, gr s.sl i = some e ∧ e.w (Λv Λ A.sb (xs x va vl) M) = x' i) : InLoop A' K' M x' va vl where
  st := List.length_eq_zero_iff.mp (H.st.len.trans (by rw [hst]; rfl))
  hd := by rw [H.hd, H.hd0]; exact h.hd
  sl := fun i hi => by obtain ⟨e, h1, h2⟩ := hs i hi; rw [H.sl i e h1, h2]
  k17 := H.r 17 _ h17
  k18 := H.r 18 _ h18
  k19 := H.r 19 _ h19
  m := fun y hy => by rw [H.sb] at hy; rw [H.m y hy, hm]; rfl

theorem car6 {x : Nat → UInt64} {va vl : UInt64} {b : Bases} : (T.ld (.mem 0) (.sub (.x 6) (.k 1)) 8).w (Λv Λ b (xs x va vl) M) = readZ M (x 6 - 1) 8 := rfl
theorem cdr6 {x : Nat → UInt64} {va vl : UInt64} {b : Bases} : (T.ld (.mem 0) (.add (.x 6) (.k 7)) 8).w (Λv Λ b (xs x va vl) M) = readZ M (x 6 + 7) 8 := rfl

/-- The loop: along the chain to the cell. -/
theorem loop (hF : P.fn gvCell = some gvCellF) (hH : P.fn htHash = some htHashF) {c cur : UInt64} {b : Bases} (hc : Chain E W p.ob b.fs M c cur) (kc : Car E W p.ob b.fs M c kv) (stop : Wd E W b.fs M stopFlag 8 0)
    (CO : ∀ y, CcW b.fs y → E.O y) {va vl : UInt64} {z : Nat} (hz : 1000 ≤ z) : ∀ {A : Act} {K : Nat → Bool} {x : Nat → UInt64}, A.sb = b → InLoop A K M x va vl → x 0 = kv → x 6 = cur →
      ∃ s1 K1, Runs E P gc gvCell 220 z A K (.ret s1 K1 A.sb A.w) ∧ (K1 16 = false ∧ s1.reg 16 = c) ∧ (K1 17 = false ∧ s1.reg 17 = va) ∧ (K1 18 = false ∧ s1.reg 18 = vl) ∧
        (K1 19 = false ∧ s1.reg 19 = nilWord) ∧ ∀ y : UInt64, ¬ CcW b.fs y → s1.mem y.toNat = M y.toNat := by
  let Λ0 : Amb := {}
  have cmp_nil : ∀ {a : UInt64}, a ≠ nilWord → (a == nilWord) = false := fun h => by simpa using h
  have tg : ∀ {a : UInt64}, a &&& 15 = 1 → (!(CC.cmp (shlW (a &&& 15) 1) 2).eq) = false := fun h => by rw [h]; decide
  induction hc with
  | @hit cur h =>
    intro A K x eb I x0 x6
    subst eb
    obtain ⟨A1, K1, R1, f1, r1⟩ := seg_goes (z := z) (gc := gc) (E := E) hF (lc_ok (Λ := Λ0) hH) Λv.ok CO I.rep (r := cX) (pc := 220) (fuel := 3000) (or := [false, false, false, false, false]) (by kernel_rfl)
      (by show 272 ≤ z; omega) (by
        simp only [cX, Λv, xs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true,
          Nat.reduceLT, Nat.reduceEqDiff, x0, x6, h.at_.eq, kc.at_.eq]
        exact ⟨cmp_nil h.nn, tg h.tag, h.at_.rd, cmp_nil kc.nn, tg kc.tag, kc.at_.rd, by decide⟩)
    have J := I.of (x' := x) R1 rfl rfl rfl rfl rfl (by
      intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩)
    have e16 := R1.r 16 _ rfl
    refine ⟨_, _, r1 _ (by
      have := Runs.ret (E := E) (P := P) (gc := gc) (pc := 359) (K := K1) hF f1 (by kernel_rfl) J.hd
      rwa [R1.sb, R1.w] at this), ⟨e16.1, e16.2.trans (car6.trans (by rw [x6]; exact h.at_.eq))⟩, J.k17, J.k18, J.k19, fun y hy => J.m y (by rw [R1.sb]; exact hy)⟩
  | @next cur e k d h he hk hd h1 ih =>
    intro A K x eb I x0 x6
    subst eb
    obtain ⟨A1, K1, R1, f1, r1⟩ := seg_goes (z := z) (gc := gc) (E := E) hF (lc_ok (Λ := Λ0) hH) Λv.ok CO I.rep (r := cT) (pc := 220) (fuel := 3000) (or := [false, false, false, false, true, false, false]) (by kernel_rfl)
      (by show 272 ≤ z; omega) (by
        simp only [cT, Λv, xs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true,
          Nat.reduceLT, Nat.reduceEqDiff, x0, x6, h.at_.eq, he.at_.eq]
        exact ⟨cmp_nil h.nn, tg h.tag, h.at_.rd, cmp_nil he.nn, tg he.tag, he.at_.rd, cmp_ne fun q => hk (u64_eq q), cmp_nil hd.nn, tg hd.tag, hd.at_.rd⟩)
    let x' : Nat → UInt64 := fun i => if i = 6 then d else x i
    have J := I.of (x' := x') R1 rfl rfl rfl rfl rfl (by
      intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      iterate 6 exact ⟨_, rfl, rfl⟩
      exact ⟨.ld (.mem 0) (.add (.x 6) (.k 7)) 8, rfl, cdr6.trans (by rw [x6]; exact hd.at_.eq)⟩)
    have sb1 : A1.sb = A.sb := R1.sb
    let A2 : Act := { A1 with s := A1.s.clobber }
    have J2 : InLoop A2 K1 M x' va vl := ⟨J.st, J.hd, J.sl, J.k17, J.k18, J.k19, J.m⟩
    have dn : d ≠ nilWord := by cases h1 with | hit q => exact q.nn | next q => exact q.nn
    obtain ⟨A3, K3, R3, f3, r3⟩ := seg_goes (z := z) (gc := gc) (E := E) hF (lc_ok (Λ := Λ0) hH) Λv.ok (by show ∀ y, CcW A1.sb.fs y → _; rw [sb1]; exact CO) J2.rep (r := cY) (pc := 311) (fuel := 2) (or := [false]) (by kernel_rfl)
      (by show 272 ≤ z; omega) (by
        simp only [cY, Λv, xs, x', List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ite_true, ite_false, Nat.reduceLT, Nat.reduceEqDiff]
        exact cmp_nil dn)
    have J3 := J2.of (x' := x') R3 rfl rfl rfl rfl rfl (by
      intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩)
    have sb3 : A3.sb = A.sb := R3.sb.trans sb1
    obtain ⟨s1, K4, run, rest⟩ := ih sb3 J3 x0 rfl
    refine ⟨s1, K4, r1 _ (.yieldH hF f1 (by kernel_rfl) ?_ (fun i hi => (stop.rd i hi).1) (r3 _ ?_)), rest⟩
    · rw [← readZ_8, ← stop.eq]
      exact readZ_congr fun i hi => J.m _ (by rw [sb1]; exact (stop.rd i hi).2)
    · rwa [sb3, show A3.w = A.w from R3.w.trans R1.w] at run

/-- The bucket's index: `n` the vector's length as a fixnum word. -/
theorem idx {L : UInt64} (h1 : 0 < L.toNat / 256) (h2 : L.toNat / 256 < 2 ^ 48) : let n := shlW (shrW L 8) 1
    (!(CC.test (n ||| 2) 1).eq) = false ∧ subOv n 2 = false ∧ n - 2 &&& 1 = 0 ∧ (!(CC.test (kvMix &&& (n - 2)) 1).eq) = false ∧
    (CC.cmp (kvMix &&& (n - 2)) 0).lt = false ∧ (!(CC.cmp (kvMix &&& (n - 2)) n).lt) = false := by
  intro n
  have a := nt_shr (a := L) (n := 8) (by decide)
  have b : n.toNat = 2 * (L.toNat / 256) := by rw [show n = shlW (shrW L 8) 1 from rfl, nt_shl1 (by rw [a]; omega), a]
  generalize n = n at b
  have c : (n - 2).toNat = n.toNat - 2 := nt_sub (by rw [b]; show 2 ≤ _; omega)
  have d : (kvMix &&& (n - 2)).toNat ≤ n.toNat - 2 := by rw [UInt64.toNat_and, c]; exact Nat.and_le_right
  have e : (kvMix &&& (n - 2)).toNat % 2 = 0 := by
    rw [UInt64.toNat_and, ← Nat.and_one_is_mod, Nat.and_assoc, Nat.and_one_is_mod, c, show (n.toNat - 2) % 2 = 0 by omega]; exact Nat.and_zero _
  refine ⟨even_bne (or_even (by omega) (by decide)), ?_, u64_eq (by rw [nt_even, c]; show _ = 0; omega), even_bne e, cmp_ge (by omega) (by decide) (Nat.zero_le _), by rw [cmp_lt (by omega) (by omega) (by omega)]; rfl⟩
  exact no_subOv (by omega) (by decide)

/-- `(%gv-cell '*co-value*)` answers `*co-value*`'s cell. -/
theorem gvCell_ok (hF : P.fn gvCell = some gvCellF) (hH : P.fn htHash = some htHashF) : SumOk E P gc (Lam E gc W G p) gvCell cellHS := by
  intro ρ A K z h0 hhd hz hr k19 r19 Gs hna hM CO hcs
  simp only [cellHS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, T.mm, Gs.I] at hcs
  obtain ⟨x0, g⟩ := hcs
  have g : GI E gc W G p A.sb.fs (ρ.m 0).2 := g
  obtain ⟨⟨ht, d0, d1, d2, d3, d4, d5, h, v, L, b, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, -⟩, st⟩ := g.tab
  have cmp_nil : ∀ {a : UInt64}, a ≠ nilWord → (a == nilWord) = false := fun h => by simpa using h
  have tg : ∀ {a : UInt64}, a &&& 15 = 1 → (!(CC.cmp (shlW (a &&& 15) 1) 2).eq) = false := fun h => by rw [h]; decide
  have H0 := Rep1.enter (F := gvCellF) (m := 1) (by decide) h0 hr k19 r19 hna hM
  obtain ⟨A1, K1, R1, f1, r1⟩ := seg_goes (z := z) (gc := gc) (E := E) hF (lc_ok (Λ := Lam E gc W G p) hH) Gs CO H0 (r := cP) (pc := 0) (fuel := 103) (or := pOr) (by kernel_rfl)
      (by show cP.2.2.2 ≤ z; have : cP.2.2.2 ≤ 3000 := by decide
          exact Nat.le_trans this hz) (by
        simp only [cP, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, T.mm, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true]
        generalize (ρ.m 0).2 = M at *
        simp only [x0, a0.eq, a1.at_.eq, a2.at_.eq, a3.at_.eq, a4.at_.eq, a5.at_.eq, a6.at_.eq, a7.at_.eq, a8.at_.eq, a12.eq,
          tg a1.tag, tg a2.tag, tg a3.tag, tg a4.tag, tg a5.tag, tg a6.tag, tg a7.tag, tg a8.tag]
        have ht0 : (CC.cmp ht 0).eq = false := cmp_f fun q => by have := a1.tag; rw [u64_eq q] at this; exact absurd this (by decide)
        have o1 : (!(CC.test v 1).eq) = true := by rw [test1]; simp [a11]
        obtain ⟨i1, i2, i3, i4, i5, i6⟩ := idx a13 a14
        have b0 : b ≠ nilWord := by cases a16 with | hit q => exact q.nn | next q => exact q.nn
        have nl : ∀ {a : UInt64}, a ≠ nilWord → (a == 3735879681) = false := cmp_nil
        exact ⟨a0.rd, ht0, nl a1.nn, trivial, nl a1.nn, trivial, a1.at_.rd, nl a2.nn, trivial, nl a2.nn, trivial, a2.at_.rd, nl a3.nn, trivial, a3.at_.rd, nl a4.nn, trivial, a4.at_.rd,
          nl a5.nn, trivial, a5.at_.rd, nl a6.nn, trivial, a6.at_.rd, nl a7.nn, trivial, a7.at_.rd, nl a8.nn, nl a8.nn, trivial, a8.at_.rd, nl a10, o1, a12.rd, a9, i1, i2, rfl, trivial, i3, i4, i5, a12.rd, a9, i6,
          a15.rd, by rw [show (513086848 : UInt64) = kvMix from rfl, a15.eq]; exact nl b0⟩)
  let x : Nat → UInt64 := fun i => match gr cP.2.1.sl i with | some e => e.w ρ | none => 0
  have xe : x 0 = kv := x0
  have xb : x 6 = b := by
    show T.w ρ _ = b
    simp only [cP, T.w, T.ev, T.mm]
    generalize (ρ.m 0).2 = M at *
    simp only [x0, a0.eq, a1.at_.eq, a2.at_.eq, a3.at_.eq, a4.at_.eq, a5.at_.eq, a6.at_.eq, a7.at_.eq, a8.at_.eq, a12.eq]
    exact a15.eq
  have I : InLoop A1 K1 (ρ.m 0).2 x (ρ.x 17).1 (ρ.x 18).1 := {
    st := List.length_eq_zero_iff.mp (R1.st.len.trans rfl)
    hd := by rw [R1.hd, R1.hd0]; exact hhd
    sl := by
      intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact R1.sl _ _ rfl
    k17 := R1.r 17 _ rfl
    k18 := R1.r 18 _ rfl
    k19 := R1.r 19 _ rfl
    m := fun y hy => by rw [R1.sb] at hy; rw [R1.m y hy]; rfl }
  have hz' : 1000 ≤ z := Nat.le_trans (by decide) hz
  obtain ⟨s1, K2, run, q1, q2, q3, q4, q5⟩ := loop hF hH (b := A.sb) a16 ⟨g.s2.nn, g.s2.tag, g.s2.car, g.s2.hp⟩ st CO hz' R1.sb I xe xb
  rw [R1.sb, R1.w] at run
  refine ⟨s1, K2, r1 _ run, q1.1, q1.2.trans (Gs.X 22 (by decide) (by decide) (by decide)).symm, ?_, fun y hy => q5 y hy⟩
  rintro v (rfl | rfl | rfl)
  · exact ⟨q2.1, q2.2.trans (hr 17 (by simp)).2.symm⟩
  · exact ⟨q3.1, q3.2.trans (hr 18 (by simp)).2.symm⟩
  · exact ⟨q4.1, q4.2.trans r19.symm⟩
end
end Mvmproof.Co
