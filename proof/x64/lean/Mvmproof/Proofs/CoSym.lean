import Mvmproof.Proofs.CoMidA
import Mvmproof.CoSymBody

/-!
# `%native-sym-resolve` of a symbol it has seen before

`*native-sym-cache*` is a vector of 256 conses, the symbol and its function, the symbol's hash (its first slot) saying which.  `hit_ok`: for a symbol that is there the function comes back and nothing is written.
On the way `%aref-slow` reads the symbol's slot (`slow_ok`).
-/
namespace Mvmproof.Co.Symb
variable [Gca]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Entry

/-- The numbers of the functions, the special's key. -/
def symResolveN : Nat := 1706
def arefSlowN : Nat := 2776
def arefSlow1N : Nat := 2777
def kc : UInt64 := 661372074

/-- `(%aref-slow s i)` for a symbol, and `%aref-slow-1`'s: its slot `i`. -/
def slowS : Summ where
  n := 2
  res := .ld (.mem 0) (.add (.add (.x 0) (.shl (.x 1) 2)) (.k 7)) 8
  cs := [.eq (.and (.x 0) (.k 15)) (.k 9), .rd (.sub (.x 0) (.k 9)) 8, .ob (.x 0), .eq (.and (.ld (.mem 0) (.sub (.x 0) (.k 9)) 8) (.k 255)) (.k 80),
    .jc .blt true (.x 1) (.k 0) false, .jc .bge true (.x 1) (.shl (.shr (.ld (.mem 0) (.sub (.x 0) (.k 9)) 8) 8) 1) false,
    .rd (.add (.add (.x 0) (.shl (.x 1) 2)) (.k 7)) 8]
  need := 300

def sw1 : Run := seg_lit% Sy.run [] (fun _ => none) arefSlow1F 3000 0 (Sy.enter arefSlow1F 2) [false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, false, false, true]
def sw2 : Run := seg_lit% Sy.run [] (fun _ => none) arefSlow1F 3000 634 (syAt arefSlow1F [(16, .k nilWord)] 2) [false, false, false, false, true, true, false, true, true, true, true, false, false]
theorem sw1_ : sw1.1 = 633 ∧ sw1.2.1.st = [] ∧ sw1.2.1.m = .mem 0 ∧ sw1.2.2.2 ≤ 300 ∧ gr sw1.2.1.r 16 = some (.x 0) ∧ gr sw1.2.1.r 17 = some (.x 17) ∧ gr sw1.2.1.r 18 = some (.x 18) ∧ gr sw1.2.1.r 19 = some (.k nilWord) ∧
    gr sw1.2.1.sl 0 = some (.x 0) ∧ gr sw1.2.1.sl 1 = some (.x 1) := by decide +kernel
theorem sw2_ : sw2.1 = 821 ∧ sw2.2.1.st = [] ∧ sw2.2.1.m = .mem 0 ∧ sw2.2.2.2 ≤ 300 ∧ gr sw2.2.1.r 16 = some slowS.res ∧ gr sw2.2.1.r 17 = some (.x 17) ∧ gr sw2.2.1.r 18 = some (.x 18) ∧ gr sw2.2.1.r 19 = some (.k nilWord) := by
  decide +kernel

section
variable {E : Env} {gc : Bool} {W W' : UInt64 → Prop} {G : Gc} {p : Gp} {P : Prog} {Λ : Amb} {fs : UInt64} {M : Nat → UInt8}

theorem slow1_ok (hF : P.fn arefSlow1N = some arefSlow1F) : SumOk E P gc Λ arefSlow1N slowS := by
  intro ρ A K z h0 hhd hz hr k19 r19 Gs hna hM CO hcs
  simp only [slowS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true] at hcs
  obtain ⟨tg, h1, ob, sb, lo, hi, el⟩ := hcs
  have hz : 300 ≤ z := hz
  obtain ⟨a1, a2, a3, a4, b16, b17, b18, b19, s0, s1⟩ := sw1_
  obtain ⟨A1, K1, R1, f1, r1⟩ := seg_goes (z := z) (gc := gc) (E := E) hF (sum := fun _ => none) (fun _ _ h => nomatch h) Gs CO (Rep1.enter (F := arefSlow1F) (m := 2) (by decide) h0 hr k19 r19 hna hM) (r := sw1) (pc := 0) (fuel := 3000)
    (or := [false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, false, false, true]) (by kernel_rfl) (by omega) (by
      simp only [sw1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, tg, sb]
      refine ⟨?_, h1, ob, ?_, ?_, h1, ob, ?_, ?_, h1, ob, ?_, ?_, h1, ob, ?_, ?_, h1, ob, ?_, ?_, h1, ob, ?_, ?_, h1, ob, ?_, ?_, h1, ob, ?_, ?_, h1, ob, ?_⟩ <;> decide)
  rw [a1] at r1
  have st1 : A1.stack = [] := List.length_eq_zero_iff.mp (R1.st.len.trans (congrArg List.length a2))
  have g16 := R1.r 16 _ b16
  have g17 := R1.r 17 _ b17
  have g18 := R1.r 18 _ b18
  have g19 := R1.r 19 _ b19
  -- the instruction that asks whether it is a cons
  have nc : isCons (A1.s.reg 16) (A1.s.reg 19) = false := by
    unfold isCons; rw [g16.2]; show (_ && (ρ.x 0).1 &&& 15 == 1) = false; rw [tg, Bool.and_eq_false_iff]; exact .inr (by decide)
  let A2 : Act := { A1 with s := (A1.s.set 16 nilWord).clobber }
  let K2 := kAfter (.consp 16 16) K1
  have kk : ∀ v, K1 v = false → K2 v = false := fun v h' => by show kAfter _ K1 v = false; unfold kAfter kdef; simp [defs, kO, clob, spilled, h']
  have r2 : ∀ R, Runs E P gc arefSlow1N 634 z A2 K2 R → Runs E P gc arefSlow1N 633 z A1 K1 R := fun R hR =>
    .op (o := .consp 16 16) hF f1 (by kernel_rfl) rfl ⟨⟨by decide, by decide, by decide⟩, fun v hv => by
        obtain rfl | rfl : v = 16 ∨ v = 19 := by simpa [uses] using hv
        · exact g16.1
        · exact g19.1, nofun, nofun, fun _ => nofun, fun _ => trivial⟩ (fun _ _ _ h => nomatch h)
      (by show Mvmproof.step A1.s _ = _; unfold Mvmproof.step; dsimp only; rw [nc, g19.2]; rfl) hR
  have hd2 : A2.hd = A2.hd0 := R1.hd.trans (hhd.trans R1.hd0.symm)
  have fs2 : A2.sb = A.sb := R1.sb
  obtain ⟨c1, c2, c3, c4, c16, c17, c18, c19⟩ := sw2_
  obtain ⟨A3, K3, R3, f3, r3⟩ := seg_goes (z := z) (gc := gc) (E := E) hF (sum := fun _ => none) (fun _ _ h => nomatch h) (ρ := ρ) (A := A2) (K := K2) (Λ := Λ) (by rw [fs2]; exact Gs) (by rw [fs2]; exact CO)
    (Rep1.mid (F := arefSlow1F) (l := [(16, .k nilWord)]) (k := 2) st1 (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨kk 16 g16.1, rfl⟩) ⟨⟨kk 17 g17.1, g17.2⟩, ⟨kk 18 g18.1, g18.2⟩, kk 19 g19.1, g19.2⟩
      (fun i hi => by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact R1.sl 0 _ s0
        · exact R1.sl 1 _ s1)
      (fun y hy => by rw [fs2] at hy; exact (R1.m y hy).trans (by rw [a3]; rfl))) (r := sw2) (pc := 634) (fuel := 3000)
    (or := [false, false, false, false, true, true, false, true, true, true, true, false, false]) (by kernel_rfl) (by omega) (by
      rw [fs2]
      simp only [sw2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, tg, sb]
      refine ⟨?_, h1, ob, ?_, ?_, ?_, ?_, h1, ob, ?_, h1, ob, ?_, ?_, ?_, ?_, ?_, lo, h1, ob, hi, el⟩ <;> decide)
  rw [c1] at r3
  have e1 : A3.sb = A.sb := R3.sb.trans fs2
  have e2 : A3.w = A.w := R3.w.trans R1.w
  refine ⟨A3.s, K3, ?_, (R3.r 16 _ c16).1, (R3.r 16 _ c16).2, fun v hv => ?_, fun y hy => (R3.m y (by rw [fs2]; exact hy)).trans (by rw [c3]; rfl)⟩
  · rw [← e1, ← e2]
    exact r1 _ (r2 _ (r3 _ (.ret hF f3 (by kernel_rfl) (R3.hd.trans (hd2.trans R3.hd0.symm)))))
  · rcases hv with rfl | rfl | rfl
    · exact ⟨(R3.r 17 _ c17).1, (R3.r 17 _ c17).2.trans (hr 17 (by simp)).2.symm⟩
    · exact ⟨(R3.r 18 _ c18).1, (R3.r 18 _ c18).2.trans (hr 18 (by simp)).2.symm⟩
    · exact ⟨(R3.r 19 _ c19).1, (R3.r 19 _ c19).2.trans r19.symm⟩

/-- `%aref-slow` hands it on: no header of an array. -/
def slowS2 : Summ := { slowS with need := 600 }
def slR : Summ := sym_lit% Sy.summ [] (sumOf [(arefSlow1N, slowS)]) arefSlowF 2 3000 [false, true]
theorem slow_ok (hF : P.fn arefSlowN = some arefSlowF) (h1 : P.fn arefSlow1N = some arefSlow1F) : SumOk E P gc Λ arefSlowN slowS2 := by
  refine (SumOk.of_run hF (sum := sumOf [(arefSlow1N, slowS)]) (sumOf_ok (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact slow1_ok h1))
    (h := []) (m := 2) (fuel := 3000) (or := [false, true]) (S := slR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  intro ρ b _ hcs
  simp only [slowS2, slowS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true] at hcs
  obtain ⟨tg, h1, ob, sb, lo, hi, el⟩ := hcs
  simp only [slR, slowS2, slowS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, tg, sb]
  exact ⟨⟨by decide, h1, ob, by decide, trivial, h1, ob, trivial, lo, hi, el⟩, trivial, fun _ _ => trivial⟩

/-! ## The cache -/
def ch : List (Nat × Summ) := [(gvRefFill, refKS 232 935), (arefSlowN, slowS2)]
/-- A cached symbol. -/
def hitR : Summ := sym_lit% Sy.summ [] (sumOf ch) symResF 1 3000 [false, true, false, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
/-- The symbol's hash, the address of its place in the cache, the cons there. -/
def hsT : T := .ld (.mem 0) (.add (.add (.x 0) (.k 0)) (.k 7)) 8
def plT : T := .add (.add vw (.shl (.and hsT (.k 510)) 2)) (.k 7)
def bkT : T := .ld (.mem 0) plT 8
theorem hitR_ : hitR.n = 1 ∧ hitR.na = 1 ∧ hitR.need ≤ 1000 ∧ hitR.m = .mem 0 ∧ hitR.res = .ld (.mem 0) (.add bkT (.k 7)) 8 := by decide +kernel

/-- The special `*native-sym-cache*` has the vector `v`, and in the vector's place for the symbol `w` there is a cons of `w` and `r`. -/
structure Hit (E : Env) (W : UInt64 → Prop) (o : Obj) (fs : UInt64) (M : Nat → UInt8) (v w r : UInt64) : Prop where
  sy : isObj w nilWord = true ∧ w &&& 15 = 9
  ex : ∃ hd hs L b, Wd E W fs M (w - 9) 8 hd ∧ hd &&& 255 = 80 ∧ 0 < hd.toNat / 256 ∧ Wd E W fs M (w + 7) 8 hs ∧ hs.toNat % 2 = 0 ∧
    (isObj v nilWord = true ∧ v &&& 15 = 9 ∧ v ≠ nilWord) ∧ Wd E W fs M (v - 9) 8 L ∧ L &&& 255 = 50 ∧ (hs &&& 510).toNat < L.toNat / 256 * 2 ∧ Wd E W fs M (v + shlW (hs &&& 510) 2 + 7) 8 b ∧
    b ≠ nilWord ∧ b &&& 15 = 1 ∧ Wd E W fs M (b - 1) 8 w ∧ Wd E W fs M (b + 7) 8 r ∧ o false (w - 9) ∧ o false (v - 9) ∧ o true (b - 1)

theorem Hit.keep {M' : Nat → UInt8} {v w r : UInt64} (h : Hit E W p.ob fs M v w r) (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) : Hit E W p.ob fs M' v w r := by
  obtain ⟨sy, hd, hs, L, b, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5⟩ := h
  exact ⟨sy, hd, hs, L, b, a1.keep hM, a2, a3, a4.keep hM, a5, a6, a7.keep hM, a8, a9, b1.keep hM, b2, b3, b4.keep hM, b5.1.keep hM, b5.2⟩

/-- **A symbol that is in the cache**: its function comes back, nothing is written. -/
theorem hit_ok (H : Fns P) (hS : P.fn symResolveN = some symResF) (hA : P.fn arefSlowN = some arefSlowF) (hA1 : P.fn arefSlow1N = some arefSlow1F) {A : Act} {K : Nat → Bool} {z : Nat} {cl v w r va vl : UInt64} (hz : 1000 ≤ z) (gi : GI E gc W G p A.sb.fs A.s.mem)
    (co : GCo E W p A.sb.fs A.s.mem) (hv : Gvc E W p A.sb.fs A.s.mem 935 kc cl v) (fr : Free E p A.sb.fs A.s.mem kc) (hit : Hit E W' p.ob A.sb.fs A.s.mem v w r) (st : A.stack = []) (hhd : A.hd = A.hd0)
    (r0 : K 0 = false ∧ A.s.reg 0 = w) (r17 : K 17 = false ∧ A.s.reg 17 = va) (r18 : K 18 = false ∧ A.s.reg 18 = vl) (r19 : K 19 = false ∧ A.s.reg 19 = nilWord) (na : readZ A.s.mem (A.sb.fs + nargsA) 4 = 1)
    (cc : ∀ y, CcW A.sb.fs y → E.O y) :
    ∃ s1 K1, Runs E P gc symResolveN 0 z A K (.ret s1 K1 A.sb A.w) ∧ (K1 16 = false ∧ s1.reg 16 = r) ∧ (K1 17 = false ∧ s1.reg 17 = va) ∧ (K1 18 = false ∧ s1.reg 18 = vl) ∧ (K1 19 = false ∧ s1.reg 19 = nilWord) ∧
      ∀ y : UInt64, ¬ CcW A.sb.fs y → s1.mem y.toNat = A.s.mem y.toNat := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hitR_
  have fn : ∀ {g f}, (g, f) ∈ Co.all → P.fn g = some f := fun h => H _ h
  let Λ : Amb := Ls E gc W G p ⟨kc, cl, v, fun _ => 0⟩
  have SU : ∀ g S, sumOf ch g = some S → SumOk E P gc Λ g S := sumOf_ok (by
    simp only [ch, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨refK_ok (fn (by simp [Co.all])) (fn (by simp [Co.all])) (by decide) (by decide), slow_ok hA hA1⟩)
  have S := SumOk.of_run (E := E) (gc := gc) (Λ := Λ) hS SU (h := []) (m := 1) (fuel := 3000) (S := hitR)
    (or := [false, true, false, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false]) (by kernel_rfl)
  let ρ : Val := Λv Λ A.sb A.s.reg A.s.mem
  have m0 : (ρ.m 0).2 = A.s.mem := rfl
  have x0 : (ρ.x 0).1 = w := r0.2
  have x37 : (ρ.x 37).1 = cl := rfl
  have x29 : (ρ.x 29).1 = kc := rfl
  have x51 : (ρ.x 51).1 = A.sb.fs := rfl
  obtain ⟨⟨o, tg⟩, hd, hs, L, b, h1, h2, h3, h4, h5, ⟨h6, h7, h8⟩, h9, i1, i2, i3, i4, i5, i6, i7, -⟩ := hit
  have a0 : w + 0 + 7 = w + 7 := by rw [UInt64.add_zero]
  obtain ⟨g1, g2, g3⟩ := gi.armed
  obtain ⟨s1, K1, q1, q2, q3, q4, q5⟩ := S ρ A K z st hhd (by omega) (fun i hi => by
      rw [a1] at hi
      rcases hi with hi | rfl | rfl
      · obtain rfl : i = 0 := by omega
        exact ⟨r0.1, rfl⟩
      · exact ⟨r17.1, rfl⟩
      · exact ⟨r18.1, rfl⟩) r19.1 r19.2 Λv.ok (by rw [a2]; exact na) (fun _ _ => rfl) cc (by
    have e0 : readZ A.s.mem (w + 0 + 7) 8 = hs := by rw [a0]; exact h4.eq
    have ne : (hs ||| 510).toNat % 2 = 0 := or_even h5 (by decide)
    have ea : (hs &&& 510).toNat % 2 = 0 := and_ev h5
    have la : (hs &&& 510).toNat ≤ 510 := and_le _ _
    have hdl := toNat_lt64 hd
    have Ll := toNat_lt64 L
    have ed : (shlW (shrW hd 8) 1).toNat = hd.toNat / 256 * 2 := by
      have e : (shrW hd 8).toNat = hd.toNat / 256 := nt_shr (by decide)
      rw [nt_shl1 (by omega), e]; omega
    have eL : (shlW (shrW L 8) 1).toNat = L.toNat / 256 * 2 := by
      have e : (shrW L 8).toNat = L.toNat / 256 := nt_shr (by decide)
      rw [nt_shl1 (by omega), e]; omega
    simp only [hitR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true, m0, x0, x37, x29, x51,
      hv.val.eq, e0, h9.eq, i3.eq, h1.eq, h2, i1, tg, h7, i5, i6.eq]
    have nT : (!(CC.cmp w 3735883785).eq) = true := by
      have : w ≠ nilWord + 0x1008 := by unfold isObj at o; simp only [Bool.and_eq_true, bne_iff_ne] at o; exact o.2
      rw [CC.cmp_eq]; simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact this
    have nb : (b == 3735879681) = false := beq_eq_false_iff_ne.mpr i4
    have rs : (CC.cmp (hs &&& 510) 0).lt = false := cmp_ge (by omega) (by decide) (Nat.zero_le _)
    have w0 : ∀ i : Nat, i < 8 → E.O (w + 0 + 7 + i.toUInt64) ∧ ¬ CcW A.sb.fs (w + 0 + 7 + i.toUInt64) := by rw [a0]; exact h4.rd
    exact ⟨g1, g2, co.self.rd, by rw [co.self.eq]; exact ne0 (by have := co.lo; omega), rfl, trivial, gi, co, fr, hv.cell, hv.val.rd, by rw [CC.cmp_eq]; simp [hv.nu], by decide, nT, h1.rd, o, by decide, by decide, by decide, by decide,
      trivial, h1.rd, o, trivial, by decide, by rw [cmp_lt (by decide) (by omega) (by rw [ed]; show 0 < _; omega)]; rfl, w0, even_beq h5, even_bne ne, beq_eq_false_iff_ne.mpr h8,
      beq_eq_false_iff_ne.mpr fun e => absurd (congrArg UInt64.toNat e) (by have : (3735879681 : UInt64).toNat = 3735879681 := rfl; omega), by decide, h9.rd, h6, by decide, rs, h9.rd, h6,
      by rw [cmp_lt (by omega) (by omega) (by omega)]; rfl, i3.rd, nb, by decide, nb, by decide, i6.rd, by rw [CC.cmp_eq]; simp, nb, by decide, i7.rd⟩)
  refine ⟨s1, K1, q1, ⟨q2, q3.trans ?_⟩, ⟨(q4 17 (by simp)).1, (q4 17 (by simp)).2.trans r17.2⟩, ⟨(q4 18 (by simp)).1, (q4 18 (by simp)).2.trans r18.2⟩, ⟨(q4 19 (by simp)).1, (q4 19 (by simp)).2.trans r19.2⟩,
    fun y hy => (q5 y hy).trans (by rw [a4]; rfl)⟩
  rw [a5]
  simp only [bkT, plT, hsT, vw, T.w, T.ev, m0, x0, x37, hv.val.eq, a0, h4.eq, i3.eq, i7.eq]
end
end Mvmproof.Co.Symb
