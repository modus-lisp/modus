import Mvmproof.Proofs.CoMidA
import Mvmproof.CoSymBody

/-!
# `%native-sym-resolve` of a symbol it has seen before

`*native-sym-cache*` is a vector of 256 conses, the symbol and its function, the symbol's hash (its first slot) saying which.  `hit_ok`: for a symbol that is there the function comes back and nothing is written.
-/
namespace Mvmproof.Co.Symb
variable [Gca]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Entry

/-- The numbers of the functions, the special's key. -/
def symResolveN : Nat := 1721
def kc : UInt64 := 661372074

/-! ## The cache -/
def ch : List (Nat × Summ) := [(gvRefFill, refKS 234 943)]
/-- A cached symbol. -/
def orH : List Bool := [false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
def hitR : Summ := sym_lit% Sy.summ [] (sumOf ch) symResF 1 3000 orH
/-- The symbol's hash, the address of its place in the cache, the cons there. -/
def hsT : T := .ld (.mem 0) (.add (.x 0) (.k 7)) 8
def plT : T := .add (.add vw (.shl (.and hsT (.k 510)) 2)) (.k 7)
def bkT : T := .ld (.mem 0) plT 8
theorem hitR_ : hitR.n = 1 ∧ hitR.na = 1 ∧ hitR.need ≤ 1000 ∧ hitR.m = .mem 0 ∧ hitR.res = .ld (.mem 0) (.add bkT (.k 7)) 8 := by decide +kernel

/-- The special `*native-sym-cache*` has the vector `v`, and in the vector's place for the symbol `w` there is a cons of `w` and `r`. -/
structure Hit (E : Env) (W : UInt64 → Prop) (o : Obj) (fs : UInt64) (M : Nat → UInt8) (v w r : UInt64) : Prop where
  sy : isObj w nilWord = true ∧ w &&& 15 = 9
  ex : ∃ hd hs L b, Wd E W fs M (w - 9) 8 hd ∧ hd &&& 255 = 80 ∧ 0 < hd.toNat / 256 ∧ Wd E W fs M (w + 7) 8 hs ∧ hs.toNat % 2 = 0 ∧
    (isObj v nilWord = true ∧ v &&& 15 = 9 ∧ v ≠ nilWord) ∧ Wd E W fs M (v - 9) 8 L ∧ L &&& 255 = 50 ∧ (hs &&& 510).toNat < L.toNat / 256 * 2 ∧ Wd E W fs M (v + shlW (hs &&& 510) 2 + 7) 8 b ∧
    b ≠ nilWord ∧ b &&& 15 = 1 ∧ Wd E W fs M (b - 1) 8 w ∧ Wd E W fs M (b + 7) 8 r ∧ o false (w - 9) ∧ o false (v - 9) ∧ o true (b - 1)

section
variable {E : Env} {gc : Bool} {W W' : UInt64 → Prop} {G : Gc} {p : Gp} {P : Prog} {Λ : Amb} {fs : UInt64} {M : Nat → UInt8}

theorem Hit.keep {M' : Nat → UInt8} {v w r : UInt64} (h : Hit E W p.ob fs M v w r) (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) : Hit E W p.ob fs M' v w r := by
  obtain ⟨sy, hd, hs, L, b, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5⟩ := h
  exact ⟨sy, hd, hs, L, b, a1.keep hM, a2, a3, a4.keep hM, a5, a6, a7.keep hM, a8, a9, b1.keep hM, b2, b3, b4.keep hM, b5.1.keep hM, b5.2⟩

/-- **A symbol that is in the cache**: its function comes back, nothing is written. -/
theorem hit_ok (H : Fns P) (hS : P.fn symResolveN = some symResF) {A : Act} {K : Nat → Bool} {z : Nat} {cl v w r va vl : UInt64} (hz : 1000 ≤ z) (gi : GI E gc W G p A.sb.fs A.s.mem)
    (co : GCo E W p A.sb.fs A.s.mem) (hv : Gvc E W p A.sb.fs A.s.mem 943 kc cl v) (fr : Free E p A.sb.fs A.s.mem kc) (hit : Hit E W' p.ob A.sb.fs A.s.mem v w r) (st : A.stack = []) (hhd : A.hd = A.hd0)
    (r0 : K 0 = false ∧ A.s.reg 0 = w) (r17 : K 17 = false ∧ A.s.reg 17 = va) (r18 : K 18 = false ∧ A.s.reg 18 = vl) (r19 : K 19 = false ∧ A.s.reg 19 = nilWord) (na : readZ A.s.mem (A.sb.fs + nargsA) 4 = 1)
    (cc : ∀ y, CcW A.sb.fs y → E.O y) :
    ∃ s1 K1, Runs E P gc symResolveN 0 z A K (.ret s1 K1 A.sb A.w) ∧ (K1 16 = false ∧ s1.reg 16 = r) ∧ (K1 17 = false ∧ s1.reg 17 = va) ∧ (K1 18 = false ∧ s1.reg 18 = vl) ∧ (K1 19 = false ∧ s1.reg 19 = nilWord) ∧
      ∀ y : UInt64, ¬ CcW A.sb.fs y → s1.mem y.toNat = A.s.mem y.toNat := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hitR_
  have fn : ∀ {g f}, (g, f) ∈ Co.all → P.fn g = some f := fun h => H _ h
  let Λ : Amb := Ls E gc W G p ⟨kc, cl, v, fun _ => 0⟩
  have SU : ∀ g S, sumOf ch g = some S → SumOk E P gc Λ g S := sumOf_ok (by
    simp only [ch, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact refK_ok (fn (by simp [Co.all])) (by decide) (by decide))
  have S := SumOk.of_run (E := E) (gc := gc) (Λ := Λ) hS SU (h := []) (m := 1) (fuel := 3000) (S := hitR)
    (or := orH) (by kernel_rfl)
  let ρ : Val := Λv Λ A.sb A.s.reg A.s.mem
  have m0 : (ρ.m 0).2 = A.s.mem := rfl
  have x0 : (ρ.x 0).1 = w := r0.2
  have x37 : (ρ.x 37).1 = cl := rfl
  have x29 : (ρ.x 29).1 = kc := rfl
  have x51 : (ρ.x 51).1 = A.sb.fs := rfl
  obtain ⟨⟨o, tg⟩, hd, hs, L, b, h1, h2, h3, h4, h5, ⟨h6, h7, h8⟩, h9, i1, i2, i3, i4, i5, i6, i7, -⟩ := hit
  obtain ⟨g1, g2, g3⟩ := gi.armed
  obtain ⟨s1, K1, q1, q2, q3, q4, q5⟩ := S ρ A K z st hhd (by omega) (fun i hi => by
      rw [a1] at hi
      rcases hi with hi | rfl | rfl
      · obtain rfl : i = 0 := by omega
        exact ⟨r0.1, rfl⟩
      · exact ⟨r17.1, rfl⟩
      · exact ⟨r18.1, rfl⟩) r19.1 r19.2 Λv.ok (by rw [a2]; exact na) (fun _ _ => rfl) cc (by
    have ne : (hs ||| 510).toNat % 2 = 0 := or_even h5 (by decide)
    have ea : (hs &&& 510).toNat % 2 = 0 := and_ev h5
    have la : (hs &&& 510).toNat ≤ 510 := and_le _ _
    have Ll := toNat_lt64 L
    have eL : (shlW (shrW L 8) 1).toNat = L.toNat / 256 * 2 := by
      have e : (shrW L 8).toNat = L.toNat / 256 := nt_shr (by decide)
      rw [nt_shl1 (by omega), e]; omega
    simp only [hitR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true, m0, x0, x37, x29, x51,
      hv.val.eq, h4.eq, h9.eq, i3.eq, i1, h7, i5, i6.eq]
    have nb : (b == 3735879681) = false := beq_eq_false_iff_ne.mpr i4
    have rs : (CC.cmp (hs &&& 510) 0).lt = false := cmp_ge (by omega) (by decide) (Nat.zero_le _)
    exact ⟨g1, g2, co.self.rd, by rw [co.self.eq]; exact ne0 (by have := co.lo; omega), rfl, trivial, gi, co, fr, hv.cell, hv.val.rd, by rw [CC.cmp_eq]; simp [hv.nu], h4.rd, even_beq h5, even_bne ne,
      beq_eq_false_iff_ne.mpr h8, beq_eq_false_iff_ne.mpr fun e => absurd (congrArg UInt64.toNat e) (by have : (3735879681 : UInt64).toNat = 3735879681 := rfl; omega), by decide, h9.rd, h6, by decide, rs,
      h9.rd, h6, by rw [cmp_lt (by omega) (by omega) (by omega)]; rfl, i3.rd, nb, by decide, nb, by decide, i6.rd, by rw [CC.cmp_eq]; simp, nb, by decide, i7.rd⟩)
  refine ⟨s1, K1, q1, ⟨q2, q3.trans ?_⟩, ⟨(q4 17 (by simp)).1, (q4 17 (by simp)).2.trans r17.2⟩, ⟨(q4 18 (by simp)).1, (q4 18 (by simp)).2.trans r18.2⟩, ⟨(q4 19 (by simp)).1, (q4 19 (by simp)).2.trans r19.2⟩,
    fun y hy => (q5 y hy).trans (by rw [a4]; rfl)⟩
  rw [a5]
  simp only [bkT, plT, hsT, vw, T.w, T.ev, m0, x0, x37, hv.val.eq, h4.eq, i3.eq, i7.eq]
end
end Mvmproof.Co.Symb
