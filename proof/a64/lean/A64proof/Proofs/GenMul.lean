import A64proof.Proofs.MulFacts
import A64proof.Proofs.MulRun1
import A64proof.Proofs.MulRun2
import A64proof.Proofs.MulRun3
import A64proof.Proofs.MulRun4
import A64proof.Proofs.GenSlow

/-!
# `GENERIC-MULTIPLY` at an overflow

`generic_mul`: called with two fixnums whose product is none, neither of them the least fixnum, it returns a new bignum, the product (with the least: `GenLeast.lean`).  `mul_slow`: so does `mul-checked`.  The
theorems are about any program that has the instructions of `mulT`, which `imgcheck` finds in the image.
-/
namespace A64proof
open Mvmproof
namespace Sym

theorem mul_runs : ∀ c ∈ mulCases, bigB c.n 32 mulZ c.lo' c.hi' (run mulT c.facts none 3000 2974 0 two) = true := by
  have h1 := mul_runs1; have h2 := mul_runs2; have h3 := mul_runs3; have h4 := mul_runs4
  rw [Bool.not_not] at h1 h2 h3 h4
  have e : mulCases = (mulCases.drop 0).take 9 ++ ((mulCases.drop 9).take 9 ++ ((mulCases.drop 18).take 9 ++ (mulCases.drop 27).take 9)) := by decide
  intro c hc
  rw [e] at hc
  rcases List.mem_append.mp hc with h | h
  · exact List.all_eq_true.mp h1 c h
  · rcases List.mem_append.mp h with h | h
    · exact List.all_eq_true.mp h2 c h
    · rcases List.mem_append.mp h with h | h
      · exact List.all_eq_true.mp h3 c h
      · exact List.all_eq_true.mp h4 c h

variable {V : Env} {P : Prog} {B : Act} {K : Nat → Bool}

/-- The bytes that the product of the fixnums `a` and `b` takes: more when both have two digits. -/
def mulN (a b : UInt64) : Nat := if (untag a).natAbs < 2 ^ 31 ∨ (untag b).natAbs < 2 ^ 31 then 224 else 352

/-- An overflow, in numbers. -/
theorem mul_over {a b : UInt64} (hb : isFix b) (h : mulOv (sarW a 1) b = true) : untag a * untag b < -2 ^ 62 ∨ 2 ^ 62 ≤ untag a * untag b := by
  have h := of_decide_eq_true h
  have e : (sarW a 1).toInt64.toInt * b.toInt64.toInt = 2 * (untag a * untag b) := by
    show untag a * ival b = _
    rw [fix_ival hb, Int.mul_left_comm]
  rw [e] at h; omega

theorem mem_cases : ∀ sa sb : Bool, ∀ k ∈ [MK.b1, .a1, .two false false, .two false true, .two true false, .two true true], ∀ lz : Bool, (sa = sb → lz = false) →
    (⟨sa, sb, k, lz⟩ : MCase) ∈ mulCases := by decide

theorem mulFix_facts {ρ : Nat → UInt64} {n : Nat} (hr : Room V B.s n 32) (hρ : More V B.s ρ) (ha : isFix (B.s.reg 0)) (hb : isFix (B.s.reg 1)) : Facts (mulFix n) ρ := by
  have r0 : ρ 0 = B.s.reg 0 := hρ 0 (by decide)
  have r1 : ρ 1 = B.s.reg 1 := hρ 1 (by decide)
  have r17 : ρ 17 = B.s.reg 17 := hρ 17 (by decide)
  have r18 : ρ 18 = B.s.reg 18 := hρ 18 (by decide)
  have r19 : ρ 19 = B.s.reg 19 := hρ 19 (by decide)
  have h1 := hr.room; have h2 := hr.low; have h3 := hr.al; have h4 := (hr.long (by decide)).1
  intro p hp
  simp only [mulFix, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [C.ev, E.ev, r0, r1, r17, r18, r19]
  · refine decide_eq_true ⟨h3, h1, h2, Nat.le_of_not_lt fun g => ?_, h4⟩
    have g' : (tWord - B.s.reg 17).toNat = (0xDEAD1009 + 2 ^ 64 - (B.s.reg 17).toNat) % 2 ^ 64 := by
      rw [UInt64.toNat_sub, show tWord.toNat = 0xDEAD1009 from rfl]; omega
    have hlt := (B.s.reg 17).toNat_lt
    refine hr.notT ((tWord - B.s.reg 17).toNat - 9) (by omega) (UInt64.toNat_inj.mp ?_)
    rw [UInt64.toNat_add, show ∀ m : Nat, m.toUInt64.toNat = m % 2 ^ 64 from fun m => UInt64.toNat_ofNat', show (0xDEAD1000 : UInt64).toNat = 0xDEAD1000 from rfl]; omega
  · exact fix_tz (by unfold isFix; omega)
  · exact fix_tz ha
  · exact fix_tz hb
  · exact fix_obj ha
  · exact fix_obj hb
  · rw [beq_eq_false_iff_ne]; intro e; exact hr.nil (by rw [← e]; rfl)
  · exact beq_self_eq_true _

/-- What a negative operand is asked. -/
theorem minus_facts {ρ : Nat → UInt64} {r : Nat} {e : E} {n : Nat} (h : 2 ^ 63 < (ρ r).toNat) (he : Is (e.ev ρ) n) : Facts (isMinus r e) ρ := by
  intro p hp
  simp only [isMinus, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · have := (ρ r).toNat_lt
    have e : sgn (0 - ρ r) = false := by rw [sgn_toNat, UInt64.toNat_sub, show (0 : UInt64).toNat = 0 from rfl, decide_eq_false_iff_not]; omega
    show subOv 0 (ρ r) = false
    unfold subOv
    rw [e, show sgn 0 = false from by decide, bne_self_eq_false, Bool.and_false]
  · exact is_lt0 he

/-- The case of two operands, and words for its names. -/
theorem mul_facts (hr : Room V B.s (mulN (B.s.reg 0) (B.s.reg 1)) 32) (ha : isFix (B.s.reg 0)) (hb : isFix (B.s.reg 1)) (na : (B.s.reg 0).toNat ≠ 2 ^ 63) (nb : (B.s.reg 1).toNat ≠ 2 ^ 63)
    (hv : mulOv (sarW (B.s.reg 0) 1) (B.s.reg 1) = true) :
    ∃ c ∈ mulCases, ∃ ρ, c.n = mulN (B.s.reg 0) (B.s.reg 1) ∧ More V B.s ρ ∧ Facts c.facts ρ ∧ isFix (c.lo'.ev ρ) ∧ isFix (c.hi'.ev ρ) ∧ 0 ≤ untag (c.lo'.ev ρ) ∧
      untag (c.lo'.ev ρ) + untag (c.hi'.ev ρ) * 2 ^ 62 = untag (B.s.reg 0) * untag (B.s.reg 1) := by
  have hov := mul_over hb hv
  have hA := abs_word ha na; have hB := abs_word hb nb
  obtain ⟨X, hX⟩ : ∃ X, X = (untag (B.s.reg 0)).natAbs := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (untag (B.s.reg 1)).natAbs := ⟨_, rfl⟩
  have hn : mulN (B.s.reg 0) (B.s.reg 1) = if X < 2 ^ 31 ∨ Y < 2 ^ 31 then 224 else 352 := by rw [hX, hY]; rfl
  rw [← hX] at hA; rw [← hY] at hB
  -- the signs
  obtain ⟨sa, ea, wa⟩ : ∃ sa : Bool, untag (B.s.reg 0) = (if sa then -1 else 1) * (X : Int) ∧
      (if sa then 2 ^ 63 < (B.s.reg 0).toNat ∧ Is (0 - B.s.reg 0) X else (B.s.reg 0).toNat < 2 ^ 63 ∧ Is (B.s.reg 0) X) := by
    rcases hA with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨false, by simpa using h3, h1, h2⟩
    · exact ⟨true, by simpa using h3, h1, h2⟩
  obtain ⟨sb, eb, wb⟩ : ∃ sb : Bool, untag (B.s.reg 1) = (if sb then -1 else 1) * (Y : Int) ∧
      (if sb then 2 ^ 63 < (B.s.reg 1).toNat ∧ Is (0 - B.s.reg 1) Y else (B.s.reg 1).toNat < 2 ^ 63 ∧ Is (B.s.reg 1) Y) := by
    rcases hB with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨false, by simpa using h3, h1, h2⟩
    · exact ⟨true, by simpa using h3, h1, h2⟩
  have ep : untag (B.s.reg 0) * untag (B.s.reg 1) = (if sa != sb then -1 else 1) * ((X * Y : Nat) : Int) := by
    rw [ea, eb, Int.natCast_mul]; cases sa <;> cases sb <;> simp [Int.neg_mul, Int.mul_neg]
  have big : 2 ^ 62 ≤ X * Y ∧ ((sa != sb) = true → X * Y ≠ 2 ^ 62) := by
    rw [ep] at hov
    cases h : sa != sb <;> rw [h] at hov <;> simp only [Bool.false_eq_true, if_false, if_true] at hov
    · exact ⟨by omega, fun h => by cases h⟩
    · exact ⟨by omega, fun _ => by omega⟩
  have lX : X < 2 ^ 62 := by cases sa <;> exact wa.2.2
  have lY : Y < 2 ^ 62 := by cases sb <;> exact wb.2.2
  have x0 : X ≠ 0 := by rintro rfl; rw [Nat.zero_mul] at big; omega
  have y0 : Y ≠ 0 := by rintro rfl; rw [Nat.mul_zero] at big; omega
  -- the case
  obtain ⟨k, hk, fit, hkn⟩ : ∃ k ∈ [MK.b1, .a1, .two false false, .two false true, .two true false, .two true true],
      (∀ sa sb lz, MCase.fits ⟨sa, sb, k, lz⟩ X Y) ∧ (∀ sa sb lz, MCase.n ⟨sa, sb, k, lz⟩ = mulN (B.s.reg 0) (B.s.reg 1)) := by
    by_cases h1 : Y < 2 ^ 31
    · have h2 : 2 ^ 31 ≤ X := Nat.le_of_not_lt fun h => by have := dig h h1; omega
      exact ⟨.b1, by simp, fun _ _ _ => ⟨h2, h1⟩, fun _ _ _ => by rw [hn, if_pos (.inr h1)]; rfl⟩
    · by_cases h2 : X < 2 ^ 31
      · exact ⟨.a1, by simp, fun _ _ _ => ⟨h2, by omega⟩, fun _ _ _ => by rw [hn, if_pos (.inl h2)]; rfl⟩
      · refine ⟨.two (decide (X % 2 ^ 31 = 0)) (decide (X * Y / 2 ^ 62 / 2 ^ 31 = 0)), ?_, fun _ _ _ => ⟨by omega, by omega, rfl, rfl⟩, fun _ _ _ => by rw [hn, if_neg (by omega)]; rfl⟩
        cases decide (X % 2 ^ 31 = 0) <;> cases decide (X * Y / 2 ^ 62 / 2 ^ 31 = 0) <;> simp
  obtain ⟨c, hc⟩ : ∃ c : MCase, c = ⟨sa, sb, k, (sa != sb) && decide (X * Y % 2 ^ 62 = 0)⟩ := ⟨_, rfl⟩
  have csa : c.sa = sa := by rw [hc]
  have csb : c.sb = sb := by rw [hc]
  have cneg : c.neg = (sa != sb) := by rw [hc]; rfl
  have clz : c.neg = true → c.lz = decide (X * Y % 2 ^ 62 = 0) := by rw [cneg]; intro h; rw [hc]; simp only [h, Bool.true_and]
  have cn : c.n = mulN (B.s.reg 0) (B.s.reg 1) := by rw [hc]; exact hkn _ _ _
  have cfit : c.fits X Y := by rw [hc]; exact fit _ _ _
  have mem : c ∈ mulCases := by rw [hc]; exact mem_cases sa sb k hk _ (fun h => by rw [h, bne_self_eq_false, Bool.false_and])
  clear hc
  -- the words
  have fr := mul_fresh c mem
  have hN : Named (nameD (rho V B.s) c.defs) c.defs := nameD_named fr
  have hρ : More V B.s (nameD (rho V B.s) c.defs) := fun i hi => nameD_old fr i hi
  revert hN hρ
  generalize nameD (rho V B.s) c.defs = ρ
  intro hN hρ
  have r0 : ρ 0 = B.s.reg 0 := hρ 0 (by decide)
  have r1 : ρ 1 = B.s.reg 1 := hρ 1 (by decide)
  obtain ⟨N1, N2⟩ := named_app hN
  obtain ⟨N2, N3⟩ := named_app N2
  obtain ⟨Na, Nb⟩ := named_app N1
  have z : (0 : UInt64).toNat % 2 = 0 := rfl
  -- the absolute values
  have A : Is (c.a.ev ρ) X ∧ slt (ρ 0) 0 = c.sa ∧ Facts (if c.sa then isMinus 0 (.x 200) else []) ρ ∧ (c.sa = true → Is (ρ 200) X) := by
    unfold MCase.a; rw [csa] at Na ⊢
    cases sa with
    | false =>
      have wa : _ ∧ _ := wa
      exact ⟨by show Is (ρ 0) X; rw [r0]; exact wa.2, by rw [r0]; exact is_lt0 wa.2, (fun p hp => by cases hp), (fun h => by cases h)⟩
    | true =>
      have wa : _ ∧ _ := wa
      have e : ρ 200 = 0 - ρ 0 := Na (200, .sub (.k 0) (.x 0)) (List.mem_cons_self ..)
      have i : Is (ρ 200) X := by rw [e, r0]; exact wa.2
      refine ⟨i, ?_, minus_facts (by rw [r0]; exact wa.1) (e := .x 200) i, fun _ => i⟩
      rw [r0, slt_val, show (0 : UInt64).toNat = 0 from rfl, decide_eq_true_iff]
      have := (B.s.reg 0).toNat_lt; have := wa.1; split <;> omega
  have A' : Is (c.b.ev ρ) Y ∧ slt (ρ 1) 0 = c.sb ∧ Facts (if c.sb then isMinus 1 (.x 201) else []) ρ ∧ (c.sb = true → Is (ρ 201) Y) := by
    unfold MCase.b; rw [csb] at Nb ⊢
    cases sb with
    | false =>
      have wb : _ ∧ _ := wb
      exact ⟨by show Is (ρ 1) Y; rw [r1]; exact wb.2, by rw [r1]; exact is_lt0 wb.2, (fun p hp => by cases hp), (fun h => by cases h)⟩
    | true =>
      have wb : _ ∧ _ := wb
      have e : ρ 201 = 0 - ρ 1 := Nb (201, .sub (.k 0) (.x 1)) (List.mem_cons_self ..)
      have i : Is (ρ 201) Y := by rw [e, r1]; exact wb.2
      refine ⟨i, ?_, minus_facts (by rw [r1]; exact wb.1) (e := .x 201) i, fun _ => i⟩
      rw [r1, slt_val, show (0 : UInt64).toNat = 0 from rfl, decide_eq_true_iff]
      have := (B.s.reg 1).toNat_lt; have := wb.1; split <;> omega
  obtain ⟨iA, sA, fA, gA⟩ := A
  obtain ⟨iB, sB, fB, gB⟩ := A'
  have ne0 : ∀ {w : UInt64}, untag w ≠ 0 → (w == 0) = false := fun h => by rw [beq_eq_false_iff_ne]; rintro rfl; exact h (by decide)
  have u0 : untag (ρ 0) ≠ 0 := by rw [r0]; omega
  have u1 : untag (ρ 1) ≠ 0 := by rw [r1]; omega
  -- the product
  obtain ⟨fM, iL, iH, fK⟩ := mag_val iA iB cfit N2
  obtain ⟨fS, fF, l1, l2, l3, l4⟩ := sgn_val iL iH (by omega) (fun h h' => by have := big.2 (cneg ▸ h); omega) clz N3
  refine ⟨c, mem, ρ, cn, hρ, ?_, l1, l2, l3, ?_⟩
  · refine facts_append (cn ▸ mulFix_facts hr hρ ha hb) (facts_append (facts_append (facts_append (fun p hp => ?_) (facts_append fA fB)) (facts_append fK fF)) (facts_append (fun p hp => ?_) fun p hp => ?_))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact sA
      · exact sB
      · exact ne0 u0
      · exact ne0 u1
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
      refine fix_tz (x := ρ d.1) ?_
      rcases List.mem_append.mp hd with hd | hd
      · rcases List.mem_append.mp hd with hd | hd
        · cases h : c.sa <;> rw [h] at hd
          · cases hd
          · rcases List.mem_singleton.mp hd with rfl; exact (gA h).fix
        · cases h : c.sb <;> rw [h] at hd
          · cases hd
          · rcases List.mem_singleton.mp hd with rfl; exact (gB h).fix
      · rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨n, hn⟩ := fM d hd; exact hn.fix
        · exact fS d hd
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
      exact beq_iff_eq.mpr (hN d hd)
  · rw [l4, ep, cneg]; congr 1
    have : X * Y % 2 ^ 62 + X * Y / 2 ^ 62 * 2 ^ 62 = X * Y := by omega
    omega

/-- `GENERIC-MULTIPLY` of two fixnums whose product is none makes a bignum, their product. -/
theorem generic_mul {z : Nat} (hT : Has P mulT) (htp : tpOf V B.w = V.fs) (hB : B.hd = B.hd0) (hl : B.stack = [])
    (h0 : K 0 = false) (h1 : K 1 = false) (h17 : K 17 = false) (h18 : K 18 = false) (h19 : K 19 = false) (hr : Room V B.s (mulN (B.s.reg 0) (B.s.reg 1)) 32) (hz : mulZ ≤ z)
    (ha : isFix (B.s.reg 0)) (hb : isFix (B.s.reg 1)) (na : (B.s.reg 0).toNat ≠ 2 ^ 63) (nb : (B.s.reg 1).toNat ≠ 2 ^ 63)
    (hv : mulOv (sarW (B.s.reg 0) 1) (B.s.reg 1) = true) :
    Makes V P 2974 z (mulN (B.s.reg 0) (B.s.reg 1)) B K (untag (B.s.reg 0) * untag (B.s.reg 1)) 32 := by
  obtain ⟨c, hc, ρ, hn, hρ, hF, f1, f2, f3, f4⟩ := mul_facts hr ha hb na nb hv
  rw [← f4, ← hn]; rw [← hn] at hr
  exact big_sound hT hρ hF (mul_runs c hc) htp hB hl h0 h1 h17 h18 h19 hr (by unfold MCase.n; split <;> decide) hz f1 f2 f3

theorem Room.of_same {s s' : S} {n w : Nat} (h : Room V s n w) (e17 : s'.reg 17 = s.reg 17) (e18 : s'.reg 18 = s.reg 18) (e19 : s'.reg 19 = s.reg 19) (em : s'.mem = s.mem) :
    Room V s' n w :=
  ⟨e17 ▸ h.heap, e17 ▸ h.al, e17 ▸ h.own, by rw [e17, e18]; exact h.room, e18 ▸ h.low, e17 ▸ h.notT, e19 ▸ h.nil, h.cnt, h.mv, e17 ▸ h.sepC, e17 ▸ h.sepM,
    fun hw => by rw [e17, e19, em]; exact h.long hw⟩

/-- The argument count is not where the threads are asked to stop. -/
theorem Room.gen {n a b : Nat} (h : Room V B.s n 32) : Room V (genU V B a b).s n 32 := by
  have e17 : (genU V B a b).s.reg 17 = B.s.reg 17 := rfl
  have e18 : (genU V B a b).s.reg 18 = B.s.reg 18 := rfl
  have e19 : (genU V B a b).s.reg 19 = B.s.reg 19 := rfl
  obtain ⟨l1, l2, l3⟩ := h.long (by decide)
  refine ⟨e17 ▸ h.heap, e17 ▸ h.al, e17 ▸ h.own, by rw [e17, e18]; exact h.room, e18 ▸ h.low, e17 ▸ h.notT, e19 ▸ h.nil, h.cnt, h.mv, e17 ▸ h.sepC, e17 ▸ h.sepM,
    fun _ => ⟨by rw [e17, e19]; exact l1, ?_, by rw [e17]; exact l3⟩⟩
  rw [← l2]
  refine readZ_agree fun i hi => ?_
  show writeN B.s.mem (V.fs + nargsA) 2 4 _ = _
  refine writeN_other _ _ _ _ _ (Nat.le_of_not_lt fun hlt => (l3 i hi).2.2.1 _ hlt ?_)
  show _ = _ + UInt64.ofNat _
  rw [UInt64.ofNat_toNat, UInt64.add_comm (V.fs + nargsA), UInt64.sub_add_cancel]

/-- `mul-checked Vd Va Vb` where the product of the fixnums at Va and Vb is no fixnum. -/
theorem mul_slow {f pc z : Nat} {Fn : Fn} {d a b : Nat} {off : Int} (hT : Has P mulT) (hg : P.gen .mul = some 2974) (hf : P.fn f = some Fn)
    (hi : Fn.body[pc]? = some (.x (.mulc d a b off))) (ho : (XOp.mulc d a b off).ok) (htp : tpOf V B.w = V.fs) (hd : d ≠ 17 ∧ d ≠ 18 ∧ d ≠ 19)
    (ka : K a = false) (kb : K b = false) (h17 : K 17 = false) (h18 : K 18 = false) (h19 : K 19 = false) (hr : Room V B.s (mulN (B.s.reg a) (B.s.reg b)) 32)
    (hz : 112 + localsOf Fn.n + 16 * (2 + B.stack.length) + mulZ ≤ z)
    (ha : isFix (B.s.reg a)) (hb : isFix (B.s.reg b)) (na : (B.s.reg a).toNat ≠ 2 ^ 63) (nb : (B.s.reg b).toNat ≠ 2 ^ 63) (hv : mulOv (sarW (B.s.reg a) 1) (B.s.reg b) = true) :
    GoesBig V P f pc z d (mulN (B.s.reg a) (B.s.reg b)) B K (untag (B.s.reg a) * untag (B.s.reg b)) 32 := by
  have fit : Fits Fn.n (2 + B.stack.length) z := by unfold Fits; unfold mulZ at hz; omega
  have e0 : ((genU V B a b).goIn (none :: none :: B.stack)).s.reg 0 = B.s.reg a := rfl
  have e1 : ((genU V B a b).goIn (none :: none :: B.stack)).s.reg 1 = B.s.reg b := rfl
  have hr' : Room V ((genU V B a b).goIn (none :: none :: B.stack)).s (mulN (((genU V B a b).goIn (none :: none :: B.stack)).s.reg 0) (((genU V B a b).goIn (none :: none :: B.stack)).s.reg 1)) 32 := by
    rw [e0, e1]; exact Room.of_same (Room.gen (a := a) (b := b) hr) rfl rfl rfl rfl
  exact slow_big hf ⟨hi, ⟨.mul, rfl, hg⟩, ho, fit, htp, hr.cnt, ka, kb, by show ¬ mulOv _ _ = false; rw [hv]; decide⟩ hd
    (generic_mul (V := V) (P := P) (B := (genU V B a b).goIn (none :: none :: B.stack)) (K := kIn (kGen K)) hT htp rfl rfl rfl rfl
      (by simp [kIn, kGen, h17]) (by simp [kIn, kGen, h18]) (by simp [kIn, kGen, h19]) hr' (by unfold down; omega) ha hb na nb hv) fit

end Sym
end A64proof
