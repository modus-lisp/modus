import A64proof.Proofs.GenBig
import A64proof.Proofs.MulDiv
import A64proof.SymTbl

/-!
# `GENERIC-ADD` at an overflow

`generic_add`: called with two fixnums whose sum is no fixnum, it returns a new bignum, the sum.  The theorem is about any program that has the
instructions of `addT`, which `imgcheck` finds in the image.
-/
namespace A64proof
open Mvmproof
namespace Sym

/-- The runs, all of them: by evaluation. -/
theorem add_runs : ∀ p ∈ addCases, bigB (lowE sumE) (.k (if p.1 then 0 - 4 else 2)) (run addT (addFacts p.1 p.2) 1000 2972 0 two) = true := by decide +kernel

theorem even_and {x : Nat} (y : Nat) (h : x % 2 = 0) : (x &&& y) % 2 = 0 := by
  have : (x &&& y).testBit 0 = false := by rw [Nat.testBit_and, Nat.testBit_zero, h]; rfl
  rw [Nat.testBit_zero] at this
  have := of_decide_eq_false this; omega
theorem low_toNat {x : UInt64} (h : isFix x) : (x &&& 0x7FFFFFFFFFFFFFFE).toNat = x.toNat % 2 ^ 63 := by
  unfold isFix at h
  rw [UInt64.toNat_and, show (0x7FFFFFFFFFFFFFFE : UInt64).toNat = 2 * (2 ^ 62 - 1) from rfl]
  have h1 : (x.toNat &&& 2 * (2 ^ 62 - 1)) / 2 = x.toNat / 2 % 2 ^ 62 := by
    rw [Nat.and_div_two, Nat.mul_div_cancel_left _ (by decide), Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (x.toNat &&& 2 * (2 ^ 62 - 1)) % 2 = 0 := even_and _ h
  omega
theorem fix_and {x y : UInt64} (h : isFix x) : isFix (x &&& y) := by
  unfold isFix at *; rw [UInt64.toNat_and]; exact even_and _ h
theorem fix_ne {x y : UInt64} (h : isFix x) (hy : y.toNat % 2 = 1) : (x == y) = false := by
  rw [beq_eq_false_iff_ne]; rintro rfl; unfold isFix at h; omega
theorem fix_tz {x : UInt64} (h : isFix x) : (x &&& 1 == 0) = true := by
  rw [beq_iff_eq]; apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]; show x.toNat &&& 1 = 0
  rw [Nat.and_one_is_mod]; exact h
theorem fix_tag {x : UInt64} (h : isFix x) : ((x &&& 0xF) <<< 1 == 18) = false := by
  rw [beq_eq_false_iff_ne]; intro e
  have h1 : (x &&& 0xF).toNat = x.toNat % 16 := by
    rw [UInt64.toNat_and, show (0xF : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := congrArg UInt64.toNat e
  rw [UInt64.toNat_shiftLeft, h1, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftLeft_eq, show (18 : UInt64).toNat = 18 from rfl] at this
  unfold isFix at h; omega

/-- The operands at an overflow, as numbers. -/
theorem over_cases {a b : UInt64} (h : addOv a b = true) :
    (a.toNat < 2 ^ 63 ∧ b.toNat < 2 ^ 63 ∧ 2 ^ 63 ≤ a.toNat + b.toNat) ∨ (2 ^ 63 ≤ a.toNat ∧ 2 ^ 63 ≤ b.toNat ∧ a.toNat + b.toNat < 2 ^ 64 + 2 ^ 63) := by
  have := a.toNat_lt; have := b.toNat_lt
  simp only [addOv, sgn_toNat, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_decide, UInt64.toNat_add] at h
  omega

variable {V : Env} {P : Prog} {B : Act} {K : Nat → Bool}

theorem slt_val (a b : UInt64) : slt a b = decide ((if a.toNat < 2 ^ 63 then (a.toNat : Int) else a.toNat - 2 ^ 64) < (if b.toNat < 2 ^ 63 then (b.toNat : Int) else b.toNat - 2 ^ 64)) := by
  rw [slt_ival, ival_eq, ival_eq]

/-- What the facts ask, of numbers. -/
theorem add_facts (hr : Room V B.s) (ha : isFix (B.s.reg 0)) (hb : isFix (B.s.reg 1)) (hv : addOv (B.s.reg 0) (B.s.reg 1) = true) :
    ∃ n w, (n, w) ∈ addCases ∧ Facts (addFacts n w) (rho V B.s) ∧ (n = true ↔ 2 ^ 63 ≤ (B.s.reg 0).toNat) := by
  have hc := over_cases hv
  have la := low_toNat ha; have lb := low_toNat hb
  have ha' := ha; have hb' := hb
  unfold isFix at ha' hb'
  have hA := (B.s.reg 0).toNat_lt; have hB := (B.s.reg 1).toNat_lt
  have o1 := new_obj hr
  have h1 := hr.room; have h2 := hr.low
  have hs : (sumE.ev (rho V B.s)).toNat = ((B.s.reg 0).toNat % 2 ^ 63 + (B.s.reg 1).toNat % 2 ^ 63) % 2 ^ 64 := by
    show ((B.s.reg 0 &&& 0x7FFFFFFFFFFFFFFE) + (B.s.reg 1 &&& 0x7FFFFFFFFFFFFFFE)).toNat = _
    rw [UInt64.toNat_add, la, lb]
  have sf : isFix (sumE.ev (rho V B.s)) := by unfold isFix; omega
  have z0 : (0 : UInt64).toNat = 0 := rfl
  have zh : (0x3FFFFFFFFFFFFFFE : UInt64).toNat = 0x3FFFFFFFFFFFFFFE := rfl
  have zl : (0xC000000000000000 : UInt64).toNat = 0xC000000000000000 := rfl
  have base : ∀ n : Bool, (n = true ↔ 2 ^ 63 ≤ (B.s.reg 0).toNat) → ∀ p ∈ (addFacts n 0).take 16, p.1.ev (rho V B.s) = p.2 := by
    intro n hn p hp
    have hn' : n = decide (2 ^ 63 ≤ (B.s.reg 0).toNat) := by
      cases n with
      | true => exact (decide_eq_true (hn.mp rfl)).symm
      | false => exact (decide_eq_false fun h => by cases hn.mpr h).symm
    simp only [addFacts, List.cons_append, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fix_tz ha
    · exact fix_tz hb
    · show isObj (B.s.reg 0) = false
      simp only [isObj, fix_ne (fix_and ha) (y := 9) rfl, Bool.false_and]
    · show isObj (B.s.reg 1) = false
      simp only [isObj, fix_ne (fix_and hb) (y := 9) rfl, Bool.false_and]
    · exact fix_tag ha
    · exact fix_tag hb
    · show (tW == B.s.reg 19) = false
      rw [beq_eq_false_iff_ne]; exact Ne.symm hr.nil
    · exact beq_self_eq_true _
    · show slt (B.s.reg 0) 0 = n
      rw [slt_val, hn', z0]; apply decide_eq_decide.mpr; omega
    · show slt (B.s.reg 1) 0 = n
      rw [slt_val, hn', z0]; apply decide_eq_decide.mpr; omega
    · show slt (sumE.ev (rho V B.s)) 0 = !n
      rw [slt_val, hs, hn', z0, ← decide_not]; apply decide_eq_decide.mpr; omega
    · show (((sumE.ev (rho V B.s) &&& 0x7FFFFFFFFFFFFFFE) &&& 5) == 1) = false
      exact fix_ne (fix_and (fix_and sf)) rfl
    · show slt (B.s.reg 17 + 32) (B.s.reg 18) = true
      rw [slt_val, UInt64.toNat_add, show (32 : UInt64).toNat = 32 from rfl, decide_eq_true_iff]; omega
    · exact o1.1
    · exact o1.2.1
    · show (((B.s.reg 17 + 9) &&& 0xF) <<< 1 == 18) = true
      rw [o1.2.2]; rfl
  have E0 : ∀ y : UInt64, ∀ x : UInt64, (x == y) = decide (x.toNat = y.toNat) := fun y x => by
    exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_iff]; exact UInt64.toNat_inj.symm)
  have fin : ∀ (n : Bool) (w : Nat), (n, w) ∈ addCases → (n = true ↔ 2 ^ 63 ≤ (B.s.reg 0).toNat) → (∀ p ∈ (addFacts n w).drop 16, p.1.ev (rho V B.s) = p.2) →
      ∃ n w, (n, w) ∈ addCases ∧ Facts (addFacts n w) (rho V B.s) ∧ (n = true ↔ 2 ^ 63 ≤ (B.s.reg 0).toNat) := fun n w hm hn h => ⟨n, w, hm, fun p hp => by
    rw [← List.take_append_drop 16 (addFacts n w)] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact base n hn p hp
    · exact h p hp, hn⟩
  have ra : rho V B.s 0 = B.s.reg 0 := rfl
  have rb : rho V B.s 1 = B.s.reg 1 := rfl
  rcases hc with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  · rcases Nat.lt_trichotomy (B.s.reg 0).toNat 0x3FFFFFFFFFFFFFFE with g | g | g
    · refine fin false 1 (by decide) (by simp; omega) fun p hp => ?_
      simp only [addFacts, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [C.ev, E0, slt_val, ra, rb, E.ev, zh, zl, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega
    · refine fin false 2 (by decide) (by simp; omega) fun p hp => ?_
      simp only [addFacts, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [C.ev, E0, slt_val, ra, rb, E.ev, zh, zl, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega
    · refine fin false 0 (by decide) (by simp; omega) fun p hp => ?_
      simp only [addFacts, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [C.ev, E0, slt_val, ra, rb, E.ev, zh, zl, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega
  · by_cases g : (B.s.reg 0).toNat < 0xC000000000000000
    · refine fin true 0 (by decide) (by simp; omega) fun p hp => ?_
      simp only [addFacts, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp only [C.ev, E0, slt_val, ra, rb, E.ev, zh, zl, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega
    · refine fin true 1 (by decide) (by simp; omega) fun p hp => ?_
      simp only [addFacts, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [C.ev, E0, slt_val, ra, rb, E.ev, zh, zl, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega

/-- The limbs are the sum's. -/
theorem add_limbs {s : S} (ha : isFix (s.reg 0)) (hb : isFix (s.reg 1)) (hv : addOv (s.reg 0) (s.reg 1) = true) {n : Bool} (hn : n = true ↔ 2 ^ 63 ≤ (s.reg 0).toNat) :
    let lo := (lowE sumE).ev (rho V s); let hi : UInt64 := if n then 0 - 4 else 2
    isFix lo ∧ isFix hi ∧ 0 ≤ untag lo ∧ untag lo + untag hi * 2 ^ 62 = untag (s.reg 0) + untag (s.reg 1) := by
  have hc := over_cases hv
  have la := low_toNat ha; have lb := low_toNat hb
  have ha' := ha; have hb' := hb
  unfold isFix at ha' hb'
  have hs : (sumE.ev (rho V s)).toNat = ((s.reg 0).toNat % 2 ^ 63 + (s.reg 1).toNat % 2 ^ 63) % 2 ^ 64 := by
    show ((s.reg 0 &&& 0x7FFFFFFFFFFFFFFE) + (s.reg 1 &&& 0x7FFFFFFFFFFFFFFE)).toNat = _
    rw [UInt64.toNat_add, la, lb]
  have sf : isFix (sumE.ev (rho V s)) := by unfold isFix; omega
  have hl : ((lowE sumE).ev (rho V s)).toNat = (sumE.ev (rho V s)).toNat % 2 ^ 63 := low_toNat sf
  intro lo hi
  have hl : lo.toNat = (sumE.ev (rho V s)).toNat % 2 ^ 63 := hl
  have f1 : isFix lo := by unfold isFix; omega
  have u1 := fix_ival f1; have u2 := fix_ival ha; have u3 := fix_ival hb
  rw [ival_eq] at u1 u2 u3
  have uh : untag hi = if n then -2 else 1 := by cases n <;> decide
  refine ⟨f1, by cases n <;> decide, ?_, ?_⟩
  · split at u1 <;> omega
  · rw [uh]
    cases n with
    | true => have := hn.mp rfl; simp only [if_true]; split at u1 <;> split at u2 <;> split at u3 <;> omega
    | false =>
      have : ¬ 2 ^ 63 ≤ (s.reg 0).toNat := fun h => by have := hn.mpr h; cases this
      simp only [Bool.false_eq_true, if_false]; split at u1 <;> split at u2 <;> split at u3 <;> omega

/-- `GENERIC-ADD` of two fixnums whose sum is none: it returns with VR pointing to a new bignum, their sum.  VA is past the object, VL and VN are as they were, and of
the memory nothing else is written but the argument count and the count of values. -/
theorem generic_add {z : Nat} (hT : Has P addT) (htp : tpOf V B.w = V.fs) (hB : B.hd = B.hd0) (hl : B.stack = [])
    (h0 : K 0 = false) (h1 : K 1 = false) (h17 : K 17 = false) (h18 : K 18 = false) (h19 : K 19 = false) (hr : Room V B.s) (hz : addZ ≤ z)
    (ha : isFix (B.s.reg 0)) (hb : isFix (B.s.reg 1)) (hv : addOv (B.s.reg 0) (B.s.reg 1) = true) :
    ∃ t Kt, Runs V P 2972 0 z B K (.ret t Kt B.w) ∧ Kt 16 = false ∧ Kt 17 = false ∧ Kt 18 = false ∧ Kt 19 = false ∧
      t.reg 16 = B.s.reg 17 + 9 ∧ IsBig t.mem (t.reg 16) (untag (B.s.reg 0) + untag (B.s.reg 1)) ∧
      t.reg 17 = B.s.reg 17 + 32 ∧ t.reg 18 = B.s.reg 18 ∧ t.reg 19 = B.s.reg 19 ∧ ∀ x : UInt64, Room.Else V B.s x → t.mem x.toNat = B.s.mem x.toNat := by
  obtain ⟨n, w, hm, hF, hn⟩ := add_facts hr ha hb hv
  obtain ⟨f1, f2, f3, f4⟩ := add_limbs (V := V) ha hb hv hn
  rw [← f4]
  exact big_sound (lo := lowE sumE) (hi := .k (if n then 0 - 4 else 2)) hT hF (add_runs (n, w) hm) htp hB hl h0 h1 h17 h18 h19 hr hz f1 f2 f3

end Sym
end A64proof
