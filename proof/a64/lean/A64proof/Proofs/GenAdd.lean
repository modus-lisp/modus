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
theorem add_runs : ∀ p ∈ addCases, bigB 32 8 addZ (lowE sumE) (.k (if p.1 then 0 - 4 else 2)) (run addT (addFacts p.1 p.2) none 1000 2972 0 two) = true := by decide +kernel

/-- The operands at an overflow, as numbers. -/
theorem over_cases {a b : UInt64} (h : addOv a b = true) :
    (a.toNat < 2 ^ 63 ∧ b.toNat < 2 ^ 63 ∧ 2 ^ 63 ≤ a.toNat + b.toNat) ∨ (2 ^ 63 ≤ a.toNat ∧ 2 ^ 63 ≤ b.toNat ∧ a.toNat + b.toNat < 2 ^ 64 + 2 ^ 63) := by
  have := a.toNat_lt; have := b.toNat_lt
  simp only [addOv, sgn_toNat, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_decide, UInt64.toNat_add] at h
  omega

variable {V : Env} {P : Prog} {B : Act} {K : Nat → Bool}

theorem beq_val (x y : UInt64) : (x == y) = decide (x.toNat = y.toNat) := by
  exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_iff]; exact UInt64.toNat_inj.symm)
theorem slt_val (a b : UInt64) : slt a b = decide ((if a.toNat < 2 ^ 63 then (a.toNat : Int) else a.toNat - 2 ^ 64) < (if b.toNat < 2 ^ 63 then (b.toNat : Int) else b.toNat - 2 ^ 64)) := by
  rw [slt_ival, ival_eq, ival_eq]

theorem sum_toNat {s : S} (ha : isFix (s.reg 0)) (hb : isFix (s.reg 1)) :
    (sumE.ev (rho V s)).toNat = ((s.reg 0).toNat % 2 ^ 63 + (s.reg 1).toNat % 2 ^ 63) % 2 ^ 64 := by
  show ((s.reg 0 &&& 0x7FFFFFFFFFFFFFFE) + (s.reg 1 &&& 0x7FFFFFFFFFFFFFFE)).toNat = _
  rw [UInt64.toNat_add, low_toNat ha, low_toNat hb]

/-- What the facts ask, of numbers. -/
theorem add_facts {n : Nat} (hr : Room V B.s n) (h32 : 32 ≤ n) (ha : isFix (B.s.reg 0)) (hb : isFix (B.s.reg 1)) (hv : addOv (B.s.reg 0) (B.s.reg 1) = true) :
    ∃ n w, (n, w) ∈ addCases ∧ Facts (addFacts n w) (rho V B.s) ∧ (n = true ↔ 2 ^ 63 ≤ (B.s.reg 0).toNat) := by
  have hc := over_cases hv
  have ha' := ha; have hb' := hb
  unfold isFix at ha' hb'
  have hA := (B.s.reg 0).toNat_lt; have hB := (B.s.reg 1).toNat_lt
  have hs := sum_toNat (V := V) ha hb
  have z0 : (0 : UInt64).toNat = 0 := rfl
  have zh : (0x3FFFFFFFFFFFFFFE : UInt64).toNat = 0x3FFFFFFFFFFFFFFE := rfl
  have zl : (0xC000000000000000 : UInt64).toNat = 0xC000000000000000 := rfl
  have ra : rho V B.s 0 = B.s.reg 0 := rfl
  have rb : rho V B.s 1 = B.s.reg 1 := rfl
  have fin : ∀ (n : Bool) (w : Nat), (n, w) ∈ addCases → (n = true ↔ 2 ^ 63 ≤ (B.s.reg 0).toNat) → Facts (addRest n w) (rho V B.s) →
      ∃ n w, (n, w) ∈ addCases ∧ Facts (addFacts n w) (rho V B.s) ∧ (n = true ↔ 2 ^ 63 ≤ (B.s.reg 0).toNat) := fun n w hm hn h =>
    ⟨n, w, hm, facts_append (fix_facts hr ha hb) (facts_append (obj_facts hr (by omega) rfl) (facts_append (fun p hp => by
      have hn' : n = decide (2 ^ 63 ≤ (B.s.reg 0).toNat) := by
        cases n with
        | true => exact (decide_eq_true (hn.mp rfl)).symm
        | false => exact (decide_eq_false fun h => by cases hn.mpr h).symm
      simp only [addSgn, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · show slt (B.s.reg 0) 0 = n
        rw [slt_val, hn', z0]; apply decide_eq_decide.mpr; omega
      · show slt (B.s.reg 1) 0 = n
        rw [slt_val, hn', z0]; apply decide_eq_decide.mpr; omega
      · show slt (sumE.ev (rho V B.s)) 0 = !n
        rw [slt_val, hs, hn', z0, ← decide_not]; apply decide_eq_decide.mpr; omega) h)), hn⟩
  rcases hc with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  · rcases Nat.lt_trichotomy (B.s.reg 0).toNat 0x3FFFFFFFFFFFFFFE with g | g | g
    · refine fin false 1 (by decide) (by simp; omega) fun p hp => ?_
      simp only [addRest, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [C.ev, beq_val, slt_val, ra, rb, E.ev, hiE, loE, zh, zl, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega
    · refine fin false 2 (by decide) (by simp; omega) fun p hp => ?_
      simp only [addRest, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [C.ev, beq_val, slt_val, ra, rb, E.ev, hiE, loE, zh, zl, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega
    · refine fin false 0 (by decide) (by simp; omega) fun p hp => ?_
      simp only [addRest, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [C.ev, beq_val, slt_val, ra, rb, E.ev, hiE, loE, zh, zl, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega
  · by_cases g : (B.s.reg 0).toNat < 0xC000000000000000
    · refine fin true 0 (by decide) (by simp; omega) fun p hp => ?_
      simp only [addRest, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp only [C.ev, beq_val, slt_val, ra, rb, E.ev, hiE, loE, zh, zl, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega
    · refine fin true 1 (by decide) (by simp; omega) fun p hp => ?_
      simp only [addRest, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [C.ev, beq_val, slt_val, ra, rb, E.ev, hiE, loE, zh, zl, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega

/-- The limbs are the sum's. -/
theorem add_limbs {s : S} (ha : isFix (s.reg 0)) (hb : isFix (s.reg 1)) (hv : addOv (s.reg 0) (s.reg 1) = true) {n : Bool} (hn : n = true ↔ 2 ^ 63 ≤ (s.reg 0).toNat) :
    let lo := (lowE sumE).ev (rho V s); let hi : UInt64 := if n then 0 - 4 else 2
    isFix lo ∧ isFix hi ∧ 0 ≤ untag lo ∧ untag lo + untag hi * 2 ^ 62 = untag (s.reg 0) + untag (s.reg 1) := by
  have hc := over_cases hv
  have ha' := ha; have hb' := hb
  unfold isFix at ha' hb'
  have hs := sum_toNat (V := V) ha hb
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

/-- What a function of the program's has made of `v`: it returns with VR pointing to a new bignum, `v`, the last of the objects made in `n` bytes.  VA is past them, VL and VN
are as they were, and of the memory nothing else is written but the argument count and `w` bytes from the count of values on (that and, past it, the other values). -/
def Makes (V : Env) (P : Prog) (g z n : Nat) (B : Act) (K : Nat → Bool) (v : Int) (w : Nat := 8) (big : (Nat → UInt8) → UInt64 → Int → Prop := IsBig) : Prop :=
  ∃ t Kt, Runs V P g 0 z B K (.ret t Kt B.w) ∧ Kt 16 = false ∧ Kt 17 = false ∧ Kt 18 = false ∧ Kt 19 = false ∧
    t.reg 16 = B.s.reg 17 + (n - 32).toUInt64 + 9 ∧ big t.mem (t.reg 16) v ∧
    t.reg 17 = B.s.reg 17 + n.toUInt64 ∧ t.reg 18 = B.s.reg 18 ∧ t.reg 19 = B.s.reg 19 ∧ ∀ x : UInt64, Room.Else V B.s n x w → t.mem x.toNat = B.s.mem x.toNat

/-- `GENERIC-ADD` of two fixnums whose sum is none makes a bignum, their sum. -/
theorem generic_add {z : Nat} (hT : Has P addT) (htp : tpOf V B.w = V.fs) (hB : B.hd = B.hd0) (hl : B.stack = [])
    (h0 : K 0 = false) (h1 : K 1 = false) (h17 : K 17 = false) (h18 : K 18 = false) (h19 : K 19 = false) (hr : Room V B.s 32) (hz : addZ ≤ z)
    (ha : isFix (B.s.reg 0)) (hb : isFix (B.s.reg 1)) (hv : addOv (B.s.reg 0) (B.s.reg 1) = true) :
    Makes V P 2972 z 32 B K (untag (B.s.reg 0) + untag (B.s.reg 1)) := by
  obtain ⟨n, w, hm, hF, hn⟩ := add_facts hr (Nat.le_refl _) ha hb hv
  obtain ⟨f1, f2, f3, f4⟩ := add_limbs (V := V) ha hb hv hn
  rw [← f4]
  exact big_sound (lo := lowE sumE) (hi := .k (if n then 0 - 4 else 2)) hT more_rho hF (add_runs (n, w) hm) htp hB hl h0 h1 h17 h18 h19 hr ⟨by decide, rfl⟩ hz f1 f2 f3

end Sym
end A64proof
