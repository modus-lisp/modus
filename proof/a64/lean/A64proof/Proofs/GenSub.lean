import A64proof.Proofs.GenAdd
import A64proof.Proofs.GenSubRun

/-!
# `GENERIC-SUBTRACT` at an overflow

`generic_sub`: called with two fixnums whose difference is no fixnum, it returns a new bignum, the difference.  On its way it makes one bignum to compare the second operand with
the least fixnum, and when it is that, one more, its negation: `subN`.
-/
namespace A64proof
open Mvmproof
namespace Sym

/-- The room it needs. -/
def subN (b : UInt64) : Nat := if b = 0x8000000000000000 then 96 else 64
theorem sub_cases {a b : UInt64} (h : subOv a b = true) :
    (a.toNat < 2 ^ 63 ∧ 2 ^ 63 ≤ b.toNat ∧ b.toNat ≤ a.toNat + 2 ^ 63) ∨ (2 ^ 63 ≤ a.toNat ∧ b.toNat < 2 ^ 63 ∧ a.toNat < b.toNat + 2 ^ 63) := by
  have := a.toNat_lt; have := b.toNat_lt
  simp only [subOv, sgn_toNat, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_decide, UInt64.toNat_sub] at h
  omega

variable {V : Env} {P : Prog} {B : Act} {K : Nat → Bool}

theorem neg_toNat (s : S) : (negE.ev (rho V s)).toNat = (2 ^ 64 - (s.reg 1).toNat) % 2 ^ 64 := by
  show (0 - s.reg 1).toNat = _
  rw [UInt64.toNat_sub, show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero]
theorem neg_fix {s : S} (hb : isFix (s.reg 1)) : isFix (negE.ev (rho V s)) := by
  have := neg_toNat (V := V) s; have := (s.reg 1).toNat_lt
  unfold isFix at *; omega
theorem dif_toNat {s : S} (ha : isFix (s.reg 0)) (hb : isFix (s.reg 1)) :
    (difE.ev (rho V s)).toNat = ((s.reg 0).toNat % 2 ^ 63 + (2 ^ 64 - (s.reg 1).toNat) % 2 ^ 64 % 2 ^ 63) % 2 ^ 64 := by
  show ((s.reg 0 &&& 0x7FFFFFFFFFFFFFFE) + (negE.ev (rho V s) &&& 0x7FFFFFFFFFFFFFFE)).toNat = _
  rw [UInt64.toNat_add, low_toNat ha, low_toNat (neg_fix hb), neg_toNat]

/-- What the facts ask, of numbers. -/
theorem sub_facts (hr : Room V B.s (subN (B.s.reg 1))) (ha : isFix (B.s.reg 0)) (hb : isFix (B.s.reg 1)) (hv : subOv (B.s.reg 0) (B.s.reg 1) = true) :
    ∃ n l w r, (n, l, w, r) ∈ subCases ∧ Facts (subFacts n l w r) (rho V B.s) ∧ n = decide (2 ^ 63 ≤ (B.s.reg 0).toNat) ∧ l = decide (B.s.reg 1 = 0x8000000000000000) := by
  have hc := sub_cases hv
  have ha' := ha; have hb' := hb
  unfold isFix at ha' hb'
  have hA := (B.s.reg 0).toNat_lt; have hB := (B.s.reg 1).toNat_lt
  have hs := dif_toNat (V := V) ha hb
  have hg := neg_toNat (V := V) B.s
  have hl := low_toNat hb
  have z0 : (0 : UInt64).toNat = 0 := rfl
  have zh : (0x3FFFFFFFFFFFFFFE : UInt64).toNat = 0x3FFFFFFFFFFFFFFE := rfl
  have zl : (0xC000000000000000 : UInt64).toNat = 0xC000000000000000 := rfl
  have zu : (0x40000000000000 : UInt64).toNat = 0x40000000000000 := rfl
  have zv : (0xFFC0000000000000 : UInt64).toNat = 0xFFC0000000000000 := rfl
  have zm : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
  have em : ∀ {x : UInt64}, x = 0x8000000000000000 ↔ x.toNat = 2 ^ 63 := fun {x} => by rw [← UInt64.toNat_inj, zm]
  have ra : rho V B.s 0 = B.s.reg 0 := rfl
  have rb : rho V B.s 1 = B.s.reg 1 := rfl
  have far : ∀ r, (r = 0 ∧ 0x40000000000000 ≤ (B.s.reg 1).toNat ∧ (B.s.reg 1).toNat < 2 ^ 63 ∨ r = 1 ∧ ((B.s.reg 1).toNat < 0x40000000000000 ∨ 0xFFC0000000000000 < (B.s.reg 1).toNat) ∨
      r = 2 ∧ (B.s.reg 1).toNat = 0xFFC0000000000000 ∨ r = 3 ∧ 2 ^ 63 ≤ (B.s.reg 1).toNat ∧ (B.s.reg 1).toNat < 0xFFC0000000000000) → Facts (farFacts r) (rho V B.s) := by
    intro r h p hp
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp only [farFacts, List.mem_cons, List.not_mem_nil, or_false] at hp
    · subst hp; simp only [C.ev, slt_val, rb, E.ev, zu, decide_eq_false_iff_not]; omega
    all_goals rcases hp with rfl | rfl | rfl <;> simp only [C.ev, beq_val, slt_val, rb, E.ev, zu, zv, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega
  have fin : ∀ (n l : Bool) (w r : Nat), (n, l, w, r) ∈ subCases → n = decide (2 ^ 63 ≤ (B.s.reg 0).toNat) → l = decide (B.s.reg 1 = 0x8000000000000000) →
      Facts (farFacts r) (rho V B.s) → Facts (subRest n w) (rho V B.s) →
      ∃ n l w r, (n, l, w, r) ∈ subCases ∧ Facts (subFacts n l w r) (rho V B.s) ∧ n = decide (2 ^ 63 ≤ (B.s.reg 0).toNat) ∧ l = decide (B.s.reg 1 = 0x8000000000000000) := by
    intro n l w r hm hn hl' h1 h2
    have n64 : 64 ≤ subN (B.s.reg 1) := by unfold subN; split <;> decide
    refine ⟨n, l, w, r, hm, facts_append (fix_facts hr ha hb) (facts_append (obj_facts hr (by omega) rfl) (facts_append (obj_facts hr (by omega) rfl)
      (facts_append ?_ (facts_append ?_ (facts_append ?_ (facts_append h1 h2)))))), hn, hl'⟩
    · split
      · rename_i e; rw [hl', decide_eq_true_eq] at e
        exact obj_facts hr (by unfold subN; rw [if_pos e]; decide) rfl
      · intro p hp; cases hp
    · intro p hp
      simp only [subSgn, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fix_obj (neg_fix hb)
      · exact fix_tag (neg_fix hb)
      · show (B.s.reg 1 == 0x8000000000000000) = l
        rw [hl']; rfl
      · show (B.s.reg 1 &&& 0x7FFFFFFFFFFFFFFE == 0) = l
        rw [beq_val, hl, hl', z0]; apply decide_eq_decide.mpr; rw [em]; omega
      · show slt (B.s.reg 0) 0 = n
        rw [slt_val, hn, z0]; apply decide_eq_decide.mpr; omega
      · show slt (B.s.reg 1) 0 = !n
        rw [slt_val, hn, z0, ← decide_not]; apply decide_eq_decide.mpr; omega
    · unfold subDif; split
      · intro p hp; cases hp
      · rename_i e; rw [hl', decide_eq_true_eq, em] at e
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · show slt (negE.ev (rho V B.s)) 0 = n
          rw [slt_val, hg, hn, z0]; apply decide_eq_decide.mpr; omega
        · show slt (difE.ev (rho V B.s)) 0 = !n
          rw [slt_val, hs, hn, z0, ← decide_not]; apply decide_eq_decide.mpr; omega
  -- the first operand's place, for the last facts
  have rest : ∀ n w, (n = false ∧ (B.s.reg 0).toNat < 2 ^ 63 ∧ (w = 0 ∧ 0x3FFFFFFFFFFFFFFE < (B.s.reg 0).toNat ∨ w = 1 ∧ (B.s.reg 0).toNat < 0x3FFFFFFFFFFFFFFE ∨ w = 2 ∧ (B.s.reg 0).toNat = 0x3FFFFFFFFFFFFFFE) ∨
      n = true ∧ 2 ^ 63 ≤ (B.s.reg 0).toNat ∧ (w = 0 ∧ (B.s.reg 0).toNat < 0xC000000000000000 ∨ w = 1 ∧ 0xC000000000000000 ≤ (B.s.reg 0).toNat)) → Facts (subRest n w) (rho V B.s) := by
    intro n w h p hp
    rcases h with ⟨rfl, h, ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩⟩ | ⟨rfl, h, ⟨rfl, g⟩ | ⟨rfl, g⟩⟩ <;> simp only [subRest, List.mem_cons, List.not_mem_nil, or_false] at hp
    · rcases hp with rfl | rfl <;> simp only [C.ev, beq_val, slt_val, ra, rb, E.ev, hiE, loE, zh, zl, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [C.ev, beq_val, slt_val, ra, rb, E.ev, hiE, loE, zh, zl, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [C.ev, beq_val, slt_val, ra, rb, E.ev, hiE, loE, zh, zl, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega
    · rcases hp with rfl | rfl | rfl <;> simp only [C.ev, beq_val, slt_val, ra, rb, E.ev, hiE, loE, zh, zl, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega
    · rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [C.ev, beq_val, slt_val, ra, rb, E.ev, hiE, loE, zh, zl, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega
  have T : ∀ {p : Prop} [Decidable p], p → true = decide p := fun h => (decide_eq_true h).symm
  have N : ∀ {p : Prop} [Decidable p], ¬ p → false = decide p := fun h => (decide_eq_false h).symm
  rcases hc with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  · by_cases hm : (B.s.reg 1).toNat = 2 ^ 63
    · rcases Nat.lt_trichotomy (B.s.reg 0).toNat 0x3FFFFFFFFFFFFFFE with g | g | g
      · exact fin false true 1 3 (by decide) (N (by omega)) (T (em.mpr hm)) (far 3 (by omega)) (rest false 1 (by simp <;> omega))
      · exact fin false true 2 3 (by decide) (N (by omega)) (T (em.mpr hm)) (far 3 (by omega)) (rest false 2 (by simp <;> omega))
      · exact fin false true 0 3 (by decide) (N (by omega)) (T (em.mpr hm)) (far 3 (by omega)) (rest false 0 (by simp <;> omega))
    · have hm := fun h => hm (em.mp h)
      rcases Nat.lt_trichotomy (B.s.reg 0).toNat 0x3FFFFFFFFFFFFFFE with g | g | g
      · exact fin false false 1 3 (by decide) (N (by omega)) (N hm) (far 3 (by omega)) (rest false 1 (by simp <;> omega))
      · exact fin false false 2 3 (by decide) (N (by omega)) (N hm) (far 3 (by omega)) (rest false 2 (by simp <;> omega))
      · rcases Nat.lt_trichotomy (B.s.reg 1).toNat 0xFFC0000000000000 with g' | g' | g'
        · exact fin false false 0 3 (by decide) (N (by omega)) (N hm) (far 3 (by omega)) (rest false 0 (by simp <;> omega))
        · exact fin false false 0 2 (by decide) (N (by omega)) (N hm) (far 2 (by omega)) (rest false 0 (by simp <;> omega))
        · exact fin false false 0 1 (by decide) (N (by omega)) (N hm) (far 1 (by omega)) (rest false 0 (by simp <;> omega))
  · have hm : ¬ B.s.reg 1 = 0x8000000000000000 := fun h => by have := em.mp h; omega
    by_cases g : (B.s.reg 0).toNat < 0xC000000000000000
    · by_cases g' : (B.s.reg 1).toNat < 0x40000000000000
      · exact fin true false 0 1 (by decide) (T (by omega)) (N hm) (far 1 (by omega)) (rest true 0 (by simp <;> omega))
      · exact fin true false 0 0 (by decide) (T (by omega)) (N hm) (far 0 (by omega)) (rest true 0 (by simp <;> omega))
    · exact fin true false 1 0 (by decide) (T (by omega)) (N hm) (far 0 (by omega)) (rest true 1 (by simp <;> omega))

/-- The limbs are the difference's. -/
theorem sub_limbs {s : S} (ha : isFix (s.reg 0)) (hb : isFix (s.reg 1)) (hv : subOv (s.reg 0) (s.reg 1) = true) {n l : Bool} (hn : n = decide (2 ^ 63 ≤ (s.reg 0).toNat))
    (hl : l = decide (s.reg 1 = 0x8000000000000000)) :
    let lo := (subLo l).ev (rho V s); let hi : UInt64 := if n then 0 - 4 else 2
    isFix lo ∧ isFix hi ∧ 0 ≤ untag lo ∧ untag lo + untag hi * 2 ^ 62 = untag (s.reg 0) - untag (s.reg 1) := by
  have hc := sub_cases hv
  have ha' := ha; have hb' := hb
  unfold isFix at ha' hb'
  have hA := (s.reg 0).toNat_lt; have hB := (s.reg 1).toNat_lt
  have hs := dif_toNat (V := V) ha hb
  have em : s.reg 1 = 0x8000000000000000 ↔ (s.reg 1).toNat = 2 ^ 63 := by rw [← UInt64.toNat_inj]; rfl
  intro lo hi
  have hlo : lo.toNat = if (s.reg 1).toNat = 2 ^ 63 then (s.reg 0).toNat % 2 ^ 63 else (difE.ev (rho V s)).toNat % 2 ^ 63 := by
    show ((subLo l).ev (rho V s)).toNat = _
    rw [hl]; unfold subLo
    by_cases h : s.reg 1 = 0x8000000000000000
    · rw [if_pos (decide_eq_true h), if_pos (em.mp h)]
      show (s.reg 0 &&& 0x7FFFFFFFFFFFFFFE &&& 0x7FFFFFFFFFFFFFFE).toNat = _
      rw [low_toNat (fix_and ha), low_toNat ha, Nat.mod_mod]
    · rw [if_neg (by rw [decide_eq_true_eq]; exact h), if_neg (fun h' => h (em.mpr h'))]
      exact low_toNat (by unfold isFix; omega)
  have f1 : isFix lo := by unfold isFix; split at hlo <;> omega
  have u1 := fix_ival f1; have u2 := fix_ival ha; have u3 := fix_ival hb
  rw [ival_eq] at u1 u2 u3
  have uh : untag hi = if n then -2 else 1 := by cases n <;> decide
  refine ⟨f1, by cases n <;> decide, ?_, ?_⟩
  · split at u1 <;> split at hlo <;> omega
  · rw [uh]
    cases n with
    | true => have := of_decide_eq_true hn.symm; simp only [if_true]; split at u1 <;> split at u2 <;> split at u3 <;> split at hlo <;> omega
    | false => have := of_decide_eq_false hn.symm; simp only [Bool.false_eq_true, if_false]; split at u1 <;> split at u2 <;> split at u3 <;> split at hlo <;> omega

/-- `GENERIC-SUBTRACT` of two fixnums whose difference is none makes a bignum, their difference. -/
theorem generic_sub {z : Nat} (hT : Has P subT) (htp : tpOf V B.w = V.fs) (hB : B.hd = B.hd0) (hl : B.stack = [])
    (h0 : K 0 = false) (h1 : K 1 = false) (h17 : K 17 = false) (h18 : K 18 = false) (h19 : K 19 = false) (hr : Room V B.s (subN (B.s.reg 1))) (hz : subZ ≤ z)
    (ha : isFix (B.s.reg 0)) (hb : isFix (B.s.reg 1)) (hv : subOv (B.s.reg 0) (B.s.reg 1) = true) :
    Makes V P 2976 z (subN (B.s.reg 1)) B K (untag (B.s.reg 0) - untag (B.s.reg 1)) := by
  obtain ⟨n, l, w, r, hm, hF, hn, hl'⟩ := sub_facts hr ha hb hv
  obtain ⟨f1, f2, f3, f4⟩ := sub_limbs (V := V) ha hb hv hn hl'
  have en : subN (B.s.reg 1) = if l then 96 else 64 := by rw [hl']; unfold subN; by_cases h : B.s.reg 1 = 0x8000000000000000 <;> simp [h]
  rw [← f4]
  rw [en] at hr ⊢
  exact big_sound (lo := subLo l) (hi := .k (if n then 0 - 4 else 2)) hT more_rho hF (sub_runs (n, l, w, r) hm) htp hB hl h0 h1 h17 h18 h19 hr (by cases l <;> decide) hz f1 f2 f3

end Sym
end A64proof
