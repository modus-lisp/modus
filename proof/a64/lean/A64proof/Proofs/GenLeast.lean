import A64proof.Proofs.GenMul
import A64proof.Proofs.LeastRun1
import A64proof.Proofs.LeastRun2
import A64proof.Proofs.LeastRun3
import A64proof.Proofs.LeastRun4
import A64proof.Proofs.LeastRun5

/-!
# `GENERIC-MULTIPLY` with the least fixnum, and with any two

`generic_mul_any`: called with two fixnums whose product is none, it returns a new bignum, the product.  `mul_slow_any`: so does `mul-checked`.  The theorems are about any
program that has the instructions of `mulT` and `leastT`, which `imgcheck` finds in the image.
-/
namespace A64proof
open Mvmproof
namespace Sym

/-- `w` points to a bignum of three limbs, the integer `v`: an object of -1 and an array, which has the sign, the number of limbs, and the limbs, 62 bits each. -/
def IsBig3 (mem : Nat → UInt8) (w : UInt64) (v : Int) : Prop :=
  isObj w = true ∧ header mem w = objHeader 2 0x30 ∧ untag (read64 mem (w + 7)) = -1 ∧
    ∃ p, p = read64 mem (w + 15) ∧ isObj p = true ∧ header mem p = objHeader 5 0x32 ∧ untag (read64 mem (p + 15)) = 3 ∧
      ∃ s l0 l1 l2 : Int, untag (read64 mem (p + 7)) = s ∧ (s = 1 ∨ s = -1) ∧ (∀ o ∈ [7, 15, 23, 31, 39], isFix (read64 mem (p + o))) ∧
        untag (read64 mem (p + 23)) = l0 ∧ untag (read64 mem (p + 31)) = l1 ∧ untag (read64 mem (p + 39)) = l2 ∧ 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 < l2 ∧
        v = s * (l0 + l1 * 2 ^ 62 + l2 * 2 ^ 124)
/-- A bignum of two limbs or three. -/
def IsBigN (mem : Nat → UInt8) (w : UInt64) (v : Int) : Prop := IsBig mem w v ∨ IsBig3 mem w v

theorem least_runs : ∀ c ∈ leastCases, bigB c.n 32 leastZ (.k 0) c.hi (run leastT c.facts (some 2976) 4000 2974 0 c.s0) = true := by
  have h1 := least_runs1; have h2 := least_runs2; have h3 := least_runs3; have h4 := least_runs4
  rw [Bool.not_not] at h1 h2 h3 h4
  have e : leastCases = (leastCases.drop 0).take 2 ++ ((leastCases.drop 2).take 2 ++ ((leastCases.drop 4).take 2 ++ (leastCases.drop 6).take 2)) := by decide
  intro c hc
  rw [e] at hc
  rcases List.mem_append.mp hc with h | h
  · exact List.all_eq_true.mp h1 c h
  · rcases List.mem_append.mp h with h | h
    · exact List.all_eq_true.mp h2 c h
    · rcases List.mem_append.mp h with h | h
      · exact List.all_eq_true.mp h3 c h
      · exact List.all_eq_true.mp h4 c h

variable {V : Env} {P : Prog} {B : Act} {K : Nat → Bool} {ρ : Nat → UInt64} {n : Nat}

/-! ## The state it starts from -/

theorem lit_rel {M : Nat → UInt8} {s : Sy} (h : Rel ρ M s B K) {i : Nat} (hi : i < 20) (hk : K i = false) (hv : B.s.reg i = leastW) :
    Rel ρ M { s with reg := s.reg.set i (some (.k leastW)) } B K where
  regs := by
    refine ⟨by simp [h.regs.1], fun r e he => ?_⟩
    by_cases hr : i = r
    · subst hr
      rw [List.getElem?_set_self (by rw [h.regs.1]; exact hi)] at he; cases he
      exact ⟨hk, hv⟩
    · rw [List.getElem?_set_ne hr] at he; exact h.regs.2 r e he
  cc := h.cc
  stl := h.stl
  st := h.st
  sl := h.sl
  mem := h.mem
  hd := h.hd

/-! ## The facts -/

theorem lb_facts (hr : Room V B.s n 32) (hρ : More V B.s ρ) {l : List Nat} (hl : ∀ m ∈ l, m + 32 ≤ n ∧ m % 16 = 0) : Facts (lbF l) ρ := by
  intro p hp
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
  have r17 : ρ 17 = B.s.reg 17 := hρ 17 (by decide)
  have := obj_facts hr (hl m hm).1 (hl m hm).2 (.tz (lbE (objE m)) (lbE (objE m)), false) (by simp [objFact])
  simp only [C.ev, E.ev, lbE, objE] at this ⊢
  rw [r17]; exact this

theorem leastFix_facts (hr : Room V B.s n 32) (hρ : More V B.s ρ) {l : List Nat} (hl : ∀ m ∈ l, m + 32 ≤ n ∧ m % 16 = 0) : Facts (leastFix n l) ρ := by
  have r17 : ρ 17 = B.s.reg 17 := hρ 17 (by decide)
  have r18 : ρ 18 = B.s.reg 18 := hρ 18 (by decide)
  have r19 : ρ 19 = B.s.reg 19 := hρ 19 (by decide)
  have h1 := hr.room; have h2 := hr.low; have h3 := hr.al; have h4 := (hr.long (by decide)).1
  refine facts_append (fun p hp => ?_) (lb_facts hr hρ hl)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp only [C.ev, E.ev, r17, r18, r19]
  · refine decide_eq_true ⟨h3, h1, h2, Nat.le_of_not_lt fun g => ?_, h4⟩
    have g' : (tWord - B.s.reg 17).toNat = (0xDEAD1009 + 2 ^ 64 - (B.s.reg 17).toNat) % 2 ^ 64 := by
      rw [UInt64.toNat_sub, show tWord.toNat = 0xDEAD1009 from rfl]; omega
    have hlt := (B.s.reg 17).toNat_lt
    refine hr.notT ((tWord - B.s.reg 17).toNat - 9) (by omega) (UInt64.toNat_inj.mp ?_)
    rw [UInt64.toNat_add, show ∀ m : Nat, m.toUInt64.toNat = m % 2 ^ 64 from fun m => UInt64.toNat_ofNat', show (0xDEAD1000 : UInt64).toNat = 0xDEAD1000 from rfl]; omega
  · exact fix_tz (by unfold isFix; omega)
  · rw [beq_eq_false_iff_ne]; intro e; exact hr.nil (by rw [← e]; rfl)
  · exact beq_self_eq_true _

/-- The digits, and that they are put together to what they were. -/
theorem dig_val {c : LCase} {Q : Nat} (hq : Is (c.q.ev ρ) Q) (h0 : Q ≠ 0) (hb : c.big = decide (2 ^ 31 ≤ Q)) (h : Named ρ c.digD) :
    Fixed ρ c.digD ∧ Is (ρ 209) Q ∧ Facts c.digF ρ := by
  have D : ∀ i e, (i, e) ∈ c.digD → ρ i = e.ev ρ := fun i e hm => h (i, e) hm
  have lQ := is_le hq; have hQ := hq.2
  have z : (0 : UInt64).toNat % 2 = 0 := rfl
  unfold LCase.digD at D ⊢; unfold LCase.digF
  cases hc : c.big with
  | true =>
    have hb := of_decide_eq_true (hb.symm.trans hc)
    rw [hc] at D
    simp only [if_true] at D ⊢
    have n201 : Is (ρ 201) (Q % 2 ^ 31) := by rw [D 201 (loD c.q) (by simp)]; exact is_lo hq
    have n202 : Is (ρ 202) (Q / 2 ^ 31) := by rw [D 202 (hiD c.q) (by simp)]; exact is_hi hq
    have n203 : Is (ρ 203) (Q % 2 ^ 31) := is_eq (by rw [D 203 (loD (.x 201)) (by simp)]; exact is_lo n201) (by omega)
    have n204 : Is (ρ 204) 0 := is_eq (by rw [D 204 (hiD (.x 201)) (by simp)]; exact is_hi n201) (by omega)
    have n205 : Is (ρ 205) (Q / 2 ^ 31) := by rw [D 205 (.add (.x 202) (.x 204)) (by simp)]; exact is_add n202 n204 (by omega)
    have n206 : Is (ρ 206) (Q / 2 ^ 31) := is_eq (by rw [D 206 (loD (.x 205)) (by simp)]; exact is_lo n205) (by omega)
    have n207 : Is (ρ 207) 0 := is_eq (by rw [D 207 (hiD (.x 205)) (by simp)]; exact is_hi n205) (by omega)
    have n208 : Is (ρ 208) (Q / 2 ^ 31 * 2 ^ 31) := by rw [D 208 (.mul (.x 206) shE) (by simp)]; exact is_mul n206 is_sh (by omega)
    have n209 : Is (ρ 209) Q := is_eq (by rw [D 209 (.add (.x 203) (.x 208)) (by simp)]; exact is_add n203 n208 (by omega)) (by omega)
    refine ⟨fun d hd => ?_, n209, fun p hp => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact ⟨_, n201⟩ | exact ⟨_, n202⟩ | exact ⟨_, n203⟩ | exact ⟨_, n204⟩ | exact ⟨_, n205⟩ | exact ⟨_, n206⟩ | exact ⟨_, n207⟩ | exact ⟨_, n208⟩ | exact ⟨_, n209⟩
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact lQ.trans (decide_eq_false (by omega))
      · exact (is_eqk n209 z).trans (decide_eq_false h0)
      · exact (is_eqk n202 z).trans (decide_eq_false (by show ¬ _ = 0; omega))
      · exact (is_eqk n207 z).trans (decide_eq_true rfl)
      · exact (is_eqk n206 z).trans (decide_eq_false (by show ¬ _ = 0; omega))
  | false =>
    have hb := of_decide_eq_false (hb.symm.trans hc)
    rw [hc] at D
    simp only [Bool.false_eq_true, if_false] at D ⊢
    have n201 : Is (ρ 201) 0 := is_eq (by rw [D 201 (hiD c.q) (by simp)]; exact is_hi hq) (by omega)
    have n202 : Is (ρ 202) Q := is_eq (by rw [D 202 (loD c.q) (by simp)]; exact is_lo hq) (by omega)
    have n203 : Is (ρ 203) 0 := by rw [D 203 (loD (.x 201)) (by simp)]; exact is_lo n201
    have n204 : Is (ρ 204) 0 := is_eq (by rw [D 204 (.mul (.x 203) shE) (by simp)]; exact is_mul n203 is_sh (by decide)) (by decide)
    have n209 : Is (ρ 209) Q := by rw [D 209 (.add (.x 202) (.x 204)) (by simp)]; exact is_add n202 n204 (by omega)
    have n210 : Is (ρ 210) 0 := by rw [D 210 (hiD (.x 201)) (by simp)]; exact is_hi n201
    refine ⟨fun d hd => ?_, n209, fun p hp => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact ⟨_, n201⟩ | exact ⟨_, n202⟩ | exact ⟨_, n203⟩ | exact ⟨_, n204⟩ | exact ⟨_, n209⟩ | exact ⟨_, n210⟩
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact lQ.trans (decide_eq_true (by omega))
      · exact (is_eqk n209 z).trans (decide_eq_false h0)
      · exact (is_eqk n210 z).trans (decide_eq_true rfl)

theorem least_fresh : ∀ c ∈ leastCases, fresh 200 c.defs = true := by decide +kernel
theorem mem_least : ∀ a b c : Bool, (⟨a, b, c⟩ : LCase) ∈ leastCases := by decide

/-- The bytes that the product of -2^62 and the fixnum `a` takes. -/
def leastN (a : UInt64) : Nat := if (untag a).natAbs < 2 ^ 31 then 336 else 464

/-- The other operand is a fixnum but the least, 0 and 1: its case, and the high limb. -/
theorem least_facts (f : Bool) {r : Nat} (er : r = if f then 0 else 1) (hr : Room V B.s (leastN (B.s.reg r)) 32) (ha : isFix (B.s.reg r)) (na : (B.s.reg r).toNat ≠ 2 ^ 63)
    (h0 : untag (B.s.reg r) ≠ 0) (h1 : untag (B.s.reg r) ≠ 1) :
    ∃ c ∈ leastCases, c.fst = f ∧ ∃ ρ, c.n = leastN (B.s.reg r) ∧ More V B.s ρ ∧ Facts c.facts ρ ∧ isFix (c.hi.ev ρ) ∧ untag (c.hi.ev ρ) = -untag (B.s.reg r) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (untag (B.s.reg r)).natAbs := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : LCase, c = ⟨f, decide (2 ^ 63 < (B.s.reg r).toNat), decide (2 ^ 31 ≤ Q)⟩ := ⟨_, rfl⟩
  have cr : c.r = r := by rw [hc, er]; rfl
  have cneg : c.neg = decide (2 ^ 63 < (B.s.reg r).toNat) := by rw [hc]
  have cbig : c.big = decide (2 ^ 31 ≤ Q) := by rw [hc]
  have cf : c.fst = f := by rw [hc]
  have cn : c.n = leastN (B.s.reg r) := by
    unfold LCase.n leastN; rw [cbig, ← hQ]
    by_cases h : Q < 2 ^ 31
    · rw [if_pos h, if_neg (by rw [decide_eq_true_iff]; omega)]
    · rw [if_neg h, if_pos (by rw [decide_eq_true_iff]; omega)]
  have mem : c ∈ leastCases := by rw [hc]; exact mem_least _ _ _
  clear hc
  have fr := least_fresh c mem
  have hN : Named (nameD (rho V B.s) c.defs) c.defs := nameD_named fr
  have hρ : More V B.s (nameD (rho V B.s) c.defs) := fun i hi => nameD_old fr i hi
  revert hN hρ
  generalize nameD (rho V B.s) c.defs = ρ
  intro hN hρ
  have rr : ρ r = B.s.reg r := by rw [er]; cases f <;> exact hρ _ (by decide)
  obtain ⟨N1, N2⟩ := named_app hN
  obtain ⟨N2, N3⟩ := named_app N2
  have q0 : Q ≠ 0 := by omega
  have z : (0 : UInt64).toNat % 2 = 0 := rfl
  -- the absolute value
  have A : Is (c.q.ev ρ) Q ∧ slt (ρ r) 0 = c.neg ∧ Facts (if c.neg then isMinus r (.x 200) else []) ρ ∧ (c.neg = true → Is (ρ 200) Q) ∧ untag (B.s.reg r) = (if c.neg then -(Q : Int) else Q) := by
    unfold LCase.absD at N1; unfold LCase.q; rw [cr] at N1 ⊢
    have t := (B.s.reg r).toNat_lt
    rcases abs_word ha na with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [← hQ] at h2 h3
    · have e : c.neg = false := by rw [cneg, decide_eq_false_iff_not]; omega
      rw [e]
      exact ⟨by show Is (ρ r) Q; rw [rr]; exact h2, by rw [rr]; exact is_lt0 h2, (fun p hp => by cases hp), (fun h => by cases h), h3⟩
    · have e : c.neg = true := by rw [cneg, decide_eq_true_iff]; exact h1
      rw [e] at N1 ⊢
      have e : ρ 200 = 0 - ρ r := N1 (200, .sub (.k 0) (.x r)) (List.mem_cons_self ..)
      have i : Is (ρ 200) Q := by rw [e, rr]; exact h2
      refine ⟨i, ?_, minus_facts (by rw [rr]; exact h1) (e := .x 200) i, fun _ => i, h3⟩
      rw [rr, slt_val, show (0 : UInt64).toNat = 0 from rfl, decide_eq_true_iff]; split <;> omega
  obtain ⟨iq, sq, fq, gq, uq⟩ := A
  obtain ⟨fD, i209, fG⟩ := dig_val iq q0 cbig N2
  have hQ2 := iq.2
  -- the sign
  have H : isFix (c.hi.ev ρ) ∧ untag (c.hi.ev ρ) = -untag (B.s.reg r) ∧ Facts c.sgnF ρ ∧ ∀ d ∈ c.sgnD, isFix (ρ d.1) := by
    unfold LCase.sgnD at N3 ⊢; unfold LCase.sgnF LCase.hi
    cases e : c.neg with
    | true =>
      rw [e, if_pos rfl] at uq
      refine ⟨i209.fix, by show untag (ρ 209) = _; rw [is_untag i209]; omega, fun p hp => ?_, fun d hd => by cases hd⟩
      simp only [if_true, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact (is_eqk (v := 0xFFFFFFFFFFFFFFFE) i209 (by decide)).trans (decide_eq_false (by show ¬ _ = 0x7FFFFFFFFFFFFFFF; omega))
      · exact (is_eqk i209 z).trans (decide_eq_false q0)
    | false =>
      rw [e] at uq N3
      simp only [Bool.false_eq_true, if_false] at uq N3 ⊢
      have n211 : ρ 211 = 0 - ρ 209 := N3 (211, _) (List.mem_cons_self ..)
      have t211 : (ρ 211).toNat = 2 ^ 64 - 2 * Q := by rw [n211, UInt64.toNat_sub, i209.1, show (0 : UInt64).toNat = 0 from rfl]; omega
      have f211 : isFix (ρ 211) := by unfold isFix; omega
      have u211 : untag (ρ 211) = -(Q : Int) := by have := fix_ival f211; rw [ival_eq] at this; split at this <;> omega
      refine ⟨f211, by show untag (ρ 211) = _; omega, fun p hp => ?_, fun d hd => by rcases List.mem_singleton.mp hd with rfl; exact f211⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show (ρ 211 == 0xFFFFFFFFFFFFFFFE) = false
        rw [beq_val, t211, show (0xFFFFFFFFFFFFFFFE : UInt64).toNat = 0xFFFFFFFFFFFFFFFE from rfl, decide_eq_false_iff_not]; omega
      · show (ρ 211 == 0) = false
        rw [beq_val, t211, show (0 : UInt64).toNat = 0 from rfl, decide_eq_false_iff_not]; omega
  obtain ⟨h2, h3, fS, gS⟩ := H
  refine ⟨c, mem, cf, ρ, cn, hρ, ?_, h2, h3⟩
  rw [← cn] at hr
  refine facts_append (leastFix_facts hr hρ (by
    intro m hm
    have : 336 ≤ c.n := by unfold LCase.n; split <;> decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> omega)) (facts_append (facts_append (facts_append (fun p hp => ?_) (cr ▸ fq)) (facts_append fG fS)) (facts_append (fun p hp => ?_) fun p hp => ?_))
  · rw [cr] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp only [C.ev, E.ev, rr]
    · exact fix_tz ha
    · exact fix_obj ha
    · rw [← rr]; exact sq
    · rw [beq_eq_false_iff_ne]; intro e; rw [e] at h0; exact h0 (by decide)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
    refine fix_tz (x := ρ d.1) ?_
    rcases List.mem_append.mp hd with hd | hd
    · unfold LCase.absD at hd; split at hd
      · rename_i e; rcases List.mem_singleton.mp hd with rfl; exact (gq e).fix
      · cases hd
    · rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨n, hn⟩ := fD d hd; exact hn.fix
      · exact gS d hd
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
    exact beq_iff_eq.mpr (hN d hd)

/-! ## The least fixnum with itself -/

/-- `run` has found a run that makes 2^124. -/
theorem sq_sound {T : Tbl} {F : List (C × Bool)} {G : Option Nat} {s0 : Sy} {fuel f z z0 : Nat} (hT : Has P T) (hG : ∀ g, G = some g → P.gen .sub = some g) (h0 : Rel ρ B.s.mem s0 B K)
    (hρ : More V B.s ρ) (hF : Facts F ρ) (hb : sqB n 32 z0 (run T F G fuel f 0 s0) = true) (hl : readZ V.g thr 4 = 0 ∨ V.fs = 0)
    (htp : tpOf V B.w = V.fs) (hr : Room V B.s n 32) (hn : 96 ≤ n ∧ n % 16 = 0) (hz : z0 ≤ z) :
    Makes V P f z n B K (2 ^ 124) 32 IsBig3 := by
  unfold sqB at hb
  split at hb
  · rename_i r obs need hrun
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r16, r17⟩, r18⟩, r19⟩, w0⟩, w1⟩, w2⟩, v0⟩, v1⟩, v2⟩, v3⟩, v4⟩, v5⟩, hw⟩, ho⟩, hn'⟩ := hb
    have hmem : ∀ {l : List Ob}, l.all (okOb n 32) = true → ∀ x ∈ l, x.holds V ρ := fun h x hx => ob_hold hr hρ (List.all_eq_true.mp h x hx)
    have hobs : ∀ x ∈ obs, x.holds V ρ := fun x hx => by
      have := List.all_eq_true.mp ho x hx
      simp only [okOb', Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact hl
      · exact ob_hold hr hρ this
    obtain ⟨t, Kt, h, hg, hm⟩ := run_sound (M := B.s.mem) hF hT hG (hρ fsI (by decide)) (hρ stI (by decide)) fuel f 0 s0 B K z r obs need hrun h0 htp hobs (Nat.le_trans hn' hz)
    have L : ∀ {o : Nat} {v : E}, last n 32 r.mem o v = true → read64 t.mem (B.s.reg 17 + UInt64.ofNat o) = v.ev ρ := by
      intro o v h
      unfold last at h; split at h
      · rename_i w l e
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        have := rd8 (M := B.s.mem) e (hmem h.2)
        rw [h.1, show (E.x 17).ev ρ = B.s.reg 17 from hρ 17 (by decide)] at this
        rw [hm, ← Mvmproof.readZ_8]; exact this
      · cases h
    obtain ⟨a16, b16⟩ := hg.2 16 _ r16; obtain ⟨a17, b17⟩ := hg.2 17 _ r17; obtain ⟨a18, b18⟩ := hg.2 18 _ r18; obtain ⟨a19, b19⟩ := hg.2 19 _ r19
    have q17 : ρ 17 = B.s.reg 17 := hρ 17 (by decide)
    have ob : ∀ m, (objE m).ev ρ = B.s.reg 17 + m.toUInt64 + 9 := fun m => by rw [← q17]; exact (UInt64.add_assoc _ _ _).symm
    have b16 := b16.trans (ob _)
    have b17 : t.reg 17 = B.s.reg 17 + n.toUInt64 := by rw [b17, ← q17]; rfl
    refine ⟨t, Kt, h, a16, a17, a18, a19, b16, ?_, b17, b18.trans (hρ 18 (by decide)), b19.trans (hρ 19 (by decide)), fun x hx => ?_⟩
    · -- a word of an object made `m` bytes from VA
      have at' : ∀ (m k : Nat) (c : UInt64), 9 + c = UInt64.ofNat k → B.s.reg 17 + m.toUInt64 + 9 + c = B.s.reg 17 + UInt64.ofNat (m + k) := fun m k c e => by
        rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_assoc, e]
      have rd : ∀ {m k o : Nat} {c : UInt64} {v : E}, last n 32 r.mem o v = true → m + k = o → 9 + c = UInt64.ofNat k → read64 t.mem (B.s.reg 17 + m.toUInt64 + 9 + c) = v.ev ρ :=
        fun h e e' => by rw [at' _ _ _ e', e]; exact L h
      have x1 := rd (m := n - 32) (k := 16) (c := 7) w1 (by omega) (by decide)
      have x2 := rd (m := n - 32) (k := 24) (c := 15) w2 (by omega) (by decide)
      have y1 := rd (m := n - 96) (k := 16) (c := 7) v1 (by omega) (by decide)
      have y2 := rd (m := n - 96) (k := 24) (c := 15) v2 (by omega) (by decide)
      have y3 := rd (m := n - 96) (k := 32) (c := 23) v3 (by omega) (by decide)
      have y4 := rd (m := n - 96) (k := 40) (c := 31) v4 (by omega) (by decide)
      have y5 := rd (m := n - 96) (k := 48) (c := 39) v5 (by omega) (by decide)
      rw [ob] at x2
      rw [b16]
      refine ⟨(new_obj hr (by omega) (by omega)).1, ?_, by rw [x1]; show untag 0xFFFFFFFFFFFFFFFE = -1; decide, _, x2.symm, (new_obj hr (by omega) (by omega)).1, ?_, by rw [y2]; show untag 6 = 3; decide,
        1, 0, 0, 1, by rw [y1]; show untag 2 = 1; decide, .inl rfl, ?_, by rw [y3]; show untag 0 = 0; decide, by rw [y4]; show untag 0 = 0; decide, by rw [y5]; show untag 2 = 1; decide,
        by decide, by decide, by decide, by decide⟩
      · unfold header; rw [UInt64.add_sub_cancel]; exact L w0
      · unfold header; rw [UInt64.add_sub_cancel]; exact L v0
      · intro o ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl
        · rw [y1]; exact (by decide : isFix 2)
        · rw [y2]; exact (by decide : isFix 6)
        · rw [y3]; exact (by decide : isFix 0)
        · rw [y4]; exact (by decide : isFix 0)
        · rw [y5]; exact (by decide : isFix 2)
    · rw [hm]
      refine mems_else fun w' hw' i hi => ?_
      obtain ⟨x1, x2, x3⟩ := hx
      rcases okAt_at hρ (List.all_eq_true.mp hw w' hw') hi with ⟨k, g, e⟩ | ⟨k, g, e⟩ | ⟨k, g, e⟩ <;> rw [e]
      · exact x1 _ g
      · exact x2 _ g
      · exact x3 _ g
  · cases hb

/-! ## Any two fixnums -/

/-- The bytes that the product of the fixnums `a` and `b` takes. -/
def prodN (a b : UInt64) : Nat :=
  if a = leastW then (if b = leastW then 576 else leastN b) else if b = leastW then leastN a else mulN a b

theorem least_toNat {w : UInt64} : w ≠ leastW → w.toNat ≠ 2 ^ 63 := fun h e => h (UInt64.toNat_inj.mp e)
theorem Makes.wide {g z w : Nat} {v : Int} (h : Makes V P g z n B K v w) : Makes V P g z n B K v w IsBigN := by
  obtain ⟨t, Kt, a, b, c, d, e, f, g, h⟩ := h
  exact ⟨t, Kt, a, b, c, d, e, f, .inl g, h⟩

/-- **`GENERIC-MULTIPLY` of two fixnums whose product is none makes a bignum, their product.**  Only for -2^62 times itself has the shared-store guard to let a store pass. -/
theorem generic_mul_any {z : Nat} (hT : Has P mulT) (hT' : Has P leastT) (hG : P.gen .sub = some 2976) (htp : tpOf V B.w = V.fs) (hB : B.hd = B.hd0) (hl : B.stack = [])
    (h0 : K 0 = false) (h1 : K 1 = false) (h17 : K 17 = false) (h18 : K 18 = false) (h19 : K 19 = false) (hr : Room V B.s (prodN (B.s.reg 0) (B.s.reg 1)) 32) (hz : leastZ ≤ z)
    (hlone : B.s.reg 0 = leastW → B.s.reg 1 = leastW → readZ V.g thr 4 = 0 ∨ V.fs = 0)
    (ha : isFix (B.s.reg 0)) (hb : isFix (B.s.reg 1)) (hv : mulOv (sarW (B.s.reg 0) 1) (B.s.reg 1) = true) :
    Makes V P 2974 z (prodN (B.s.reg 0) (B.s.reg 1)) B K (untag (B.s.reg 0) * untag (B.s.reg 1)) 32 IsBigN := by
  have hG' : ∀ g, some 2976 = some g → P.gen .sub = some g := fun g h => h ▸ hG
  have hov := mul_over hb hv
  have ul : untag leastW = -2 ^ 62 := by decide
  -- one of them is the least: `r` is the other one's place
  have one : ∀ (f : Bool) (r q : Nat), r = (if f then 0 else 1) → q = 1 - r → B.s.reg q = leastW → B.s.reg r ≠ leastW → isFix (B.s.reg r) → K q = false → Room V B.s (leastN (B.s.reg r)) 32 →
      untag (B.s.reg 0) * untag (B.s.reg 1) = -2 ^ 62 * untag (B.s.reg r) → Makes V P 2974 z (leastN (B.s.reg r)) B K (untag (B.s.reg 0) * untag (B.s.reg 1)) 32 IsBigN := by
    intro f r q er eq hq hne hfix hk hr' e
    rw [e] at hov ⊢
    obtain ⟨c, hc, cf, ρ, hn, hρ, hF, f2, f3⟩ := least_facts f er hr' hfix (least_toNat hne) (by omega) (by omega)
    rw [← hn] at hr' ⊢
    have cr : c.r = r := by unfold LCase.r; rw [cf, er]
    have h2 := lit_rel (two_rel hρ hB hl h0 h1 h17 h18 h19) (i := q) (by omega) hk hq
    have h2 : Rel ρ B.s.mem c.s0 B K := by unfold LCase.s0; rw [cr, ← eq]; exact h2
    have m := big_from hT' hG' h2 hρ hF (least_runs c hc) htp hr' (by unfold LCase.n; split <;> decide) hz (by show isFix 0; decide) f2 (by show 0 ≤ untag 0; decide)
    have ev : untag ((E.k 0).ev ρ) + untag (c.hi.ev ρ) * 2 ^ 62 = -2 ^ 62 * untag (B.s.reg r) := by
      rw [f3]; show untag 0 + _ = _; rw [show untag 0 = 0 by decide]; omega
    rw [ev] at m
    exact Makes.wide m
  unfold prodN at hr ⊢
  by_cases a0 : B.s.reg 0 = leastW
  · rw [if_pos a0] at hr ⊢
    by_cases b0 : B.s.reg 1 = leastW
    · rw [if_pos b0] at hr ⊢
      have hρ : More V B.s (rho V B.s) := more_rho
      have h2 := lit_rel (lit_rel (two_rel hρ hB hl h0 h1 h17 h18 h19) (i := 0) (by decide) h0 a0) (i := 1) (by decide) h1 b0
      have q := sq_run; rw [Bool.not_not] at q
      have m := sq_sound (z := z) hT' hG' (s0 := sqS) h2 hρ (leastFix_facts hr hρ (by decide)) q (hlone a0 b0) htp hr (by decide) hz
      rw [a0, b0, show untag leastW * untag leastW = 2 ^ 124 by decide]
      obtain ⟨t, Kt, a, b, c, d, e, f, g, h⟩ := m
      exact ⟨t, Kt, a, b, c, d, e, f, .inr g, h⟩
    · rw [if_neg b0] at hr ⊢
      exact one false 1 0 rfl rfl a0 b0 hb h0 hr (by rw [a0, ul])
  · rw [if_neg a0] at hr ⊢
    by_cases b0 : B.s.reg 1 = leastW
    · rw [if_pos b0] at hr ⊢
      exact one true 0 1 rfl rfl b0 a0 ha h1 hr (by rw [b0, ul, Int.mul_comm])
    · rw [if_neg b0] at hr ⊢
      exact Makes.wide (generic_mul hT htp hB hl h0 h1 h17 h18 h19 hr (Nat.le_trans (by decide) hz) ha hb (least_toNat a0) (least_toNat b0) hv)

/-- **`mul-checked Vd Va Vb` where the product of the fixnums at Va and Vb is no fixnum.** -/
theorem mul_slow_any {f pc z : Nat} {Fn : Fn} {d a b : Nat} {off : Int} (hT : Has P mulT) (hT' : Has P leastT) (hg : P.gen .mul = some 2974) (hG : P.gen .sub = some 2976) (hf : P.fn f = some Fn)
    (hi : Fn.body[pc]? = some (.x (.mulc d a b off))) (ho : (XOp.mulc d a b off).ok) (htp : tpOf V B.w = V.fs) (hd : d ≠ 17 ∧ d ≠ 18 ∧ d ≠ 19)
    (ka : K a = false) (kb : K b = false) (h17 : K 17 = false) (h18 : K 18 = false) (h19 : K 19 = false) (hr : Room V B.s (prodN (B.s.reg a) (B.s.reg b)) 32)
    (hz : 112 + localsOf Fn.n + 16 * (2 + B.stack.length) + leastZ ≤ z) (hlone : B.s.reg a = leastW → B.s.reg b = leastW → readZ V.g thr 4 = 0 ∨ V.fs = 0)
    (ha : isFix (B.s.reg a)) (hb : isFix (B.s.reg b)) (hv : mulOv (sarW (B.s.reg a) 1) (B.s.reg b) = true) :
    GoesBig V P f pc z d (prodN (B.s.reg a) (B.s.reg b)) B K (untag (B.s.reg a) * untag (B.s.reg b)) 32 IsBigN := by
  have fit : Fits Fn.n (2 + B.stack.length) z := by unfold Fits; unfold leastZ at hz; omega
  have e0 : ((genU V B a b).goIn (none :: none :: B.stack)).s.reg 0 = B.s.reg a := rfl
  have e1 : ((genU V B a b).goIn (none :: none :: B.stack)).s.reg 1 = B.s.reg b := rfl
  have hr' : Room V ((genU V B a b).goIn (none :: none :: B.stack)).s (prodN (((genU V B a b).goIn (none :: none :: B.stack)).s.reg 0) (((genU V B a b).goIn (none :: none :: B.stack)).s.reg 1)) 32 := by
    rw [e0, e1]; exact Room.of_same (Room.gen (a := a) (b := b) hr) rfl rfl rfl rfl
  exact slow_big hf ⟨hi, ⟨.mul, rfl, hg⟩, ho, fit, htp, hr.cnt, ka, kb, by show ¬ mulOv _ _ = false; rw [hv]; decide⟩ hd
    (generic_mul_any (V := V) (P := P) (B := (genU V B a b).goIn (none :: none :: B.stack)) (K := kIn (kGen K)) hT hT' hG htp rfl rfl rfl rfl
      (by simp [kIn, kGen, h17]) (by simp [kIn, kGen, h18]) (by simp [kIn, kGen, h19]) hr' (by unfold down; omega) hlone ha hb hv) fit

end Sym
end A64proof
