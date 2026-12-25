import A64proof.Proofs.MulNum
import A64proof.Proofs.GenAdd

/-!
# Two fixnums whose product is none: their case

`mul_facts`: there is a case of `mulCases`, and there are words for its names, with which all it asks holds; and its limbs are the product's.
-/
namespace A64proof
open Mvmproof
namespace Sym

/-! ## Names -/

def E.old (n : Nat) : E → Bool
  | .k _ => true
  | .x i => i < n
  | .add a b | .sub a b | .band a b | .bor a b | .bxor a b | .mul a b => a.old n && b.old n
  | .shl a _ | .shr a _ | .sar a _ | .tag a => a.old n
/-- Each name is new, and goes by older ones. -/
def fresh (m : Nat) : List (Nat × E) → Bool
  | [] => true
  | (i, e) :: D => m ≤ i && e.old i && fresh (i + 1) D
def nameD (ρ : Nat → UInt64) : List (Nat × E) → Nat → UInt64
  | [] => ρ
  | (i, e) :: D => nameD (fun j => if j = i then e.ev ρ else ρ j) D

theorem ev_below {ρ ρ' : Nat → UInt64} {n : Nat} (h : ∀ i, i < n → ρ i = ρ' i) : ∀ {e : E}, e.old n = true → e.ev ρ = e.ev ρ' := by
  intro e
  induction e with
  | k w => intro _; rfl
  | x i => intro g; exact h i (of_decide_eq_true g)
  | add a b ia ib | sub a b ia ib | band a b ia ib | bor a b ia ib | bxor a b ia ib | mul a b ia ib =>
    intro g; simp only [E.old, Bool.and_eq_true] at g; simp only [E.ev, ia g.1, ib g.2]
  | shl a _ ia | shr a _ ia | sar a _ ia | tag a ia => intro g; simp only [E.old] at g; simp only [E.ev, ia g]

theorem nameD_old : ∀ {D : List (Nat × E)} {m : Nat} {ρ : Nat → UInt64}, fresh m D = true → ∀ i, i < m → nameD ρ D i = ρ i
  | [], _, _, _, _, _ => rfl
  | (j, e) :: D, m, ρ, h, i, hi => by
    simp only [fresh, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [nameD, nameD_old h.2 i (by omega)]; exact if_neg (by omega)
theorem nameD_named : ∀ {D : List (Nat × E)} {m : Nat} {ρ : Nat → UInt64}, fresh m D = true → Named (nameD ρ D) D
  | [], _, _, _ => fun d hd => by cases hd
  | (j, e) :: D, m, ρ, h => fun d hd => by
    have h' := h
    simp only [fresh, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hd with rfl | hd
    · show nameD _ D j = _
      rw [nameD_old h.2 j (by omega), if_pos rfl]
      refine ev_below (fun i hi => ?_) h.1.2
      exact ((nameD_old (m := j) (D := (j, e) :: D) (by simp only [fresh, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨Nat.le_refl _, h.1.2⟩, h.2⟩) i hi)).symm
    · exact nameD_named h.2 d hd

theorem mul_fresh : ∀ c ∈ mulCases, fresh 200 c.defs = true := by decide +kernel

theorem named_app {ρ : Nat → UInt64} {D D' : List (Nat × E)} (h : Named ρ (D ++ D')) : Named ρ D ∧ Named ρ D' :=
  ⟨fun d hd => h d (List.mem_append_left _ hd), fun d hd => h d (List.mem_append_right _ hd)⟩

variable {ρ : Nat → UInt64} {P Q : Nat}

/-! ## Words and numbers -/

theorem is_eqk {w v : UInt64} {n : Nat} (h : Is w n) (hv : v.toNat % 2 = 0) : (w == v) = decide (n = v.toNat / 2) := by
  rw [beq_val]; apply decide_eq_decide.mpr; have := h.1; omega
theorem is_lt0 {w : UInt64} {n : Nat} (h : Is w n) : slt w 0 = false := by
  rw [slt_val, show (0 : UInt64).toNat = 0 from rfl, decide_eq_false_iff_not]; have := h.1; have := h.2; split <;> omega
theorem is_le {w : UInt64} {n : Nat} (h : Is w n) : (w == 0xFFFFFFFE || slt w 0xFFFFFFFE) = decide (n < 2 ^ 31) := by
  have h1 := h.1; have h2 := h.2
  rw [beq_val, slt_val, show (0xFFFFFFFE : UInt64).toNat = 0xFFFFFFFE from rfl, ← Bool.decide_or]
  apply decide_eq_decide.mpr; split <;> split <;> omega
theorem is_untag {w : UInt64} {n : Nat} (h : Is w n) : untag w = n := by
  have h1 := h.1; have h2 := h.2
  have := fix_ival h.fix; rw [ival_eq] at this; split at this <;> omega

/-- A fixnum but the least: the sign, and the absolute value. -/
theorem abs_word {w : UInt64} (hw : isFix w) (hn : w.toNat ≠ 2 ^ 63) :
    (w.toNat < 2 ^ 63 ∧ Is w (untag w).natAbs ∧ untag w = (untag w).natAbs) ∨ (2 ^ 63 < w.toNat ∧ Is (0 - w) (untag w).natAbs ∧ untag w = -((untag w).natAbs : Int)) := by
  have := w.toNat_lt
  have h1 := fix_ival hw; rw [ival_eq] at h1; have hw' := hw; unfold isFix at hw'
  by_cases h : w.toNat < 2 ^ 63
  · rw [if_pos h] at h1; exact .inl ⟨h, ⟨by omega, by omega⟩, by omega⟩
  · rw [if_neg h] at h1
    exact .inr ⟨by omega, ⟨by rw [UInt64.toNat_sub, show (0 : UInt64).toNat = 0 from rfl]; omega, by omega⟩, by omega⟩

theorem xor_mod2 (a b : Nat) : (a ^^^ b) % 2 = (a + b) % 2 := by
  have h : (a ^^^ b).testBit 0 = (a.testBit 0 ^^ b.testBit 0) := Nat.testBit_xor ..
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one a with x | x <;> rcases Nat.mod_two_eq_zero_or_one b with y | y <;> rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with z | z <;>
    rw [x, y, z] at h <;> first | exact absurd h (by decide) | omega

theorem xor_ones : ∀ n x : Nat, x < 2 ^ n → x ^^^ (2 ^ n - 1) = 2 ^ n - 1 - x
  | 0, x, h => by have : x = 0 := by omega
                  subst this; rfl
  | n + 1, x, h => by
    have h' : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hp : 0 < 2 ^ n := Nat.pos_of_ne_zero (by simp)
    have ih := xor_ones n (x / 2) (by omega)
    have a : (x ^^^ (2 ^ (n + 1) - 1)) / 2 = 2 ^ n - 1 - x / 2 := by
      rw [Nat.xor_div_two, show (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 by omega, ih]
    have b : (x ^^^ (2 ^ (n + 1) - 1)) % 2 = (x + (2 ^ (n + 1) - 1)) % 2 := xor_mod2 _ _
    omega
/-- The low limb of a product below 0. -/
theorem is_comp {w : UInt64} {n : Nat} (h : Is w n) (h0 : n ≠ 0) : Is ((w ^^^ 0x7FFFFFFFFFFFFFFE) + 2) (2 ^ 62 - n) := by
  obtain ⟨h1, h2⟩ := h
  have a : (w ^^^ 0x7FFFFFFFFFFFFFFE).toNat = 2 * (2 ^ 62 - 1 - n) := by
    rw [UInt64.toNat_xor, h1, show (0x7FFFFFFFFFFFFFFE : UInt64).toNat = 2 * (2 ^ 62 - 1) from rfl]
    have a : (2 * n ^^^ 2 * (2 ^ 62 - 1)) / 2 = 2 ^ 62 - 1 - n := by
      rw [Nat.xor_div_two, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide), xor_ones 62 n h2]
    have b : (2 * n ^^^ 2 * (2 ^ 62 - 1)) % 2 = (2 * n + 2 * (2 ^ 62 - 1)) % 2 := xor_mod2 _ _
    omega
  refine ⟨?_, by omega⟩
  rw [UInt64.toNat_add, a, show (2 : UInt64).toNat = 2 from rfl]; omega

/-! ## The digits -/

/-- The digits' case is that of `P` and `Q`. -/
def MCase.fits (c : MCase) (P Q : Nat) : Prop := match c.k with
  | .b1 => 2 ^ 31 ≤ P ∧ Q < 2 ^ 31
  | .a1 => P < 2 ^ 31 ∧ 2 ^ 31 ≤ Q
  | .two z0 z3 => 2 ^ 31 ≤ P ∧ 2 ^ 31 ≤ Q ∧ z0 = decide (P % 2 ^ 31 = 0) ∧ z3 = decide (P * Q / 2 ^ 62 / 2 ^ 31 = 0)

theorem mag_val {c : MCase} (hP : Is (c.a.ev ρ) P) (hQ : Is (c.b.ev ρ) Q) (hk : c.fits P Q) (h : Named ρ c.magD) :
    Fixed ρ c.magD ∧ Is (c.lo.ev ρ) (P * Q % 2 ^ 62) ∧ Is (c.hi.ev ρ) (P * Q / 2 ^ 62) ∧ Facts c.magF ρ := by
  have lP := is_le hP; have lQ := is_le hQ
  obtain ⟨sa, sb, k, lz⟩ := c
  cases k with
  | b1 =>
    obtain ⟨k1, k2⟩ : 2 ^ 31 ≤ P ∧ Q < 2 ^ 31 := hk
    obtain ⟨f, l, u⟩ := mulS_val hP hQ k2 h
    refine ⟨f, l, u, fun p hp => ?_⟩
    simp only [MCase.magF, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact lP.trans (decide_eq_false (by omega))
    · exact lQ.trans (decide_eq_true (by omega))
  | a1 =>
    obtain ⟨k1, k2⟩ : P < 2 ^ 31 ∧ 2 ^ 31 ≤ Q := hk
    obtain ⟨f, l, u⟩ := mulS_val hQ hP k1 h
    rw [Nat.mul_comm Q P] at l u
    refine ⟨f, l, u, fun p hp => ?_⟩
    simp only [MCase.magF, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact lP.trans (decide_eq_true (by omega))
    · exact lQ.trans (decide_eq_false (by omega))
  | two z0 z3 =>
    obtain ⟨k1, k2, k3, k4⟩ : 2 ^ 31 ≤ P ∧ 2 ^ 31 ≤ Q ∧ z0 = decide (P % 2 ^ 31 = 0) ∧ z3 = decide (P * Q / 2 ^ 62 / 2 ^ 31 = 0) := hk
    have hP2 := hP.2; have hQ2 := hQ.2
    have z : (0 : UInt64).toNat % 2 = 0 := rfl
    have fin : ∀ {r}, r = (if z0 then 216 else 228) → Is (ρ 202) (P % 2 ^ 31) → Is (ρ 203) (P / 2 ^ 31) → Is (ρ 205) (Q / 2 ^ 31) → Is (ρ r) (P * Q / 2 ^ 62 / 2 ^ 31) →
        Facts (MCase.magF ⟨sa, sb, .two z0 z3, lz⟩) ρ := by
      intro r hr n202 n203 n205 nr p hp
      subst hr
      simp only [MCase.magF, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact lP.trans (decide_eq_false (by omega))
      · exact lQ.trans (decide_eq_false (by omega))
      · exact (is_eqk n203 z).trans (decide_eq_false (by show ¬ _ = 0; omega))
      · exact (is_eqk n205 z).trans (decide_eq_false (by show ¬ _ = 0; omega))
      · exact (is_eqk n202 z).trans k3.symm
      · exact (is_eqk nr z).trans k4.symm
    cases z0 with
    | true =>
      obtain ⟨f, n202, n203, n205, l, d, u, t⟩ := mulL0_val hP hQ (of_decide_eq_true k3.symm) h
      refine ⟨f, l, ?_, fin rfl n202 n203 n205 u⟩
      cases z3 with
      | true => exact is_eq d (by have := of_decide_eq_true k4.symm; omega)
      | false => exact t
    | false =>
      obtain ⟨f, n202, n203, n205, l, d, u, t⟩ := mulL1_val hP hQ h
      refine ⟨f, l, ?_, fin rfl n202 n203 n205 u⟩
      cases z3 with
      | true => exact is_eq d (by have := of_decide_eq_true k4.symm; omega)
      | false => exact t

/-! ## The sign -/

/-- The limbs of `L + H * 2^62`, or of that negated. -/
theorem sgn_val {c : MCase} {L H : Nat} (hl : Is (c.lo.ev ρ) L) (hh : Is (c.hi.ev ρ) H) (h1 : H ≠ 0) (h2 : c.neg = true → L = 0 → H ≠ 1)
    (hz : c.neg = true → c.lz = decide (L = 0)) (h : Named ρ c.sgnD) :
    (∀ d ∈ c.sgnD, isFix (ρ d.1)) ∧ Facts c.sgnF ρ ∧ isFix (c.lo'.ev ρ) ∧ isFix (c.hi'.ev ρ) ∧ 0 ≤ untag (c.lo'.ev ρ) ∧
      untag (c.lo'.ev ρ) + untag (c.hi'.ev ρ) * 2 ^ 62 = (if c.neg then -1 else 1) * (L + H * 2 ^ 62 : Int) := by
  have z : (0 : UInt64).toNat % 2 = 0 := rfl
  have m : (0xFFFFFFFFFFFFFFFE : UInt64).toNat % 2 = 0 := rfl
  have l1 := hl.2; have u1 := hh.2
  have eh0 : (c.hi.ev ρ == 0) = false := (is_eqk hh z).trans (decide_eq_false h1)
  have e' : ∀ {w : UInt64} {n : Nat}, Is w n → (w == 0xFFFFFFFFFFFFFFFE) = false := fun h =>
    (is_eqk h m).trans (decide_eq_false (by have := h.2; show ¬ _ = 0x7FFFFFFFFFFFFFFF; omega))
  unfold MCase.sgnD at h ⊢; unfold MCase.sgnF MCase.lo' MCase.hi'
  cases hn : c.neg with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    refine ⟨fun d hd => (by cases hd), fun p hp => ?_, hl.fix, hh.fix, by rw [is_untag hl]; omega, by rw [is_untag hl, is_untag hh]; omega⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact eh0
    · exact e' hh
    · exact e' hl
  | true =>
    have hz := hz hn; have h2 := h2 hn
    rw [hn] at h
    simp only [if_true] at h ⊢
    have n250 : ρ 250 = 0 - c.hi.ev ρ := h (250, _) (List.mem_cons_self ..)
    have t250 : (ρ 250).toNat = 2 ^ 64 - 2 * H := by rw [n250, UInt64.toNat_sub, hh.1, show (0 : UInt64).toNat = 0 from rfl]; omega
    have f250 : isFix (ρ 250) := by unfold isFix; omega
    have u250 : untag (ρ 250) = -(H : Int) := by have := fix_ival f250; rw [ival_eq] at this; split at this <;> omega
    have elo : (c.lo.ev ρ == 0) = c.lz := (is_eqk hl z).trans hz.symm
    cases hlz : c.lz with
    | true =>
      have hL : L = 0 := of_decide_eq_true (hz.symm.trans hlz)
      simp only [if_true]
      refine ⟨fun d hd => ?_, fun p hp => ?_, (by decide : isFix 0), f250, (by decide : (0 : Int) ≤ untag 0), ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; exact f250
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact eh0
        · show (ρ 250 == 0xFFFFFFFFFFFFFFFE) = false
          rw [beq_val, t250, show (0xFFFFFFFFFFFFFFFE : UInt64).toNat = 0xFFFFFFFFFFFFFFFE from rfl, decide_eq_false_iff_not]
          have := h2 hL; omega
        · exact elo.trans hlz
        · show (ρ 250 == 0) = false
          rw [beq_val, t250, show (0 : UInt64).toNat = 0 from rfl, decide_eq_false_iff_not]; omega
      · show untag 0 + untag (ρ 250) * 2 ^ 62 = _
        rw [u250, show untag 0 = 0 from by decide, hL]; omega
    | false =>
      have hL : L ≠ 0 := of_decide_eq_false (hz.symm.trans hlz)
      rw [hlz] at h
      simp only [Bool.false_eq_true, if_false] at h ⊢
      have n251 : ρ 251 = (c.lo.ev ρ ^^^ 0x7FFFFFFFFFFFFFFE) + 2 := h (251, .add (.bxor c.lo (.k 0x7FFFFFFFFFFFFFFE)) (.k 2)) (by simp)
      have n252 : ρ 252 = ρ 250 + 0xFFFFFFFFFFFFFFFE := h (252, .add (.x 250) m1E) (by simp)
      have i251 : Is (ρ 251) (2 ^ 62 - L) := by rw [n251]; exact is_comp hl hL
      have t252 : (ρ 252).toNat = 2 ^ 64 - 2 * H - 2 := by rw [n252, UInt64.toNat_add, t250, show (0xFFFFFFFFFFFFFFFE : UInt64).toNat = 2 ^ 64 - 2 from rfl]; omega
      have f252 : isFix (ρ 252) := by unfold isFix; omega
      have u252 : untag (ρ 252) = -(H : Int) - 1 := by have := fix_ival f252; rw [ival_eq] at this; split at this <;> omega
      refine ⟨fun d hd => ?_, fun p hp => ?_, i251.fix, f252, by show 0 ≤ untag (ρ 251); rw [is_untag i251]; omega, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact f250
        · exact i251.fix
        · exact f252
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact eh0
        · show (ρ 252 == 0xFFFFFFFFFFFFFFFE) = false
          rw [beq_val, t252, show (0xFFFFFFFFFFFFFFFE : UInt64).toNat = 0xFFFFFFFFFFFFFFFE from rfl, decide_eq_false_iff_not]; omega
        · exact elo.trans hlz
        · show (ρ 252 == 0) = false
          rw [beq_val, t252, show (0 : UInt64).toNat = 0 from rfl, decide_eq_false_iff_not]; omega
        · exact e' i251
      · show untag (ρ 251) + untag (ρ 252) * 2 ^ 62 = _
        rw [is_untag i251, u252]; omega

end Sym
end A64proof
