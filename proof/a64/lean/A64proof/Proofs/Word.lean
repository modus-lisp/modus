import A64proof.A64

/-!
# Words and flags

`sgn`, `slt` and `ival` as `toNat` arithmetic (`sgn_toNat`, `slt_toNat`, `ival_eq` are
mvmproof's, `Proofs/Cmp.lean` and `Proofs/MulDiv.lean`), and what `AddWithCarry` leaves: the
sum or difference, and NZCV meaning what the spec's `CC.cmp`, `addOv`, `subOv` say.
-/

namespace A64proof
open Mvmproof

theorem sgn_toNat (x : UInt64) : sgn x = decide (2^63 ≤ x.toNat) := by
  unfold sgn
  have h := x.toNat_lt
  have : (x >>> 63).toNat = x.toNat / 2^63 := by
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  by_cases hx : 2^63 ≤ x.toNat
  · have : x >>> 63 = 1 := UInt64.toNat_inj.mp (by rw [this]; simp; omega)
    simp [this, hx]
  · have : x >>> 63 ≠ 1 := fun h' => by
      have := congrArg UInt64.toNat h'; simp at this; omega
    simp [this, hx]

theorem ival_eq (x : UInt64) : ival x = if x.toNat < 2^63 then (x.toNat : Int) else x.toNat - 2^64 := by
  unfold ival
  simp only [Int64.toInt, UInt64.toInt64, BitVec.toInt_eq_toNat_cond]
  have e : ({ toUInt64 := x } : Int64).toBitVec.toNat = x.toNat := rfl
  rw [e]; have := x.toNat_lt
  split <;> split <;> omega

theorem slt_ival (a b : UInt64) : slt a b = decide (ival a < ival b) := by
  unfold slt
  rw [Bool.decide_eq_true, BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond,
    BitVec.toInt_eq_toNat_cond, ival_eq, ival_eq]
  simp only [UInt64.toNat_toBitVec, decide_eq_decide]
  have := a.toNat_lt; have := b.toNat_lt
  split <;> split <;> split <;> split <;> omega

theorem toNat_not (y : UInt64) : (~~~ y).toNat = 2 ^ 64 - 1 - y.toNat := by
  rw [UInt64.toNat_not]

theorem toNat_add (x y : UInt64) : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ 64 := UInt64.toNat_add x y

theorem toNat_sub (x y : UInt64) : (x - y).toNat = (2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64 :=
  UInt64.toNat_sub x y

theorem ival_lt (x : UInt64) : -2^63 ≤ ival x ∧ ival x < 2^63 := by
  rw [ival_eq]; have := x.toNat_lt; split <;> omega

theorem sgn_ival (x : UInt64) : sgn x = decide (ival x < 0) := by
  rw [sgn_toNat, ival_eq]; have := x.toNat_lt
  by_cases h : 2 ^ 63 ≤ x.toNat
  · simp only [h, decide_true]; rw [if_neg (by omega)]; exact (decide_eq_true (by omega)).symm
  · simp only [h, decide_false]; rw [if_pos (by omega)]; exact (decide_eq_false (by omega)).symm

theorem ival_sub (x y : UInt64) : ival (x - y) = ival x - ival y ∨ ival (x - y) = ival x - ival y + 2 ^ 64 ∨
    ival (x - y) = ival x - ival y - 2 ^ 64 := by
  rw [ival_eq, ival_eq, ival_eq, toNat_sub]; have := x.toNat_lt; have := y.toNat_lt
  split <;> split <;> split <;> omega

theorem ival_add (x y : UInt64) : ival (x + y) = ival x + ival y ∨ ival (x + y) = ival x + ival y + 2 ^ 64 ∨
    ival (x + y) = ival x + ival y - 2 ^ 64 := by
  rw [ival_eq, ival_eq, ival_eq, toNat_add]; have := x.toNat_lt; have := y.toNat_lt
  split <;> split <;> split <;> omega

theorem ival_not (y : UInt64) : ival (~~~ y) = - ival y - 1 := by
  rw [ival_eq, ival_eq, toNat_not]; have := y.toNat_lt; split <;> split <;> omega

theorem ival_inj {x y : UInt64} (h : ival x = ival y) : x = y := by
  rw [ival_eq, ival_eq] at h; have := x.toNat_lt; have := y.toNat_lt
  apply UInt64.toNat_inj.mp; split at h <;> split at h <;> omega

/-! ## AddWithCarry -/

theorem awc_eq (x y : UInt64) (c : Bool) : addWithCarry x y c =
    let r := x + y + UInt64.ofNat (if c then 1 else 0)
    (r, (sgn r, r == 0, decide (2 ^ 64 ≤ x.toNat + y.toNat + (if c then 1 else 0)),
      decide (ival r ≠ ival x + ival y + ((if c then 1 else 0 : Nat) : Int)))) := rfl

theorem not_add_one (y : UInt64) : ~~~ y + 1 = 0 - y := by
  apply UInt64.toNat_inj.mp
  rw [toNat_add, toNat_not, toNat_sub]; have := y.toNat_lt; simp; omega

theorem awc_sub (x y : UInt64) : addWithCarry x (~~~ y) true =
    (x - y, (sgn (x - y), x - y == 0, decide (2 ^ 64 ≤ x.toNat + (~~~ y).toNat + 1),
      decide (ival (x - y) ≠ ival x - ival y))) := by
  have e : x + ~~~ y + UInt64.ofNat 1 = x - y := by
    rw [show UInt64.ofNat 1 = 1 from rfl, UInt64.add_assoc, not_add_one, UInt64.sub_eq_add_neg,
      UInt64.sub_eq_add_neg, UInt64.zero_add]
  rw [awc_eq]; simp only [ite_true, e, ival_not]
  congr 4; simp only [decide_eq_decide]; constructor <;> intro h <;> omega

theorem awc_add (x y : UInt64) : addWithCarry x y false =
    (x + y, (sgn (x + y), x + y == 0, decide (2 ^ 64 ≤ x.toNat + y.toNat),
      decide (ival (x + y) ≠ ival x + ival y))) := by
  rw [awc_eq]; simp

theorem sub_eq_zero_beq (x y : UInt64) : (x - y == 0) = (x == y) := by
  by_cases h : x = y
  · subst h; simp
  · have : x - y ≠ 0 := fun h' => h (by
      have := congrArg UInt64.toNat h'; rw [toNat_sub, UInt64.toNat_zero] at this
      have := x.toNat_lt; have := y.toNat_lt
      exact UInt64.toNat_inj.mp (by omega))
    rw [beq_false_of_ne this, beq_false_of_ne h]

/-- SUBS: N ≠ V is signed less-than. -/
theorem sub_lt (x y : UInt64) :
    (sgn (x - y) != decide (ival (x - y) ≠ ival x - ival y)) = slt x y := by
  rw [sgn_ival, slt_ival]
  have := ival_lt x; have := ival_lt y; have := ival_lt (x - y)
  rcases ival_sub x y with h | h | h <;> rw [h] <;>
    by_cases h1 : ival x - ival y < 0 <;> by_cases h2 : ival x < ival y <;>
    by_cases h3 : ival x - ival y + 0 < 0 <;> simp [h1, h2] <;> omega

/-- SUBS: V is the spec's `subOv`. -/
theorem sub_ov (x y : UInt64) : decide (ival (x - y) ≠ ival x - ival y) = subOv x y := by
  unfold subOv; rw [sgn_ival, sgn_ival, sgn_ival]
  have := ival_lt x; have := ival_lt y; have := ival_lt (x - y); have hs := ival_sub x y
  generalize ival (x - y) = r' at *
  rcases hs with h | h | h <;>
    by_cases h1 : ival x < 0 <;> by_cases h2 : ival y < 0 <;> by_cases h3 : r' < 0 <;>
    by_cases h4 : r' = ival x - ival y <;> simp [h1, h2, h3, h4] <;> omega

/-- ADDS: V is the spec's `addOv`. -/
theorem add_ov (x y : UInt64) : decide (ival (x + y) ≠ ival x + ival y) = addOv x y := by
  unfold addOv; rw [sgn_ival, sgn_ival, sgn_ival]
  have := ival_lt x; have := ival_lt y; have := ival_lt (x + y); have hs := ival_add x y
  generalize ival (x + y) = r' at *
  rcases hs with h | h | h <;>
    by_cases h1 : ival x < 0 <;> by_cases h2 : ival y < 0 <;> by_cases h3 : r' < 0 <;>
    by_cases h4 : r' = ival x + ival y <;> simp [h1, h2, h3, h4] <;> omega

end A64proof
