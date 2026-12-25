import Mvmproof.Proofs.SymStep
import Mvmproof.Proofs.MulDiv
import Mvmproof.Proofs.BlkLoop
import Mvmproof.Proofs.GcCheck

/-!
# Words below 2^63, as numbers
-/
namespace Mvmproof
variable [Gca]

theorem nt_add {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h
theorem nt_sub {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)
theorem nt_shr1 (a : UInt64) : (shrW a 1).toNat = a.toNat / 2 := by
  unfold shrW; rw [if_pos (by decide), UInt64.toNat_shiftRight, show (Nat.toUInt64 1).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow]
theorem nt_shr {a : UInt64} {n : Nat} (h : n < 64) : (shrW a n).toNat = a.toNat / 2 ^ n := by
  unfold shrW
  rw [if_pos h, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  congr 2
  have : n.toUInt64.toNat = n := by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  omega
theorem nt_shr62 (a : UInt64) : (shrW a 62).toNat = a.toNat / 2 ^ 62 := by
  unfold shrW; rw [if_pos (by decide), UInt64.toNat_shiftRight, show (Nat.toUInt64 62).toNat % 64 = 62 from rfl, Nat.shiftRight_eq_div_pow]
theorem nt_shl1 {a : UInt64} (h : a.toNat < 2 ^ 63) : (shlW a 1).toNat = 2 * a.toNat := by
  unfold shlW; rw [if_pos (by decide), UInt64.toNat_shiftLeft, show (Nat.toUInt64 1).toNat % 64 = 1 from rfl, Nat.shiftLeft_eq]; omega
theorem nt_sar1 {a : UInt64} (h : a.toNat < 2 ^ 63) : (sarW a 1).toNat = a.toNat / 2 := by
  have h1 := ival_sar1 a
  rw [ival_eq, ival_eq, if_pos h] at h1
  have := toNat_lt64 (sarW a 1)
  split at h1 <;> omega
theorem nt_sar16 {a : UInt64} (h : a.toNat < 2 ^ 63) : (sarW a 16).toNat = a.toNat / 65536 := by
  have h1 : ival (sarW a 16) = ival a / 65536 := by
    unfold ival sarW
    have h1 : (min 16 63 : Nat).toUInt64.toInt64 = 16 := rfl
    rw [h1, show ∀ y : Int64, y.toUInt64.toInt64 = y from fun y => rfl]
    simp only [Int64.toInt, Int64.toBitVec_shiftRight]
    have h3 : (Int64.toBitVec 16).smod 64 = 16#64 := by decide
    rw [h3, BitVec.sshiftRight', BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rfl
  rw [ival_eq, ival_eq, if_pos h] at h1
  have := toNat_lt64 (sarW a 16)
  split at h1 <;> omega
theorem nt_mulW {a b : UInt64} (h : a.toNat < 2 ^ 63) (h2 : a.toNat / 2 * b.toNat < 2 ^ 64) : (mulW a b).toNat = a.toNat / 2 * b.toNat := by
  unfold mulW; rw [UInt64.toNat_mul, nt_sar1 h]; exact Nat.mod_eq_of_lt h2
theorem nt_even (a : UInt64) : (a &&& 1).toNat = a.toNat % 2 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
theorem nt_even' (a : UInt64) : (a &&& 0xFFFFFFFFFFFFFFFE).toNat = a.toNat / 2 * 2 := by
  rw [UInt64.toNat_and, show (0xFFFFFFFFFFFFFFFE : UInt64).toNat = 2 ^ 1 * (2 ^ 63 - 1) from rfl, show a.toNat / 2 * 2 = 2 ^ 1 * (a.toNat / 2 ^ 1) by omega]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h : 1 ≤ i
  · rw [show i - 1 + 1 = i by omega]
    by_cases h2 : i - 1 < 63
    · simp [h, h2]
    · have : a.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (toNat_lt64 a) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64 ≤ i)))
      simp [this]
  · simp [h]

theorem or_even {a b : UInt64} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) : (a ||| b).toNat % 2 = 0 := by
  rw [UInt64.toNat_or, ← Nat.and_one_is_mod, Nat.and_or_distrib_right, Nat.and_one_is_mod, Nat.and_one_is_mod, ha, hb]; rfl

theorem test1 (a : UInt64) : (CC.test a 1).eq = decide (a.toNat % 2 = 0) := by
  unfold CC.test
  by_cases h : a.toNat % 2 = 0
  · have : a &&& 1 = 0 := u64_eq (by rw [nt_even, h]; rfl)
    simp [this, h]
  · have : a &&& 1 ≠ 0 := fun e => h (by rw [← nt_even, e]; rfl)
    simp [this, h]

theorem no_addOv {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 63) : addOv a b = false := by
  unfold addOv; rw [sgn_toNat, sgn_toNat, sgn_toNat, nt_add (by omega)]
  simp; omega
theorem no_subOv {a b : UInt64} (h : a.toNat < 2 ^ 63) (h2 : b.toNat < 2 ^ 63) : subOv a b = false := by
  unfold subOv; rw [sgn_toNat, sgn_toNat, decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
theorem no_mulOv {a b : UInt64} (h : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) (h2 : a.toNat / 2 * b.toNat < 2 ^ 63) : mulOv (sarW a 1) b = false := by
  have h1 : (sarW a 1).toInt64.toInt = ((a.toNat / 2 : Nat) : Int) := by
    have : ival (sarW a 1) = _ := ival_eq _
    rw [nt_sar1 h, if_pos (by omega)] at this; exact this
  have h3 : b.toInt64.toInt = (b.toNat : Int) := by have := ival_eq b; rw [if_pos hb] at this; exact this
  unfold mulOv
  rw [h1, h3, ← Int.natCast_mul]
  simp only [decide_eq_false_iff_not]; omega

/-- Eight bytes are two fours. -/
theorem readZ_44 (M : Nat → UInt8) (a : UInt64) : (readZ M a 8).toNat = (readZ M a 4).toNat + 4294967296 * (readZ M (a + 4) 4).toNat := by
  have e : ∀ i : Nat, i < 4 → a + 4 + i.toUInt64 = a + (i + 4).toUInt64 := fun i hi => by
    rw [UInt64.add_assoc]; congr 1
    rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
  simp only [readZ, List.range, List.range.loop, List.foldr]
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]
  have b := fun i : Nat => (M (a + i.toUInt64).toNat).toNat_lt
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3; have b4 := b 4; have b5 := b 5; have b6 := b 6; have b7 := b 7
  simp only [UInt64.toNat_ofNat', Nat.reducePow, Nat.zero_add, Nat.reduceAdd] at *
  omega

theorem writeN_44 (M : Nat → UInt8) (a v lo hi : UInt64) (h1 : lo.toNat = v.toNat % 2 ^ 32) (h2 : hi.toNat = v.toNat / 2 ^ 32) (y : UInt64) :
    writeN (writeN M a lo 4) (a + 4) hi 4 y.toNat = writeN M a v 8 y.toNat := by
  simp only [writeN, UInt64.ofNat_toNat]
  have hy : y.toNat < 2 ^ 64 := toNat_lt64 y
  have e : y - (a + 4) = y - a - 4 := by
    apply u64_eq; have := toNat_lt64 a; simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.reduceToNat]; omega
  rw [e]
  generalize y - a = d
  have hd := toNat_lt64 d
  have sh : ∀ (w : UInt64) (k : UInt64), k.toNat < 8 → (w >>> (8 * k)).toUInt8.toNat = w.toNat / 2 ^ (8 * k.toNat) % 256 := fun w k hk => by
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega : 8 * k.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * k.toNat < 64), Nat.shiftRight_eq_div_pow]
  by_cases h4 : d.toNat < 4
  · have : ¬ ((d - 4).toNat < 4 ∧ y.toNat < 2 ^ 64) := by rw [UInt64.toNat_sub]; simp only [UInt64.reduceToNat]; omega
    rw [if_neg this, if_pos ⟨h4, hy⟩, if_pos ⟨by omega, hy⟩]
    apply UInt8.toNat_inj.mp
    rw [sh _ _ (by omega), sh _ _ (by omega), h1]
    have : d.toNat = 0 ∨ d.toNat = 1 ∨ d.toNat = 2 ∨ d.toNat = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> simp only [Nat.reduceMul, Nat.reducePow] <;> omega
  · by_cases h8 : d.toNat < 8
    · have e4 : (d - 4).toNat = d.toNat - 4 := nt_sub (by simp only [UInt64.reduceToNat]; omega)
      rw [if_pos ⟨by omega, hy⟩, if_pos ⟨h8, hy⟩]
      apply UInt8.toNat_inj.mp
      rw [sh _ _ (by omega), sh _ _ (by omega), h2, e4]
      have : d.toNat = 4 ∨ d.toNat = 5 ∨ d.toNat = 6 ∨ d.toNat = 7 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceSub] <;> omega
    · have e4 : (d - 4).toNat = d.toNat - 4 := nt_sub (by simp only [UInt64.reduceToNat]; omega)
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end Mvmproof
