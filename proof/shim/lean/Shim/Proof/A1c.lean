import Shim.Proof.A1b

/-!
# A1, step 4: the page tables, one store at a time

`mTb c m0 t` is memory after the first `t` of step 4's stores (`Points.lean`).  `tbAddr t`: where the `t`-th goes; one store
changes only its own word (`tbWord_succ`), so memory after it is memory before it but for those bytes (`mTb_succ8`, and
`mTb_succ4` for the patches, which store the high half of an entry).
-/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

/-- Where step 4's `t`-th store goes: the word's address (for the patches, the entry's; they store its high half). -/
def tbAddr (t : Nat) : Nat :=
  if t = 0 then 0x10000 else if t ≤ 4 then 0x11000 + 8 * (t - 1) else if t ≤ 2052 then 0x12000 + 8 * (t - 5)
  else if t = 2053 then 0x12300 else 0x14A00 + 8 * (t - 2054)

theorem tbAddr_eq (t : Nat) (ht : t < 2110) :
    (t = 0 ∧ tbAddr t = 0x10000) ∨ (1 ≤ t ∧ t ≤ 4 ∧ tbAddr t = 0x11000 + 8 * (t - 1)) ∨
    (5 ≤ t ∧ t ≤ 2052 ∧ tbAddr t = 0x12000 + 8 * (t - 5)) ∨ (t = 2053 ∧ tbAddr t = 0x12300) ∨
    (2054 ≤ t ∧ tbAddr t = 0x14A00 + 8 * (t - 2054)) := by
  unfold tbAddr
  by_cases h0 : t = 0
  · left; simp [h0]
  by_cases h1 : t ≤ 4
  · right; left; simp [h0, h1]; omega
  by_cases h2 : t ≤ 2052
  · right; right; left; simp [h0, h1, h2]; omega
  by_cases h3 : t = 2053
  · right; right; right; left; simp [h3]
  · right; right; right; right; simp [h0, h1, h2, h3]; omega

theorem tbPatched_succ {t j : Nat} (h : ¬ (t = 2053 ∧ j = 0x60) ∧ ¬ (2054 ≤ t ∧ j = 1344 + (t - 2054))) :
    tbPatched (t + 1) j = tbPatched t j := by
  unfold tbPatched
  rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega

theorem tbWord_succ (c : Nat) {t b : Nat} (ht : t < 2110) (hb : b ≠ tbAddr t) (hb8 : b % 8 = 0) :
    tbWord c (t + 1) b = tbWord c t b := by
  have ha := tbAddr_eq t ht
  unfold tbWord
  by_cases h1 : b = 0x10000
  · rw [if_pos h1, if_pos h1]; split <;> split <;> first | rfl | omega
  rw [if_neg h1, if_neg h1]
  by_cases h2 : 0x11000 ≤ b ∧ b < 0x11020
  · rw [if_pos h2, if_pos h2]; split <;> split <;> first | rfl | omega
  rw [if_neg h2, if_neg h2]
  by_cases h3 : 0x12000 ≤ b ∧ b < 0x16000
  · rw [if_pos h3, if_pos h3]; simp only
    rw [tbPatched_succ (by omega)]
    generalize (if tbPatched t ((b - 0x12000) / 8) = true then 0 else 2 ^ c) = z
    split <;> split <;> first | rfl | omega
  rw [if_neg h3, if_neg h3]


theorem tbAddr_in {t : Nat} (ht : t < 2110) : tbAddr t % 8 = 0 ∧ 0x10000 ≤ tbAddr t ∧ tbAddr t + 8 ≤ 0x16000 := by
  rcases tbAddr_eq t ht with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega

/-- Memory after one more of step 4's quadword stores. -/
theorem mTb_succ8 (c : Nat) (m0 : UInt64 → UInt8) {t : Nat} (ht : t < 2110) (x : UInt64) :
    mTb c m0 (t + 1) x = if (x - .ofNat (tbAddr t)).toNat < 8 then wb (tbWord c (t + 1) (tbAddr t)) (x - .ofNat (tbAddr t)).toNat
      else mTb c m0 t x := by
  obtain ⟨a8, a1, a2⟩ := tbAddr_in ht
  have hA : (UInt64.ofNat (tbAddr t)).toNat = tbAddr t := by rw [UInt64.toNat_ofNat']; omega
  by_cases h : (x - UInt64.ofNat (tbAddr t)).toNat < 8
  · rw [if_pos h]
    have h' := (sub_toNat_lt (by rw [hA]; omega)).mp h
    rw [hA] at h'
    rw [sub_toNat_eq (by rw [hA]; omega), hA]
    unfold mTb; rw [if_pos (by omega), show x.toNat / 8 * 8 = tbAddr t by omega, show x.toNat % 8 = x.toNat - tbAddr t by omega]
  · rw [if_neg h]
    have h' : ¬ (tbAddr t ≤ x.toNat ∧ x.toNat < tbAddr t + 8) := by
      rw [← hA]; exact fun g => h ((sub_toNat_lt (by rw [hA]; omega)).mpr g)
    unfold mTb
    split
    · rw [tbWord_succ c ht (by omega) (by omega)]
    · rfl

end Shim.Proof
