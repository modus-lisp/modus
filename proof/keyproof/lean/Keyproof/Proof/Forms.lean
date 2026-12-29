import Keyproof.Proof.Key3

/-! # The block's forms of a key are the statement's: AES by its rounds, H reversed, H times x -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false

theorem dword_bit (v : V) (i k : Nat) : (v.dword i).toNat.testBit k = (decide (k < 32) && v.getLsbD (32 * i + k)) := by
  unfold V.dword
  rw [UInt32.toNat_ofNat', BitVec.extractLsb'_toNat, Nat.mod_mod_of_dvd _ (by decide), Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  rfl

theorem ofDwords_bit (f : Nat → UInt32) (j : Nat) :
    (V.ofDwords f).getLsbD j = (decide (j < 128) && (f (j / 32)).toNat.testBit (j % 32)) := by
  unfold V.ofDwords
  rw [BitVec.getLsbD_ofNat]
  simp only [List.range, List.range.loop, List.foldr, Nat.mul_zero, Nat.add_zero]
  have h0 := (f 0).toNat_lt
  have h1 := (f 1).toNat_lt
  have h2 := (f 2).toNat_lt
  have h3 := (f 3).toNat_lt
  rw [Nat.add_comm (f 0).toNat, Nat.testBit_two_pow_mul_add _ h0, Nat.add_comm (f 1).toNat, Nat.testBit_two_pow_mul_add _ h1,
    Nat.add_comm (f 2).toNat, Nat.testBit_two_pow_mul_add _ h2]
  by_cases hj : j < 128
  · simp only [hj, decide_true, Bool.true_and]
    by_cases a : j < 32
    · simp [a, Nat.div_eq_of_lt a, Nat.mod_eq_of_lt a]
    by_cases b : j - 32 < 32
    · have e1 : j / 32 = 1 := by omega
      have e2 : j % 32 = j - 32 := by omega
      simp [a, b, e1, e2]
    by_cases d : j - 32 - 32 < 32
    · have e1 : j / 32 = 2 := by omega
      have e2 : j % 32 = j - 32 - 32 := by omega
      simp [a, b, d, e1, e2]
    · have e1 : j / 32 = 3 := by omega
      have e2 : j % 32 = j - 32 - 32 - 32 := by omega
      simp [a, b, d, e1, e2]
  · simp only [hj, decide_false, Bool.false_and]

theorem u32_xor_bit (a b : UInt32) (k : Nat) : (a ^^^ b).toNat.testBit k = (a.toNat.testBit k ^^ b.toNat.testBit k) := by
  rw [UInt32.toNat_xor, Nat.testBit_xor]

/-- Bit `32q + r` of a value. -/
theorem split_bit (j : Nat) (hj : j < 128) : ∃ q r, r < 32 ∧ q < 4 ∧ j = 32 * q + r := ⟨j / 32, j % 32, by omega, by omega, by omega⟩

set_option maxHeartbeats 0 in
theorem even1_eq (x t : V) : even1 x t = Spec.mix x (t.dword 3) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold even1 evenB evenA pslldq Spec.mix pshufd
  simp only [show ¬ (4 > 15) from by decide, show ¬ (8 > 15) from by decide, if_false, BitVec.getLsbD_xor,
    BitVec.getLsbD_shiftLeft, ofDwords_bit, dword_bit, u32_xor_bit]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨ j = 48 ∨ j = 49 ∨ j = 50 ∨ j = 51 ∨ j = 52 ∨ j = 53 ∨ j = 54 ∨ j = 55 ∨ j = 56 ∨ j = 57 ∨ j = 58 ∨ j = 59 ∨ j = 60 ∨ j = 61 ∨ j = 62 ∨ j = 63 ∨ j = 64 ∨ j = 65 ∨ j = 66 ∨ j = 67 ∨ j = 68 ∨ j = 69 ∨ j = 70 ∨ j = 71 ∨ j = 72 ∨ j = 73 ∨ j = 74 ∨ j = 75 ∨ j = 76 ∨ j = 77 ∨ j = 78 ∨ j = 79 ∨ j = 80 ∨ j = 81 ∨ j = 82 ∨ j = 83 ∨ j = 84 ∨ j = 85 ∨ j = 86 ∨ j = 87 ∨ j = 88 ∨ j = 89 ∨ j = 90 ∨ j = 91 ∨ j = 92 ∨ j = 93 ∨ j = 94 ∨ j = 95 ∨ j = 96 ∨ j = 97 ∨ j = 98 ∨ j = 99 ∨ j = 100 ∨ j = 101 ∨ j = 102 ∨ j = 103 ∨ j = 104 ∨ j = 105 ∨ j = 106 ∨ j = 107 ∨ j = 108 ∨ j = 109 ∨ j = 110 ∨ j = 111 ∨ j = 112 ∨ j = 113 ∨ j = 114 ∨ j = 115 ∨ j = 116 ∨ j = 117 ∨ j = 118 ∨ j = 119 ∨ j = 120 ∨ j = 121 ∨ j = 122 ∨ j = 123 ∨ j = 124 ∨ j = 125 ∨ j = 126 ∨ j = 127 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, u32_xor_bit, dword_bit, -Nat.testBit_zero]

theorem dword_ofDwords (f : Nat → UInt32) (i : Nat) (hi : i < 4) : (V.ofDwords f).dword i = f i := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  rw [dword_bit, ofDwords_bit]
  by_cases hk : k < 32
  · have e1 : (32 * i + k) / 32 = i := by omega
    have e2 : (32 * i + k) % 32 = k := by omega
    simp [hk, e1, e2, show 32 * i + k < 128 by omega]
  · simp only [hk, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (f i).toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem pshufd_B4 (t : V) : (pshufd t 0xB4).dword 3 = t.dword 2 := by
  unfold pshufd; rw [dword_ofDwords _ 3 (by decide)]

theorem aesF_eq (o : Ops) (lo hi : V) : aesF o 0 lo hi = Spec.aes o lo hi 0 := by
  simp only [aesF, aesR, Spec.aes, Spec.roundKeys, List.foldl, even1_eq, pshufd_B4, List.cons_append, List.nil_append,
    List.take, List.drop, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem ofBytes_congr {f g : Nat → UInt8} (h : ∀ i < 16, f i = g i) : V.ofBytes f = V.ofBytes g := by
  unfold V.ofBytes
  rw [foldr_congr_mem (List.range 16) (fun i acc => (f i).toNat + 256 * acc) (fun i acc => (g i).toNat + 256 * acc) 0
    (fun i hi b => by rw [h i (List.mem_range.mp hi)])]

theorem revMask_byte (i : Nat) (hi : i < 16) : (revMask.byte i).toNat = 15 - i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨
    i = 14 ∨ i = 15 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pshufb_rev (x : V) : pshufb x revMask = Spec.rev x := by
  unfold pshufb Spec.rev
  apply ofBytes_congr
  intro i hi
  simp only [revMask_byte i hi, show ¬ (15 - i ≥ 128) by omega, if_false, Nat.mod_eq_of_lt (show 15 - i < 16 by omega)]

theorem dotR_eq (o : Ops) (a b : V) : dotR o a b Spec.poly = Spec.dot o a b := rfl

end Keyproof.Proof
