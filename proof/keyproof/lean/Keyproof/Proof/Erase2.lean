import Keyproof.Proof.Erase

/-! # LISP-ERASE: its records, and memory as the loop leaves it -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false
set_option maxRecDepth 100000

theorem ofNat_toNat_add (a : UInt64) (i : Nat) : UInt64.ofNat (a.toNat + i) = a + UInt64.ofNat i := by
  apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add]

theorem num_congr {m m' : UInt64 → UInt8} {b n : Nat} (h : ∀ i < n, m (.ofNat (b + i)) = m' (.ofNat (b + i))) :
    num m b n = num m' b n := by
  simp only [num]
  apply foldr_congr_mem
  intro i hi x
  rw [h i (List.mem_range.mp hi)]

theorem num_wr4 (m : UInt64 → UInt8) (a : UInt64) (v : Nat) (ha : a.toNat + 4 ≤ 2 ^ 64) : num (wr m a 4 v) a.toNat 4 = v % 2 ^ 32 := by
  have h : ∀ i : Nat, i < 4 → (a + UInt64.ofNat i - a).toNat = i := by
    intro i hi; rw [add_sub_self']; simp; omega
  simp only [num, wr, List.range, List.range.loop, List.foldr, ofNat_toNat_add]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  simp only [Nat.reduceLT, ite_true, UInt8.toNat_ofNat']
  omega

theorem num_wr_out (m : UInt64 → UInt8) (a : UInt64) (k v b n : Nat) (hb : b + n < 2 ^ 64) (ha : a.toNat + k ≤ 2 ^ 64)
    (h : b + n ≤ a.toNat ∨ a.toNat + k ≤ b) : num (wr m a k v) b n = num m b n := by
  apply num_congr
  intro i hi
  have e : (UInt64.ofNat (b + i)).toNat = b + i := by simp; omega
  exact wr_out _ _ _ _ _ ha (by rw [e]; omega)

theorem window_congr {m m' : UInt64 → UInt8} {a : Nat} (h : ∀ i < 16, m (.ofNat (a + i)) = m' (.ofNat (a + i))) :
    window m a = window m' a := by
  unfold window; exact ofBytes_congr h

theorem acc_lt (x y B : Nat) (hx : x < 256) (hy : y < B) : x + 256 * y < 256 * B := by omega

theorem bytes_zero (f : Nat → UInt8) (h : V.ofBytes f = 0) : ∀ i < 16, f i = 0 := by
  have hn := congrArg BitVec.toNat h
  unfold V.ofBytes at hn
  rw [BitVec.toNat_ofNat, show BitVec.toNat (0 : BitVec 128) = 0 from rfl] at hn
  simp only [List.range, List.range.loop, List.foldr, Nat.reducePow, Nat.mul_zero, Nat.add_zero] at hn
  have b : ∀ i, (f i).toNat < 256 := fun i => (f i).toNat_lt
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3; have b4 := b 4; have b5 := b 5; have b6 := b 6; have b7 := b 7
  have b8 := b 8; have b9 := b 9; have b10 := b 10; have b11 := b 11; have b12 := b 12; have b13 := b 13; have b14 := b 14
  have b15 := b 15
  have hlt := Nat.lt_of_lt_of_eq (acc_lt _ _ _ b0 (acc_lt _ _ _ b1 (acc_lt _ _ _ b2 (acc_lt _ _ _ b3 (acc_lt _ _ _ b4 (acc_lt _ _ _ b5 (acc_lt _ _ _ b6 (acc_lt _ _ _ b7 (acc_lt _ _ _ b8 (acc_lt _ _ _ b9 (acc_lt _ _ _ b10 (acc_lt _ _ _ b11 (acc_lt _ _ _ b12 (acc_lt _ _ _ b13 (acc_lt _ _ _ b14 (b15)))))))))))))))) (show _ = 340282366920938463463374607431768211456 from rfl)
  rw [Nat.mod_eq_of_lt hlt] at hn
  simp only [Nat.add_eq_zero_iff, Nat.mul_eq_zero, Nat.reduceEqDiff, false_or] at hn
  intro i hi
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_zero]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨
    i = 14 ∨ i = 15 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hn]

theorem window_zero {m : UInt64 → UInt8} {a : Nat} (h : window m a = 0) : ∀ i < 16, m (.ofNat (a + i)) = 0 :=
  bytes_zero (fun i => m (.ofNat (a + i))) h

theorem window_of_zero {m : UInt64 → UInt8} {a : Nat} (h : ∀ i < 16, m (.ofNat (a + i)) = 0) : window m a = 0 := by
  rw [window_congr (m' := fun _ => 0) h]
  unfold window V.ofBytes
  simp [List.range, List.range.loop]

end Keyproof.Proof
