import Shim.Proof.Step

/-! # Bits: the control registers' arithmetic -/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

theorem hb0 : ∀ i (_ : i < 64) (b : Bool), (32 ≤ i → b = false) → ¬(b && (4294967283#64)[i] || (2#64)[i]) = b → (18446744073709551601#64)[i] = false := by decide
theorem hb4 : ∀ i (_ : i < 64), (1536#64)[i] = true → (18446744073709550079#64)[i] = false := by decide
theorem hi32 {x : UInt64} (h : x.toNat < 2 ^ 32) {i : Nat} (hi : i < 64) : 32 ≤ i → x.toBitVec[i] = false := by
  intro h2
  rw [BitVec.getElem_eq_testBit_toNat]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) h2))
theorem cr0x {x : UInt64} (h : x.toNat < 2 ^ 32) : (((x &&& 0xFFFFFFF3) ||| 2) ^^^ x) &&& ~~~0xE = 0 := by
  apply UInt64.eq_of_toBitVec_eq; ext i hi; simp
  exact hb0 i hi _ (hi32 h hi)
theorem cr4x (x : UInt64) : ((x ||| 0x600) ^^^ x) &&& ~~~0x600 = 0 := by
  apply UInt64.eq_of_toBitVec_eq; ext i hi; simp
  intro a _; exact hb4 i hi a
theorem hb0y : ∀ i (_ : i < 64) (b : Bool), (32 ≤ i → b = false) →
    (b && (4294967283#64)[i] || (2#64)[i]) = (b && (18446744073709551603#64)[i] || (2#64)[i]) := by decide
theorem cr0y {x : UInt64} (h : x.toNat < 2 ^ 32) : ((x &&& 0xFFFFFFF3) ||| 2) = (x &&& ~~~0xC) ||| 2 := by
  apply UInt64.eq_of_toBitVec_eq; ext i hi; simp
  exact hb0y i hi _ (hi32 h hi)
theorem and32 {x : UInt64} (h : x.toNat < 2 ^ 32) (c : Nat) (hc : c < 2 ^ 32) :
    UInt64.ofNat ((x.toNat % 4294967296 &&& c) % 4294967296) = x &&& .ofNat c := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show x.toNat < 4294967296 from h)]
  have := Nat.and_le_left (n := x.toNat) (m := c)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this h), Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this (by omega)), Nat.mod_eq_of_lt (by omega : c < 2^64)]

theorem or32 {a : UInt64} (h : a.toNat < 2 ^ 32) (c : Nat) (hc : c < 2 ^ 32) :
    UInt64.ofNat ((a.toNat % 4294967296 ||| c) % 4294967296) = a ||| .ofNat c := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show a.toNat < 4294967296 from h)]
  have := Nat.or_lt_two_pow h hc
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega : c < 2^64), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this (by decide))]

theorem and_lt32 {x : UInt64} (h : x.toNat < 2 ^ 32) (c : UInt64) : (x &&& c).toNat < 2 ^ 32 := by
  rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left h

theorem bl_set (x : UInt64) (v : UInt8) : ((x &&& 0xFFFFFFFFFFFFFF00) ||| v.toUInt64).toNat % 256 = v.toNat := by
  rw [UInt64.toNat_or, UInt64.toNat_and, show (256 : Nat) = 2 ^ 8 from rfl, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  have : (0xFFFFFFFFFFFFFF00 : UInt64).toNat % 2 ^ 8 = 0 := rfl
  rw [this, Nat.and_zero, Nat.zero_or, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt v.toNat_lt]

end Shim.Proof
