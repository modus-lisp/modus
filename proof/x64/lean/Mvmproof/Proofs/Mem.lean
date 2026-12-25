import Mvmproof.X64

/-!
# Words in memory

`read64` after `write64`: the same address gives the word written; an address whose 8 bytes
do not overlap gives what was there.  `Dj a b`: the words at `a` and `b` do not overlap
(addresses mod 2^64).
-/

namespace Mvmproof
variable [Gca]

theorem add_sub_left' (a i : UInt64) : a + i - a = i := by rw [UInt64.add_comm, UInt64.add_sub_cancel]

theorem toNat_lt64 (x : UInt64) : x.toNat < 18446744073709551616 := x.toNat_lt

theorem read64_write64 (m : Nat → UInt8) (a v : UInt64) : read64 (write64 m a v) a = v := by
  have hl := v.toNat_lt
  apply UInt64.toNat_inj.mp
  simp only [read64, write64, UInt64.ofNat_toNat, add_sub_left', and_true, toNat_lt64,
    UInt64.reduceToNat, Nat.reduceLT, ↓reduceIte, UInt64.reduceMul, UInt64.toNat_toUInt8,
    UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow,
    Nat.reducePow, Nat.reduceMod, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat']
  omega

/-- The words at `a` and `b` do not overlap. -/
def Dj (a b : UInt64) : Prop := 8 ≤ (b - a).toNat ∧ 8 ≤ (a - b).toNat

theorem Dj.symm {a b : UInt64} (h : Dj a b) : Dj b a := ⟨h.2, h.1⟩

/-- A byte outside the word written is unchanged. -/
theorem write64_other (m : Nat → UInt8) (a v : UInt64) (x : UInt64) (h : 8 ≤ (x - a).toNat) :
    write64 m a v x.toNat = m x.toNat := by
  simp only [write64, UInt64.ofNat_toNat]
  rw [if_neg (by omega)]

theorem read64_write64_dj (m : Nat → UInt8) {a b : UInt64} (v : UInt64) (h : Dj a b) :
    read64 (write64 m a v) b = read64 m b := by
  have h1 := h.1; have h2 := h.2
  have key : ∀ i : UInt64, i.toNat < 8 → 8 ≤ (b + i - a).toNat := by
    intro i hi
    have := toNat_lt64 a; have := toNat_lt64 b
    simp only [UInt64.toNat_sub, UInt64.toNat_add] at *
    omega
  simp only [read64]
  rw [write64_other _ _ _ _ (key 0 (by decide)), write64_other _ _ _ _ (key 1 (by decide)),
    write64_other _ _ _ _ (key 2 (by decide)), write64_other _ _ _ _ (key 3 (by decide)),
    write64_other _ _ _ _ (key 4 (by decide)), write64_other _ _ _ _ (key 5 (by decide)),
    write64_other _ _ _ _ (key 6 (by decide)), write64_other _ _ _ _ (key 7 (by decide))]

end Mvmproof
