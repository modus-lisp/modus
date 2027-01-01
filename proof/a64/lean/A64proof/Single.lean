import Mvmproof.Ieee

/-!
# Single precision, and the square root

What mvmproof's `Ieee` does not have, in its terms, as ARM does it (DDI 0487: `FPConvert`, `FPSqrt`; round to nearest, no
flush to zero, NaNs propagated).  A single is the low 32 bits of a word.
-/

namespace A64proof
open Mvmproof

/-- FCVT Sd, Dn.  A NaN keeps its sign and the top of its fraction, and comes out quiet. -/
def dToS (w : UInt64) : UInt64 :=
  let s := if Ieee.isNeg w then 2 ^ 31 else 0
  if Ieee.isNaN w then UInt64.ofNat (s + 0x7FC00000 + Ieee.mag w / 2 ^ 29 % 2 ^ 22)
  else if Ieee.isInf w then UInt64.ofNat (s + 0x7F800000)
  else
    let (q, t) := Ieee.roundTo 24 (-149) (Ieee.mant w) (Ieee.expo w)
    let b := if q < 2 ^ 23 then q else (t + 149).toNat * 2 ^ 23 + q
    UInt64.ofNat (s + min b 0x7F800000)

/-- It is a single: 32 bits. -/
theorem dToS_lt (w : UInt64) : (dToS w).toNat < 2 ^ 32 := by
  have h : ∀ (b : Bool) (n : Nat), n < 2 ^ 31 → (UInt64.ofNat ((if b then 2 ^ 31 else 0) + n)).toNat < 2 ^ 32 := fun b n hn => by
    rw [UInt64.toNat_ofNat']; cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
  unfold dToS
  simp only
  split
  · rw [Nat.add_assoc]; exact h _ _ (by omega)
  · split
    · exact h _ _ (by decide)
    · exact h _ _ (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide))
theorem dToS_low (w : UInt64) : dToS w &&& 0xFFFFFFFF = dToS w := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 32).trans (Nat.mod_eq_of_lt (dToS_lt w))

/-- FCVT Dd, Sn: exact, but for a signalling NaN. -/
def sToD (w : UInt64) : UInt64 :=
  let x := w.toNat % 2 ^ 32
  let s := decide (2 ^ 31 ≤ x)
  let g := x % 2 ^ 31
  if 0x7F800000 < g then Ieee.ofMag s (0x7FF8000000000000 + g % 2 ^ 22 * 2 ^ 29)
  else if g = 0x7F800000 then Ieee.inf s
  else if g / 2 ^ 23 = 0 then Ieee.pack s (g % 2 ^ 23) (-149)
  else Ieee.pack s (g % 2 ^ 23 + 2 ^ 23) ((g / 2 ^ 23 : Nat) - 150)

/-! ## The root -/

/-- The largest number whose square is not over `n`, a bit at a time from bit `k - 1`. -/
def isq (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | k + 1, r => isq n k (if (r + 2 ^ k) * (r + 2 ^ k) ≤ n then r + 2 ^ k else r)
def isqrt (n : Nat) : Nat := isq n (n.log2 / 2 + 1) 0

theorem isq_spec (n : Nat) : ∀ k r, r * r ≤ n → n < (r + 2 ^ k) * (r + 2 ^ k) → isq n k r * isq n k r ≤ n ∧ n < (isq n k r + 1) * (isq n k r + 1)
  | 0, _, h1, h2 => ⟨h1, h2⟩
  | k + 1, r, h1, h2 => by
    unfold isq
    split
    · rename_i h; refine isq_spec n k _ h ?_
      rwa [Nat.add_assoc, ← Nat.two_mul, ← Nat.pow_succ']
    · rename_i h; exact isq_spec n k r h1 (Nat.not_le.mp h)

theorem isqrt_spec (n : Nat) : isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  refine isq_spec n _ 0 (Nat.zero_le _) ?_
  rw [Nat.zero_add, ← Nat.pow_add]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))

/-- FSQRT.  The root of a finite one to at least 55 bits, one more below them set when it is not exact, then rounded once. -/
def sqrtA (w : UInt64) : UInt64 :=
  if Ieee.isNaN w then Ieee.quiet w
  else if Ieee.isZero w then w
  else if Ieee.isNeg w then 0x7FF8000000000000
  else if Ieee.isInf w then w
  else
    let odd := Ieee.expo w % 2 = 1
    let m := if odd then 2 * Ieee.mant w else Ieee.mant w
    let e := if odd then Ieee.expo w - 1 else Ieee.expo w
    let n := m * 2 ^ 110
    Ieee.pack false (2 * isqrt n + if isqrt n * isqrt n = n then 0 else 1) (e / 2 - 56)

end A64proof
