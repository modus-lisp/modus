import Mvmproof.Crypt
import Mvmproof.Proofs.VRun

/-! # The bytes of 128-bit words, and of memory written 16 or 1 at a time -/
namespace Mvmproof
variable [Gca]

theorem u8_xor_shift (a b : UInt64) (n : UInt64) : ((a ^^^ b) >>> n).toUInt8 = (a >>> n).toUInt8 ^^^ (b >>> n).toUInt8 := by
  rw [UInt64.shiftRight_xor, UInt64.toUInt8_xor]

theorem XV.b_xor (x y : XV) (i : Nat) : (x ^^^ y).b i = x.b i ^^^ y.b i := by
  unfold XV.b; rw [XV.xor_lo, XV.xor_hi]
  split <;> exact u8_xor_shift _ _ _

theorem read64_b (M : Nat → UInt8) (a : UInt64) {i : Nat} (hi : i < 8) : (read64 M a >>> UInt64.ofNat (8 * i)).toUInt8 = M (a + UInt64.ofNat i).toNat := by
  apply UInt8.toNat_inj.mp
  have b := fun i => (M (a + i).toNat).toNat_lt
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3; have b4 := b 4; have b5 := b 5; have b6 := b 6; have b7 := b 7
  have e : (UInt64.ofNat (8 * i)).toNat % 64 = 8 * i := by rw [UInt64.toNat_ofNat']; omega
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, e, Nat.shiftRight_eq_div_pow]
  unfold read64
  simp only [UInt64.toNat_ofNat']
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [Nat.reduceMul, Nat.reducePow]
    first
      | (show _ = (M (a + 0).toNat).toNat; omega) | (show _ = (M (a + 1).toNat).toNat; omega)
      | (show _ = (M (a + 2).toNat).toNat; omega) | (show _ = (M (a + 3).toNat).toNat; omega)
      | (show _ = (M (a + 4).toNat).toNat; omega) | (show _ = (M (a + 5).toNat).toNat; omega)
      | (show _ = (M (a + 6).toNat).toNat; omega) | (show _ = (M (a + 7).toNat).toNat; omega)

theorem read128_b (M : Nat → UInt8) (a : UInt64) {i : Nat} (hi : i < 16) : (read128 M a).b i = M (a + UInt64.ofNat i).toNat := by
  unfold XV.b read128
  split
  · exact read64_b M a ‹_›
  · dsimp only
    rw [read64_b M (a + 8) (by omega), UInt64.add_assoc]
    rw [show (8 : UInt64) + UInt64.ofNat (i - 8) = UInt64.ofNat i by rw [show i = 8 + (i - 8) by omega, UInt64.ofNat_add, show 8 + (i - 8) - 8 = i - 8 by omega]; rfl]

theorem read128_congr {M M' : Nat → UInt8} {a : UInt64} (h : ∀ i : Nat, i < 16 → M' (a + UInt64.ofNat i).toNat = M (a + UInt64.ofNat i).toNat) : read128 M' a = read128 M a := by
  have h1 : readZ M' a 8 = readZ M a 8 := readZ_congr fun i hi => h i (by omega)
  have h2 : readZ M' (a + 8) 8 = readZ M (a + 8) 8 := readZ_congr fun i hi => by
    have := h (8 + i) (by omega)
    rwa [UInt64.ofNat_add, ← UInt64.add_assoc] at this
  unfold read128
  rw [← readZ_8, ← readZ_8, ← readZ_8, ← readZ_8, h1, h2]

theorem ofNat_addN (a : UInt64) (i j : Nat) : a + UInt64.ofNat i + UInt64.ofNat j = a + UInt64.ofNat (i + j) := by
  rw [UInt64.ofNat_add, UInt64.add_assoc]

/-- The third word of a block, as `mov r32, [a + 12]` reads it. -/
theorem read_top (M : Nat → UInt8) (a : UInt64) : (readZ M (a + 12) 4).toUInt32 = ((read128 M a).hi >>> 32).toUInt32 := by
  have e : ∀ i : UInt64, a + 8 + (4 + i) = a + 12 + i := fun i => by
    rw [← UInt64.add_assoc, UInt64.add_assoc a 8 4]; rfl
  have b := fun i => (M (a + 8 + i).toNat).toNat_lt
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3; have b4 := b 4; have b5 := b 5; have b6 := b 6; have b7 := b 7
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
  show _ = ((read64 M (a + 8)).toNat >>> (32 % 64)) % _
  unfold read64 readZ
  simp only [List.range, List.range.loop, List.foldr, UInt64.toNat_ofNat', Nat.reducePow, Nat.reduceMod, Nat.shiftRight_eq_div_pow]
  have f0 := e (0 : Nat).toUInt64; have f1 := e (1 : Nat).toUInt64; have f2 := e (2 : Nat).toUInt64; have f3 := e (3 : Nat).toUInt64
  rw [← f0, ← f1, ← f2, ← f3]
  show ((M (a + 8 + 4).toNat).toNat + 256 * ((M (a + 8 + 5).toNat).toNat + 256 * ((M (a + 8 + 6).toNat).toNat + 256 * ((M (a + 8 + 7).toNat).toNat + 256 * 0)))) % _ % _ = _
  omega

/-! ## A stream's bytes on data's, `k` of them -/

def ctrM (M : Nat → UInt8) (op ip : UInt64) (kb : Nat → UInt8) (k : Nat) : Nat → UInt8 := fun x =>
  if (UInt64.ofNat x - op).toNat < k ∧ x < 2 ^ 64 then M (ip + (UInt64.ofNat x - op)).toNat ^^^ kb (UInt64.ofNat x - op).toNat else M x

section
variable {M : Nat → UInt8} {op ip : UInt64} {kb : Nat → UInt8} {k : Nat}

theorem ctrM_zero : ctrM M op ip kb 0 = M := by funext x; unfold ctrM; rw [ite_eq_right]; omega

theorem ctrM_step {w : Nat} {v : UInt64} (hk : op.toNat + (k + w) < 2 ^ 64)
    (hv : ∀ i : Nat, i < w → (v >>> UInt64.ofNat (8 * i)).toUInt8 = M (ip + UInt64.ofNat (k + i)).toNat ^^^ kb (k + i)) :
    writeN (ctrM M op ip kb k) (op + UInt64.ofNat k) v w = ctrM M op ip kb (k + w) := by
  funext x
  by_cases hx : x < 2 ^ 64
  · have ho := toNat_lt64 op
    have ex : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
    have e1 : (UInt64.ofNat x - op).toNat = (2 ^ 64 - op.toNat + x) % 2 ^ 64 := by rw [UInt64.toNat_sub, ex]
    have e2 : (UInt64.ofNat x - (op + UInt64.ofNat k)).toNat = (2 ^ 64 - (op.toNat + k) + x) % 2 ^ 64 := by
      rw [UInt64.toNat_sub, ex, add_nat (by omega)]
    unfold writeN ctrM
    by_cases h1 : (UInt64.ofNat x - op).toNat < k
    · rw [ite_eq_right (by omega), ite_eq_left ⟨h1, hx⟩, ite_eq_left ⟨by omega, hx⟩]
    · by_cases h2 : (UInt64.ofNat x - op).toNat < k + w
      · have h3 : (UInt64.ofNat x - (op + UInt64.ofNat k)).toNat = (UInt64.ofNat x - op).toNat - k := by omega
        rw [ite_eq_left ⟨by omega, hx⟩, ite_eq_left ⟨h2, hx⟩]
        have h4 := hv ((UInt64.ofNat x - op).toNat - k) (by omega)
        rw [show k + ((UInt64.ofNat x - op).toNat - k) = (UInt64.ofNat x - op).toNat by omega, UInt64.ofNat_toNat] at h4
        rw [← h4]; congr 2
        apply u64_eq
        rw [UInt64.toNat_mul, h3, UInt64.toNat_ofNat']; rfl
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · unfold writeN ctrM
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem ctrM_block {v : XV} (hk : op.toNat + (k + 16) < 2 ^ 64) (hv : ∀ i : Nat, i < 16 → v.b i = M (ip + UInt64.ofNat (k + i)).toNat ^^^ kb (k + i)) :
    write128 (ctrM M op ip kb k) (op + UInt64.ofNat k) v = ctrM M op ip kb (k + 16) := by
  unfold write128
  rw [write64_two, write64_two, ctrM_step (by omega) fun i hi => ?_, show op + UInt64.ofNat k + 8 = op + UInt64.ofNat (k + 8) from ofNat_addN op k 8, ctrM_step (by omega) fun i hi => ?_]
  · have := hv (8 + i) (by omega)
    unfold XV.b at this
    rw [ite_eq_right (by omega), show 8 + i - 8 = i by omega, show k + (8 + i) = k + 8 + i by omega] at this
    exact this
  · have := hv i (by omega)
    unfold XV.b at this
    rwa [ite_eq_left hi] at this

/-- Bytes the output does not reach yet. -/
theorem ctrM_off {a : UInt64} (h : k ≤ (a - op).toNat) : ctrM M op ip kb k a.toNat = M a.toNat := by
  unfold ctrM; rw [ite_eq_right]; rw [UInt64.ofNat_toNat]; omega

end

theorem aesFrom_congr {M M' : Nat → UInt8} : ∀ {n : Nat} {p : UInt64} {x : XV},
    (∀ i : Nat, i < 16 * (n + 1) → M' (p + UInt64.ofNat i).toNat = M (p + UInt64.ofNat i).toNat) → aesFrom M' p n x = aesFrom M p n x
  | 0, p, x, h => by unfold aesFrom; rw [read128_congr fun i hi => h i (by omega)]
  | n + 1, p, x, h => by
    unfold aesFrom
    rw [read128_congr fun i hi => h i (by omega)]
    refine aesFrom_congr fun i hi => ?_
    have := h (16 + i) (by omega)
    rwa [← ofNat_addN p 16 i] at this

end Mvmproof
