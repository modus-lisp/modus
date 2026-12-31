import Mvmproof.Proofs.CxRun
import Mvmproof.Proofs.Bitmap
import Mvmproof.Proofs.XvBytes
import Mvmproof.CollBody

/-!
# The collector's marks

Each 16 bytes of the heap from the page base up have a bit in each of two bitmaps: an object starts here; and it is a cons.  Here a mark is a bit of a byte, and
reading and setting it as the collector does is that.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca]

/-- The number of the 16 bytes at `y`, from the page base `pb` up. -/
def gr (pb y : Nat) : Nat := (y - pb) / 16
/-- The bit of the bitmap at `b`. -/
def bitAt (M : Nat → UInt8) (b pb y : Nat) : Bool := (M (b + gr pb y / 8)).toNat.testBit (gr pb y % 8)

/-- Where the marks are.  `pb` to `pe` is what they cover, `b` the starts, `c` the conses. -/
structure Bm where
  (pb pe b c : Nat)
  /-- addresses in other threads' regions: of the marks there nothing is said (`Obs`) -/
  rg : Nat → Prop := fun _ => False

/-- The bitmap's bytes. -/
def Bm.len (B : Bm) : Nat := (B.pe - B.pb) / 128 + 8
def Bm.base (B : Bm) (k : Bool) : Nat := if k then B.c else B.b

/-- The words in low memory say so. -/
structure Bm.At (B : Bm) (M : Nat → UInt8) : Prop where
  pb : read64 M pageBaseA = UInt64.ofNat B.pb
  b : read64 M bitmapA = UInt64.ofNat B.b
  c : read64 M bitmapA + read64 M kindDeltaA = UInt64.ofNat B.c

structure Bm.Ok (B : Bm) : Prop where
  pe : B.pe < 2 ^ 64
  b : B.b + B.len < 2 ^ 64
  c : B.c + B.len < 2 ^ 64
  dj : B.b + B.len ≤ B.c ∨ B.c + B.len ≤ B.b

section
variable {B : Bm} {M : Nat → UInt8}

theorem Bm.Ok.bk (h : B.Ok) (k : Bool) : B.base k + B.len < 2 ^ 64 := by cases k; exact h.b; exact h.c

omit [Gca] in
theorem gr_lt (h1 : B.pb ≤ y) (h2 : y < B.pe) : gr B.pb y / 8 < B.len ∧ gr B.pb y / 64 * 8 + 8 ≤ B.len := by
  unfold gr Bm.len; omega

theorem granule_eq (hA : B.At M) (ho : B.Ok) {y : Nat} (h1 : B.pb ≤ y) (h2 : y < B.pe) : (granule M (UInt64.ofNat y)).toNat = gr B.pb y := by
  have hp := ho.pe
  unfold granule gr
  rw [hA.pb, UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftRight_eq_div_pow]

theorem bitWord_eq (hA : B.At M) (ho : B.Ok) (k : Bool) {y : Nat} (h1 : B.pb ≤ y) (h2 : y < B.pe) :
    bitWord k M (UInt64.ofNat y) = UInt64.ofNat (B.base k + gr B.pb y / 64 * 8) := by
  have hg := granule_eq hA ho h1 h2
  have hl := (gr_lt (B := B) h1 h2).2
  have hk := ho.bk k
  have e : read64 M bitmapA + (if k then read64 M kindDeltaA else 0) = UInt64.ofNat (B.base k) := by
    cases k
    · show _ + 0 = _; rw [UInt64.add_zero]; exact hA.b
    · exact hA.c
  unfold bitWord
  rw [e, UInt64.ofNat_add]; congr 1
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, hg, UInt64.toNat_ofNat', show (3 : UInt64).toNat % 64 = 3 from rfl, show (6 : UInt64).toNat % 64 = 6 from rfl,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]

theorem and63 (g : UInt64) : (g &&& 63).toNat = g.toNat % 64 := by
  rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- Bit `j` of a word, two ways. -/
theorem bit_nat (R g : UInt64) : ((R >>> (g &&& 63)) &&& 1 == 1) = R.toNat.testBit (g.toNat % 64) := by
  have h : ((R >>> (g &&& 63)) &&& 1).toNat = R.toNat / 2 ^ (g.toNat % 64) % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, and63, Nat.mod_mod, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq, ← h]
  by_cases e : (R >>> (g &&& 63)) &&& 1 = 1
  · rw [e]; rfl
  · rw [beq_eq_false_iff_ne.mpr e]; symm; exact decide_eq_false fun q => e (UInt64.toNat_inj.mp q)

/-- A bit of a byte of a word. -/
theorem byte_bit (R : UInt64) {i j : Nat} (hi : i < 8) (hj : j < 8) : (R >>> UInt64.ofNat (8 * i)).toUInt8.toNat.testBit j = R.toNat.testBit (8 * i + j) := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := 8 * i) (by omega), Nat.mod_eq_of_lt (a := 8 * i) (by omega)]
  rw [show (2 : Nat) ^ 8 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hj]

/-- **The collector's way to read a mark.** -/
theorem bit_read (hA : B.At M) (ho : B.Ok) (k : Bool) {y : Nat} (h1 : B.pb ≤ y) (h2 : y < B.pe) :
    ((read64 M (bitWord k M (UInt64.ofNat y)) >>> (granule M (UInt64.ofNat y) &&& 63)) &&& 1 == 1) = bitAt M (B.base k) B.pb y := by
  have hl := (gr_lt (B := B) h1 h2).2
  have hk := ho.bk k
  rw [bit_nat, granule_eq hA ho h1 h2, bitWord_eq hA ho k h1 h2]
  unfold bitAt
  have hb := read64_b M (UInt64.ofNat (B.base k + gr B.pb y / 64 * 8)) (i := gr B.pb y % 64 / 8) (by omega)
  rw [← UInt64.ofNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := B.base k + gr B.pb y / 64 * 8 + gr B.pb y % 64 / 8) (by omega), show B.base k + gr B.pb y / 64 * 8 + gr B.pb y % 64 / 8 = B.base k + gr B.pb y / 8 by omega] at hb
  rw [← hb, byte_bit _ (by omega) (by omega)]
  congr 1; omega

/-- What setting a mark does to a byte. -/
theorem setBit_byte (hA : B.At M) (ho : B.Ok) (k : Bool) {y : Nat} (h1 : B.pb ≤ y) (h2 : y < B.pe) {a : Nat} (ha : a < 2 ^ 64) :
    setBit k M (UInt64.ofNat y) a = if a = B.base k + gr B.pb y / 8 then M a ||| 1 <<< UInt8.ofNat (gr B.pb y % 8) else M a := by
  have hl := (gr_lt (B := B) h1 h2).2
  have hk := ho.bk k
  unfold setBit
  rw [bitWord_eq hA ho k h1 h2, write64_eq_writeN]
  generalize hw : B.base k + gr B.pb y / 64 * 8 = w
  by_cases hin : w ≤ a ∧ a < w + 8
  · have ea : a = (UInt64.ofNat w + UInt64.ofNat (a - w)).toNat := by rw [← UInt64.ofNat_add, UInt64.toNat_ofNat']; omega
    have hb := read64_b M (UInt64.ofNat w) (i := a - w) (by omega)
    have hbb := read64_b (writeN M (UInt64.ofNat w) (read64 M (UInt64.ofNat w) ||| 1 <<< (granule M (UInt64.ofNat y) &&& 63)) 8) (UInt64.ofNat w) (i := a - w) (by omega)
    rw [← ea] at hb hbb
    rw [← hbb, ← hb, ← write64_eq_writeN, read64_write64]
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < 8
    · rw [byte_bit _ (by omega) hj, UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft, and63, granule_eq hA ho h1 h2, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_mod,
        Nat.testBit_mod_two_pow, Nat.one_shiftLeft, Nat.testBit_two_pow]
      split
      · rename_i e
        rw [UInt8.toNat_or, Nat.testBit_or, byte_bit _ (by omega) hj, UInt8.toNat_shiftLeft, UInt8.toNat_ofNat', show (1 : UInt8).toNat = 1 from rfl, Nat.testBit_mod_two_pow, Nat.one_shiftLeft, Nat.testBit_two_pow]
        congr 1
        rw [show decide (8 * (a - w) + j < 64) = true from decide_eq_true (by omega), show decide (j < 8) = true from decide_eq_true hj]
        congr 1
        exact decide_eq_decide.mpr (by omega)
      · rename_i e
        rw [byte_bit _ (by omega) hj, show decide (gr B.pb y % 64 = 8 * (a - w) + j) = false from decide_eq_false (by omega)]; simp
    · have b8 : ∀ x : UInt8, x.toNat.testBit j = false := fun x => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [b8, b8]
  · rw [ite_eq_right (by omega)]
    have := writeN_other M (UInt64.ofNat w) (read64 M (UInt64.ofNat w) ||| 1 <<< (granule M (UInt64.ofNat y) &&& 63)) 8 (UInt64.ofNat a) (by
      rw [UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha] at this

/-- **Setting a mark sets that one.** -/
theorem setBit_bit (hA : B.At M) (ho : B.Ok) (k k' : Bool) {y z : Nat} (h1 : B.pb ≤ y) (h2 : y < B.pe) (h3 : B.pb ≤ z) (h4 : z < B.pe) :
    bitAt (setBit k M (UInt64.ofNat y)) (B.base k') B.pb z = (bitAt M (B.base k') B.pb z || (decide (k = k') && decide (gr B.pb y = gr B.pb z))) := by
  have hy := (gr_lt (B := B) h1 h2).1
  have hz := (gr_lt (B := B) h3 h4).1
  have hk := ho.bk k
  have hk' := ho.bk k'
  have hd := ho.dj
  unfold bitAt
  rw [setBit_byte hA ho k h1 h2 (by omega)]
  split
  · rename_i e
    have ek : k = k' := by
      cases k <;> cases k' <;> first | rfl | (exfalso; simp only [Bm.base] at e; revert e; simp; omega)
    subst ek
    rw [UInt8.toNat_or, Nat.testBit_or, UInt8.toNat_shiftLeft, UInt8.toNat_ofNat', show (1 : UInt8).toNat = 1 from rfl, Nat.testBit_mod_two_pow, Nat.one_shiftLeft, Nat.testBit_two_pow]
    congr 1
    simp only [decide_true, Bool.true_and]
    rw [show decide (gr B.pb z % 8 < 8) = true from decide_eq_true (by omega), Bool.true_and]
    exact decide_eq_decide.mpr (by omega)
  · rename_i e
    have : (decide (k = k') && decide (gr B.pb y = gr B.pb z)) = false := by
      by_cases ek : k = k'
      · subst ek; simp; intro q; rw [q] at e; exact e rfl
      · simp [ek]
    rw [this, Bool.or_false]
end
end Mvmproof.Gcp
