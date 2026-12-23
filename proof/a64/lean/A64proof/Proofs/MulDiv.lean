import A64proof.Proofs.ExtBase

/-!
# `mul div mod`, `mul-checked`, `add-imm`: the instructions and the arithmetic

`sdiv` takes the tagged words.  On two fixnum words the tag's factor of two cancels in the quotient
and stays in the remainder.  `mul-checked` compares the product's high word with the sign of its low
one: they are equal when the product fits.
-/

namespace A64proof
open Mvmproof

/-! ## Decoding -/

theorem dec_madd {d n m a : Nat} (hd : d < 32) (hn : n < 32) (hm : m < 32) (ha : a < 32) :
    decode (enc (0x9B000000 + m * 65536 + a * 1024 + n * 32 + d)).toNat = some (.madd false d n m a) := by
  dec2; simp only [fld_def, Option.some.injEq, I.madd.injEq]
  refine ⟨decide_eq_false (by omega), ?_, ?_, ?_, ?_⟩ <;> omega

theorem dec_mul {d n m : Nat} (hd : d < 32) (hn : n < 32) (hm : m < 32) : decode (eMul d n m).toNat = some (.madd false d n m 31) := by
  have h := dec_madd (a := 31) hd hn hm (by decide)
  unfold eMul
  rwa [show 0x9B000000 + m * 65536 + 31 * 1024 + n * 32 + d = 0x9B007C00 + m * 65536 + n * 32 + d by omega] at h

theorem dec_msub {d n m a : Nat} (hd : d < 32) (hn : n < 32) (hm : m < 32) (ha : a < 32) :
    decode (eMsub d n m a).toNat = some (.madd true d n m a) := by
  unfold eMsub; dec2; simp only [fld_def, Option.some.injEq, I.madd.injEq]
  refine ⟨decide_eq_true (by omega), ?_, ?_, ?_, ?_⟩ <;> omega

theorem dec_smulh {d n m : Nat} (hd : d < 32) (hn : n < 32) (hm : m < 32) : decode (eSmulh d n m).toNat = some (.smulh d n m) := by
  unfold eSmulh; dec2; simp only [fld_def, Option.some.injEq, I.smulh.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem dec_sdiv {d n m : Nat} (hd : d < 32) (hn : n < 32) (hm : m < 32) : decode (eSdiv d n m).toNat = some (.sdiv d n m) := by
  unfold eSdiv; dec2; simp only [fld_def, Option.some.injEq, I.sdiv.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem dec_subsAsr {d n m k : Nat} (hd : d < 32) (hn : n < 32) (hm : m < 32) (hk : k < 64) :
    decode (eSubsAsr d n m k).toNat = some (.subsasr d n m k) := by
  unfold eSubsAsr; dec2; simp only [fld_def, Option.some.injEq, I.subsasr.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem dec_addImm12 {d n i : Nat} (hd : d < 32) (hn : n < 32) (hi : i < 4096) :
    decode (eAddImm12 d n i).toNat = some (.addsub false false d n (.imm (UInt64.ofNat (i * 4096)))) := by
  unfold eAddImm12; dec1
  simp only [fld_def, Option.some.injEq, I.addsub.injEq, Op2.imm.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)
  · first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)
  · omega
  · omega
  · exact congrArg UInt64.ofNat (by omega)
theorem dec_subImm12 {d n i : Nat} (hd : d < 32) (hn : n < 32) (hi : i < 4096) :
    decode (eSubImm12 d n i).toNat = some (.addsub true false d n (.imm (UInt64.ofNat (i * 4096)))) := by
  unfold eSubImm12; dec1
  simp only [fld_def, Option.some.injEq, I.addsub.injEq, Op2.imm.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)
  · first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)
  · omega
  · omega
  · exact congrArg UInt64.ofNat (by omega)

/-! ## What the instructions do -/

section
variable [Loc] {m : A} {d n r a : Nat}

theorem ex_mul (hd : d < 31) (hn : n < 31) (hr : r < 31) : exec (.madd false d n r 31) m = m.put d (m.reg n * m.reg r) := by
  simp only [exec, A.wz, rz_of hn, rz_of hr]; rw [if_neg (by omega)]; simp [A.rz, A.put]
theorem ex_msub (hd : d < 31) (hn : n < 31) (hr : r < 31) (ha : a < 31) :
    exec (.madd true d n r a) m = m.put d (m.reg a - m.reg n * m.reg r) := by
  simp only [exec, A.wz, rz_of hn, rz_of hr, rz_of ha]; rw [if_neg (by omega)]; simp [A.put]
theorem ex_smulh (hd : d < 31) (hn : n < 31) (hr : r < 31) :
    exec (.smulh d n r) m = m.put d (wOfInt (ival (m.reg n) * ival (m.reg r) / 2 ^ 64)) := by
  simp only [exec, A.wz, rz_of hn, rz_of hr]; rw [if_neg (by omega)]; rfl
theorem ex_sdiv (hd : d < 31) (hn : n < 31) (hr : r < 31) :
    exec (.sdiv d n r) m = m.put d (if m.reg r = 0 then 0 else wOfInt ((ival (m.reg n)).tdiv (ival (m.reg r)))) := by
  simp only [exec, A.wz, rz_of hn, rz_of hr]; rw [if_neg (by omega)]; rfl
theorem ex_cmpAsr {k : Nat} (hn : n < 31) (hr : r < 31) :
    exec (.subsasr 31 n r k) m = m.next.setNZCV (subF (m.reg n) (sarW (m.reg r) k)) := by
  simp only [exec, A.wz, subF, A.next, rz_of hn, rz_of hr]; rfl
end

/-! ## Words and integers -/

theorem wOfInt_toNat (i : Int) : ((wOfInt i).toNat : Int) = i % 18446744073709551616 := by
  unfold wOfInt; rw [UInt64.toNat_ofNat']; omega

theorem wOfInt_of {i : Int} {w : UInt64} (h : i % 18446744073709551616 = w.toNat) : wOfInt i = w :=
  UInt64.toNat_inj.mp (by have := wOfInt_toNat i; omega)

theorem wOfInt_congr {i j : Int} (h : i % 18446744073709551616 = j % 18446744073709551616) : wOfInt i = wOfInt j :=
  wOfInt_of (h.trans (wOfInt_toNat j).symm)

theorem wOfInt_ival (w : UInt64) : wOfInt (ival w) = w := wOfInt_of (by
  rw [ival_eq]; have := w.toNat_lt; split <;> omega)

theorem ival_wOfInt {i : Int} (h : -2 ^ 63 ≤ i ∧ i < 2 ^ 63) : ival (wOfInt i) = i := by
  rw [ival_eq]; have := wOfInt_toNat i; have := (wOfInt i).toNat_lt; split <;> omega

theorem wOfInt_mul (i j : Int) : wOfInt i * wOfInt j = wOfInt (i * j) := by
  symm; apply wOfInt_of
  rw [UInt64.toNat_mul]
  have h1 := wOfInt_toNat i; have h2 := wOfInt_toNat j
  rw [Int.mul_emod, ← h1, ← h2, Int.natCast_emod, Int.natCast_mul]
  rfl

theorem wOfInt_sub (i j : Int) : wOfInt i - wOfInt j = wOfInt (i - j) := by
  symm; apply wOfInt_of
  rw [toNat_sub]
  have h1 := wOfInt_toNat i; have h2 := wOfInt_toNat j
  have := (wOfInt i).toNat_lt; have := (wOfInt j).toNat_lt
  omega

theorem mul_ival (x y : UInt64) : x * y = wOfInt (ival x * ival y) := by
  rw [← wOfInt_mul, wOfInt_ival, wOfInt_ival]

/-! An arithmetic shift is a division, rounding down. -/

theorem ival_sar1 (w : UInt64) : ival (sarW w 1) = ival w / 2 ^ 1 := by
  unfold ival sarW
  have h1 : (min 1 63 : Nat).toUInt64.toInt64 = 1 := rfl
  have h2 : ∀ y : Int64, y.toUInt64.toInt64 = y := fun y => rfl
  rw [h1, h2]
  simp only [Int64.toInt, Int64.toBitVec_shiftRight]
  have h3 : (Int64.toBitVec 1).smod 64 = 1#64 := by decide
  rw [h3, BitVec.sshiftRight', BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  rfl

theorem ival_sar63 (w : UInt64) : ival (sarW w 63) = ival w / 2 ^ 63 := by
  unfold ival sarW
  have h1 : (min 63 63 : Nat).toUInt64.toInt64 = 63 := rfl
  have h2 : ∀ y : Int64, y.toUInt64.toInt64 = y := fun y => rfl
  rw [h1, h2]
  simp only [Int64.toInt, Int64.toBitVec_shiftRight]
  have h3 : (Int64.toBitVec 63).smod 64 = 63#64 := by decide
  rw [h3, BitVec.sshiftRight', BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  rfl

theorem fix_ival {w : UInt64} (h : isFix w) : ival w = 2 * untag w := by
  unfold untag; rw [ival_sar1, ival_eq]; unfold isFix at h; split <;> omega

theorem lsl1 (q : Int) : wOfInt q <<< (1 : UInt64) = wOfInt (2 * q) := by
  symm; apply wOfInt_of
  rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
  have := wOfInt_toNat q; have := (wOfInt q).toNat_lt
  rw [show (1 : UInt64).toNat % 64 = 1 from rfl]; omega

theorem sdiv_fix {a b : UInt64} (ha : isFix a) (hb : isFix b) (h0 : untag b ≠ 0) :
    (if b = 0 then 0 else wOfInt ((ival a).tdiv (ival b))) = wOfInt ((untag a).tdiv (untag b)) := by
  rw [if_neg (by rintro rfl; exact h0 (by unfold untag; rw [ival_sar1, ival_eq]; rfl)), fix_ival ha, fix_ival hb, Int.mul_tdiv_mul_of_pos _ _ (by decide)]

theorem msub_fix {a b : UInt64} (ha : isFix a) (hb : isFix b) :
    a - wOfInt ((untag a).tdiv (untag b)) * b = modW a b := by
  conv => lhs; rw [← wOfInt_ival a, ← wOfInt_ival b]
  rw [wOfInt_mul, wOfInt_sub, wOfInt_ival, wOfInt_ival, fix_ival ha, fix_ival hb]
  unfold modW; congr 1
  rw [Int.tmod_def, Int.mul_sub, Int.mul_left_comm, Int.mul_comm (untag b)]

/-- The product fits: its high word is its low word's sign. -/
theorem mul_fits {x y : UInt64} (h : mulOv x y = false) : wOfInt (ival x * ival y / 2 ^ 64) = sarW (x * y) 63 := by
  have hp : -2 ^ 63 ≤ ival x * ival y ∧ ival x * ival y < 2 ^ 63 := by
    unfold mulOv at h
    have h : ¬ (ival x * ival y < -2 ^ 63 ∨ 2 ^ 63 ≤ ival x * ival y) := of_decide_eq_false h
    omega
  apply ival_inj
  rw [ival_sar63, mul_ival, ival_wOfInt hp]
  generalize ival x * ival y = p at hp
  rw [ival_wOfInt (by omega)]; omega

theorem ofInt_wOfInt (k : Int) : UInt64.ofInt k = wOfInt k := rfl

theorem addI_pos (x : UInt64) {k : Int} (h : 0 ≤ k) : x + UInt64.ofNat k.toNat = x + UInt64.ofInt k := by
  congr 1; rw [ofInt_wOfInt]; symm; apply wOfInt_of; rw [UInt64.toNat_ofNat']; omega

theorem addI_neg (x : UInt64) {k : Int} (h : k ≤ 0) : x - UInt64.ofNat (-k).toNat = x + UInt64.ofInt k := by
  rw [ofInt_wOfInt]; apply UInt64.toNat_inj.mp
  rw [toNat_sub, toNat_add, UInt64.toNat_ofNat']
  have := wOfInt_toNat k; have := x.toNat_lt; omega

end A64proof
