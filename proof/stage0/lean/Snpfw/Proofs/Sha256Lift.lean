import Snpfw.Gen.Sha256
import Snpfw.Spec.Sha256

/-!
# FWL's 32-bit helpers are FIPS's functions

FWL keeps a 32-bit word in a u64 below 2^32.  Each lemma here says a helper, applied to such
words, gives the FIPS function's result.  The bit-twiddling ones are closed by `bitwise`:
to `BitVec`, then bit by bit, each of the 64 positions by `simp`.  The kernel checks it all
(these were `bv_decide`, whose certificate is checked by compiled code).
-/

namespace Snpfw.Proofs.Sha256
open Snpfw.Gen.Sha256
namespace S
export Snpfw.Spec.Sha256 (K rotr Ch Maj Sigma0 Sigma1 sigma0 sigma1 be64 pad word W Vars H0
  round rounds compress hashBlocks be32 sha256)
end S

/-- A 32-bit word as FWL holds it. -/
abbrev L (x : UInt32) : UInt64 := x.toUInt64

set_option linter.unusedSimpArgs false

theorem m32_bit (i : Nat) : (4294967295#64).getLsbD i = decide (i < 32) := by
  rw [BitVec.getLsbD_ofNat, show (4294967295 : Nat) = 2^32 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases h : i < 32 <;> simp [h] <;> omega

macro "bitwise" : tactic => `(tactic| (
  first | apply UInt64.eq_of_toBitVec_eq | apply UInt8.eq_of_toBitVec_eq
  simp only [UInt8.toBitVec_toUInt64, UInt8.toBitVec_toUInt32, UInt64.toBitVec_toUInt8,
    UInt32.toBitVec_toUInt8, UInt8.toBitVec_and, UInt8.toBitVec_ofNat, UInt32.toBitVec_or,UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_xor, UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_xor, UInt32.toBitVec_not,
    UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt32.toBitVec_shiftLeft, UInt64.toBitVec_ofNat, UInt32.toBitVec_ofNat]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_not,
    BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    m32_bit, hi, decide_true, Bool.true_and]
  all_goals iterate 64 (rcases i with _ | i; · simp [BitVec.getLsbD_of_ge]; done)
  all_goals omega))


theorem add32_L (a b : UInt32) : add32 (L a) (L b) = L (a + b) := by
  unfold add32 m32
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_add, UInt64.toNat_and]
  rw [show (4294967295 : Nat) = 2^32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := a.toNat_lt; have := b.toNat_lt
  omega

theorem ch_L (x y z : UInt32) : ch (L x) (L y) (L z) = L (S.Ch x y z) := by
  unfold ch m32 S.Ch; bitwise

theorem maj_L (x y z : UInt32) : maj (L x) (L y) (L z) = L (S.Maj x y z) := by
  unfold maj S.Maj; bitwise

theorem bsig0_L (x : UInt32) : bsig0 (L x) = L (S.Sigma0 x) := by
  unfold bsig0 rotr32 m32 S.Sigma0 S.rotr; bitwise

theorem bsig1_L (x : UInt32) : bsig1 (L x) = L (S.Sigma1 x) := by
  unfold bsig1 rotr32 m32 S.Sigma1 S.rotr; bitwise

theorem ssig0_L (x : UInt32) : ssig0 (L x) = L (S.sigma0 x) := by
  unfold ssig0 rotr32 m32 S.sigma0 S.rotr; bitwise

theorem ssig1_L (x : UInt32) : ssig1 (L x) = L (S.sigma1 x) := by
  unfold ssig1 rotr32 m32 S.sigma1 S.rotr; bitwise

/-- Four bytes, big-endian, as `padded-word` assembles them. -/
theorem word_L (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt64 <<< 24 ||| b1.toUInt64 <<< 16) ||| (b2.toUInt64 <<< 8 ||| b3.toUInt64)) =
    L (b0.toUInt32 <<< 24 ||| b1.toUInt32 <<< 16 ||| b2.toUInt32 <<< 8 ||| b3.toUInt32) := by
  bitwise

/-- The digest's bytes: byte `r` of a big-endian word, as the output loop extracts it. -/
theorem u8_and255 (y : UInt8) : y &&& 255 = y := by bitwise
theorem shr24_L (x : UInt32) : (L x >>> 24).toUInt8 = (x >>> 24).toUInt8 := by bitwise
theorem shr16_L (x : UInt32) : (L x >>> 16).toUInt8 = (x >>> 16).toUInt8 := by bitwise
theorem shr8_L (x : UInt32) : (L x >>> 8).toUInt8 = (x >>> 8).toUInt8 := by bitwise

theorem k256_L : ∀ i : Nat, i < 64 → k256.getD i 0 = L (S.K.getD i 0) := by
  decide

end Snpfw.Proofs.Sha256
