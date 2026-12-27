import Snpfw.Lib
import Snpfw.Proofs.Sha256Lift

/-!
# `sha256.fw` computes FIPS 180-4's SHA-256

The statement to review is `sha256_correct` at the bottom.
-/

set_option maxRecDepth 100000

namespace Snpfw.Proofs.Sha256
open Snpfw Snpfw.Gen.Sha256

/-- The message: `len` bytes of memory from `src`. -/
def msg (R : Frame) (src len : UInt64) : List UInt8 :=
  (List.range len.toNat).map fun j => R.mem (src + UInt64.ofNat j)

theorem msg_length (R : Frame) (src len : UInt64) : (msg R src len).length = len.toNat := by
  simp [msg]

/-! ## Padding -/

def zeros (n : Nat) : Nat := (119 - n % 64) % 64

theorem pad_length (m : List UInt8) : (S.pad m).length = 64 * ((m.length + 8) / 64 + 1) := by
  simp [S.pad, S.be64]; omega

theorem pad_getElem? (m : List UInt8) (k : Nat) :
    (S.pad m)[k]? =
      if k < m.length then m[k]?
      else if k = m.length then some 0x80
      else if k < m.length + 1 + zeros m.length then some 0
      else (S.be64 (8 * m.length))[k - (m.length + 1 + zeros m.length)]? := by
  simp only [S.pad, zeros, List.append_assoc]
  by_cases h1 : k < m.length
  · rw [List.getElem?_append_left h1]; simp [h1]
  · rw [List.getElem?_append_right (by omega)]
    simp only [h1, ↓reduceIte]
    by_cases h2 : k = m.length
    · subst h2; simp
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [h2, ↓reduceIte, List.length_singleton]
      by_cases h3 : k < m.length + 1 + (119 - m.length % 64) % 64
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
        simp only [h3, ↓reduceIte]
        rw [if_pos (by omega)]
      · rw [List.getElem?_append_right (by simp; omega)]
        simp only [h3, ↓reduceIte, List.length_replicate]
        congr 1; omega

/-- What `padded-byte` must answer for byte `k` of the padded message. -/
def padByte (R : Frame) (src len : UInt64) (k : Nat) : UInt64 :=
  ((S.pad (msg R src len)).getD k 0).toUInt64

/-- The code's `plen`: the padded length. -/
def plenOf (len : UInt64) : UInt64 := (((len + 8) >>> 6) + 1) <<< 6

theorem plenOf_toNat (len : UInt64) (h : len.toNat < 2^60) :
    (plenOf len).toNat = 64 * ((len.toNat + 8) / 64 + 1) := by
  simp only [plenOf, UInt64.toNat_shiftLeft, UInt64.toNat_add, UInt64.toNat_shiftRight,
    UInt64.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]
  omega

/-- The private bytes the code reads. -/
def MsgPrivate (R : Frame) (src len : UInt64) : Prop :=
  ∀ j, j < len.toNat → R.shared (src + UInt64.ofNat j) = false

theorem padded_byte_ret (R : Frame) (src len k : UInt64) (hlen : len.toNat < 2^60)
    (hk : k.toNat < (plenOf len).toNat) (hpriv : MsgPrivate R src len) :
    Ret R (padded_byte src len (plenOf len) k) (padByte R src len k.toNat) := by
  have hpl := plenOf_toNat len hlen
  have hml := msg_length R src len
  unfold padded_byte padByte
  simp only [List.getD_eq_getElem?_getD, pad_getElem?, hml]
  by_cases h1 : k < len
  · have h1' : k.toNat < len.toNat := UInt64.lt_iff_toNat_lt.mp h1
    simp only [h1, decide_true, ↓reduceIte, h1']
    have hs := hpriv k.toNat h1'
    rw [UInt64.ofNat_toNat] at hs
    refine Ret.bind (Ret.load8 R _ hs) (Ret.pure R _) |>.of_eq ?_
    simp [msg, h1']
  · have h1' : ¬ k.toNat < len.toNat := fun h => h1 (UInt64.lt_iff_toNat_lt.mpr h)
    simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, h1']
    by_cases h2 : k = len
    · subst h2; simp [Ret.pure]
    · have h2' : ¬ k.toNat = len.toNat := fun h => h2 (UInt64.toNat_inj.mp h)
      simp only [h2, beq_iff_eq, ↓reduceIte, h2']
      have hz : len.toNat + 1 + zeros len.toNat + 8 = (plenOf len).toNat := by
        rw [hpl]; unfold zeros; omega
      have hsub : (plenOf len - 8).toNat = (plenOf len).toNat - 8 :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
      by_cases h3 : k ≥ plenOf len - 8
      · have h3' : (plenOf len).toNat - 8 ≤ k.toNat := hsub ▸ UInt64.le_iff_toNat_le.mp h3
        simp only [h3, decide_true, ↓reduceIte]
        rw [if_neg (by omega)]
        have hi : k.toNat - (len.toNat + 1 + zeros len.toNat) < 8 := by omega
        simp only [S.be64, List.getElem?_map, List.getElem?_range hi, Option.map_some,
          Option.getD_some]
        refine (Ret.pure R _).of_eq ?_
        have h1sub : (plenOf len - 1).toNat = (plenOf len).toNat - 1 :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
        have hd : (plenOf len - 1 - k).toNat = (plenOf len).toNat - 1 - k.toNat := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1sub]; omega)),
            h1sub]
        apply UInt64.toNat_inj.mp
        simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, hd,
          UInt64.reduceToNat, UInt8.toNat_toUInt64, UInt8.toNat_ofNat, Nat.shiftLeft_eq,
          Nat.shiftRight_eq_div_pow]
        rw [show (255 : Nat) = 2^8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        have e1 : len.toNat * 2^3 % 2^64 = 8 * len.toNat := by omega
        have e2 : ((plenOf len).toNat - 1 - k.toNat) * 2^3 % 2^64 % 64 =
            8 * (7 - (k.toNat - (len.toNat + 1 + zeros len.toNat))) := by omega
        rw [e1, e2, UInt8.toNat_ofNat']
      · have h3' : ¬ (plenOf len).toNat - 8 ≤ k.toNat :=
          fun h => h3 (UInt64.le_iff_toNat_le.mpr (hsub ▸ h))
        simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [ite_cond_eq_true _ _ (eq_true (by omega))]
        exact Ret.pure R _

theorem toNat_add_small (k : UInt64) (n : Nat) (h : k.toNat + n < 2^64) :
    (k + UInt64.ofNat n).toNat = k.toNat + n := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  exact Nat.mod_eq_of_lt h

/-- What `padded-word` must answer: FIPS's big-endian word at byte `k` of the padded message. -/
theorem padded_word_ret (R : Frame) (src len k : UInt64) (hlen : len.toNat < 2^60)
    (hk : k.toNat + 3 < (plenOf len).toNat) (hpriv : MsgPrivate R src len) :
    Ret R (padded_word src len (plenOf len) k) (L (S.word (S.pad (msg R src len)) k.toNat)) := by
  have hp := plenOf_toNat len hlen
  have e1 := toNat_add_small k 1 (by omega)
  have e2 := toNat_add_small k 2 (by omega)
  have e3 := toNat_add_small k 3 (by omega)
  unfold padded_word
  refine Ret.bind (padded_byte_ret R src len k hlen (by omega) hpriv) ?_
  refine Ret.bind (padded_byte_ret R src len (k + 1) hlen (by simpa using (by omega : _)) hpriv) ?_
  refine Ret.bind (padded_byte_ret R src len (k + 2) hlen (by simpa using (by omega : _)) hpriv) ?_
  refine Ret.bind (padded_byte_ret R src len (k + 3) hlen (by simpa using (by omega : _)) hpriv) ?_
  refine (Ret.pure R _).of_eq ?_
  simp only [padByte]
  rw [word_L]
  simp only [S.word]
  rw [show (k + 1).toNat = k.toNat + 1 by simpa using e1, show (k + 2).toNat = k.toNat + 2 by simpa using e2,
    show (k + 3).toNat = k.toNat + 3 by simpa using e3]

/-! ## One round -/

/-- Window entry `m` before round `j`: the schedule word `W (j + m - 16)`, or 0 before it exists. -/
def win (Mf : Nat → UInt32) (j m : Nat) : UInt64 :=
  if 16 ≤ j + m then L (S.W Mf (j + m - 16)) else 0

theorem win_succ (Mf : Nat → UInt32) (j m : Nat) (_ : m < 15) :
    win Mf (j + 1) m = win Mf j (m + 1) := by
  unfold win
  rw [show j + 1 + m = j + (m + 1) by omega]

theorem win_eq (Mf : Nat → UInt32) (j m : Nat) (h : 16 ≤ j + m) :
    win Mf j m = L (S.W Mf (j + m - 16)) := by
  unfold win; simp [h]

theorem win_new (Mf : Nat → UInt32) (j : Nat) : win Mf (j + 1) 15 = L (S.W Mf j) := by
  unfold win; simp

abbrev T24 := UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
  UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
  UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64

/-- The round loop's carried values before round `j`: the working variables after `j` FIPS
rounds, then the schedule window. -/
def expect (H : S.Vars) (Mf : Nat → UInt32) (j : Nat) : T24 :=
  let v := S.rounds H Mf j
  (L v.a, L v.b, L v.c, L v.d, L v.e, L v.f, L v.g, L v.h, win Mf j 0, win Mf j 1, win Mf j 2, win Mf j 3, win Mf j 4, win Mf j 5, win Mf j 6, win Mf j 7, win Mf j 8, win Mf j 9, win Mf j 10, win Mf j 11, win Mf j 12, win Mf j 13, win Mf j 14, win Mf j 15)

/-- The words of block `b` of the padded message. -/
def Mw (R : Frame) (src len : UInt64) (b : Nat) (t : Nat) : UInt32 :=
  S.word (S.pad (msg R src len)) (64 * b + 4 * t)

theorem W_lt16 (Mf : Nat → UInt32) (t : Nat) (h : t < 16) : S.W Mf t = Mf t := by
  rw [S.W]; simp [h]

theorem W_ge16 (Mf : Nat → UInt32) (t : Nat) (h : 16 ≤ t) :
    S.W Mf t = S.sigma1 (S.W Mf (t - 2)) + S.W Mf (t - 7) + S.sigma0 (S.W Mf (t - 15)) +
      S.W Mf (t - 16) := by
  rw [S.W]; simp [show ¬ t < 16 by omega]

theorem round_ret (R : Frame) (src len dst nblocks blk h0 h1 h2 h3 h4 h5 h6 h7 : UInt64)
    (H : S.Vars) (j : Nat) (hj : j < 64) (hlen : len.toNat < 2^60)
    (hblk : blk.toNat < (len.toNat + 8) / 64 + 1) (hpriv : MsgPrivate R src len) :
    Ret R (sha256.fold2 src len dst nblocks (plenOf len) blk h0 h1 h2 h3 h4 h5 h6 h7
            (0 + UInt64.ofNat j) (expect H (Mw R src len blk.toNat) j))
          (expect H (Mw R src len blk.toNat) (j + 1)) := by
  have hp := plenOf_toNat len hlen
  have hjn : (0 + UInt64.ofNat j).toNat = j := by
    rw [UInt64.zero_add, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  generalize hMf : Mw R src len blk.toNat = Mf
  unfold sha256.fold2
  simp only [expect]
  -- the schedule word this round uses
  have hwi : Ret R (if decide (0 + UInt64.ofNat j < 16) = true then
        padded_word src len (plenOf len) (blk <<< 6 + (0 + UInt64.ofNat j) <<< 2)
      else pure (add32 (add32 (ssig1 (win Mf j 14)) (win Mf j 9))
        (add32 (ssig0 (win Mf j 1)) (win Mf j 0)))) (L (S.W Mf j)) := by
    by_cases h16 : j < 16
    · have hd : decide (0 + UInt64.ofNat j < 16) = true := by
        simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hjn]; simpa using h16
      rw [if_pos hd]
      have hk : (blk <<< 6 + (0 + UInt64.ofNat j) <<< 2).toNat = 64 * blk.toNat + 4 * j := by
        simp only [UInt64.toNat_add, UInt64.toNat_shiftLeft, hjn, UInt64.reduceToNat,
          Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]
        omega
      refine (padded_word_ret R src len _ hlen (by omega) hpriv).of_eq ?_
      rw [hk, W_lt16 Mf j h16, ← hMf, Mw]
    · have hn : ¬ (0 + UInt64.ofNat j < 16) := fun h => h16 (by
        have := UInt64.lt_iff_toNat_lt.mp h; rw [hjn] at this; simpa using this)
      simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine (Ret.pure R _).of_eq ?_
      rw [win_eq Mf j 14 (by omega), win_eq Mf j 9 (by omega), win_eq Mf j 1 (by omega),
        win_eq Mf j 0 (by omega), ssig1_L, ssig0_L,
        add32_L, add32_L, add32_L, W_ge16 Mf j (by omega), UInt32.add_assoc _ (S.sigma0 _)]
      rw [show j + 14 - 16 = j - 2 by omega, show j + 9 - 16 = j - 7 by omega,
        show j + 1 - 16 = j - 15 by omega, show j + 0 - 16 = j - 16 by omega]
  refine Ret.bind hwi ((Ret.pure R _).of_eq ?_)
  rw [hjn, k256_L j hj]
  simp only [bsig1_L, ch_L, add32_L, bsig0_L, maj_L, win_new, win_succ Mf j 0 (by decide), win_succ Mf j 1 (by decide), win_succ Mf j 2 (by decide), win_succ Mf j 3 (by decide), win_succ Mf j 4 (by decide), win_succ Mf j 5 (by decide), win_succ Mf j 6 (by decide), win_succ Mf j 7 (by decide), win_succ Mf j 8 (by decide), win_succ Mf j 9 (by decide), win_succ Mf j 10 (by decide), win_succ Mf j 11 (by decide), win_succ Mf j 12 (by decide), win_succ Mf j 13 (by decide), win_succ Mf j 14 (by decide)]
  simp only [S.rounds, S.round, UInt32.add_assoc]
  done

/-! ## One block, all blocks -/

theorem expect_zero (H : S.Vars) (Mf : Nat → UInt32) :
    expect H Mf 0 = (L H.a, L H.b, L H.c, L H.d, L H.e, L H.f, L H.g, L H.h,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0) := by
  simp [expect, S.rounds, win]

/-- H as the block loop carries it. -/
def LH (H : S.Vars) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  (L H.a, L H.b, L H.c, L H.d, L H.e, L H.f, L H.g, L H.h)

theorem block_ret (R : Frame) (src len dst nblocks blk : UInt64) (H : S.Vars)
    (hlen : len.toNat < 2^60) (hblk : blk.toNat < (len.toNat + 8) / 64 + 1)
    (hpriv : MsgPrivate R src len) :
    Ret R (sha256.fold1 src len dst nblocks (plenOf len) blk (LH H))
          (LH (S.compress H (Mw R src len blk.toNat))) := by
  unfold sha256.fold1
  simp only [LH]
  have hr := Ret.foldSeq R
    (sha256.fold2 src len dst nblocks (plenOf len) blk (L H.a) (L H.b) (L H.c) (L H.d) (L H.e)
      (L H.f) (L H.g) (L H.h))
    (expect H (Mw R src len blk.toNat)) 64 0 0
    (fun j hj => by
      simpa using round_ret R src len dst nblocks blk _ _ _ _ _ _ _ _ H j hj hlen hblk hpriv)
  simp only [Nat.zero_add, expect_zero] at hr
  refine Ret.bind (m := forFold 0 64 _ _) hr ?_
  refine (Ret.pure R _).of_eq ?_
  simp [expect, S.compress, add32_L]

theorem blocks_ret (R : Frame) (src len dst : UInt64) (hlen : len.toNat < 2^60)
    (hpriv : MsgPrivate R src len) :
    Ret R (forFold 0 (((len + 8) >>> 6) + 1)
            (0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB,
             0x5BE0CD19)
            (sha256.fold1 src len dst (((len + 8) >>> 6) + 1) (plenOf len)))
          (LH (S.hashBlocks (S.pad (msg R src len)) ((len.toNat + 8) / 64 + 1))) := by
  have hn : ((((len + 8) >>> 6) + 1 : UInt64)).toNat = (len.toNat + 8) / 64 + 1 := by
    simp only [UInt64.toNat_add, UInt64.toNat_shiftRight, UInt64.reduceToNat,
      Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]
    omega
  have hr := Ret.foldSeq R (sha256.fold1 src len dst (((len + 8) >>> 6) + 1) (plenOf len))
    (fun b => LH (S.hashBlocks (S.pad (msg R src len)) b)) ((len.toNat + 8) / 64 + 1) 0 0
    (fun b hb => by
      have hbn : (0 + UInt64.ofNat b).toNat = b := by
        rw [UInt64.zero_add, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
      have := block_ret R src len dst (((len + 8) >>> 6) + 1) (0 + UInt64.ofNat b)
        (S.hashBlocks (S.pad (msg R src len)) b) hlen (by omega) hpriv
      rw [hbn] at this
      simp only [S.hashBlocks, UInt64.zero_add, Nat.zero_add] at this ⊢; exact this)
  simp only [Nat.zero_add] at hr
  unfold forFold
  rw [hn]
  simpa [S.hashBlocks, LH, S.H0] using hr

/-! ## The digest -/

theorem digest_byte (H : S.Vars) (k : Nat) (hk : k < 32) :
    (((pick8 (UInt64.ofNat k >>> 2) (L H.a) (L H.b) (L H.c) (L H.d) (L H.e) (L H.f) (L H.g) (L H.h))
        >>> ((24 : UInt64) - ((UInt64.ofNat k &&& 3) <<< 3))) &&& 255).toUInt8 =
      (S.be32 H.a ++ S.be32 H.b ++ S.be32 H.c ++ S.be32 H.d ++ S.be32 H.e ++ S.be32 H.f ++
        S.be32 H.g ++ S.be32 H.h).getD k 0 := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [pick8, S.be32, u8_and255, shr24_L, shr16_L, shr8_L]

/-- **The statement to review.**  Run on any machine state where the `len` message bytes at
`src` are private memory (and `len` is below 2^60): `sha256 src len dst` returns, and

* the 32 bytes at `dst` are FIPS 180-4's SHA-256 of the message;
* no other byte of memory changed;
* the trace is exactly those 32 one-byte stores (no page-state change, no PVALIDATE);
* which bytes are shared is unchanged.
-/
theorem sha256_correct (src len dst : UInt64) (s : St) (hlen : len.toNat < 2^60)
    (hpriv : ∀ j, j < len.toNat → s.shared (src + UInt64.ofNat j) = false) :
    ∃ s', sha256 src len dst s = .ok () s' ∧
      (∀ k, k < 32 → s'.mem (dst + UInt64.ofNat k) =
        (S.sha256 ((List.range len.toNat).map fun j => s.mem (src + UInt64.ofNat j))).getD k 0) ∧
      (∀ x, (∀ k, k < 32 → x ≠ dst + UInt64.ofNat k) → s'.mem x = s.mem x) ∧
      s'.trace = s.trace ++ (List.range' 0 32).map (fun k => .store (dst + UInt64.ofNat k) 1) ∧
      s'.shared = s.shared := by
  let R : Frame := ⟨s.mem, s.shared, s.trace⟩
  obtain ⟨s1, h1, hm1, hs1, ht1⟩ := blocks_ret R src len dst hlen hpriv s ⟨rfl, rfl, rfl⟩
  generalize hHf : S.hashBlocks (S.pad (msg R src len)) ((len.toNat + 8) / 64 + 1) = Hf at h1
  obtain ⟨s', h', hset, hkeep, htr, hsh⟩ := forRange_store8 dst
    (fun k => (pick8 (k >>> 2) (L Hf.a) (L Hf.b) (L Hf.c) (L Hf.d) (L Hf.e) (L Hf.f) (L Hf.g)
      (L Hf.h) >>> ((24 : UInt64) - ((k &&& 3) <<< 3))) &&& 255)
    (sha256.loop3 src len dst (((len + 8) >>> 6) + 1) (plenOf len) (L Hf.a) (L Hf.b) (L Hf.c)
      (L Hf.d) (L Hf.e) (L Hf.f) (L Hf.g) (L Hf.h))
    (fun k => rfl) 32 0 s1 (by omega)
  refine ⟨s', ?_, ?_, ?_, ?_, by rw [hsh, hs1]⟩
  · unfold sha256
    rw [show ((len + 8) >>> 6 + 1) <<< 6 = plenOf len from rfl]
    change EStateM.bind _ _ s = _
    unfold EStateM.bind
    rw [h1]
    dsimp only [LH]
    change EStateM.bind (forRange.loop _ 32 (UInt64.ofNat 0)) _ s1 = _
    unfold EStateM.bind
    rw [h']
    rfl
  · intro k hk
    change _ = (S.sha256 (msg R src len)).getD k 0
    rw [hset k (by omega) (by omega), digest_byte Hf k hk]
    have hpl : (S.pad (msg R src len)).length / 64 = (len.toNat + 8) / 64 + 1 := by
      rw [pad_length, msg_length]; omega
    simp only [S.sha256, hpl, hHf]
  · intro x hx
    rw [hkeep x fun j _ h2 => hx j (by omega), hm1]
  · rw [htr, ht1]

end Snpfw.Proofs.Sha256
