import Shim.Proof.A3e

/-! # A3: at the kernel's first instruction (`AtKernel`): the pages, the memory, the requests -/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

theorem pages_length (lo hi : Nat) : (pages lo hi).length = (hi - lo) / 0x1000 := by simp [pages]
theorem takeReqs_length (lo hi : Nat) : (takeReqs lo hi).length = 2 * ((hi - lo) / 0x1000) := by
  unfold takeReqs
  rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil]
  rw [List.map_const', pages_length]; simp [Nat.mul_comm]
theorem shareReqs_length (lo hi : Nat) : (shareReqs lo hi).length = (hi - lo) / 0x1000 := by simp [shareReqs, pages_length]

/-- `requests` is as long as the points count: the last step has made all of them. -/
theorem requests_length : requests.length = nPuts + msgLen := by
  simp only [requests, List.length_append, takeReqs_length, shareReqs_length, List.length_replicate, List.length_cons,
    List.length_nil]
  decide

variable {H : Hw} {s0 s : S}

/-- At the last step, the validated pages are exactly those of private RAM and stage 0's ROM. -/
theorem rmp_tail (hs : SF H s0) {p : Pt} (hp : p.isTail = true) (hI : Inv H s0 p s) (g : UInt64) :
    s.st.rmp g = true ↔ g.toNat % 0x1000 = 0 ∧ (InRam g.toNat ∨ RomByte g.toNat) := by
  have hv : ∀ u : TakeC, vAt p u = u.hi - u.lo := fun u => by
    cases p <;> simp [Pt.isTail] at hp <;> simp [vAt] <;> cases u <;> simp [TakeC.rank]
  rw [hI.rmp]; unfold rmpAt
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq, hs.pages, hv, takes,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  simp only [Stage0.launched, InRam, RomByte, TakeC.lo, TakeC.hi, kernelAt, validEnd_eq, blobAt]
  omega

/-- Memory at the kernel's first instruction, at the bytes of private RAM and the ROM, is `expected`. -/
theorem mKZ_expected (c : Nat) (hc : 32 ≤ c ∧ c < 52) (m0 : UInt64 → UInt8) (x : UInt64)
    (hx : InRam x.toNat ∨ RomByte x.toNat) : mKZ c m0 kzeroLen x = expected c m0 x.toNat := by
  have hkz : kzeroLen = validEnd - (kernelAt + kernelSize) := rfl
  have kE : kernelAt + kernelSize = 0x27F4400 := by rw [kernelSize_eq]; rfl
  unfold expected
  by_cases h1 : 0x10000 ≤ x.toNat ∧ x.toNat < 0x16000
  · rw [if_pos h1]
    have := memAt_t_tail (c := c) (m0 := m0) (p := .kzero kzeroLen) rfl h1
    simp only [memAt] at this
    rw [this]; unfold tableByte wb; rw [tbWord_done _ _ (by omega) (by omega)]
  rw [if_neg h1]
  -- below 1 MB: what LTR and WIPE-END left
  have hlo : x.toNat < 0x100000 → mKZ c m0 kzeroLen x =
      if wipeEndAt ≤ x.toNat ∧ x.toNat < wipeEndAt + 8 then wb ramEnd (x.toNat - wipeEndAt) else m4 c m0 x := fun h => by
    unfold mKZ zr; rw [ovl_out (by rw [kE]; omega)]
    unfold mK; rw [ovl_out (by unfold kernelAt; omega)]
    unfold mE; rw [stkOv_late (.inl h)]; exact mW_late (.inl h)
  have m4l : x.toNat < 0x100000 → ¬ (0x10000 ≤ x.toNat ∧ x.toNat < 0x16000) → x.toNat ≠ 0x1A225 → m4 c m0 x = m3 m0 x :=
    fun h h' h'' => by unfold m4; rw [ovl_out (by omega)]; unfold mTb; rw [if_neg h']
  by_cases h2 : CopyPage x.toNat
  · rw [if_pos h2]; unfold CopyPage at h2
    rw [hlo (by omega), if_neg (by unfold wipeEndAt low; omega), m4l (by omega) h1 (by omega)]
    unfold m3 mC; rw [ovl_out (by omega)]; unfold m3b mZ zr; rw [ovl_out (by omega)]; unfold m3a mS; rw [ovl_in (by omega)]
  rw [if_neg h2]; unfold CopyPage at h2
  by_cases h3 : 0x1E000 ≤ x.toNat ∧ x.toNat < 0x1F000
  · rw [if_pos h3, hlo (by omega), if_neg (by unfold wipeEndAt low; omega), m4l (by omega) h1 (by omega)]
    unfold m3 mC; rw [ovl_in (by omega)]
  rw [if_neg h3]
  by_cases h4 : wipeEndAt ≤ x.toNat ∧ x.toNat < wipeEndAt + 8
  · rw [if_pos h4, hlo (by unfold wipeEndAt low at h4; omega), if_pos h4]; rfl
  rw [if_neg h4]
  by_cases h5 : x.toNat = 0x1A225
  · rw [if_pos h5, hlo (by omega), if_neg h4]; unfold m4; rw [ovl_in (by omega)]
  rw [if_neg h5]
  by_cases h6 : 0x18000 ≤ x.toNat ∧ x.toNat < 0x22000
  · rw [if_pos h6, hlo (by omega), if_neg h4, m4l (by omega) h1 h5]
    unfold m3 mC; rw [ovl_out (by omega)]; unfold m3b mZ zr; rw [ovl_out (by omega)]; unfold m3a mS; rw [ovl_out (by omega)]
    unfold m2 mL; rw [ovl_in (by omega), show 0x1000 + (x.toNat - 0x18000) = x.toNat - 0x17000 by omega]
  rw [if_neg h6]
  by_cases h7 : x.toNat < 0xA0000
  · rw [if_pos h7, hlo (by omega), if_neg h4, m4l (by omega) h1 h5]
    unfold m3 mC; rw [ovl_out (by omega)]; unfold m3b mZ zr; rw [ovl_out (by omega)]; unfold m3a mS; rw [ovl_out (by omega)]
    unfold m2 mL; rw [ovl_out (by omega)]; unfold m1 mT0 zr; rw [ovl_in (by omega)]
  rw [if_neg h7]
  by_cases h8 : kernelAt ≤ x.toNat ∧ x.toNat < kernelAt + kernelSize
  · rw [if_pos h8]
    unfold mKZ zr; rw [ovl_out (by omega)]; unfold mK; rw [ovl_in h8]
  rw [if_neg h8]
  by_cases h9 : RomByte x.toNat
  · rw [if_pos h9]; unfold RomByte at h9
    unfold mKZ zr; rw [ovl_out (by rw [hkz, validEnd_eq, kE]; omega)]; unfold mK; rw [ovl_out (by omega)]
    unfold mE; rw [stkOv_out _ _ (by unfold stkTop; omega)]
    rw [UInt64.ofNat_toNat]; exact mW_q (c := c) (m0 := m0) (x := x) (by unfold Quiet; omega)
  rw [if_neg h9]
  have hr : InRam x.toNat := hx.resolve_right h9
  unfold InRam at hr; unfold RomByte at h9
  rw [kE] at h8
  by_cases g1 : x.toNat < validEnd
  · unfold mKZ zr; rw [ovl_in (by rw [validEnd_eq] at g1; rw [kE, hkz, validEnd_eq, kE]; unfold kernelAt at h8; omega)]
  rw [validEnd_eq] at g1
  unfold mKZ zr; rw [ovl_out (by rw [hkz, validEnd_eq, kE]; omega)]; unfold mK; rw [ovl_out (by unfold kernelAt at *; omega)]
  unfold mE; rw [stkOv_out _ _ (by unfold stkTop; omega)]
  unfold mW; rw [ovl_out (by unfold wipeEndAt low; omega)]
  unfold m5; simp only [mT5]
  by_cases g2 : x.toNat < 0xC000000
  · unfold mR4 zr; rw [ovl_out (by simp only [TakeC.lo]; omega)]; unfold mR3 zr
    rw [ovl_in (by simp only [TakeC.lo, TakeC.hi, validEnd_eq]; omega)]
  · unfold mR4 zr; rw [ovl_in (by simp only [TakeC.lo, TakeC.hi]; omega)]

end Shim.Proof
