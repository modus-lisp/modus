import Shim.Proof.A3e
import Shim.Proof.A3bytes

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

/-- Low RAM at the last step's points, below `WIPE-END`'s word: the copy of LOW-IMAGE (and LTR's mark). -/
theorem low_tail {p : Pt} (hp : p.isTail = true) (hI : Inv H s0 p s) {x : Nat} (h1 : 0x18000 ≤ x) (h2 : x < wipeEndAt) :
    s.st.mem (.ofNat x) = Bytes.byte (x - 0x17000) := by
  have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; unfold wipeEndAt low at h2; omega
  rw [hI.mem _ (ghcb_out (by rw [e]; unfold ghcb wipeEndAt low at *; omega)),
    memAt_late hI.valid (by rw [posOf_tail hp]; decide) (.inl (by rw [e]; unfold wipeEndAt low at h2; omega)),
    if_neg (by rw [e]; omega), m4_code (by rw [e]; omega) (by rw [e]; unfold wipeEndAt low at h2; omega),
    if_neg (by rw [e]; unfold wipeEndAt low at h2; omega), e]

theorem gates_tail {p : Pt} (hp : p.isTail = true) (hI : Inv H s0 p s) : Gates s := by
  intro v hv
  refine ⟨word_wb (gateLo_lt v hv) fun i hi => ?_, word_wb (by decide) fun i hi => ?_, ?_⟩
  · rw [low_tail hp hI (by omega) (by unfold wipeEndAt low; omega), show 0x18000 + 16 * v + i - 0x17000 = 0x1000 + 16 * v + i by omega,
      gate_bytes v hv i (by omega), if_pos hi]
  · rw [low_tail hp hI (by omega) (by unfold wipeEndAt low; omega), show 0x18008 + 16 * v + i - 0x17000 = 0x1000 + 16 * v + (8 + i) by omega,
      gate_bytes v hv (8 + i) (by omega), if_neg (by omega)]; exact (wb_zero i).symm
  · apply List.ext_getElem (by simp [Stage0.bytesAt])
    intro i h1 h2
    simp only [Stage0.bytesAt, List.length_map, List.length_range] at h1
    have hb := stub_bytes v hv i h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at hb
    simp only [Stage0.bytesAt, List.getElem_map, List.getElem_range]
    rw [low_tail hp hI (by omega) (by unfold wipeEndAt low; omega), show 0x19000 + 7 * v + i - 0x17000 = 0x2000 + 7 * v + i by omega, hb]

/-- **JMP RAX: the kernel's first instruction, as `AtKernel` says.** -/
theorem a3_9039 (hs : SF H s0) (hI : Inv H s0 (.tail 0x9039) s) {s' : S} (hk : Known H (.run s) (.run s')) : AtKernel H s0 s' := by
  have hd := decode_tail (by rfl) hI hI.rip (by decide) (fun f => by rw [code_9039]; exact dec_l_9039 f)
  have he := known_exec hd (by intro q; simp) hk
  simp only [exec, Option.some.injEq] at he
  subst he
  have hR := hI.regs
  simp only [RegsAt, tailRegs] at hR
  simp (config := { decide := true }) only [if_true, if_false, true_implies] at hR
  obtain ⟨r15, r12, r14, r4, r5, r0⟩ := hR
  have ha := armed_of_inv hs hI (by decide)
  have hpos : posOf (.tail 0x9039) = 0x1DB := rfl
  have hw : wipeEnd s = ramEnd := by
    unfold wipeEnd
    refine word_wb (by unfold ramEnd; omega) fun i hi => ?_
    have e : (UInt64.ofNat (wipeEndAt + i)).toNat = wipeEndAt + i := by rw [UInt64.toNat_ofNat']; unfold wipeEndAt low; omega
    rw [hI.mem _ (ghcb_out (by rw [e]; unfold ghcb wipeEndAt low; omega)),
      memAt_late hI.valid (by decide) (.inl (by rw [e]; unfold wipeEndAt low; omega)), if_pos (by rw [e, hpos]; omega), e,
      show wipeEndAt + i - wipeEndAt = i by omega]
  have hst : stopping s = 0 := by
    unfold stopping
    refine word_wb (by decide) fun i hi => ?_
    rw [low_tail (p := .tail 0x9039) rfl hI (by unfold stoppingAt low; omega) (by unfold stoppingAt wipeEndAt low; omega),
      show stoppingAt + i - 0x17000 = 0x2A10 + i by unfold stoppingAt low; omega]
    exact stopping_bytes i hi
  refine ⟨r0, ⟨r15, r12, r14, r4, r5⟩, ⟨(hI.intr_false hs : s.intr = false), (hI.df_false hs : s.df = false), hI.same.2.2.1.trans hs.flags.2.2⟩, ?_,
    ⟨⟨ha.idtr, ha.gdtr, ha.tr, ha.cs, ha.sse, ha.cr3, ha.tables, ha.shared, ha.mapped, ha.code, ha.lowValid, ha.wipe⟩, hw, hst⟩,
    gates_tail (s := s) (p := .tail 0x9039) rfl hI, rmp_tail (s := s) hs (p := .tail 0x9039) rfl hI, fun x hx => ?_, ?_, hI.shStores, hI.secrets⟩
  · refine ⟨hI.same.1, ?_, ?_, hI.same.2.1⟩
    · have := hI.cr0; rw [if_pos (by rw [hpos]; decide)] at this; exact this
    · have := hI.cr4; rw [if_pos (by rw [hpos]; decide)] at this; exact this
  · -- a byte the guest's alone is in private RAM or the ROM
    have hp' : s.priv x = true := hx
    unfold S.priv at hp'
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp'
    obtain ⟨⟨hlt, hsh⟩, hrm⟩ := hp'
    have hpg := pageOf_toNat x
    have hm := (rmp_tail hs (p := .tail 0x9039) rfl hI (pageOf x)).mp hrm
    rw [hpg] at hm
    have hx' : InRam x.toNat ∨ RomByte x.toNat := by unfold InRam RomByte at *; omega
    have hg : ¬ GhcbPage x := fun g => by
      rw [hI.shared] at hsh; unfold sharedAt at hsh; rw [hpos, if_pos (by decide)] at hsh
      simp only [decide_eq_false_iff_not] at hsh; unfold GhcbPage ghcb at g; unfold SharedRegion at hsh; omega
    show s.st.mem x = _
    rw [hI.mem x hg]
    simp (config := { decide := true }) only [memAt, if_true, if_false]
    exact mKZ_expected _ hs.cpos _ x hx'
  · show s.st.trace = _
    rw [hI.trace]; simp only [kOf, extraAt, List.append_nil]
    rw [List.take_of_length_le (by rw [requests_length]; exact Nat.le_refl _)]

end Shim.Proof
