import Shim.Proof.A1e

/-! # A1, step 4: the patches (the high halves of the shared regions' PD entries made zero)

Store 2053 is the high half of the entry for 0xC000000 (at 0x12304), stores 2054 to 2109 those of the 56 entries for the results
region (0x14A04 + 8j).  Each takes the C-bit out of its entry: the low half stays, the high half becomes zero (`mTb_succ4`). -/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

theorem tbAddr_patch {t : Nat} (ht : 2053 ≤ t ∧ t < 2110) :
    tbAddr t = 0x12000 + 8 * (if t = 2053 then 0x60 else 1344 + (t - 2054)) := by
  unfold tbAddr; by_cases h : t = 2053
  · subst h; rfl
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h, if_neg h]; omega

/-- A patch takes the C-bit out of its entry, which is below 4 GB without it. -/
theorem tbWord_patch (c : Nat) {t : Nat} (ht : 2053 ≤ t ∧ t < 2110) :
    tbWord c t (tbAddr t) = tbWord c (t + 1) (tbAddr t) + 2 ^ c ∧ tbWord c (t + 1) (tbAddr t) < 2 ^ 32 := by
  rw [tbAddr_patch ht]
  generalize hj : (if t = 2053 then 0x60 else 1344 + (t - 2054)) = j
  have hj' : (t = 2053 ∧ j = 0x60) ∨ (2054 ≤ t ∧ j = 1344 + (t - 2054)) := by
    by_cases h : t = 2053
    · left; rw [if_pos h] at hj; omega
    · right; rw [if_neg h] at hj; omega
  unfold tbWord
  simp only [if_neg (show ¬ (0x12000 + 8 * j = 0x10000) by omega),
    if_neg (show ¬ (0x11000 ≤ 0x12000 + 8 * j ∧ 0x12000 + 8 * j < 0x11020) by omega),
    if_pos (show 0x12000 ≤ 0x12000 + 8 * j ∧ 0x12000 + 8 * j < 0x16000 by omega)]
  have h1 : tbPatched t j = false := by unfold tbPatched; simp; omega
  have h2 : tbPatched (t + 1) j = true := by unfold tbPatched; simp; omega
  simp only [show (0x12000 + 8 * j - 0x12000) / 8 = j by omega, h1, h2, if_pos (show 6 + j ≤ t by omega),
    if_pos (show 6 + j ≤ t + 1 by omega)]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  constructor <;> omega

/-- Memory after one of the patches: the four bytes of the entry's high half zero, the rest as it was. -/
theorem mTb_succ4 (c : Nat) (m0 : UInt64 → UInt8) (hc : 32 ≤ c) {t : Nat} (ht : 2053 ≤ t ∧ t < 2110) (x : UInt64) :
    mTb c m0 (t + 1) x = if (x - .ofNat (tbAddr t + 4)).toNat < 4 then 0 else mTb c m0 t x := by
  obtain ⟨a8, a1, a2⟩ := tbAddr_in (show t < 2110 by omega)
  obtain ⟨hw, hlt⟩ := tbWord_patch c ht
  have hA : (UInt64.ofNat (tbAddr t + 4)).toNat = tbAddr t + 4 := by rw [UInt64.toNat_ofNat']; omega
  have hiff : (x - UInt64.ofNat (tbAddr t + 4)).toNat < 4 ↔ tbAddr t + 4 ≤ x.toNat ∧ x.toNat < tbAddr t + 8 := by
    rw [sub_toNat_lt (by rw [hA]; omega), hA]
  have p32 : 2 ^ c = 4294967296 * 2 ^ (c - 32) := by
    rw [show c = 32 + (c - 32) by omega, Nat.pow_add]; simp
  unfold mTb
  by_cases hx : 0x10000 ≤ x.toNat ∧ x.toNat < 0x16000
  · rw [if_pos hx, if_pos hx]
    by_cases hb : x.toNat / 8 * 8 = tbAddr t
    · rw [hb]
      by_cases h4 : (x - UInt64.ofNat (tbAddr t + 4)).toNat < 4
      · rw [if_pos h4]
        have := hiff.mp h4
        unfold wb
        have : x.toNat % 8 = 4 ∨ x.toNat % 8 = 5 ∨ x.toNat % 8 = 6 ∨ x.toNat % 8 = 7 := by omega
        rcases this with g | g | g | g <;> rw [g] <;> rw [Nat.div_eq_of_lt (by omega)] <;> (try rfl)
      · rw [if_neg h4]
        have : x.toNat % 8 < 4 := by
          refine Nat.lt_of_not_le fun hc => h4 (hiff.mpr ?_); omega
        unfold wb; rw [hw]
        apply UInt8.toNat_inj.mp
        simp only [UInt8.toNat_ofNat']
        generalize tbWord c (t + 1) (tbAddr t) = v
        rw [p32]
        generalize 2 ^ (c - 32) = q
        have : x.toNat % 8 = 0 ∨ x.toNat % 8 = 1 ∨ x.toNat % 8 = 2 ∨ x.toNat % 8 = 3 := by omega
        rcases this with g | g | g | g <;> rw [g] <;> simp <;> omega
    · have h4 : ¬ (x - UInt64.ofNat (tbAddr t + 4)).toNat < 4 := fun h => by have := hiff.mp h; omega
      rw [if_neg h4, tbWord_succ c (by omega) hb (by omega)]
  · rw [if_neg hx, if_neg hx]
    have h4 : ¬ (x - UInt64.ofNat (tbAddr t + 4)).toNat < 4 := fun h => by have := hiff.mp h; omega
    rw [if_neg h4]

variable {H : Hw} {s0 s s' : S}

/-- One of step 4's patches: a 4-byte store of 0 to the high half of the entry `tbAddr t`, from `p` to `p'`. -/
theorem a1_tbpatch {p p' : Pt} {o len t : Nat} {ad : Keyproof.Addr} (ht : 2053 ≤ t ∧ t < 2110) (hs : SF H s0) (hI : Inv H s0 p s)
    (hk : Known H (.run s) (.run s'))
    (hdec : ∀ f, decode (.ofNat (blobAt + o)) (ov f (codeAt o)) = some (.k (.mov .d (.mem ad) (.imm 0)), len))
    (hrip : addrOf p = blobAt + o) (hrip' : addrOf p' = blobAt + o + len)
    (hea : ∀ c : Keyproof.C, c.reg = s.reg → c.ea (s.rip + .ofNat len) ad = .ofNat (tbAddr t + 4))
    (ho : o + 16 ≤ 0xFFE8) (hpo : 0x2B < posOf p ∧ posOf p ≤ 0x15D) (hpo' : 0x2B < posOf p' ∧ posOf p' ≤ 0x15D)
    (hpos : ∀ b ∈ [0x14, 0x1F, 0x15D, 0x160, 0x16D, 0x170], b < posOf p' ↔ b < posOf p)
    (hd00 : depthOf p = 0) (hd0 : depthOf p' = 0) (hn0 : p' ≠ .main 0) (hvo : p'.valid = true)
    (hstk : stkAt p' = stkAt p)
    (hm : phaseMem H.cpos s0.st.mem p = mTb H.cpos s0.st.mem t)
    (hm' : phaseMem H.cpos s0.st.mem p' = mTb H.cpos s0.st.mem (t + 1))
    (hR : ∀ s1 : S, s1.reg = s.reg → s1.fl = s.fl → RegsAt H s0 p' s1)
    (hk' : kOf p' = kOf p) (hr : rmpAt p' s0.st.rmp = rmpAt p s0.st.rmp) (he : extraAt p' = extraAt p)
    (hsec : secAt p' = secAt p) :
    Inv H s0 p' s' := by
  have hd := decode_main hs hI (by omega) (by rw [hI.rip, hrip]) ho hdec
  have he' := known_exec hd (by intro q; simp) hk
  obtain ⟨a8, a1, a2⟩ := tbAddr_in (show t < 2110 by omega)
  have ea : ∀ i < 4, (UInt64.ofNat (tbAddr t + 4) + UInt64.ofNat i).toNat = tbAddr t + 4 + i := fun i hi => by
    rw [u64_ofNat_add, UInt64.toNat_ofNat']; omega
  have hp : ∀ i < 4, s.priv (UInt64.ofNat (tbAddr t + 4) + .ofNat i) = true := fun i hi =>
    priv_low hs hI (by omega) (by rw [ea i hi]; omega)
  exec_simp at he'
  rw [hea _ rfl, st_some (fun i hi => ⟨ok_priv (hp i hi), by rw [ea i hi]; unfold Keyproof.codePage; omega⟩)] at he'
  simp at he'
  subst he'
  refine inv_store hs hI (fun x hx => ?_) (by omega) ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, fun r hr => ?_⟩ hvo ?_ ?_ ?_ ?_ hr
    (by unfold sharedAt; rw [if_neg (by omega), if_neg (by omega)]) hk' he hsec (intr_keep hs hI rfl) (df_keep hs hI rfl) hpos
  · have hz : UInt64.ofNat (tbAddr t) + 4 = UInt64.ofNat (tbAddr t + 4) := by
      rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl, u64_ofNat_add]
    rw [after_store4, hz, memAt_of (by omega), hstk, hm']
    have hA : (UInt64.ofNat (tbAddr t + 4)).toNat = tbAddr t + 4 := by rw [UInt64.toNat_ofNat']; omega
    by_cases g : x.toNat < stkTop - 24 ∨ stkTop ≤ x.toNat
    · rw [stkOv_out _ _ g, mTb_succ4 _ _ hs.cpos.1 ht]
      split
      · simp
      · rw [hI.mem x hx, memAt_of (by omega), stkOv_out _ _ g, hm]
    · have hn : ¬ (x - UInt64.ofNat (tbAddr t + 4)).toNat < 4 := fun h => by
        have := (sub_toNat_lt (by rw [hA]; omega)).mp h
        rw [hA] at this; unfold stkTop at g; omega
      rw [if_neg hn, hI.mem x hx, memAt_of (by omega)]
      exact stkOv_in _ _ _ (by omega)
  · obtain ⟨acc, hacc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hacc
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    have := hp j (List.mem_range.mp hj); unfold S.priv at this; simp at this; exact this.1.2
  · show s.rip + _ = _; rw [hI.rip, hrip, hrip', u64_ofNat_add]
  · intro _
    have := hI.rsp (by rintro rfl; simp [posOf] at hpo)
    show s.reg 4 = _
    rw [this, rspOf_eq (fun o => .inl (by rintro rfl; simp [posOf] at hpo)), rspOf_eq (fun o => .inl (by rintro rfl; simp [posOf] at hpo'; try omega)), hd0, hd00]
  · intro _ _; exact hI.r15 (by omega) (by omega)
  · exact hR _ rfl rfl

/-- The patch of the entry for 0xC000000 (the fw_cfg / GHCB region). -/
theorem a1_012E (hs : SF H s0) (hI : Inv H s0 (.main 0x12E) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x139) s' := by
  refine a1_tbpatch (t := 2053) (o := 0x12E) (len := 11) (ad := ⟨none, none, 74500, false⟩) (by decide) hs hI hk
    (fun f => by rw [code_012E]; exact dec_b_012E f) rfl rfl
    (fun c _ => by simp only [Keyproof.C.ea, Bool.false_eq_true, ite_false]; decide)
    (by decide) (by simp [posOf]) (by simp [posOf]) (by simp [posOf]) rfl rfl (by simp) (by simp [Pt.valid, mainOffs]) rfl ?_ ?_
    (fun _ _ _ => by simp [RegsAt, mainRegs]) rfl rfl rfl rfl
  · show mainMem _ _ 0x12E = _; simp (config := { decide := true }) only [mainMem, if_true, if_false]
  · show mainMem _ _ 0x139 = _; simp (config := { decide := true }) only [mainMem, if_true, if_false]

theorem a1_0139 (hs : SF H s0) (hI : Inv H s0 (.main 0x139) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x13E) s' := by
  rstep (fun f => by rw [code_0139]; exact dec_b_0139 f)
theorem a1_013E (hs : SF H s0) (hI : Inv H s0 (.main 0x13E) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.zap 0 0x143) s' := by
  rstep (fun f => by rw [code_013E]; exact dec_b_013E f)

/-- The results region's loop: entry `j`'s high half zeroed. -/
theorem a1_zap_143 (hs : SF H s0) {j : Nat} (hj : j < 56) (hI : Inv H s0 (.zap j 0x143) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.zap j 0x149) s' := by
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h7, h1, -⟩ := hR
  simp (config := { decide := true }) only [if_false, Nat.add_zero] at h7 h1
  refine a1_tbpatch (t := 2054 + j) (o := 0x143) (len := 6) (ad := ⟨some 7, none, 0, false⟩) (by omega) hs hI hk
    (fun f => by rw [code_0143]; exact dec_b_0143 f) rfl rfl
    (fun c hc => by
      simp only [Keyproof.C.ea, hc, h7, Bool.false_eq_true, ite_false]
      simp only [tbAddr, show ¬ (2054 + j = 0) by omega, show ¬ (2054 + j ≤ 4) by omega, show ¬ (2054 + j ≤ 2052) by omega,
        show ¬ (2054 + j = 2053) by omega, if_false]
      apply UInt64.toNat_inj.mp; simp; omega)
    (by decide) (by simp [posOf]) (by simp [posOf]) (by simp [posOf]) rfl rfl (by simp) (by simp [Pt.valid, zapOffs]; omega)
    rfl ?_ ?_ ?_ rfl rfl rfl rfl
  · show mTb _ _ (2054 + j + (if 0x143 < 0x143 then 1 else 0)) = _; rfl
  · show mTb _ _ (2054 + j + (if 0x143 < 0x149 then 1 else 0)) = _; rfl
  · intro s1 hr hf
    simp only [RegsAt, hr]
    simp (config := { decide := true }) only [if_false, Nat.add_zero]
    exact ⟨h7, h1, fun h => h.elim⟩

theorem a1_zap_149 (hs : SF H s0) {j : Nat} (hj : j < 56) (hI : Inv H s0 (.zap j 0x149) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.zap j 0x14D) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_0149]; exact dec_b_0149 f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h7, h1, -⟩ := hR
  simp (config := { decide := true }) only [if_false, if_true, Nat.add_zero] at h7 h1
  exec_simp at he
  subst he
  refine inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩
    (by simp [Pt.valid, zapOffs]; omega) ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl
    (by first | exact intr_keep hs hI rfl | exact intr_keep hs hI (by simp [S.after]))
    (by first | exact df_keep hs hI rfl | exact df_keep hs hI (by simp [S.after])) (by simp [posOf])
  · show s.rip + _ = _; rw [hI.rip]; simp only [addrOf]; rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl, u64_ofNat_add]
  · intro _; simp [depthOf, S.after]; exact hI.rsp (by simp)
  · intro _ _; simp [S.after]; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp only [RegsAt]
    simp (config := { decide := true }) only [if_false, if_true, Nat.add_zero]
    refine ⟨?_, h1, fun h => h.elim⟩
    rw [h7]; apply UInt64.toNat_inj.mp; simp <;> omega
  · simp (config := { decide := true }) only [memAt, phaseMem, stkAt, if_true, if_false]

theorem a1_zap_14D (hs : SF H s0) {j : Nat} (hj : j < 56) (hI : Inv H s0 (.zap j 0x14D) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.zap j 0x14F) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_014D]; exact dec_b_014D f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h7, h1, -⟩ := hR
  simp (config := { decide := true }) only [if_false, if_true, Nat.add_zero, Nat.sub_zero] at h7 h1
  obtain ⟨f, hf, hx⟩ := x_dec32 (H := H) (s := s) (next := s.rip + .ofNat 2) h1 (by omega)
  rw [hx] at he
  cases he
  refine inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩
    (by simp [Pt.valid, zapOffs]; omega) ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl
    (intr_keep hs hI (by simp [S.after])) (df_keep hs hI (by simp [S.after])) (by simp [posOf])
  · show s.rip + _ = _; rw [hI.rip]; simp only [addrOf]; decide
  · intro _; simp [depthOf, S.after]; exact hI.rsp (by simp)
  · intro _ _; simp [S.after]; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp only [RegsAt]
    simp (config := { decide := true }) only [if_false, if_true, Nat.add_zero, Nat.sub_zero]
    refine ⟨?_, ?_, fun _ => ?_⟩
    · exact h7
    · trivial
    · rw [hf]; simp only [decide_eq_decide]; omega
  · simp (config := { decide := true }) only [memAt, phaseMem, stkAt, if_true, if_false]

theorem a1_zap_14F (hs : SF H s0) {j : Nat} (hj : j < 56) (hI : Inv H s0 (.zap j 0x14F) s) (hk : Known H (.run s) (.run s')) :
    (j + 1 < 56 ∧ Inv H s0 (.zap (j + 1) 0x143) s') ∨ (j + 1 = 56 ∧ Inv H s0 (.main 0x155) s') := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_014F]; exact dec_b_014F f)
  have he := known_exec hd (by intro q; simp) hk
  exec_simp at he
  subst he
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h7, h1, hz⟩ := hR
  simp (config := { decide := true }) only [if_false, if_true] at h7 h1
  have hz := hz trivial
  have hc : Keyproof.cond s.fl 5 = !decide (j + 1 = 56) := by
    simp only [Keyproof.cond]; rw [hz]; rfl
  by_cases hl : j + 1 = 56
  · right
    refine ⟨hl, inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩ rfl ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl
      rfl (intr_keep hs hI (by simp [S.after])) (df_keep hs hI (by simp [S.after])) (by simp [posOf])⟩
    · simp only [hc, hl, decide_true, Bool.not_true]; simp; rw [hI.rip]; simp only [addrOf]
      rw [show (6 : UInt64) = UInt64.ofNat 6 from rfl, u64_ofNat_add]
    · intro _; simp [depthOf, S.after]; exact hI.rsp (by simp)
    · intro _ _; simp [S.after]; exact hI.r15 (by simp [posOf]) (by simp [posOf])
    · simp [RegsAt, mainRegs]
    · simp only [memAt, phaseMem, stkAt, mainMem]
      simp (config := { decide := true }) only [if_true, if_false]
      rw [show 2054 + j + 1 = tbDone by unfold tbDone; omega]
  · left
    refine ⟨by omega, inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩
      (by simp [Pt.valid, zapOffs]; omega) ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl
      rfl (intr_keep hs hI (by simp [S.after])) (df_keep hs hI (by simp [S.after])) (by simp [posOf])⟩
    · simp only [hc, hl, decide_false, Bool.not_false]; simp [addrOf]; rfl
    · intro _; simp [depthOf, S.after]; exact hI.rsp (by simp)
    · intro _ _; simp [S.after]; exact hI.r15 (by simp [posOf]) (by simp [posOf])
    · simp only [RegsAt]
      simp (config := { decide := true }) only [if_false, if_true, Nat.add_zero]
      refine ⟨?_, ?_, fun h => absurd h (by decide)⟩
      · rw [h7]; congr 1
      · rw [h1]; congr 1
    · simp only [memAt, phaseMem, stkAt]
      simp (config := { decide := true }) only [if_true, if_false, Nat.add_zero]
      rw [show 2054 + (j + 1) = 2054 + j + 1 by omega]

theorem a1_0155 (hs : SF H s0) (hI : Inv H s0 (.main 0x155) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x15A) s' := by
  rstep (fun f => by rw [code_0155]; exact dec_b_0155 f)
theorem a1_015A (hs : SF H s0) (hI : Inv H s0 (.main 0x15A) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x15D) s' := by
  rstep (fun f => by rw [code_015A]; exact dec_b_015A f)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', UInt64.toNat_or, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.or_lt_two_pow (by decide) (UInt64.toNat_lt _))]; rfl

end Shim.Proof
