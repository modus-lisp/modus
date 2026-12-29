import Shim.Proof.A1b

/-!
# A1, step 4: the page tables, one store at a time

`mTb c m0 t` is memory after the first `t` of step 4's stores (`Points.lean`).  `tbAddr t`: where the `t`-th goes; one store
changes only its own word (`tbWord_succ`), so memory after it is memory before it but for those bytes (`mTb_succ8`, and
`mTb_succ4` for the patches, which store the high half of an entry).
-/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

/-- Where step 4's `t`-th store goes: the word's address (for the patches, the entry's; they store its high half). -/
def tbAddr (t : Nat) : Nat :=
  if t = 0 then 0x10000 else if t ≤ 4 then 0x11000 + 8 * (t - 1) else if t ≤ 2052 then 0x12000 + 8 * (t - 5)
  else if t = 2053 then 0x12300 else 0x14A00 + 8 * (t - 2054)

theorem tbAddr_eq (t : Nat) (ht : t < 2110) :
    (t = 0 ∧ tbAddr t = 0x10000) ∨ (1 ≤ t ∧ t ≤ 4 ∧ tbAddr t = 0x11000 + 8 * (t - 1)) ∨
    (5 ≤ t ∧ t ≤ 2052 ∧ tbAddr t = 0x12000 + 8 * (t - 5)) ∨ (t = 2053 ∧ tbAddr t = 0x12300) ∨
    (2054 ≤ t ∧ tbAddr t = 0x14A00 + 8 * (t - 2054)) := by
  unfold tbAddr
  by_cases h0 : t = 0
  · left; simp [h0]
  by_cases h1 : t ≤ 4
  · right; left; simp [h0, h1]; omega
  by_cases h2 : t ≤ 2052
  · right; right; left; simp [h0, h1, h2]; omega
  by_cases h3 : t = 2053
  · right; right; right; left; simp [h3]
  · right; right; right; right; simp [h0, h1, h2, h3]; omega

theorem tbPatched_succ {t j : Nat} (h : ¬ (t = 2053 ∧ j = 0x60) ∧ ¬ (2054 ≤ t ∧ j = 1344 + (t - 2054))) :
    tbPatched (t + 1) j = tbPatched t j := by
  unfold tbPatched
  rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega

theorem tbWord_succ (c : Nat) {t b : Nat} (ht : t < 2110) (hb : b ≠ tbAddr t) (hb8 : b % 8 = 0) :
    tbWord c (t + 1) b = tbWord c t b := by
  have ha := tbAddr_eq t ht
  unfold tbWord
  by_cases h1 : b = 0x10000
  · rw [if_pos h1, if_pos h1]; split <;> split <;> first | rfl | omega
  rw [if_neg h1, if_neg h1]
  by_cases h2 : 0x11000 ≤ b ∧ b < 0x11020
  · rw [if_pos h2, if_pos h2]; split <;> split <;> first | rfl | omega
  rw [if_neg h2, if_neg h2]
  by_cases h3 : 0x12000 ≤ b ∧ b < 0x16000
  · rw [if_pos h3, if_pos h3]; simp only
    rw [tbPatched_succ (by omega)]
    generalize (if tbPatched t ((b - 0x12000) / 8) = true then 0 else 2 ^ c) = z
    split <;> split <;> first | rfl | omega
  rw [if_neg h3, if_neg h3]


theorem tbAddr_in {t : Nat} (ht : t < 2110) : tbAddr t % 8 = 0 ∧ 0x10000 ≤ tbAddr t ∧ tbAddr t + 8 ≤ 0x16000 := by
  rcases tbAddr_eq t ht with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega

/-- Memory after one more of step 4's quadword stores. -/
theorem mTb_succ8 (c : Nat) (m0 : UInt64 → UInt8) {t : Nat} (ht : t < 2110) (x : UInt64) :
    mTb c m0 (t + 1) x = if (x - .ofNat (tbAddr t)).toNat < 8 then wb (tbWord c (t + 1) (tbAddr t)) (x - .ofNat (tbAddr t)).toNat
      else mTb c m0 t x := by
  obtain ⟨a8, a1, a2⟩ := tbAddr_in ht
  have hA : (UInt64.ofNat (tbAddr t)).toNat = tbAddr t := by rw [UInt64.toNat_ofNat']; omega
  by_cases h : (x - UInt64.ofNat (tbAddr t)).toNat < 8
  · rw [if_pos h]
    have h' := (sub_toNat_lt (by rw [hA]; omega)).mp h
    rw [hA] at h'
    rw [sub_toNat_eq (by rw [hA]; omega), hA]
    unfold mTb; rw [if_pos (by omega), show x.toNat / 8 * 8 = tbAddr t by omega, show x.toNat % 8 = x.toNat - tbAddr t by omega]
  · rw [if_neg h]
    have h' : ¬ (tbAddr t ≤ x.toNat ∧ x.toNat < tbAddr t + 8) := by
      rw [← hA]; exact fun g => h ((sub_toNat_lt (by rw [hA]; omega)).mpr g)
    unfold mTb
    split
    · rw [tbWord_succ c ht (by omega) (by omega)]
    · rfl


variable {H : Hw} {s0 s s' : S}

/-- One of step 4's quadword stores of RAX to a table word, from `main o` to `main o'`. -/
theorem a1_tbstore {o o' t : Nat} (ht : t < 2053) (hs : SF H s0) (hI : Inv H s0 (.main o) s) (hk : Known H (.run s) (.run s'))
    (hdec : ∀ f, decode (.ofNat (blobAt + o)) (ov f (codeAt o)) =
      some (.k (.mov .q (.mem ⟨none, none, .ofNat (tbAddr t), false⟩) (.reg 0)), 8))
    (ho : o + 16 ≤ 0xFFE8) (hpo : 0x2B < o ∧ o ≤ 0x140) (ho' : o' = o + 8) (hvo : (Pt.main o').valid = true)
    (hpos : ∀ b ∈ [0x14, 0x1F, 0x15D, 0x160, 0x16D, 0x170], b < o' ↔ b < o)
    (hv : (s.reg 0).toNat = tbWord H.cpos (t + 1) (tbAddr t))
    (hstk : stkAt (.main o') = stkAt (.main o))
    (hm : phaseMem H.cpos s0.st.mem (.main o) = mTb H.cpos s0.st.mem t)
    (hm' : phaseMem H.cpos s0.st.mem (.main o') = mTb H.cpos s0.st.mem (t + 1))
    (hR : ∀ s : S, RegsAt H s0 (.main o') s) (hk' : kOf (.main o') = kOf (.main o)) (hr : rmpAt (.main o') s0.st.rmp = rmpAt (.main o) s0.st.rmp)
    (hsec : secAt (.main o') = secAt (.main o)) :
    Inv H s0 (.main o') s' := by
  subst ho'
  have hd := decode_main hs hI (by simp [posOf]; omega) hI.rip ho hdec
  have he := known_exec hd (by intro q; simp) hk
  obtain ⟨a8, a1, a2⟩ := tbAddr_in (show t < 2110 by omega)
  have ea : ∀ i < 8, (UInt64.ofNat (tbAddr t) + UInt64.ofNat i).toNat = tbAddr t + i := fun i hi => by
    rw [u64_ofNat_add, UInt64.toNat_ofNat']; omega
  have hp : ∀ i < 8, s.priv (UInt64.ofNat (tbAddr t) + .ofNat i) = true := fun i hi =>
    priv_low hs hI (by simp [posOf]; omega) (by rw [ea i hi]; omega)
  exec_simp at he
  simp only [Keyproof.C.ea, Bool.false_eq_true, ite_false, if_false] at he
  have hz : ((0 : UInt64) + 0 + 0 + UInt64.ofNat (tbAddr t)) = UInt64.ofNat (tbAddr t) := by simp
  rw [hz] at he
  rw [st_some (fun i hi => ⟨ok_priv (hp i hi), by rw [ea i hi]; unfold Keyproof.codePage; omega⟩)] at he
  simp at he
  subst he
  refine inv_store hs hI (fun x hx => ?_) (by simp [posOf]; omega) ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, fun r hr => ?_⟩ hvo ?_ ?_ ?_ (hR _) hr
    (by unfold sharedAt; rw [if_neg (show ¬ (0x15D < posOf (.main (o + 8))) by simp [posOf]; omega), if_neg (show ¬ (0x15D < posOf (.main o)) by simp [posOf]; omega)]) hk' rfl hsec
    (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simpa [posOf] using hpos)
  · rw [after_store8, memAt_of (by simp [posOf]; omega), hstk, hm']
    by_cases g : x.toNat < stkTop - 24 ∨ stkTop ≤ x.toNat
    · rw [stkOv_out _ _ g, mTb_succ8 _ _ (by omega)]
      split
      · rename_i h
        unfold wb; rw [hv]
      · rw [hI.mem x hx, memAt_of (by simp [posOf]; omega), stkOv_out _ _ g, hm]
    · have hn : ¬ (x - UInt64.ofNat (tbAddr t)).toNat < 8 := fun h => by
        have := (sub_toNat_lt (by rw [UInt64.toNat_ofNat']; omega)).mp h
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; unfold stkTop at g; omega
      rw [if_neg hn, hI.mem x hx, memAt_of (by simp [posOf]; omega)]
      exact stkOv_in _ _ _ (by omega)
  · obtain ⟨acc, hacc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hacc
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    have := hp j (List.mem_range.mp hj); unfold S.priv at this; simp at this; exact this.1.2
  · show s.rip + 8 = _; rw [hI.rip]; simp only [addrOf]; rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, u64_ofNat_add]; rfl
  · intro _; exact hI.rsp (by simp; omega)
  · intro _ _; exact hI.r15 (by simp [posOf]; omega) (by simp [posOf]; omega)


theorem a1_tbstoreP {p p' : Pt} {o len t : Nat} {ad : Keyproof.Addr} (ht : t < 2053) (hs : SF H s0) (hI : Inv H s0 p s)
    (hk : Known H (.run s) (.run s'))
    (hdec : ∀ f, decode (.ofNat (blobAt + o)) (ov f (codeAt o)) = some (.k (.mov .q (.mem ad) (.reg 0)), len))
    (hrip : addrOf p = blobAt + o) (hrip' : addrOf p' = blobAt + o + len)
    (hea : ∀ c : Keyproof.C, c.reg = s.reg → c.ea (s.rip + .ofNat len) ad = .ofNat (tbAddr t))
    (ho : o + 16 ≤ 0xFFE8) (hpo : 0x2B < posOf p ∧ posOf p ≤ 0x140) (hpo' : posOf p' = posOf p)
    (hd00 : depthOf p = 0) (hd0 : depthOf p' = 0) (hn0 : p' ≠ .main 0) (hvo : p'.valid = true)
    (hv : (s.reg 0).toNat = tbWord H.cpos (t + 1) (tbAddr t))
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
  have ea : ∀ i < 8, (UInt64.ofNat (tbAddr t) + UInt64.ofNat i).toNat = tbAddr t + i := fun i hi => by
    rw [u64_ofNat_add, UInt64.toNat_ofNat']; omega
  have hp : ∀ i < 8, s.priv (UInt64.ofNat (tbAddr t) + .ofNat i) = true := fun i hi =>
    priv_low hs hI (by omega) (by rw [ea i hi]; omega)
  exec_simp at he'
  rw [hea _ rfl, st_some (fun i hi => ⟨ok_priv (hp i hi), by rw [ea i hi]; unfold Keyproof.codePage; omega⟩)] at he'
  simp at he'
  subst he'
  refine inv_store hs hI (fun x hx => ?_) (by omega) ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, fun r hr => ?_⟩ hvo ?_ ?_ ?_ ?_ hr
    (by unfold sharedAt; rw [hpo']) hk' he hsec (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [hpo'])
  · rw [after_store8, memAt_of (by omega), hstk, hm']
    by_cases g : x.toNat < stkTop - 24 ∨ stkTop ≤ x.toNat
    · rw [stkOv_out _ _ g, mTb_succ8 _ _ (by omega)]
      split
      · rename_i h
        unfold wb; rw [hv]
      · rw [hI.mem x hx, memAt_of (by omega), stkOv_out _ _ g, hm]
    · have hn : ¬ (x - UInt64.ofNat (tbAddr t)).toNat < 8 := fun h => by
        have := (sub_toNat_lt (by rw [UInt64.toNat_ofNat']; omega)).mp h
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; unfold stkTop at g; omega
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
    rw [this, rspOf_eq (fun o => .inl (by rintro rfl; simp [posOf] at hpo)), rspOf_eq (fun o => .inl (by rintro rfl; simp [posOf] at hpo'; omega)), hd0, hd00]
  · intro _ _; exact hI.r15 (by omega) (by omega)
  · exact hR _ rfl rfl

theorem a1_00B7 (hs : SF H s0) (hI : Inv H s0 (.main 0x00B7) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x00BC) s' := by
  rstep (fun f => by rw [code_00B7]; exact dec_b_00B7 f)
theorem a1_00BC (hs : SF H s0) (hI : Inv H s0 (.main 0x00BC) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x00BF) s' := by
  rstep (fun f => by rw [code_00BC]; exact dec_b_00BC f)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', UInt64.toNat_or, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.or_lt_two_pow (by decide) (UInt64.toNat_lt _))]; rfl
theorem a1_00BF (hs : SF H s0) (hI : Inv H s0 (.main 0x00BF) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x00C7) s' := by
  have hR : s.reg 0 = 0x11023 ||| cbit H.cpos := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
  have hp : 2 ^ H.cpos < 2 ^ 52 := Nat.pow_lt_pow_right (by decide : 1 < 2) hs.cpos.2
  have hp2 : 2 ^ 32 ≤ 2 ^ H.cpos := Nat.pow_le_pow_right (by decide) hs.cpos.1
  refine a1_tbstore (t := 0) (by decide) hs hI hk (fun f => by rw [code_00BF]; exact dec_b_00BF f) (by decide) (by decide) rfl rfl
    (by simp) ?_ rfl rfl rfl (fun _ => by simp [RegsAt, mainRegs]) rfl rfl rfl
  rw [hR, UInt64.toNat_or, cbit, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 ^ H.cpos < 2 ^ 64)]
  rw [show (UInt64.toNat 0x11023) = 0x11023 from rfl, Nat.or_two_pow_eq_add_of_lt (by omega : 0x11023 < 2 ^ H.cpos)]
  simp [tbWord, tbAddr]

theorem a1_00C7 (hs : SF H s0) (hI : Inv H s0 (.main 0x00C7) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x00CC) s' := by
  rstep (fun f => by rw [code_00C7]; exact dec_b_00C7 f)
theorem a1_00CC (hs : SF H s0) (hI : Inv H s0 (.main 0x00CC) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x00CF) s' := by
  rstep (fun f => by rw [code_00CC]; exact dec_b_00CC f)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', UInt64.toNat_or, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.or_lt_two_pow (by decide) (UInt64.toNat_lt _))]; rfl
theorem a1_00CF (hs : SF H s0) (hI : Inv H s0 (.main 0x00CF) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x00D7) s' := by
  have hR : s.reg 0 = 0x12023 ||| cbit H.cpos := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
  have hp : 2 ^ H.cpos < 2 ^ 52 := Nat.pow_lt_pow_right (by decide : 1 < 2) hs.cpos.2
  have hp2 : 2 ^ 32 ≤ 2 ^ H.cpos := Nat.pow_le_pow_right (by decide) hs.cpos.1
  refine a1_tbstore (t := 1) (by decide) hs hI hk (fun f => by rw [code_00CF]; exact dec_b_00CF f) (by decide) (by decide) rfl rfl
    (by simp) ?_ rfl rfl rfl (fun _ => by simp [RegsAt, mainRegs]) rfl rfl rfl
  rw [hR, UInt64.toNat_or, cbit, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 ^ H.cpos < 2 ^ 64)]
  rw [show (UInt64.toNat 0x12023) = 0x12023 from rfl, Nat.or_two_pow_eq_add_of_lt (by omega : 0x12023 < 2 ^ H.cpos)]
  simp [tbWord, tbAddr]

theorem a1_00D7 (hs : SF H s0) (hI : Inv H s0 (.main 0x00D7) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x00DC) s' := by
  rstep (fun f => by rw [code_00D7]; exact dec_b_00D7 f)
theorem a1_00DC (hs : SF H s0) (hI : Inv H s0 (.main 0x00DC) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x00DF) s' := by
  rstep (fun f => by rw [code_00DC]; exact dec_b_00DC f)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', UInt64.toNat_or, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.or_lt_two_pow (by decide) (UInt64.toNat_lt _))]; rfl
theorem a1_00DF (hs : SF H s0) (hI : Inv H s0 (.main 0x00DF) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x00E7) s' := by
  have hR : s.reg 0 = 0x13023 ||| cbit H.cpos := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
  have hp : 2 ^ H.cpos < 2 ^ 52 := Nat.pow_lt_pow_right (by decide : 1 < 2) hs.cpos.2
  have hp2 : 2 ^ 32 ≤ 2 ^ H.cpos := Nat.pow_le_pow_right (by decide) hs.cpos.1
  refine a1_tbstore (t := 2) (by decide) hs hI hk (fun f => by rw [code_00DF]; exact dec_b_00DF f) (by decide) (by decide) rfl rfl
    (by simp) ?_ rfl rfl rfl (fun _ => by simp [RegsAt, mainRegs]) rfl rfl rfl
  rw [hR, UInt64.toNat_or, cbit, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 ^ H.cpos < 2 ^ 64)]
  rw [show (UInt64.toNat 0x13023) = 0x13023 from rfl, Nat.or_two_pow_eq_add_of_lt (by omega : 0x13023 < 2 ^ H.cpos)]
  simp [tbWord, tbAddr]

theorem a1_00E7 (hs : SF H s0) (hI : Inv H s0 (.main 0x00E7) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x00EC) s' := by
  rstep (fun f => by rw [code_00E7]; exact dec_b_00E7 f)
theorem a1_00EC (hs : SF H s0) (hI : Inv H s0 (.main 0x00EC) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x00EF) s' := by
  rstep (fun f => by rw [code_00EC]; exact dec_b_00EC f)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', UInt64.toNat_or, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.or_lt_two_pow (by decide) (UInt64.toNat_lt _))]; rfl
theorem a1_00EF (hs : SF H s0) (hI : Inv H s0 (.main 0x00EF) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x00F7) s' := by
  have hR : s.reg 0 = 0x14023 ||| cbit H.cpos := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
  have hp : 2 ^ H.cpos < 2 ^ 52 := Nat.pow_lt_pow_right (by decide : 1 < 2) hs.cpos.2
  have hp2 : 2 ^ 32 ≤ 2 ^ H.cpos := Nat.pow_le_pow_right (by decide) hs.cpos.1
  refine a1_tbstore (t := 3) (by decide) hs hI hk (fun f => by rw [code_00EF]; exact dec_b_00EF f) (by decide) (by decide) rfl rfl
    (by simp) ?_ rfl rfl rfl (fun _ => by simp [RegsAt, mainRegs]) rfl rfl rfl
  rw [hR, UInt64.toNat_or, cbit, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 ^ H.cpos < 2 ^ 64)]
  rw [show (UInt64.toNat 0x14023) = 0x14023 from rfl, Nat.or_two_pow_eq_add_of_lt (by omega : 0x14023 < 2 ^ H.cpos)]
  simp [tbWord, tbAddr]

theorem a1_00F7 (hs : SF H s0) (hI : Inv H s0 (.main 0x00F7) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x00FC) s' := by
  rstep (fun f => by rw [code_00F7]; exact dec_b_00F7 f)
theorem a1_00FC (hs : SF H s0) (hI : Inv H s0 (.main 0x00FC) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x00FF) s' := by
  rstep (fun f => by rw [code_00FC]; exact dec_b_00FC f)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', UInt64.toNat_or, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.or_lt_two_pow (by decide) (UInt64.toNat_lt _))]; rfl
theorem a1_00FF (hs : SF H s0) (hI : Inv H s0 (.main 0x00FF) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x0107) s' := by
  have hR : s.reg 0 = 0x15023 ||| cbit H.cpos := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
  have hp : 2 ^ H.cpos < 2 ^ 52 := Nat.pow_lt_pow_right (by decide : 1 < 2) hs.cpos.2
  have hp2 : 2 ^ 32 ≤ 2 ^ H.cpos := Nat.pow_le_pow_right (by decide) hs.cpos.1
  refine a1_tbstore (t := 4) (by decide) hs hI hk (fun f => by rw [code_00FF]; exact dec_b_00FF f) (by decide) (by decide) rfl rfl
    (by simp) ?_ rfl rfl rfl (fun _ => by simp [RegsAt, mainRegs]) rfl rfl rfl
  rw [hR, UInt64.toNat_or, cbit, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 ^ H.cpos < 2 ^ 64)]
  rw [show (UInt64.toNat 0x15023) = 0x15023 from rfl, Nat.or_two_pow_eq_add_of_lt (by omega : 0x15023 < 2 ^ H.cpos)]
  simp [tbWord, tbAddr]


theorem a1_0107 (hs : SF H s0) (hI : Inv H s0 (.main 0x107) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x10C) s' := by
  rstep (fun f => by rw [code_0107]; exact dec_b_0107 f)
theorem a1_010C (hs : SF H s0) (hI : Inv H s0 (.main 0x10C) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x111) s' := by
  rstep (fun f => by rw [code_010C]; exact dec_b_010C f)
theorem a1_0111 (hs : SF H s0) (hI : Inv H s0 (.main 0x111) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x114) s' := by
  rstep (fun f => by rw [code_0111]; exact dec_b_0111 f)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', UInt64.toNat_or, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.or_lt_two_pow (by decide) (UInt64.toNat_lt _))]; rfl
theorem a1_0114 (hs : SF H s0) (hI : Inv H s0 (.main 0x114) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.pd 0 0x119) s' := by
  rstep (fun f => by rw [code_0114]; exact dec_b_0114 f)
  have hp : 2 ^ H.cpos < 2 ^ 52 := Nat.pow_lt_pow_right (by decide : 1 < 2) hs.cpos.2
  have hp2 : 2 ^ 32 ≤ 2 ^ H.cpos := Nat.pow_le_pow_right (by decide) hs.cpos.1
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_add, cbit, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 ^ H.cpos < 2 ^ 64)]
  rw [show (UInt64.toNat 227) = 227 from rfl, Nat.or_two_pow_eq_add_of_lt (by omega : 227 < 2 ^ H.cpos)]
  omega


/-- The PD loop: entry `j` stored. -/
theorem a1_pd_119 (hs : SF H s0) {j : Nat} (hj : j < 2048) (hI : Inv H s0 (.pd j 0x119) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.pd j 0x11C) s' := by
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h7, h0, h1, -⟩ := hR
  simp (config := { decide := true }) only [if_false, Nat.add_zero] at h7 h0 h1
  have hp : 2 ^ H.cpos < 2 ^ 52 := Nat.pow_lt_pow_right (by decide : 1 < 2) hs.cpos.2
  refine a1_tbstoreP (t := 5 + j) (o := 0x119) (len := 3) (ad := ⟨some 7, none, 0, false⟩) (by omega) hs hI hk
    (fun f => by rw [code_0119]; exact dec_b_0119 f) rfl rfl
    (fun c hc => by
      simp only [Keyproof.C.ea, hc, h7, Bool.false_eq_true, ite_false]
      simp only [tbAddr, show ¬ (5 + j = 0) by omega, show ¬ (5 + j ≤ 4) by omega, show 5 + j ≤ 2052 by omega, if_false, if_true]
      apply UInt64.toNat_inj.mp; simp)
    (by decide) (by simp [posOf]) rfl rfl rfl (by simp) (by simp [Pt.valid, pdOffs]; omega) ?_ rfl ?_ ?_ ?_ rfl rfl rfl rfl
  · rw [h0, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    simp only [tbWord, tbAddr, show ¬ (5 + j = 0) by omega, show ¬ (5 + j ≤ 4) by omega, show 5 + j ≤ 2052 by omega, if_false, if_true]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp only [show (0x12000 + 8 * (5 + j - 5) - 0x12000) / 8 = j by omega]
    rw [if_pos (by omega), show tbPatched (5 + j + 1) j = false by unfold tbPatched; simp; omega]
    simp
  · show mTb _ _ (5 + j + (if 0x119 < 0x119 then 1 else 0)) = _; rfl
  · show mTb _ _ (5 + j + (if 0x119 < 0x11C then 1 else 0)) = _; rfl
  · intro s1 hr hf
    simp only [RegsAt, hr]
    simp (config := { decide := true }) only [if_false, Nat.add_zero]
    exact ⟨h7, h0, h1, fun h => h.elim⟩


end Shim.Proof
