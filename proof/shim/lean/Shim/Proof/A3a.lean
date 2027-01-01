import Shim.Proof.A1i

/-! # A3: step 5 after LIDT (0x178 .. 0x1DA): the four TAKEs' calls, the message's, `WIPE-END`, the jump to the last step -/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

variable {H : Hw} {s0 s s' : S}

/-- A CALL from step 5's straight-line code to a routine's first point `q`. -/
theorem a3_call {o : Nat} {q : Pt} {tgt : UInt64} (hs : SF H s0) (hI : Inv H s0 (.main o) s) (hk : Known H (.run s) (.run s'))
    (hdec : ∀ f, decode (.ofNat (blobAt + o)) (ov f (codeAt o)) = some (.k (.call tgt), 5))
    (ho : o + 16 ≤ 0xFFE8) (hpo : 0x170 < o ∧ o ≤ 0x1DA) (hq : q.valid = true) (htgt : tgt = .ofNat (addrOf q))
    (hdq : depthOf q = 1) (hposq : posOf q = o) (hq0 : q ≠ .main 0)
    (hstk : stkAt q = (blobAt + o + 5, (stkAt (.main o)).2.1, (stkAt (.main o)).2.2))
    (hph : phaseMem H.cpos s0.st.mem q = phaseMem H.cpos s0.st.mem (.main o))
    (hmq : memAt H.cpos q s0.st.mem = stkOv (stkAt q) (phaseMem H.cpos s0.st.mem q))
    (hR : ∀ s1 : S, s1.reg 6 = s.reg 6 → s1.reg 12 = s.reg 12 → s1.reg 13 = s.reg 13 → s1.reg 0 = s.reg 0 →
      s1.reg 2 = s.reg 2 → s1.fl = s.fl → RegsAt H s0 q s1)
    (hr : rmpAt q s0.st.rmp = rmpAt (.main o) s0.st.rmp) (hk' : kOf q = kOf (.main o)) (he : extraAt q = [])
    (hsec : secAt q = secAt (.main o)) (hsh : sharedAt q s0.st.shared = sharedAt (.main o) s0.st.shared) :
    Inv H s0 q s' := by
  have hd := decode_main hs hI (by simp [posOf]; omega) hI.rip ho hdec
  have he' := known_exec hd (by intro q; simp) hk
  have h4 : s.reg 4 = 0x1010000 := hI.rsp (by simp; omega)
  have hrip : s.rip = .ofNat (blobAt + o) := hI.rip
  have ea : ∀ i < 8, (s.reg 4 - 8 + UInt64.ofNat i).toNat = 0x100FFF8 + i := fun i hi => by
    rw [h4]; simp; omega
  have hp : ∀ i < 8, s.priv (s.reg 4 - 8 + .ofNat i) = true := fun i hi =>
    priv_blob hs hI (by rw [ea i hi]; unfold blobAt; omega) (by rw [ea i hi]; unfold blobAt; omega)
  exec_simp at he'
  rw [st_some (fun i hi => ⟨ok_priv (hp i hi), by rw [ea i hi]; unfold Keyproof.codePage; omega⟩)] at he'
  simp at he'
  subst he'
  have hripn : (s.rip.toNat + 5) % 18446744073709551616 = blobAt + o + 5 := by
    rw [hrip, UInt64.toNat_ofNat']; unfold blobAt at *; omega
  have ha : s.reg 4 - 8 = UInt64.ofNat (stkTop - 8) := by rw [h4]; rfl
  refine inv_store hs hI (fun x hx => ?_) (by omega) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, fun r hr => ?_⟩ hq ?_ ?_ ?_ ?_ hr hsh hk' (by rw [he]; rfl) hsec (intr_keep hs hI rfl) (df_keep hs hI rfl)
    (by simp [hposq, posOf])
  · rw [after_store8, ha, hmq, hstk, hph, stkOv_w1 (stkAt (.main o)).1, hripn]
    split
    · rfl
    · rw [hI.mem x hx, memAt_of (by simp [posOf]; omega)]
  · simp at hr; obtain ⟨i, hi, rfl⟩ := hr
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    rw [ha]; simp only
    have : s.st.shared (UInt64.ofNat (stkTop - 8) + UInt64.ofNat i) = false := by
      have := hp i hi; rw [ha] at this; unfold S.priv at this; simp at this; exact this.1.2
    exact this
  · exact htgt
  · intro _; rw [rspOf_eq (fun o => .inl (by rintro rfl; simp [depthOf] at hdq))]; simp [hdq, h4]; rfl
  · intro _ _; exact hI.r15 (by simp [posOf]; omega) (by simp [posOf]; omega)
  · exact hR _ (by simp) (by simp) (by simp) (by simp) (by simp) rfl

theorem a3_0178 (hs : SF H s0) (hI : Inv H s0 (.main 0x178) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x17E) s' := by
  rstep (fun f => by rw [code_0178]; exact dec_b_0178 f)
theorem a3_017E (hs : SF H s0) (hI : Inv H s0 (.main 0x17E) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x184) s' := by
  rstep (fun f => by rw [code_017E]; exact dec_b_017E f)
theorem a3_0189 (hs : SF H s0) (hI : Inv H s0 (.main 0x189) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x18F) s' := by
  rstep (fun f => by rw [code_0189]; exact dec_b_0189 f)
theorem a3_018F (hs : SF H s0) (hI : Inv H s0 (.main 0x18F) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x195) s' := by
  rstep (fun f => by rw [code_018F]; exact dec_b_018F f)
theorem a3_019A (hs : SF H s0) (hI : Inv H s0 (.main 0x19A) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x1A0) s' := by
  rstep (fun f => by rw [code_019A]; exact dec_b_019A f)
theorem a3_01A0 (hs : SF H s0) (hI : Inv H s0 (.main 0x1A0) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x1A6) s' := by
  rstep (fun f => by rw [code_01A0]; exact dec_b_01A0 f)
theorem a3_01AB (hs : SF H s0) (hI : Inv H s0 (.main 0x1AB) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x1B1) s' := by
  rstep (fun f => by rw [code_01AB]; exact dec_b_01AB f)
theorem a3_01B1 (hs : SF H s0) (hI : Inv H s0 (.main 0x1B1) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x1B7) s' := by
  rstep (fun f => by rw [code_01B1]; exact dec_b_01B1 f)
theorem a3_01BC (hs : SF H s0) (hI : Inv H s0 (.main 0x1BC) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x1C3) s' := by
  rstep (fun f => by rw [code_01BC]; exact dec_b_01BC f)
  simp only [Keyproof.C.ea, ite_true]; rw [hI.rip]; decide
theorem a3_01C8 (hs : SF H s0) (hI : Inv H s0 (.main 0x1C8) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x1CD) s' := by
  rstep (fun f => by rw [code_01C8]; exact dec_b_01C8 f)
theorem a3_01D5 (hs : SF H s0) (hI : Inv H s0 (.main 0x1D5) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x1DA) s' := by
  rstep (fun f => by rw [code_01D5]; exact dec_b_01D5 f)

theorem a3_0184 (hs : SF H s0) (hI : Inv H s0 (.main 0x184) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.take .r1 0 0x1DC) s' := by
  have hR := hI.regs; simp [RegsAt, mainRegs] at hR
  refine a3_call hs hI hk (fun f => by rw [code_0184]; exact dec_b_0184 f) (by decide) (by decide) (by decide) rfl rfl rfl (by simp)
    rfl ?_ rfl ?_ ?_ rfl rfl rfl (by simp [sharedAt, posOf, TakeC.at])
  · show mT5 _ _ .r1 0 = m4 _ _; simp [mT5, mR1, zr]
  · intro s1 h6 h12 h13 h0 h2 hf; simp [RegsAt, h12, h13, hR, TakeC.lo, TakeC.hi]
  · funext g; simp [rmpAt, vAt, takes, TakeC.rank]

theorem a3_0195 (hs : SF H s0) (hI : Inv H s0 (.main 0x195) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.take .r2 0 0x1DC) s' := by
  have hR := hI.regs; simp [RegsAt, mainRegs] at hR
  refine a3_call hs hI hk (fun f => by rw [code_0195]; exact dec_b_0195 f) (by decide) (by decide) (by decide) rfl rfl rfl (by simp)
    rfl ?_ rfl ?_ ?_ rfl rfl rfl (by simp [sharedAt, posOf, TakeC.at])
  · show mT5 _ _ .r2 0 = _; simp [mT5, mR2, zr]; simp (config := { decide := true }) only [phaseMem, mainMem, mT5, if_true, if_false]
  · intro s1 h6 h12 h13 h0 h2 hf; simp [RegsAt, h12, h13, hR, TakeC.lo, TakeC.hi]
  · funext g; simp [rmpAt, vAt, takes, TakeC.rank]

theorem a3_01A6 (hs : SF H s0) (hI : Inv H s0 (.main 0x1A6) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.take .r3 0 0x1DC) s' := by
  have hR := hI.regs; simp [RegsAt, mainRegs] at hR
  refine a3_call hs hI hk (fun f => by rw [code_01A6]; exact dec_b_01A6 f) (by decide) (by decide) (by decide) rfl rfl rfl (by simp)
    rfl ?_ rfl ?_ ?_ rfl rfl rfl (by simp [sharedAt, posOf, TakeC.at])
  · show mT5 _ _ .r3 0 = _; simp [mT5, mR3, zr]; simp (config := { decide := true }) only [phaseMem, mainMem, mT5, if_true, if_false]
  · intro s1 h6 h12 h13 h0 h2 hf; simp [RegsAt, h12, h13, hR, TakeC.lo, TakeC.hi]
  · funext g; simp [rmpAt, vAt, takes, TakeC.rank]

theorem a3_01B7 (hs : SF H s0) (hI : Inv H s0 (.main 0x1B7) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.take .r4 0 0x1DC) s' := by
  have hR := hI.regs; simp [RegsAt, mainRegs] at hR
  refine a3_call hs hI hk (fun f => by rw [code_01B7]; exact dec_b_01B7 f) (by decide) (by decide) (by decide) rfl rfl rfl (by simp)
    rfl ?_ rfl ?_ ?_ rfl rfl rfl (by simp [sharedAt, posOf, TakeC.at])
  · show mT5 _ _ .r4 0 = _; simp [mT5, mR4, zr]; simp (config := { decide := true }) only [phaseMem, mainMem, mT5, if_true, if_false]
  · intro s1 h6 h12 h13 h0 h2 hf; simp [RegsAt, h12, h13, hR, TakeC.lo, TakeC.hi]
  · funext g; simp [rmpAt, vAt, takes, TakeC.rank]

theorem a3_01C3 (hs : SF H s0) (hI : Inv H s0 (.main 0x1C3) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.puts 0 0x29BC) s' := by
  have hR := hI.regs; simp [RegsAt, mainRegs] at hR
  refine a3_call hs hI hk (fun f => by rw [code_01C3]; exact dec_b_01C3 f) (by decide) (by decide) (by decide) rfl rfl rfl (by simp)
    rfl ?_ rfl ?_ ?_ rfl rfl rfl (by simp [sharedAt, posOf])
  · simp (config := { decide := true }) only [phaseMem, mainMem, if_true, if_false]
  · intro s1 h6 h12 h13 h0 h2 hf; simp [RegsAt, h6, hR]
  · funext g; simp [rmpAt, vAt, takes, TakeC.rank]

/-- `WIPE-END` set to the end of RAM: from here on STOP zeroes all of RAM from 1 MB. -/
theorem a3_01CD (hs : SF H s0) (hI : Inv H s0 (.main 0x1CD) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x1D5) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_01CD]; exact dec_b_01CD f)
  have he := known_exec hd (by intro q; simp) hk
  have h0 : s.reg 0 = .ofNat ramEnd := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
  have ea : ∀ i < 8, (UInt64.ofNat wipeEndAt + UInt64.ofNat i).toNat = wipeEndAt + i := fun i hi => by
    rw [u64_ofNat_add, UInt64.toNat_ofNat']; unfold wipeEndAt low; omega
  have hp : ∀ i < 8, s.priv (UInt64.ofNat wipeEndAt + .ofNat i) = true := fun i hi =>
    priv_low hs hI (by simp [posOf]) (by rw [ea i hi]; unfold wipeEndAt low; omega)
  exec_simp at he
  have hea : ∀ c : Keyproof.C, c.ea (s.rip + 8) ⟨none, none, 104984, false⟩ = UInt64.ofNat wipeEndAt := fun c => by
    simp [Keyproof.C.ea]; rfl
  rw [hea, st_some (fun i hi => ⟨ok_priv (hp i hi), by rw [ea i hi]; unfold Keyproof.codePage wipeEndAt low; omega⟩)] at he
  simp at he
  subst he
  have hA : (UInt64.ofNat wipeEndAt).toNat = wipeEndAt := by rw [UInt64.toNat_ofNat']; unfold wipeEndAt low; omega
  refine inv_store hs hI (fun x hx => ?_) (by simp [posOf]) ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, fun r hr => ?_⟩ (by simp [Pt.valid, mainOffs]) ?_ ?_ ?_
    (by simp [RegsAt, mainRegs]) (by funext g; simp [rmpAt, vAt, takes, TakeC.rank]) (by simp [sharedAt, posOf]) rfl rfl
    (by simp [secAt, posOf]) (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
  · rw [after_store8, memAt_of (by simp [posOf])]
    simp (config := { decide := true }) only [stkAt, phaseMem, mainMem, if_true, if_false]
    by_cases g : (x - UInt64.ofNat wipeEndAt).toNat < 8
    · rw [if_pos g]
      have h' := (sub_toNat_lt (by rw [hA]; unfold wipeEndAt low; omega)).mp g
      rw [hA] at h'
      rw [stkOv_out _ _ (by unfold stkTop wipeEndAt low at *; omega), mW, ovl_in (by omega), sub_toNat_eq (by rw [hA]; omega), hA,
        h0, UInt64.toNat_ofNat']
      rfl
    · rw [if_neg g, hI.mem x hx, memAt_of (by simp [posOf])]
      simp (config := { decide := true }) only [stkAt, phaseMem, mainMem, if_true, if_false]
      have g' : ¬ (wipeEndAt ≤ x.toNat ∧ x.toNat < wipeEndAt + 8) := fun h =>
        g ((sub_toNat_lt (by rw [hA]; unfold wipeEndAt low; omega)).mpr (by rw [hA]; exact h))
      by_cases gs : x.toNat < stkTop - 24 ∨ stkTop ≤ x.toNat
      · rw [stkOv_out _ _ gs, stkOv_out _ _ gs, mW, ovl_out (by omega)]
      · exact stkOv_in _ _ _ (by omega)
  · obtain ⟨acc, hacc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hacc
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    have := hp j (List.mem_range.mp hj); unfold S.priv at this; simp at this; exact this.1.2
  · show s.rip + _ = _; rw [hI.rip]; simp only [addrOf]; rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, u64_ofNat_add]
  · intro _; exact hI.rsp (by simp)
  · intro _ _; exact hI.r15 (by simp [posOf]) (by simp [posOf])

/-- JMP RAX: to the last step, in low RAM. -/
theorem a3_01DA (hs : SF H s0) (hI : Inv H s0 (.main 0x1DA) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.tail 0x9000) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_01DA]; exact dec_b_01DA f)
  have he := known_exec hd (by intro q; simp) hk
  have h0 : s.reg 0 = 0x20000 := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
  simp only [exec, Option.some.injEq] at he
  subst he
  refine inv_reg hI ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨[], by simp, by simp⟩
    (by simp [Pt.valid, tailOffs]) ?_ (fun _ => by simpa [depthOf] using hI.rsp (by simp)) (fun _ h => by simp [posOf] at h)
    (by simp [RegsAt, tailRegs]) ?_ (by funext g; simp [rmpAt, vAt, takes, TakeC.rank]) (by simp [sharedAt, posOf]) rfl rfl
    (by simp [secAt, posOf]) (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
  · simp [addrOf, h0, low]
  · simp (config := { decide := true }) only [memAt, phaseMem, stkAt, mainMem, mE, if_true, if_false]

end Shim.Proof
