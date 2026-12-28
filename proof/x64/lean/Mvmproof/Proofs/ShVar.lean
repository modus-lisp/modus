import Mvmproof.Proofs.MulDiv

/-!
# Shifts by a register: `shlv sarv`

R13 and RCX are saved; Vs goes into R13 and the count into RCX, which is untagged; the shift is by CL, whose low six bits count.
RCX is back before Vd is written, so Vd, Vs and Vc may be any vregs.

The interpreter shifts the untagged value by the whole count.  For a count of 0 to 63 `:shlv` is the same; `:sarv` leaves the bit
shifted into the tag, which the compiler clears (`compile-ash`), where the interpreter leaves 0.
-/

namespace Mvmproof
variable [Gca]

theorem decode_shCl (here : Nat) (rest : List UInt8) (k : Sh) :
    decode here ([rexW 0 13, 0xD3, modrm 3 k.ext 13] ++ rest) = some (.shCl k 13, 3) := by
  cases k <;> rfl

theorem seg_shCl (k : Sh) : Seg [rexW 0 13, 0xD3, modrm 3 k.ext 13]
    (fun m m' => m'.reg = upd m.reg 13 (k.val (m.reg 13) (m.reg 1 &&& 0xFF)) ∧ m'.mem = m.mem) :=
  Seg.one (fun h r => decode_shCl h r k) (fun m => ⟨_, .shCl (zf := m.zf) (sf := m.sf) (cf := m.cf) (of := m.of)⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)

theorem and_ff_63 (w : UInt64) : w &&& 0xFF &&& 63 = w &&& 63 := by rw [UInt64.and_assoc]; rfl

theorem cnt_lt (w : UInt64) : cntW w < 64 := by
  unfold cntW; rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem shl_cl (w c : UInt64) : Sh.val .shl w (sarW c 1 &&& 0xFF) = shlW w (cntW c) := by
  simp only [Sh.val, shlW, cnt_lt, ↓reduceIte, and_ff_63]
  unfold cntW; rw [Nat.toUInt64, UInt64.ofNat_toNat]

theorem sar_cl (w c : UInt64) : Sh.val .sar w (sarW c 1 &&& 0xFF) = sarW w (cntW c) := by
  have e : sarW w (cntW c) = (w.toInt64 >>> (cntW c).toUInt64.toInt64).toUInt64 := by
    rw [sarW, Nat.min_eq_left (by have := cnt_lt c; omega)]
  rw [e, cntW, Nat.toUInt64, UInt64.ofNat_toNat]
  simp only [Sh.val, and_ff_63]

theorem shv_impl {o : Op} {d a c : Nat} (hd : okReg d) (ha : okReg a) (hc : okReg c) (k : Sh) {f : UInt64 → UInt64 → UInt64}
    (hf : ∀ w c, k.val w (sarW c 1 &&& 0xFF) = f w c) (he : emit o = shvT k.ext d a c)
    (hs : ∀ s, step s o = .next (s.set d (f (s.reg a) (s.reg c))).clobber) : Impl (clob d) o := by
  unfold Impl; rw [he]; unfold shvT
  have h13 : R16 13 := by decide
  have h1 : R16 1 := by decide
  refine ((((((((seg_push h13).seq (seg_push h1)).seq (seg_loadV h13)).seq (seg_loadV h1)).seq
    (seg_shImm .sar h1 (by decide))).seq (seg_shCl k)).seq (seg_pop h1 (by decide))).seq (seg_storeV h13)).seq
    (seg_pop h13 (by decide)) |>.mono ?_
  rintro m mI ⟨mH, ⟨mG, ⟨mF, ⟨mE, ⟨mD, ⟨mC, ⟨mB, ⟨mA, hA, hB⟩, hC⟩, hD⟩, hE⟩, hF⟩, hG⟩, hH⟩, hI⟩ s s' hst hrep hso
  rw [hs, Res.next.injEq] at hst; subst hst
  have va : vget m a = s.reg a := hrep.1 a ha rfl
  have vc : vget m c = s.reg c := hrep.1 c hc rfl
  have rA : mA.reg = upd m.reg 4 (m.reg 4 - 8) := by rw [hA]
  have memA : mA.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13) := by rw [hA]
  have rB : mB.reg = upd m.reg 4 (m.reg 4 - 16) := by rw [hB]; dsimp only; rw [rA, upd_upd, upd_eq, sub8_8]
  have memB : mB.mem = write64 (write64 m.mem (m.reg 4 - 8) (m.reg 13)) (m.reg 4 - 16) (m.reg 1) := by
    rw [hB]; dsimp only; rw [memA, rA, upd_eq, sub8_8, upd_ne (by decide)]
  have wB : StackW m mB := .inr (.inr ⟨_, _, memB⟩)
  have get : ∀ v, okReg v → vget mB v = vget m v := fun v hv => by
    rw [vget_sw hso (by rw [rB, upd_ne (by decide)]) wB hv]
    unfold vget; split
    · rename_i p hp; show mB.reg p = _; rw [rB, upd_ne (phys_ne hp).1]
    · unfold vslot; show read64 m.mem (mB.reg 5 + _) = _; rw [rB, upd_ne (by decide)]
  obtain ⟨rC, memC, -⟩ := hC
  obtain ⟨rD, memD, -⟩ := hD
  obtain ⟨rE, memE⟩ := hE
  obtain ⟨rF, memF⟩ := hF
  have cC : vget mC c = vget m c := by
    rw [← get c hc]; unfold vget; split
    · rename_i p hp; rw [rC, upd_ne (phys_ne hp).2.2]
    · unfold vslot; rw [rC, upd_ne (by decide), memC]
  have rF' : mF.reg = upd (upd (upd m.reg 4 (m.reg 4 - 16)) 13 (f (s.reg a) (s.reg c))) 1 (sarW (s.reg c) 1) := by
    have e1 : mE.reg 1 = sarW (s.reg c) 1 := by rw [rE, upd_eq, rD, upd_eq, cC, vc]; exact sar1 _
    have e13 : mE.reg 13 = s.reg a := by rw [rE, upd_ne (by decide), rD, upd_ne (by decide), rC, upd_eq, get a ha, va]
    rw [rF, e1, e13, hf]
    funext q
    by_cases q1 : q = 1
    · subst q1; rw [upd_ne (by decide), upd_eq, e1]
    by_cases q13 : q = 13
    · subst q13; rw [upd_eq, upd_ne q1, upd_eq]
    · rw [upd_ne q13, upd_ne q1, upd_ne q13, rE, upd_ne q1, rD, upd_ne q1, rC, upd_ne q13, rB]
  have memF' : mF.mem = mB.mem := by rw [memF, memE, memD, memC]
  have rG : mG.reg = upd (upd m.reg 4 (m.reg 4 - 8)) 13 (f (s.reg a) (s.reg c)) := by
    rw [hG]; dsimp only
    rw [rF', memF', memB, upd_ne (by decide), upd_ne (by decide), upd_eq, read64_write64, sub16_8]
    funext q
    by_cases q1 : q = 1
    · subst q1; rw [upd_eq, upd_ne (by decide), upd_ne (by decide)]
    by_cases q4 : q = 4
    · subst q4; rw [upd_ne (by decide), upd_eq, upd_ne (by decide), upd_eq]
    by_cases q13 : q = 13
    · subst q13; rw [upd_ne q1, upd_ne q4, upd_ne q1, upd_eq, upd_eq]
    · rw [upd_ne q1, upd_ne q4, upd_ne q1, upd_ne q13, upd_ne q4, upd_ne q13, upd_ne q4]
  have memG : mG.mem = mB.mem := by rw [hG]; exact memF'
  have old : read64 mB.mem (m.reg 4 - 8) = m.reg 13 := by
    rw [memB, read64_write64_dj _ _ (dj16_8 _), read64_write64]
  have rI : mI.reg = upd (upd mH.reg 4 (mH.reg 4 + 8)) 13 (read64 mH.mem (mH.reg 4)) := by rw [hI]
  have memI : mI.mem = mH.mem := by rw [hI]
  -- the state that is as `m` but for the two words pushed
  have v0 : VRep (fun _ => false) s { m with mem := mB.mem } :=
    vrep_congr hrep.1 fun v hv => vget_sw (m' := { m with mem := mB.mem }) hso rfl wB hv
  have fr0 : Frame m { m with mem := mB.mem } := Frame.stackw rfl rfl rfl wB
  have flags : FlagsOk (s.set d (f (s.reg a) (s.reg c))).clobber mI := by
    unfold FlagsOk
    exact ⟨fun c hc => by simp [S.clobber] at hc, fun v hv' => by simp [S.clobber] at hv'⟩
  obtain ⟨hsome, hnone⟩ := hH
  cases hpd : phys d with
  | some q =>
    obtain ⟨rH, memH⟩ := hsome q hpd
    obtain ⟨n4, n5, n13⟩ := phys_ne hpd
    have hr : mI.reg = upd m.reg q (f (s.reg a) (s.reg c)) := by
      have h4 : mH.reg 4 = m.reg 4 - 8 := by rw [rH, upd_ne (Ne.symm n4), rG, upd_ne (by decide), upd_eq]
      rw [rI, h4, memH, memG, UInt64.sub_add_cancel, old, rH, rG, show upd (upd m.reg 4 (m.reg 4 - 8)) 13 (f (s.reg a) (s.reg c)) 13 = _ from upd_eq ..]
      funext p
      by_cases p13 : p = 13
      · subst p13; rw [upd_eq, upd_ne (Ne.symm n13)]
      by_cases p4 : p = 4
      · subst p4; rw [upd_ne (by decide), upd_eq, upd_ne (Ne.symm n4)]
      rw [upd_ne p13, upd_ne p4]
      by_cases pq : p = q
      · subst pq; rw [upd_eq, upd_eq]
      · rw [upd_ne pq, upd_ne pq, upd_ne p13, upd_ne p4]
    have hm : mI.mem = mB.mem := by rw [memI, memH, memG]
    exact ⟨vrep_mono (vrep_reg v0 hpd hr hm) fun _ _ => rfl, flags, fr0.trans (Frame.reg (phys_ne hpd) hr hm)⟩
  | none =>
    have hds := phys_none hd hpd
    obtain ⟨rH, memH⟩ := hnone hpd
    have sl : vslot mG d = vslot m d := by unfold vslot; rw [rG, upd_ne (by decide), upd_ne (by decide)]
    have hm : mI.mem = write64 mB.mem (vslot m d) (f (s.reg a) (s.reg c)) := by rw [memI, memH, memG, sl, rG, upd_eq]
    have dj : Dj (vslot m d) (m.reg 4 - 8) := (hso d hds).1.symm
    have hr : mI.reg = m.reg := by
      have h4 : mH.reg 4 = m.reg 4 - 8 := by rw [rH, rG, upd_ne (by decide), upd_eq]
      rw [rI, h4, memH, memG, UInt64.sub_add_cancel, sl, read64_write64_dj _ _ dj, old, rH, rG]
      funext p
      by_cases p13 : p = 13
      · subst p13; rw [upd_eq]
      by_cases p4 : p = 4
      · subst p4; rw [upd_ne (by decide), upd_eq]
      · rw [upd_ne p13, upd_ne p4, upd_ne p13, upd_ne p4]
    exact ⟨vrep_mono (vrep_slot v0 hds hr hm) fun _ _ => rfl, flags, fr0.trans (Frame.slot hds hr hm)⟩

theorem shlv_impl {d a c : Nat} (hd : okReg d) (ha : okReg a) (hc : okReg c) : Impl (clob d) (.shlv d a c) :=
  shv_impl hd ha hc .shl shl_cl rfl fun _ => rfl

theorem sarv_impl {d a c : Nat} (hd : okReg d) (ha : okReg a) (hc : okReg c) : Impl (clob d) (.sarv d a c) :=
  shv_impl hd ha hc .sar sar_cl rfl fun _ => rfl

end Mvmproof
