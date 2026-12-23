import Mvmproof.Proofs.Store
import Mvmproof.Proofs.MulDiv
import Mvmproof.Proofs.Bitmap

/-!
# Byte vectors: `u8-ref u8-set`

The byte's address less 7 is built in RAX: the index halved (it is a fixnum), plus the object.
An object in RAX (VR) is kept there and the halved index comes in through R13, saved
(`emit-x64-index-vr-array`).  `u8-ref` is `movzx eax, byte [rax + 7]`, `add rax, rax` (the tag),
then the move to Vd; `u8-set` halves the value into R13 (saved) and stores its low byte.  A value
in RAX is taken into R13 before RAX becomes the address.
-/

namespace Mvmproof

/-- The word below RSP is clear of every spill slot: what one push needs. -/
def Room8 (m : X) : Prop := ∀ v, spilled v = true → Dj (m.reg 4 - 8) (vslot m v)

/-- Memory is unchanged, or one word was pushed below RSP. -/
def Push1 (m m' : X) : Prop := m'.mem = m.mem ∨ ∃ w, m'.mem = write64 m.mem (m.reg 4 - 8) w

theorem Push1.stackW {m m' : X} (h : Push1 m m') : StackW m m' := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (.inl h)

theorem fetch_movzx0 (here : Nat) (rest : List UInt8) :
    fetch here ([0x0F, 0xB6, 0x40, 0x07] ++ rest) = some (.loadZ 1 0 0 (sx8 7), 4) := rfl

theorem fetch_st8 (here : Nat) (rest : List UInt8) :
    fetch here ([0x44, 0x88, 0x68, 0x07] ++ rest) = some (.storeN 1 0 (sx8 7) 13, 4) := rfl

theorem seg_movzx0 : Seg [0x0F, 0xB6, 0x40, 0x07] (fun m m' =>
    m'.reg = upd m.reg 0 (readZ m.mem (m.reg 0 + sx8 7) 1) ∧ m'.mem = m.mem) :=
  Seg.oneX (fun h r => fetch_movzx0 h r) (fun _ => ⟨_, .loadZ⟩) (fun _ _ hx => by cases hx; rfl)
    (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)

theorem seg_st8 : Seg [0x44, 0x88, 0x68, 0x07] (StR 0 (sx8 7) 13 1) :=
  Seg.oneX (fun h r => fetch_st8 h r) (fun _ => ⟨_, .storeN⟩) (fun _ _ hx => by cases hx; rfl)
    (fun _ _ hx => by cases hx; exact ⟨rfl, rfl, rfl⟩)

theorem sx8_7 : sx8 7 = 7 := rfl

/-- `add rax, Vo`; a spilled object through a pushed R13. -/
theorem seg_u8Add {o : Nat} :
    Seg (match phys o with
      | some po => eAlu Alu.add.opc 0 po
      | none => ePush 13 ++ loadV o 13 ++ eAlu Alu.add.opc 0 13 ++ ePop 13)
      (fun m1 m2 => (phys o = none → Dj (m1.reg 4 - 8) (vslot m1 o)) →
        m2.reg = upd m1.reg 0 (m1.reg 0 + vget m1 o) ∧
        (m2.mem = m1.mem ∨ ∃ w, m2.mem = write64 m1.mem (m1.reg 4 - 8) w)) := by
  have h13 : R16 13 := by decide
  have h0 : R16 0 := by decide
  split
  · rename_i po hpo
    refine (seg_alu (op := .add) (by decide) h0 (phys_lt hpo)).mono ?_
    rintro m m' h _
    rw [vget_phys hpo]
    exact ⟨by rw [h]; rfl, .inl (by rw [h]; rfl)⟩
  · rename_i hpo
    have S := seg_wrap1 (x := o) h13 (by decide) (seg_alu (op := .add) (by decide) h0 h13)
    refine (S.cast (by simp only [List.append_assoc])).mono ?_
    rintro m m' H hdj
    obtain ⟨mB, mC, rB, memB, -, hC, rD, memD, -⟩ := H hdj
    have rC : mC.reg = upd mB.reg 0 (mB.reg 0 + mB.reg 13) := by rw [hC]; rfl
    have memC : mC.mem = mB.mem := by rw [hC]; rfl
    have c4 : mC.reg 4 = m.reg 4 - 8 := by rw [rC, upd_ne (by decide), rB, upd_ne (by decide), upd_eq]
    have b0 : mB.reg 0 = m.reg 0 := by rw [rB, upd_ne (by decide), upd_ne (by decide)]
    have b13 : mB.reg 13 = vget m o := by rw [rB, upd_eq]
    refine ⟨?_, .inr ⟨m.reg 13, by rw [memD, memC, memB]⟩⟩
    rw [rD, c4, memC, memB, read64_write64, UInt64.sub_add_cancel, rC, b13, b0, rB]
    funext q
    by_cases q13 : q = 13
    · subst q13; rw [upd_eq, upd_ne (by decide)]
    · rw [upd_ne q13]
      by_cases q4 : q = 4
      · subst q4; rw [upd_eq, upd_ne (by decide)]
      · rw [upd_ne q4]
        by_cases q0 : q = 0
        · subst q0; rw [upd_eq, upd_eq]
        · rw [upd_ne q0, upd_ne q0, upd_ne q13, upd_ne q4]

/-- An element's address less 7 into RAX: the object's plus the index scaled by `g` (`sc`, the
index brought to RAX by `ix`); only RAX changes, and at most one word is pushed. -/
theorem seg_addrG {o i : Nat} (ho : okReg o) (hi : okReg i) {ix : List UInt8} {sc : Nat → List UInt8} {g : UInt64 → UInt64}
    (hix : Seg ix (fun m m1 => Upd 0 (vget m i) m m1))
    (hsc : ∀ r, r = 0 ∨ r = 13 → Seg (sc r) (fun m m' => m'.reg = upd m.reg r (g (m.reg r)) ∧ m'.mem = m.mem)) :
    Seg (if phys o = some 0 then ePush 13 ++ (loadV i 13 ++ (sc 13 ++ eAlu 0x01 0 13)) ++ ePop 13
      else (ix ++ sc 0) ++ (match phys o with
        | some po => eAlu 0x01 0 po
        | none => ePush 13 ++ loadV o 13 ++ eAlu 0x01 0 13 ++ ePop 13)) (fun m m2 => Room8 m →
      m2.reg = upd m.reg 0 (vget m o + g (vget m i)) ∧ Push1 m m2) := by
  have h0 : R16 0 := by decide
  have h13 : R16 13 := by decide
  by_cases hc : phys o = some 0
  · rw [if_pos hc]
    have S := seg_wrap1 (x := i) h13 (by decide)
      ((hsc 13 (.inr rfl)).seq (seg_alu (op := .add) (by decide) h0 h13))
    refine S.mono ?_
    rintro m m2 H hroom
    obtain ⟨mB, mC, rB, memB, -, ⟨m1, ⟨r1, mem1⟩, hC⟩, rD, memD, -⟩ :=
      H fun hp => hroom i (phys_none hi hp)
    have rC : mC.reg = upd m1.reg 0 (m1.reg 0 + m1.reg 13) := by rw [hC]; rfl
    have memC : mC.mem = m1.mem := by rw [hC]; rfl
    have c13 : m1.reg 13 = g (vget m i) := by rw [r1, upd_eq, rB, upd_eq]
    have c0 : m1.reg 0 = m.reg 0 := by
      rw [r1, upd_ne (by decide), rB, upd_ne (by decide), upd_ne (by decide)]
    have c4 : mC.reg 4 = m.reg 4 - 8 := by
      rw [rC, upd_ne (by decide), r1, upd_ne (by decide), rB, upd_ne (by decide), upd_eq]
    have memC' : mC.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13) := by rw [memC, mem1, memB]
    refine ⟨?_, .inr ⟨m.reg 13, by rw [memD, memC']⟩⟩
    rw [vget_phys hc, rD, c4, memC', read64_write64, UInt64.sub_add_cancel, rC, c0, c13, r1, rB]
    funext q
    by_cases q13 : q = 13
    · subst q13; rw [upd_eq, upd_ne (by decide)]
    · rw [upd_ne q13]
      by_cases q4 : q = 4
      · subst q4; rw [upd_eq, upd_ne (by decide)]
      · rw [upd_ne q4]
        by_cases q0 : q = 0
        · subst q0; rw [upd_eq, upd_eq]
        · rw [upd_ne q0, upd_ne q0, upd_ne q13, upd_ne q13, upd_ne q4]
  · rw [if_neg hc]
    refine ((hix.seq (hsc 0 (.inl rfl))).seq (seg_u8Add (o := o))).mono ?_
    rintro m m3 ⟨m2, ⟨m1, ⟨r1, mem1, -⟩, r2, mem2⟩, h3⟩ hroom
    have r2' : m2.reg = upd m.reg 0 (g (vget m i)) := by rw [r2, r1, upd_eq, upd_upd]
    have mem2' : m2.mem = m.mem := mem2.trans mem1
    have e4 : m2.reg 4 = m.reg 4 := by rw [r2', upd_ne (by decide)]
    have e5 : m2.reg 5 = m.reg 5 := by rw [r2', upd_ne (by decide)]
    obtain ⟨r3, mem3⟩ := h3 fun hp => by
      have e : vslot m2 o = vslot m o := by unfold vslot; rw [e5]
      rw [e4, e]; exact hroom o (phys_none ho hp)
    have vo : vget m2 o = vget m o := by
      rw [vget_of_reg (by decide) r2' mem2' o, if_neg hc]
    refine ⟨?_, ?_⟩
    · rw [r3, vo, r2', upd_eq, upd_upd, UInt64.add_comm]
    · rcases mem3 with e | ⟨w, e⟩
      · exact .inl (by rw [e, mem2'])
      · exact .inr ⟨w, by rw [e, mem2', e4]⟩

theorem seg_u8Addr {o i : Nat} (ho : okReg o) (hi : okReg i) :
    Seg (u8AddrT o i) (fun m m2 => Room8 m →
      m2.reg = upd m.reg 0 (vget m o + sarW (vget m i) 1) ∧ Push1 m m2) := by
  have h0 : R16 0 := by decide
  have s1 : Seg (match phys i with
      | some q => eMovRR 0 q
      | none => loadV i 0) (fun m m1 => Upd 0 (vget m i) m m1) := by
    split
    · rename_i q hq
      refine (seg_movRR h0 (phys_lt hq)).mono fun m m1 h => ?_
      rw [vget_phys hq]
      exact ⟨by rw [h], by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩
    · exact seg_loadV h0
  refine (seg_addrG ho hi s1 (sc := fun r => eShImm 7 r 1) (g := fun x => sarW x 1) fun r hr =>
    (seg_shImm .sar (show R16 r by rcases hr with rfl | rfl <;> decide) (by decide : 1 < 256)).mono fun m m' h =>
      ⟨by rw [h.1, sar1], h.2⟩).cast ?_
  unfold u8AddrT; simp only [List.append_assoc]; rfl

theorem StackOk.room8 {m : X} (h : StackOk m) : Room8 m := fun v hv => (h v hv).1

theorem u8ref_impl {d o i : Nat} (hd : okReg d) (ho : okReg o) (hi : okReg i) :
    ImplM (fun v => v == 16 && v != d) (.u8ref d o i) := by
  unfold ImplM
  show Seg (u8refT d o i) _
  unfold u8refT
  have h0 : R16 0 := by decide
  refine ((((seg_u8Addr ho hi).seq seg_movzx0).seq (seg_alu (op := .add) (by decide) h0 h0)).seq
    (seg_movRR (dest_lt d) h0) |>.seq (seg_finishK hd)).mono ?_
  rintro m m5 ⟨m4, ⟨m3, ⟨m2, ⟨m1, h1, r2, mem2⟩, h3⟩, h4⟩, h5⟩ s s' hst hrep hmem hso hread
  simp only [step, Res.next.injEq] at hst; subst hst
  obtain ⟨r1, w1⟩ := h1 hso.room8
  replace w1 := w1.stackW
  have vo : vget m o = s.reg o := hrep.1 o ho rfl
  have vi : vget m i = s.reg i := hrep.1 i hi rfl
  have hR : Readable m (u8a s o i) 1 := hread (u8a s o i, 1) (List.mem_singleton.mpr rfl)
  have hB : readZ m1.mem (m1.reg 0 + sx8 7) 1 = readZ s.mem (u8a s o i) 1 := by
    rw [r1, upd_eq, vo, vi, sx8_7]
    exact readZ_agree fun j hj => (w1.out (hR j hj)).trans (hmem _ (hR j hj))
  generalize readZ s.mem (u8a s o i) 1 = B at hB
  have r2' : m2.reg = upd m.reg 0 B := by rw [r2, hB, r1, upd_upd]
  have r3 : m3.reg = upd m.reg 0 (B + B) := by
    rw [show m3.reg = upd m2.reg 0 (m2.reg 0 + m2.reg 0) by rw [h3]; rfl, r2', upd_eq, upd_upd]
  have mem3 : m3.mem = m1.mem := by rw [show m3.mem = m2.mem by rw [h3]; rfl, mem2]
  have r4 : m4.reg = upd (upd m.reg 0 (B + B)) (dest d) (B + B) := by
    rw [show m4.reg = upd m3.reg (dest d) (m3.reg 0) by rw [h4], r3, upd_eq]
  have mem4 : m4.mem = m1.mem := by rw [show m4.mem = m3.mem by rw [h4], mem3]
  let mb : X := { m with reg := upd m.reg 0 (B + B) }
  have hvb : VRep (fun v => false || v == 16) s mb :=
    vrep_clob (m' := mb) hrep.1 (show phys 16 = some 0 from rfl) rfl rfl
  have hsob : StackOk mb := hso.of_regs (m' := mb)
    (show upd m.reg 0 (B + B) 4 = m.reg 4 from upd_ne (by decide) _)
    (show upd m.reg 0 (B + B) 5 = m.reg 5 from upd_ne (by decide) _)
  have fb : Frame m mb := Frame.reg (m' := mb) (by decide) rfl rfl
  obtain ⟨hv, -, hf⟩ := h5 _ mb s _ hvb hsob r4
    ((StackW.of (m := mb) (m1 := m) rfl
      (show m.reg 4 = upd m.reg 0 (B + B) 4 from (upd_ne (by decide) _).symm) w1).mem_eq mem4)
  refine ⟨vrep_mono hv fun v hk => ?_, ?_, fb.trans hf, hmem.frame (fb.trans hf) rfl⟩
  · simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hk ⊢
    rcases hk with hk | hk
    · left; simp [clob, hk]
    · right; exact hk
  · exact ⟨fun c hc => by simp [S.clobber] at hc, fun v hv' => by simp [S.clobber] at hv'⟩

/-- `u8setT` with the value spilled or in a register other than RAX: the address first. -/
theorem u8setT_B {o i v : Nat} (hv0 : phys v ≠ some 0) :
    u8setT o i v = u8AddrT o i ++
      (ePush 13 ++ (loadV v 13 ++ (eShImm Sh.sar.ext 13 1 ++ [0x44, 0x88, 0x68, 0x07])) ++ ePop 13) := by
  unfold u8setT
  simp only [hv0, ↓reduceIte]
  cases hp : phys v with
  | some pv =>
    have := (phys_ne hp).2.2
    simp only [loadV, hp, this, ↓reduceIte, List.nil_append, List.append_assoc]; rfl
  | none => simp only [loadV, hp, List.nil_append, List.append_assoc]; rfl

/-- `u8setT` with the value in RAX: into R13 first. -/
theorem u8setT_A {o i v : Nat} (hv0 : phys v = some 0) :
    u8setT o i v =
      ePush 13 ++ (loadV v 13 ++ (eShImm Sh.sar.ext 13 1 ++ u8AddrT o i ++ [0x44, 0x88, 0x68, 0x07])) ++
        ePop 13 := by
  unfold u8setT
  simp only [loadV, hv0, show (0 : Nat) ≠ 13 by decide, ↓reduceIte, List.append_nil,
    List.append_assoc]; rfl

/-- A fixnum's integer stored in an element, through a pushed R13: `AT` builds the address, `st`
stores `n` bytes.  A value in RAX goes to R13 before the address is built. -/
theorem seg_setG {o i v n : Nat} (ho : okReg o) (hi : okReg i) (hv : okReg v) {AT st : List UInt8} {g : UInt64 → UInt64}
    (hAT : Seg AT (fun m m2 => Room8 m → m2.reg = upd m.reg 0 (vget m o + g (vget m i)) ∧ Push1 m m2))
    (hst : Seg st (StR 0 (sx8 7) 13 n)) :
    Seg (if phys v = some 0 then ePush 13 ++ (loadV v 13 ++ (eShImm Sh.sar.ext 13 1 ++ AT ++ st)) ++ ePop 13
      else AT ++ (ePush 13 ++ (loadV v 13 ++ (eShImm Sh.sar.ext 13 1 ++ st)) ++ ePop 13))
      (fun m m' => StackOk m → Readable m (vget m o + g (vget m i) + 7) n →
      (∀ q, q ≠ 0 → m'.reg q = m.reg q) ∧ ∃ M, Junk m M ∧
        m'.mem = writeN M (vget m o + g (vget m i) + 7) (sarW (vget m v) 1) n) := by
  have h13 : R16 13 := by decide
  by_cases hv0 : phys v = some 0
  · rw [if_pos hv0]
    refine (seg_wrap1 (x := v) h13 (by decide)
      (((seg_shImm .sar h13 (by decide : 1 < 256)).seq hAT).seq hst)).mono ?_
    rintro m m' H hso hrd
    obtain ⟨mB, mC, rB, memB, -, ⟨mA, ⟨mS, ⟨rS, memS⟩, hAd⟩, rC, -, memC⟩, rD, memD, -⟩ :=
      H fun hp => by rw [hv0] at hp; cases hp
    have rS' : mS.reg = upd (upd m.reg 4 (m.reg 4 - 8)) 13 (sarW (vget m v) 1) := by
      rw [rS, rB, upd_eq, upd_upd, sar1]
    have s4 : mS.reg 4 = m.reg 4 - 8 := by rw [rS', upd_ne (by decide), upd_eq]
    have s5 : mS.reg 5 = m.reg 5 := by rw [rS', upd_ne (by decide), upd_ne (by decide)]
    have memS' : mS.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13) := by rw [memS, memB]
    have jS : Junk m mS.mem := by rw [memS']; exact junk1 m _
    have keep : ∀ p, p ≠ 4 → p ≠ 13 → mS.reg p = m.reg p := fun p h4 h13 => by
      rw [rS', upd_ne h13, upd_ne h4]
    have vS : ∀ x, okReg x → vget mS x = vget m x := fun x hx => vget_junk hso s5 jS hx
      fun p hp => keep p (phys_ne hp).1 (phys_ne hp).2.2
    obtain ⟨rA, wA⟩ := hAd fun x hx => by
      have e : vslot mS x = vslot m x := by unfold vslot; rw [s5]
      rw [s4, sub8_8, e]; exact (hso x hx).2
    rw [vS o ho, vS i hi] at rA
    have a0 : mA.reg 0 = vget m o + g (vget m i) := by rw [rA, upd_eq]
    have a13 : mA.reg 13 = sarW (vget m v) 1 := by rw [rA, upd_ne (by decide), rS', upd_eq]
    have a4 : mA.reg 4 = m.reg 4 - 8 := by rw [rA, upd_ne (by decide), s4]
    have jA : Junk m mA.mem ∧ read64 mA.mem (m.reg 4 - 8) = m.reg 13 := by
      rcases wA with e | ⟨w, e⟩ <;> rw [e]
      · exact ⟨jS, by rw [memS', read64_write64]⟩
      · rw [s4, sub8_8]
        exact ⟨jS.push16 w, by rw [read64_write64_dj _ _ (dj_16_8 _), memS', read64_write64]⟩
    have ea : mA.reg 0 + sx8 7 = vget m o + g (vget m i) + 7 := by rw [a0, sx8_7]
    rw [ea, a13] at memC
    have c4 : mC.reg 4 = m.reg 4 - 8 := by rw [rC, a4]
    refine ⟨fun q hq => ?_, mA.mem, jA.1, by rw [memD, memC]⟩
    rw [rD]
    by_cases q13 : q = 13
    · subst q13; rw [upd_eq, c4, memC, read64_writeN _ _ hrd.clear8, jA.2]
    · rw [upd_ne q13]
      by_cases q4 : q = 4
      · subst q4; rw [upd_eq, c4, UInt64.sub_add_cancel]
      · rw [upd_ne q4, rC, rA, upd_ne hq, keep q q4 q13]
  · rw [if_neg hv0]
    refine (hAT.seq (seg_wrap1 (x := v) h13 (by decide)
      ((seg_shImm .sar h13 (by decide : 1 < 256)).seq hst))).mono ?_
    rintro m m' ⟨mA, hAd, hW⟩ hso hrd
    obtain ⟨rA, wA⟩ := hAd hso.room8
    replace wA := wA.stackW
    have a4 : mA.reg 4 = m.reg 4 := by rw [rA, upd_ne (by decide)]
    have a5 : mA.reg 5 = m.reg 5 := by rw [rA, upd_ne (by decide)]
    have a13 : mA.reg 13 = m.reg 13 := by rw [rA, upd_ne (by decide)]
    obtain ⟨mB, mC, rB, memB, -, ⟨mS, ⟨rS, memS⟩, rC, -, memC⟩, rD, memD, -⟩ := hW fun hp => by
      have e : vslot mA v = vslot m v := by unfold vslot; rw [a5]
      rw [a4, e]; exact (hso v (phys_none hv hp)).1
    have vA : vget mA v = vget m v := vget_junk hso a5 wA.junk hv fun p hp => by
      rw [rA, upd_ne fun e => hv0 (by rw [hp, e])]
    have s0 : mS.reg 0 = vget m o + g (vget m i) := by
      rw [rS, upd_ne (by decide), rB, upd_ne (by decide), upd_ne (by decide), rA, upd_eq]
    have s13 : mS.reg 13 = sarW (vget m v) 1 := by rw [rS, upd_eq, rB, upd_eq, vA, sar1]
    have s4 : mS.reg 4 = m.reg 4 - 8 := by
      rw [rS, upd_ne (by decide), rB, upd_ne (by decide), upd_eq, a4]
    have memS' : mS.mem = write64 mA.mem (m.reg 4 - 8) (m.reg 13) := by rw [memS, memB, a4, a13]
    rw [s0, s13, sx8_7] at memC
    have c4 : mC.reg 4 = m.reg 4 - 8 := by rw [rC, s4]
    refine ⟨fun q hq => ?_, mS.mem, by rw [memS']; exact wA.junk.push8 _, by rw [memD, memC]⟩
    rw [rD]
    by_cases q13 : q = 13
    · subst q13; rw [upd_eq, c4, memC, read64_writeN _ _ hrd.clear8, memS', read64_write64]
    · rw [upd_ne q13]
      by_cases q4 : q = 4
      · subst q4; rw [upd_eq, c4, UInt64.sub_add_cancel]
      · rw [upd_ne q4, rC, rS, upd_ne q13, rB, upd_ne q13, upd_ne q4, rA, upd_ne hq]

theorem seg_u8setBody {o i v : Nat} (ho : okReg o) (hi : okReg i) (hv : okReg v) :
    Seg (u8setT o i v) (fun m m' => StackOk m → Readable m (vget m o + sarW (vget m i) 1 + 7) 1 →
      (∀ q, q ≠ 0 → m'.reg q = m.reg q) ∧ ∃ M, Junk m M ∧
        m'.mem = writeN M (vget m o + sarW (vget m i) 1 + 7) (sarW (vget m v) 1) 1) := by
  refine (seg_setG ho hi hv (g := fun x => sarW x 1) (seg_u8Addr ho hi) seg_st8).cast ?_
  split
  · rename_i h; exact (u8setT_A h).symm
  · rename_i h; exact (u8setT_B h).symm

theorem u8set_impl {o i v : Nat} (ho : okReg o) (hi : okReg i) (hv : okReg v) :
    ImplW (fun x => x == 16) (.u8set o i v) := by
  unfold ImplW
  show Seg (u8setT o i v) _
  refine (seg_u8setBody ho hi hv).mono ?_
  rintro m m' H s s' hst hrep hmem hso hrd
  simp only [step, Res.next.injEq] at hst; subst hst
  rw [hrep.1 o ho rfl, hrep.1 i hi rfl, hrep.1 v hv rfl] at H
  have hR : Readable m (u8a s o i) 1 := hrd (u8a s o i, 1) (by simp [reads, writes])
  obtain ⟨rg, M, hj, mem⟩ := H hso hR
  obtain ⟨a, b, c⟩ := store_finish (k := fun x => x == 16)
    (s' := ({ s with mem := writeN s.mem (u8a s o i) (sarW (s.reg v) 1) 1 }).clobber)
    hrep hmem hso hR (fun q hq => if h : q = 0 then absurd (hq h) (by decide) else rg q h) hj mem rfl rfl
  exact ⟨a, ⟨fun c hc => by simp [S.clobber] at hc, fun v hv' => by simp [S.clobber] at hv'⟩, b, c⟩

end Mvmproof
