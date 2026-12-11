import Mvmproof.Proofs.Cmp

/-!
# `cmpImm testImm`

`cmp r, imm32` (`83` / `3D` / `81 /7`) and `test r, imm32` (`F7 /0`), or `test al, imm8` (`A8`)
when the operand is in RAX and the immediate is 0..255.  The 8-bit form sets SF from bit 7,
so it is wrong for 128..255 (the testimm bug, `docs/divergence.md`); `testImm_impl` assumes
that case away.
-/

namespace Mvmproof

theorem sxI32_range (u : UInt32) : -2^31 ≤ sxI32 u ∧ sxI32 u < 2^31 := by
  unfold sxI32; have := u.toNat_lt; split <;> omega

theorem wOfInt_sxI32 (u : UInt32) : wOfInt (sxI32 u) = sx32 u := by
  have h := sx32_imm (sxI32_range u).1 (sxI32_range u).2
  rw [← h]; congr 1
  apply UInt32.toNat_inj.mp
  have := u.toNat_lt
  simp only [UInt32.toNat_ofNat', sxI32]
  split <;> omega

theorem seg_cmpImm {r : Nat} (hr : R16 r) {imm : Int} (h1 : -2^31 ≤ imm) (h2 : imm < 2^31) :
    Seg (eAluImm 7 0x3D r imm) (fun m m' => m'.reg = m.reg ∧ m'.mem = m.mem ∧
      (m'.zf, m'.sf, m'.cf, m'.of) = Alu.flags .cmp (m.reg r) (wOfInt imm)) := by
  have hl : (eAluImm 7 0x3D r imm).length = aluImmLen r imm := by
    unfold eAluImm aluImmLen; split
    · rfl
    · split <;> simp [le32]
  exact Seg.one (fun h rest => by rw [hl]; exact decode_aluImm h rest .cmp hr h1 h2)
    (fun _ => ⟨_, .cmpImm⟩) (fun _ _ hx => by cases hx <;> first | rfl | contradiction)
    (fun _ _ hx => by cases hx <;> first | exact ⟨rfl, rfl, rfl⟩ | contradiction)

/-- An 8-bit AND against a mask below 256 is the 64-bit one. -/
theorem and_low8 (x : UInt64) {y : Nat} (hy : y < 256) :
    (x.toUInt8 &&& UInt8.ofNat y).toNat = (x &&& UInt64.ofNat y).toNat := by
  simp only [UInt8.toNat_and, UInt64.toNat_and, UInt64.toNat_toUInt8, UInt8.toNat_ofNat',
    UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (show y < 2^8 by omega), Nat.mod_eq_of_lt (show y < 2^64 by omega)]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < 8
  · simp [hi]
  · have : y.testBit i = false := Nat.testBit_lt_two_pow (by
      have : 2^8 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      omega)
    simp [this]

theorem seg_testImm {r : Nat} (hr : R16 r) {imm : Int} (h1 : -2^31 ≤ imm) (h2 : imm < 2^31)
    (hok : ¬ (r = 0 ∧ 128 ≤ imm ∧ imm ≤ 255)) :
    Seg (eTestImm r imm) (fun m m' => m'.reg = m.reg ∧ m'.mem = m.mem ∧
      m'.zf = (m.reg r &&& wOfInt imm == 0) ∧ (m'.sf != m'.of) = sgn (m.reg r &&& wOfInt imm)) := by
  have hl : (eTestImm r imm).length = testImmLen r imm := by
    unfold eTestImm testImmLen; split
    · rfl
    · simp [le32]
  refine Seg.one (fun h rest => by rw [hl]; exact decode_testImm h rest hr h1 h2)
    (fun _ => by unfold testImmInstr; split
                 · exact ⟨_, .testAl⟩
                 · exact ⟨_, .testImm⟩)
    (fun _ _ hx => by unfold testImmInstr at hx; split at hx <;> cases hx <;> rfl) ?_
  intro m m' hx
  unfold testImmInstr at hx
  split at hx
  · rename_i hs
    obtain ⟨rfl, h0, h255⟩ := hs
    have h127 : imm ≤ 127 := by omega
    cases hx
    have hn : imm.toNat < 128 := by omega
    have hw : wOfInt imm = UInt64.ofNat imm.toNat := by
      unfold wOfInt; congr 1; omega
    have ht := and_low8 (m.reg 0) (y := imm.toNat) (by omega)
    rw [hw]
    have hle : (m.reg 0 &&& UInt64.ofNat imm.toNat).toNat < 128 := by
      rw [UInt64.toNat_and, UInt64.toNat_ofNat']
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by rw [Nat.mod_eq_of_lt (by omega)]; exact hn)
    dsimp only
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt8.toNat_inj, ← UInt64.toNat_inj, ht]
      simp
    · have h8 : ((m.reg 0).toUInt8 &&& UInt8.ofNat imm.toNat) >>> 7 = 0 := by
        apply UInt8.toNat_inj.mp
        simp only [UInt8.toNat_shiftRight, UInt8.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow,
          Nat.reducePow, ht]
        omega
      have hn63 : ¬ 2^63 ≤ (m.reg 0 &&& UInt64.ofNat imm.toNat).toNat := by omega
      rw [h8, sgn_toNat, decide_eq_false hn63]; rfl
  · cases hx
    exact ⟨rfl, rfl, rfl, by simp [X.setFlags, Alu.flags, Alu.val]⟩

/-- The `cmp-imm`/`test-imm` template: the body on Va's register, or on RAX around a push. -/
theorem cmpImmT_ok {test : Bool} {a : Nat} {u : UInt32} (ha : okReg a) (C : UInt64 → CC)
    (hbody : ∀ r, R16 r → r = (phys a).getD 0 →
      Seg (if test then eTestImm r (imm32s u) else eAluImm 7 0x3D r (imm32s u)) (fun m m' =>
        m'.reg = m.reg ∧ m'.mem = m.mem ∧ m'.zf = (C (m.reg r)).eq ∧ (m'.sf != m'.of) = (C (m.reg r)).lt)) :
    Seg (cmpImmT test a u) (fun m m' => StackOk m → m'.reg = m.reg ∧ StackW m m' ∧
      m'.zf = (C (vget m a)).eq ∧ (m'.sf != m'.of) = (C (vget m a)).lt) := by
  unfold cmpImmT
  cases hpa : phys a with
  | some p =>
    simp only [Option.getD_some]
    refine (hbody p (phys_lt hpa) (by simp [hpa])).mono fun m m' ⟨hr, hm, hz, hs⟩ _ => ?_
    rw [vget_phys hpa]; exact ⟨hr, .inl hm, hz, hs⟩
  | none =>
    have ha' := phys_none ha hpa
    simp only [Option.getD_none, loadV, hpa]
    refine ((((seg_push (by decide : R16 0)).seq (seg_load (by decide : R16 0) _)).seq
      (hbody 0 (by decide) (by simp [hpa]))).seq (seg_pop (by decide : R16 0) (by decide))).mono ?_
    rintro m m' ⟨mC, ⟨mB, ⟨mA, hA, hB⟩, hC⟩, hD⟩ hst
    cases mA; st hA; cases mB; st hB; cases mC
    obtain ⟨hr, hm, hz, hs⟩ := hC
    simp only at hr hm hz hs
    subst hr hm
    cases m'; st hD
    have e1 : read64 (write64 m.mem (m.reg 4 - 8) (m.reg 0)) (m.reg 5 + sx8 (spillDisp a)) = vget m a := by
      rw [vget_spill hpa]; exact read64_write64_dj _ _ (hst a ha').1
    simp (disch := omega) only [upd_eq, upd_ne, e1, read64_write64, UInt64.sub_add_cancel] at hz hs ⊢
    refine ⟨?_, .inr (.inl ⟨m.reg 0, rfl⟩), hz, hs⟩
    funext q; simp only [upd]; split <;> (try split) <;> simp_all

/-- A template that leaves the registers, pushes at most two words and sets the flags to mean
`cc`, for an op whose spec sets `cc` and clears V. -/
theorem flagset_impl {o : Op} {a : Nat} (ha : okReg a) (C : UInt64 → CC)
    (hseg : Seg (emit o) (fun m m' => StackOk m → m'.reg = m.reg ∧ StackW m m' ∧
      m'.zf = (C (vget m a)).eq ∧ (m'.sf != m'.of) = (C (vget m a)).lt))
    (hs : ∀ s, step s o = .next { s with cc := some (C (s.reg a)), v := none }) :
    Impl (fun _ => false) o := by
  refine hseg.mono fun m m' h s s' hst hr hso => ?_
  rw [hs, Res.next.injEq] at hst; subst hst
  obtain ⟨hreg, hw, hz, hsf⟩ := h hso
  have h5 : m'.reg 5 = m.reg 5 := by rw [hreg]
  refine ⟨vrep_congr hr.1 fun v hv => by rw [vget_sw hso h5 hw hv, hreg], ?_,
    Frame.stackw (by rw [hreg]) h5 (by rw [hreg]) hw⟩
  unfold FlagsOk
  refine ⟨fun c hc => ?_, fun v hv => by simp at hv⟩
  simp only [Option.some.injEq] at hc; subst hc
  rw [← hr.1 a ha rfl]; exact ⟨hz, hsf⟩

theorem cmpImm_impl {a : Nat} (ha : okReg a) (u : UInt32) : Impl (fun _ => false) (.cmpImm a u) := by
  refine flagset_impl ha (fun x => CC.cmp x (sx32 u)) ?_ fun _ => rfl
  show Seg (cmpImmT false a u) _
  refine cmpImmT_ok (test := false) ha (fun x => CC.cmp x (sx32 u)) fun r hr _ => ?_
  have hi := sxI32_range u
  simp only [Bool.false_eq_true, ↓reduceIte, imm32s]
  refine (seg_cmpImm hr hi.1 hi.2).mono fun m m' ⟨hreg, hm, hf⟩ => ⟨hreg, hm, ?_⟩
  rw [wOfInt_sxI32] at hf
  have hz : m'.zf = (Alu.flags .cmp (m.reg r) (sx32 u)).1 := by rw [← hf]
  have hs : m'.sf = (Alu.flags .cmp (m.reg r) (sx32 u)).2.1 := by rw [← hf]
  have ho : m'.of = (Alu.flags .cmp (m.reg r) (sx32 u)).2.2.2 := by rw [← hf]
  rw [hz, hs, ho]; exact cmp_flags _ _

/-- Correct unless the operand ends up in RAX and the immediate is 128..255. -/
theorem testImm_impl {a : Nat} (ha : okReg a) (u : UInt32)
    (hok : ¬ ((phys a).getD 0 = 0 ∧ 128 ≤ imm32s u ∧ imm32s u ≤ 255)) :
    Impl (fun _ => false) (.testImm a u) := by
  refine flagset_impl ha (fun x => CC.test x (sx32 u)) ?_ fun _ => rfl
  show Seg (cmpImmT true a u) _
  refine cmpImmT_ok (test := true) ha (fun x => CC.test x (sx32 u)) fun r hr hra => ?_
  have hi := sxI32_range u
  simp only [↓reduceIte]
  refine (seg_testImm hr hi.1 hi.2 (by rw [hra]; exact hok)).mono fun m m' ⟨hreg, hm, hz, hs⟩ =>
    ⟨hreg, hm, ?_⟩
  simp only [imm32s, wOfInt_sxI32] at hz hs
  exact ⟨hz, hs⟩

/-! ## `inc dec` (by 2: a fixnum step) -/

theorem seg_aluImm {op : Alu} (hop : op ≠ .cmp) {r : Nat} (hr : R16 r) {imm : Int}
    (h1 : -2^31 ≤ imm) (h2 : imm < 2^31) :
    Seg (eAluImm op.ext op.raxOpc r imm) (fun m m' =>
      m'.reg = upd m.reg r (op.val (m.reg r) (wOfInt imm)) ∧ m'.mem = m.mem) := by
  have hl : (eAluImm op.ext op.raxOpc r imm).length = aluImmLen r imm := by
    unfold eAluImm aluImmLen; split
    · rfl
    · split <;> simp [le32]
  exact Seg.one (fun h rest => by rw [hl]; exact decode_aluImm h rest op hr h1 h2)
    (fun _ => ⟨_, .aluImm hop⟩) (fun _ _ hx => by cases hx <;> first | rfl | contradiction)
    (fun _ _ hx => by cases hx <;> first | exact ⟨rfl, rfl⟩ | contradiction)

theorem incDec_shape {op : Alu} {d : Nat} (hd : okReg d) :
    incDec op.ext op.raxOpc d = loadV d (dest d) ++ eAluImm op.ext op.raxOpc (dest d) 2 ++ storeScratch d := by
  unfold incDec
  cases hpd : phys d with
  | some p => simp [loadV, dest, storeScratch, hpd, phys_some_not_spilled hpd]
  | none =>
    have := phys_none hd hpd
    simp [loadV, dest, storeScratch, hpd, this]

theorem inc_impl {d : Nat} (hd : okReg d) : Impl (clob d) (.inc d) :=
  unary_impl (f := fun w => w + 2) hd hd
    ((seg_aluImm (op := .add) (by decide) (dest_lt d) (by decide) (by decide)).mono
      fun _ _ h => ⟨by rw [h.1]; rfl, h.2⟩)
    (incDec_shape (op := .add) hd) fun _ => rfl

theorem dec_impl {d : Nat} (hd : okReg d) : Impl (clob d) (.dec d) :=
  unary_impl (f := fun w => w - 2) hd hd
    ((seg_aluImm (op := .sub) (by decide) (dest_lt d) (by decide) (by decide)).mono
      fun _ _ h => ⟨by rw [h.1]; rfl, h.2⟩)
    (incDec_shape (op := .sub) hd) fun _ => rfl

end Mvmproof
