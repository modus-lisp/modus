import Mvmproof.Proofs.Unary

/-!
# `cmp test` (register-register)

The flags a compare leaves mean what the spec's condition codes say: ZF is `a == b` and
SF ≠ OF is signed less (`cmp_flags`).  The template is correct except when one operand is VR
and the other is spilled: it loads the spilled one into RAX and compares RAX with itself
(`docs/divergence.md`).  `cmpRR_ok` assumes that case away.
-/

namespace Mvmproof

/-- Replace a destructured state by its fields' values. -/
macro "st " h:ident : tactic =>
  `(tactic| (simp only [X.setFlags, X.mk.injEq, true_and] at $h:ident;
             obtain ⟨h1, h2, h3, h4, h5, h6⟩ := $h:ident; subst h1 h2 h3 h4 h5 h6))

theorem sgn_toNat (x : UInt64) : sgn x = decide (2^63 ≤ x.toNat) := by
  unfold sgn
  have h := x.toNat_lt
  have : (x >>> 63).toNat = x.toNat / 2^63 := by
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  by_cases hx : 2^63 ≤ x.toNat
  · have : x >>> 63 = 1 := UInt64.toNat_inj.mp (by rw [this]; simp; omega)
    simp [this, hx]
  · have : x >>> 63 ≠ 1 := fun h' => by
      have := congrArg UInt64.toNat h'; simp at this; omega
    simp [this, hx]

theorem slt_toNat (a b : UInt64) : slt a b =
    decide ((if a.toNat < 2^63 then (a.toNat : Int) else a.toNat - 2^64) <
      (if b.toNat < 2^63 then (b.toNat : Int) else b.toNat - 2^64)) := by
  unfold slt
  rw [Bool.decide_eq_true, BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond,
    BitVec.toInt_eq_toNat_cond]
  simp only [UInt64.toNat_toBitVec, decide_eq_decide]
  have := a.toNat_lt; have := b.toNat_lt
  split <;> split <;> split <;> split <;> omega

theorem cmp_flags (a b : UInt64) :
    (Alu.flags .cmp a b).1 = (a == b) ∧
    ((Alu.flags .cmp a b).2.1 != (Alu.flags .cmp a b).2.2.2) = slt a b := by
  simp only [Alu.flags, sgn_toNat, slt_toNat]
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have hs : (a - b).toNat = (2^64 - b.toNat + a.toNat) % 2^64 := by simp [UInt64.toNat_sub]
  refine ⟨?_, ?_⟩
  · rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, ← UInt64.toNat_inj, hs]
    simp only [UInt64.toNat_zero]
    constructor <;> intro <;> omega
  · rw [hs]
    by_cases h1 : 2^63 ≤ a.toNat <;> by_cases h2 : 2^63 ≤ b.toNat <;>
    by_cases h3 : 2^63 ≤ (2^64 - b.toNat + a.toNat) % 2^64 <;>
    simp only [h1, h2, h3, decide_true, decide_false] <;> simp <;> omega


theorem test_flags (a b : UInt64) :
    (Alu.flags .and a b).1 = (a &&& b == 0) ∧
    ((Alu.flags .and a b).2.1 != (Alu.flags .and a b).2.2.2) = sgn (a &&& b) := by
  simp [Alu.flags, Alu.val]

theorem phys_zero {v : Nat} (h : phys v = some 0) : v = 16 := by
  revert h; unfold phys; split <;> intro h <;> simp_all

theorem sub8_8 (r : UInt64) : r - 8 - 8 = r - 16 := by
  apply UInt64.toNat_inj.mp; have := r.toNat_lt
  simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow]; omega

theorem sub16_8 (r : UInt64) : r - 16 + 8 = r - 8 := by
  apply UInt64.toNat_inj.mp; have := r.toNat_lt
  simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow]; omega

theorem dj16_8 (r : UInt64) : Dj (r - 16) (r - 8) := by
  unfold Dj; have := r.toNat_lt
  simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow]; omega

theorem cmpRR_ok {opc : UInt8} {F : UInt64 → UInt64 → Bool × Bool × Bool × Bool}
    (hseg : ∀ x y, R16 x → R16 y →
      Seg (eAlu opc x y) (fun m m' => m' = { m with rip := m'.rip }.setFlags (F (m.reg x) (m.reg y))))
    {a b : Nat} (ha : okReg a) (hb : okReg b)
    (hal : ¬ (a = 16 ∧ phys b = none) ∧ ¬ (b = 16 ∧ phys a = none)) :
    Seg (cmpRR opc a b) (fun m m' => StackOk m → m'.reg = m.reg ∧ StackW m m' ∧
      (m'.zf, m'.sf, m'.cf, m'.of) = F (vget m a) (vget m b)) := by
  unfold cmpRR
  cases hpa : phys a with
  | some pa =>
    cases hpb : phys b with
    | some pb =>
      refine (hseg pa pb (phys_lt hpa) (phys_lt hpb)).mono fun m m' h _ => ?_
      rw [vget_phys hpa, vget_phys hpb]
      exact ⟨by rw [h]; rfl, .inl (by rw [h]; rfl), by rw [h]; rfl⟩
    | none =>
      have hb' := phys_none hb hpb
      have hpa0 : pa ≠ 0 := by rintro rfl; exact hal.1 ⟨phys_zero hpa, hpb⟩
      simp only [loadV, hpb]
      refine ((((seg_push (by decide : R16 0)).seq (seg_load (by decide : R16 0) _)).seq
        (hseg pa 0 (phys_lt hpa) (by decide))).seq (seg_pop (by decide : R16 0) (by decide))).mono ?_
      rintro m m' ⟨mC, ⟨mB, ⟨mA, hA, hB⟩, hC⟩, hD⟩ hst
      cases mA; st hA; cases mB; st hB; cases mC; st hC; cases m'; st hD
      have hpa4 : pa ≠ 4 := (phys_ne hpa).1
      have e1 : read64 (write64 m.mem (m.reg 4 - 8) (m.reg 0)) (m.reg 5 + sx8 (spillDisp b)) = vget m b := by
        rw [vget_spill hpb]; exact read64_write64_dj _ _ (hst b hb').1
      simp (disch := omega) only [upd_eq, upd_ne, e1, read64_write64, UInt64.sub_add_cancel]
      rw [vget_phys hpa]
      refine ⟨?_, .inr (.inl ⟨m.reg 0, rfl⟩), rfl⟩
      funext q; simp only [upd]; split <;> (try split) <;> simp_all
  | none =>
    have ha' := phys_none ha hpa
    cases hpb : phys b with
    | some pb =>
      have hpb0 : pb ≠ 0 := by rintro rfl; exact hal.2 ⟨phys_zero hpb, hpa⟩
      simp only [loadV, hpa]
      refine ((((seg_push (by decide : R16 0)).seq (seg_load (by decide : R16 0) _)).seq
        (hseg 0 pb (by decide) (phys_lt hpb))).seq (seg_pop (by decide : R16 0) (by decide))).mono ?_
      rintro m m' ⟨mC, ⟨mB, ⟨mA, hA, hB⟩, hC⟩, hD⟩ hst
      cases mA; st hA; cases mB; st hB; cases mC; st hC; cases m'; st hD
      have hpb4 : pb ≠ 4 := (phys_ne hpb).1
      have e1 : read64 (write64 m.mem (m.reg 4 - 8) (m.reg 0)) (m.reg 5 + sx8 (spillDisp a)) = vget m a := by
        rw [vget_spill hpa]; exact read64_write64_dj _ _ (hst a ha').1
      simp (disch := omega) only [upd_eq, upd_ne, e1, read64_write64, UInt64.sub_add_cancel]
      rw [vget_phys hpb]
      refine ⟨?_, .inr (.inl ⟨m.reg 0, rfl⟩), rfl⟩
      funext q; simp only [upd]; split <;> (try split) <;> simp_all
    | none =>
      have hb' := phys_none hb hpb
      simp only [loadV, hpa, hpb]
      refine ((((((seg_push (by decide : R16 0)).seq (seg_push (by decide : R16 13))).seq
        (seg_load (by decide : R16 0) _)).seq (seg_load (by decide : R16 13) _)).seq
        (hseg 0 13 (by decide) (by decide))).seq (seg_pop (by decide : R16 13) (by decide))).seq
        (seg_pop (by decide : R16 0) (by decide)) |>.mono ?_
      rintro m m' ⟨mF, ⟨mE, ⟨mD, ⟨mC, ⟨mB, ⟨mA, hA, hB⟩, hC⟩, hD⟩, hE⟩, hF⟩, hG⟩ hst
      cases mA; st hA; cases mB; st hB; cases mC; st hC; cases mD; st hD; cases mE; st hE
      cases mF; st hF; cases m'; st hG
      have ea : read64 (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 0)) (m.reg 4 - 16) (m.reg 13))
          (m.reg 5 + sx8 (spillDisp a)) = vget m a := by
        rw [vget_spill hpa]
        exact (read64_write64_dj _ _ (hst a ha').2).trans (read64_write64_dj _ _ (hst a ha').1)
      have eb : read64 (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 0)) (m.reg 4 - 16) (m.reg 13))
          (m.reg 5 + sx8 (spillDisp b)) = vget m b := by
        rw [vget_spill hpb]
        exact (read64_write64_dj _ _ (hst b hb').2).trans (read64_write64_dj _ _ (hst b hb').1)
      have e8 : read64 (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 0)) (m.reg 4 - 16) (m.reg 13))
          (m.reg 4 - 8) = m.reg 0 := by
        rw [read64_write64_dj _ _ (dj16_8 _), read64_write64]
      simp (disch := omega) only [upd_eq, upd_ne, sub8_8, ea, eb, e8, read64_write64, sub16_8,
        UInt64.sub_add_cancel]
      refine ⟨?_, .inr (.inr ⟨m.reg 0, m.reg 13, rfl⟩), trivial⟩
      funext q; simp only [upd]; split <;> (try split) <;> (try split) <;> simp_all

/-- A compare template's effect, given the flags mean `cc`. -/
theorem cmp_like_impl {o : Op} {opc : UInt8} {F : UInt64 → UInt64 → Bool × Bool × Bool × Bool}
    (hseg : ∀ x y, R16 x → R16 y →
      Seg (eAlu opc x y) (fun m m' => m' = { m with rip := m'.rip }.setFlags (F (m.reg x) (m.reg y))))
    {a b : Nat} (ha : okReg a) (hb : okReg b)
    (hal : ¬ (a = 16 ∧ phys b = none) ∧ ¬ (b = 16 ∧ phys a = none))
    (he : emit o = cmpRR opc a b) (cc : UInt64 → UInt64 → CC)
    (hs : ∀ s, step s o = .next { s with cc := some (cc (s.reg a) (s.reg b)), v := none })
    (hF : ∀ x y, (F x y).1 = (cc x y).eq ∧ ((F x y).2.1 != (F x y).2.2.2) = (cc x y).lt) :
    Impl (fun _ => false) o := by
  unfold Impl; rw [he]
  refine (cmpRR_ok hseg ha hb hal).mono fun m m' h s s' hst hr hso => ?_
  rw [hs, Res.next.injEq] at hst; subst hst
  obtain ⟨hreg, hw, hf⟩ := h hso
  have h5 : m'.reg 5 = m.reg 5 := by rw [hreg]
  refine ⟨vrep_congr hr.1 fun v hv => by rw [vget_sw hso h5 hw hv, hreg], ?_,
    Frame.stackw (by rw [hreg]) h5 (by rw [hreg]) hw⟩
  unfold FlagsOk
  refine ⟨fun c hc => ?_, fun v hv => by simp at hv⟩
  simp only [Option.some.injEq] at hc; subst hc
  have va : vget m a = s.reg a := hr.1 a ha rfl
  have vb : vget m b = s.reg b := hr.1 b hb rfl
  rw [va, vb] at hf
  have hz : m'.zf = (F (s.reg a) (s.reg b)).1 := by rw [← hf]
  have hs' : m'.sf = (F (s.reg a) (s.reg b)).2.1 := by rw [← hf]
  have ho : m'.of = (F (s.reg a) (s.reg b)).2.2.2 := by rw [← hf]
  rw [hz, hs', ho]; exact hF _ _

theorem cmp_impl {a b : Nat} (ha : okReg a) (hb : okReg b)
    (hal : ¬ (a = 16 ∧ phys b = none) ∧ ¬ (b = 16 ∧ phys a = none)) :
    Impl (fun _ => false) (.cmp a b) :=
  cmp_like_impl (F := Alu.flags .cmp) (opc := Alu.cmp.opc) (fun _ _ hx hy => seg_cmp hx hy) ha hb hal rfl
    CC.cmp (fun _ => rfl) fun x y => cmp_flags x y

theorem test_impl {a b : Nat} (ha : okReg a) (hb : okReg b)
    (hal : ¬ (a = 16 ∧ phys b = none) ∧ ¬ (b = 16 ∧ phys a = none)) :
    Impl (fun _ => false) (.test a b) :=
  cmp_like_impl (F := Alu.flags .and) (opc := 0x85) (fun _ _ hx hy => seg_test hx hy) ha hb hal rfl
    CC.test (fun _ => rfl) fun x y => test_flags x y

end Mvmproof
