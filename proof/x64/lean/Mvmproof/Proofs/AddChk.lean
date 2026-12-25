import Mvmproof.Proofs.Alu
import Mvmproof.Proofs.Yield
import Mvmproof.Proofs.Store
import Mvmproof.Proofs.MulDiv

/-!
# `add-checked`, `sub-checked`, `mul-checked`

R13 is saved, `r13 := Va`, `r13 += Vb` (a spilled Vb through a pushed RAX), and `jno` past the
slow path (a call of GENERIC-ADD) to `mov Vd, r13 ; pop r13` and the spill store.  With no signed
overflow the branch is taken: what `add` does, the words below RSP and a spill slot written.
`sub-checked` has `-=`; `mul-checked` untags R13 (`sar r13, 1`) and has `imul r13, Vb`.
-/
namespace Mvmproof
variable [Gca]

theorem vget_push13 {m mA : X} (hso : StackOk m) (hr : mA.reg = upd m.reg 4 (m.reg 4 - 8))
    (hm : mA.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13)) {v : Nat} (hv : okReg v)
    {m1 : X} (h1 : m1.reg 5 = mA.reg 5) (hm1 : m1.mem = mA.mem)
    (h1' : ∀ q, phys v = some q → m1.reg q = mA.reg q) : vget m1 v = vget m v ∧ vget mA v = vget m v := by
  have r5 : mA.reg 5 = m.reg 5 := by rw [hr, upd_ne (by decide)]
  cases hp : phys v with
  | some q =>
    have q4 := (phys_ne hp).1
    rw [vget_phys hp, vget_phys hp, vget_phys hp, h1' q hp, hr, upd_ne q4]
    exact ⟨rfl, rfl⟩
  | none =>
    rw [vget_spill hp, vget_spill hp, vget_spill hp]
    unfold vslot
    have r15 : m1.reg 5 = m.reg 5 := by rw [h1, r5]
    rw [hm1, r15, hm, r5]
    have := read64_write64_dj (m := m.mem) (a := m.reg 4 - 8) (b := m.reg 5 + sx8 (spillDisp v)) (m.reg 13)
      (hso v (phys_none hv hp)).1
    exact ⟨this, this⟩

/-- To the `jno`: R13 holds the sum, its old value is the word below RSP. -/
theorem seg_addPre {sub : Bool} {a b : Nat} (ha : okReg a) (hb : okReg b) :
    Seg (addPreT sub a b) (fun m m2 => StackOk m → (∀ m1 : X, m1.reg 4 = m.reg 4 - 8 → m1.reg 5 = m.reg 5 → StackOk m1) →
      m2.reg = upd (upd m.reg 4 (m.reg 4 - 8)) 13 ((chkAlu sub).val (vget m a) (vget m b)) ∧
      m2.of = chkOv (if sub then .sub else .add) (vget m a) (vget m b) ∧
      (m2.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13) ∨
        ∃ w, m2.mem = write64 (write64 m.mem (m.reg 4 - 8) (m.reg 13)) (m.reg 4 - 8 - 8) w)) := by
  have h13 : R16 13 := by decide
  have pa13 : ∀ q, phys a = some q → q ≠ 13 := fun q hq => (phys_ne hq).2.2
  have pre := (seg_push h13).seq (seg_s1 (a := a) h13)
  cases hpb : phys b with
  | some q =>
    have e : addPreT sub a b = (ePush 13 ++ (match phys a with
        | some q => if q = 13 then [] else eMovRR 13 q
        | none => loadV a 13)) ++ eAlu (chkAlu sub).opc 13 q := by
      simp only [addPreT, hpb]; rfl
    rw [e]
    refine (pre.seq (seg_alu (op := chkAlu sub) (by cases sub <;> decide) h13 (phys_lt hpb))).mono ?_
    rintro m m2 ⟨m1, ⟨mA, hA, h1⟩, h2⟩ hso _
    have rA : mA.reg = upd m.reg 4 (m.reg 4 - 8) := by rw [hA]
    have memA : mA.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13) := by rw [hA]
    obtain ⟨r1, mem1, -⟩ := h1
    have q13 := (phys_ne hpb).2.2
    have q4 := (phys_ne hpb).1
    obtain ⟨-, vaA⟩ := vget_push13 hso rA memA ha (by rw [r1, upd_ne (by decide)]) mem1 fun q' hq' => by
      rw [r1, upd_ne (pa13 q' hq')]
    have c13 : m1.reg 13 = vget m a := by rw [r1, upd_eq, vaA]
    have cq : m1.reg q = vget m b := by rw [r1, upd_ne q13, rA, upd_ne q4, vget_phys hpb]
    have r2 : m2.reg = upd m1.reg 13 ((chkAlu sub).val (m1.reg 13) (m1.reg q)) := by rw [h2]; rfl
    have f2 : m2.of = (Alu.flags (chkAlu sub) (m1.reg 13) (m1.reg q)).2.2.2 := by rw [h2]; rfl
    have mem2 : m2.mem = m1.mem := by rw [h2]; rfl
    refine ⟨?_, by rw [f2, c13, cq]; cases sub <;> rfl, .inl (by rw [mem2, mem1, memA])⟩
    rw [r2, c13, cq, r1, upd_upd, rA]
  | none =>
    have hbs := phys_none hb hpb
    have e : addPreT sub a b = (ePush 13 ++ (match phys a with
        | some q => if q = 13 then [] else eMovRR 13 q
        | none => loadV a 13)) ++ (ePush 0 ++ loadV b 0 ++ eAlu (chkAlu sub).opc 13 0 ++ ePop 0) := by
      simp only [addPreT, hpb]; rfl
    rw [e]
    refine (pre.seq (seg_s2sX (op := chkAlu sub) (by cases sub <;> decide) h13 (by decide) (by decide) (by decide)
      (by decide) (by decide) hpb hbs)).mono ?_
    rintro m m2 ⟨m1, ⟨mA, hA, h1⟩, h2⟩ hso hso8
    have rA : mA.reg = upd m.reg 4 (m.reg 4 - 8) := by rw [hA]
    have memA : mA.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13) := by rw [hA]
    obtain ⟨r1, mem1, -⟩ := h1
    obtain ⟨-, vaA⟩ := vget_push13 hso rA memA ha (by rw [r1, upd_ne (by decide)]) mem1 fun q' hq' => by
      rw [r1, upd_ne (pa13 q' hq')]
    obtain ⟨vb1, -⟩ := vget_push13 hso rA memA hb (by rw [r1, upd_ne (by decide)]) mem1
      fun q hq => by rw [hpb] at hq; cases hq
    have a4 : m1.reg 4 = m.reg 4 - 8 := by rw [r1, upd_ne (by decide), rA, upd_eq]
    have a5 : m1.reg 5 = m.reg 5 := by rw [r1, upd_ne (by decide), rA, upd_ne (by decide)]
    obtain ⟨r2, f2, mem2⟩ := h2 (hso8 m1 a4 a5)
    have c13 : m1.reg 13 = vget m a := by rw [r1, upd_eq, vaA]
    refine ⟨?_, ?_, .inr ⟨m1.reg 0, by rw [mem2, mem1, memA, a4]⟩⟩
    · rw [r2, c13, vb1, r1, upd_upd, rA]
    · have := congrArg (fun t => t.2.2.2) f2
      simp only at this
      rw [this, c13, vb1]; cases sub <;> rfl

theorem seg_imulF {d s : Nat} (hd : R16 d) (hs : R16 s) :
    Seg (eImul d s) (fun m m' => m'.reg = upd m.reg d (m.reg d * m.reg s) ∧ m'.mem = m.mem ∧
      m'.of = mulOv (m.reg d) (m.reg s)) :=
  Seg.one (fun h r => decode_imul h r hd hs)
    (fun m => ⟨_, .imul (zf := m.zf) (sf := m.sf)⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl, rfl⟩)

/-- `mul-checked` to the `jno`: R13 holds the product, its old value is the word below RSP. -/
theorem seg_mulPre {a b : Nat} (ha : okReg a) (hb : okReg b) :
    Seg (mulPreT a b) (fun m m2 => StackOk m → (∀ m1 : X, m1.reg 4 = m.reg 4 - 8 → m1.reg 5 = m.reg 5 → StackOk m1) →
      m2.reg = upd (upd m.reg 4 (m.reg 4 - 8)) 13 (mulW (vget m a) (vget m b)) ∧
      m2.of = mulOv (sarW (vget m a) 1) (vget m b) ∧
      (m2.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13) ∨
        ∃ w, m2.mem = write64 (write64 m.mem (m.reg 4 - 8) (m.reg 13)) (m.reg 4 - 8 - 8) w)) := by
  have h13 : R16 13 := by decide
  have h0 : R16 0 := by decide
  -- what the three leave: R13 = Va >> 1 over a push of R13
  have pre : Seg (ePush 13 ++ loadV a 13 ++ eShImm Sh.sar.ext 13 1) (fun m m1 => StackOk m →
      m1.reg = upd (upd m.reg 4 (m.reg 4 - 8)) 13 (sarW (vget m a) 1) ∧
      m1.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13)) := by
    refine (((seg_push h13).seq (seg_loadV (v := a) h13)).seq (seg_shImm .sar h13 (by decide : 1 < 256))).mono ?_
    rintro m m1 ⟨mL, ⟨mA, hA, rL, memL, -⟩, r1, mem1⟩ hso
    have rA : mA.reg = upd m.reg 4 (m.reg 4 - 8) := by rw [hA]
    have memA : mA.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13) := by rw [hA]
    obtain ⟨-, vaA⟩ := vget_push13 hso rA memA ha (m1 := mA) rfl rfl fun _ _ => rfl
    exact ⟨by rw [r1, rL, upd_eq, upd_upd, vaA, sar1, rA], by rw [mem1, memL, memA]⟩
  cases hpb : phys b with
  | some q =>
    have e : mulPreT a b = ePush 13 ++ loadV a 13 ++ eShImm Sh.sar.ext 13 1 ++ eImul 13 q := by
      simp only [mulPreT, hpb]; rfl
    rw [e]
    refine (pre.seq (seg_imulF h13 (phys_lt hpb))).mono ?_
    rintro m m2 ⟨m1, H1, r2, mem2, of2⟩ hso _
    obtain ⟨r1, mem1⟩ := H1 hso
    have q13 := (phys_ne hpb).2.2
    have q4 := (phys_ne hpb).1
    have c13 : m1.reg 13 = sarW (vget m a) 1 := by rw [r1, upd_eq]
    have cq : m1.reg q = vget m b := by rw [r1, upd_ne q13, upd_ne q4, vget_phys hpb]
    refine ⟨?_, by rw [of2, c13, cq], .inl (by rw [mem2, mem1])⟩
    rw [r2, c13, cq, r1, upd_upd]; rfl
  | none =>
    have hbs := phys_none hb hpb
    have e : mulPreT a b = ePush 13 ++ loadV a 13 ++ eShImm Sh.sar.ext 13 1 ++
        (ePush 0 ++ (loadV b 0 ++ eImul 13 0) ++ ePop 0) := by
      simp only [mulPreT, hpb, List.append_assoc]; rfl
    rw [e]
    refine (pre.seq (seg_wrap1 (x := b) h0 (by decide) (seg_imulF h13 h0))).mono ?_
    rintro m m2 ⟨m1, H1, H2⟩ hso _
    obtain ⟨r1, mem1⟩ := H1 hso
    have a4 : m1.reg 4 = m.reg 4 - 8 := by rw [r1, upd_ne (by decide), upd_eq]
    have a5 : m1.reg 5 = m.reg 5 := by rw [r1, upd_ne (by decide), upd_ne (by decide)]
    obtain ⟨mB, mC, rB, memB, -, ⟨rC, memC, ofC⟩, rD, memD, fD⟩ := H2 fun _ => by
      have e : vslot m1 b = vslot m b := by unfold vslot; rw [a5]
      rw [a4, sub8_8, e]; exact (hso b hbs).2
    have vb1 : vget m1 b = vget m b := by
      rw [vget_spill hpb, vget_spill hpb]; unfold vslot
      rw [a5, mem1]; exact read64_write64_dj _ _ (hso b hbs).1
    have b13 : mB.reg 13 = sarW (vget m a) 1 := by rw [rB, upd_ne (by decide), upd_ne (by decide), r1, upd_eq]
    have b0 : mB.reg 0 = vget m b := by rw [rB, upd_eq, vb1]
    have c4 : mC.reg 4 = m.reg 4 - 8 - 8 := by rw [rC, upd_ne (by decide), rB, upd_ne (by decide), upd_eq, a4]
    have memC' : mC.mem = write64 (write64 m.mem (m.reg 4 - 8) (m.reg 13)) (m.reg 4 - 8 - 8) (m1.reg 0) := by
      rw [memC, memB, a4, mem1]
    have m10 : m1.reg 0 = m.reg 0 := by rw [r1, upd_ne (by decide), upd_ne (by decide)]
    refine ⟨?_, ?_, .inr ⟨m1.reg 0, by rw [memD, memC']⟩⟩
    · rw [rD, c4, memC', read64_write64, UInt64.sub_add_cancel, m10]
      funext q
      by_cases q0 : q = 0
      · subst q0; rw [upd_eq, upd_ne (by decide), upd_ne (by decide)]
      · rw [upd_ne q0]
        by_cases q4 : q = 4
        · subst q4; rw [upd_eq, upd_ne (by decide), upd_eq]
        · rw [upd_ne q4, rC]
          by_cases q13 : q = 13
          · subst q13; rw [upd_eq, upd_eq, b13, b0]; rfl
          · rw [upd_ne q13, upd_ne q13, rB, upd_ne q0, upd_ne q4, r1, upd_ne q13, upd_ne q4]
    · have := congrArg (fun t => t.2.2.2) fD
      simp only [Fl] at this
      rw [this, ofC, b13, b0]

theorem seg_chkPre {ck : Chk} {a b : Nat} (ha : okReg a) (hb : okReg b) :
    Seg (chkPreT ck a b) (fun m m2 => StackOk m → (∀ m1 : X, m1.reg 4 = m.reg 4 - 8 → m1.reg 5 = m.reg 5 → StackOk m1) →
      m2.reg = upd (upd m.reg 4 (m.reg 4 - 8)) 13 (chkVal ck (vget m a) (vget m b)) ∧
      m2.of = chkOv ck (vget m a) (vget m b) ∧
      (m2.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13) ∨
        ∃ w, m2.mem = write64 (write64 m.mem (m.reg 4 - 8) (m.reg 13)) (m.reg 4 - 8 - 8) w)) := by
  cases ck
  · exact seg_addPre (sub := false) ha hb
  · exact seg_addPre (sub := true) ha hb
  · exact seg_mulPre ha hb

/-- With room below RSP, a state one word further down still has the two words below its RSP clear of
the spill slots. -/
theorem ARep.stackOk8 {c : Ctx} {K : Nat → Bool} {A : Act} {m : X} (h : ARep c K A m) (hz : c.room m 40)
    {m1 : X} (h4 : m1.reg 4 = m.reg 4 - 8) (h5 : m1.reg 5 = m.reg 5) : StackOk m1 := by
  have hg := h.geo; have hb := h.bp_big; have ht := h.top; have hh := h.hi
  unfold frameBytes at hg hb; unfold Env.room at hz
  intro v hv
  have sl := slot_toNat (m := m) hv (by rw [h.bp]; omega)
  have := spilled_range hv
  rw [h.bp] at sl
  have es : vslot m1 v = vslot m v := by unfold vslot; rw [h5]
  rw [es, h4]
  have e16 : (m.reg 4 - 8 - 8).toNat = (m.reg 4).toNat - 16 := by
    simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow]; omega
  have e24 : (m.reg 4 - 8 - 16).toNat = (m.reg 4).toNat - 24 := by
    simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow]; omega
  exact ⟨dj_nat (by omega) (by omega) (by omega), dj_nat (by omega) (by omega) (by omega)⟩

theorem sub88 {r : UInt64} (h : 16 ≤ r.toNat) : r - 8 - 8 = r - 16 :=
  UInt64.toNat_inj.mp (by simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow]; omega)

/-- The fast path, when the result has no signed overflow. -/
theorem chk_run {ck : Chk} {d a b : Nat} (hd : okReg d) (ha : okReg a) (hb : okReg b) {k : Int} (hk : rel32 k)
    {code : List UInt8} {base a0 c e b0 : Nat} (h1 : HasAt code base a0 (chkPreT ck a b ++ eJccTo 1 k) c)
    (hce : (c : Int) + k = e) (h2 : HasAt code base e (addPostT d) b0)
    {m : X} (hm : m.rip = a0) {s : S} (hr : Rep s m) (hso : StackOk m)
    (hso8 : ∀ m1 : X, m1.reg 4 = m.reg 4 - 8 → m1.reg 5 = m.reg 5 → StackOk m1) (h16 : 16 ≤ (m.reg 4).toNat)
    (hov : chkOv ck (s.reg a) (s.reg b) = false) :
    Reaches code base (fun m' => m'.rip = b0 ∧ VRep (clob d) (s.set d (chkVal ck (s.reg a) (s.reg b))).clobber m' ∧
      FlagsOk (s.set d (chkVal ck (s.reg a) (s.reg b))).clobber m' ∧ Frame m m') m := by
  have h13 : R16 13 := by decide
  have hdl := dest_lt d
  have hdn := dest_ne d
  obtain ⟨hb0, hc, rest, hd0⟩ := h1
  have va : vget m a = s.reg a := hr.1 a ha rfl
  have vb : vget m b = s.reg b := hr.1 b hb rfl
  refine (seg_chkPre ha hb code (eJccTo 1 k ++ rest) base a0 hb0 (by rw [hd0, List.append_assoc]) m hm).trans ?_
  rintro m2 ⟨hr2, H2⟩
  obtain ⟨r2, of2, mem2⟩ := H2 hso hso8
  have hd9 : code.drop (a0 + (chkPreT ck a b).length - base) = eJccTo Cc.no.nibble k ++ rest := by
    rw [show a0 + (chkPreT ck a b).length - base = (a0 - base) + (chkPreT ck a b).length by omega, ← List.drop_drop,
      hd0, List.append_assoc, List.drop_left]; rfl
  refine (reach_jcc .no hk.1 hk.2 (by omega) hd9 hr2).trans ?_
  rintro m3 rfl
  have hl : (chkPreT ck a b ++ eJccTo 1 k).length = (chkPreT ck a b).length + 6 := by simp [eJccTo, le32]
  have hj : jccTo .no m2 (a0 + (chkPreT ck a b).length) k = e := by
    have ho : Cc.holds .no m2 = true := by simp only [Cc.holds, of2, va, vb, hov]; rfl
    simp only [jccTo, ho, ite_true]
    rw [show a0 + (chkPreT ck a b).length + 6 = c by rw [hc, hl]; omega, hce, Int.toNat_natCast]
  -- after the jump: `mov dd, r13 ; pop r13`
  have hlt := toNat_lt64 (m.reg 4)
  have rd13 : read64 m2.mem (m.reg 4 - 8) = m.reg 13 := by
    rcases mem2 with h | ⟨w, h⟩ <;> rw [h]
    · exact read64_write64 _ _ _
    · rw [sub88 h16, rd_other (a := m.reg 4 - 16) (b := m.reg 4 - 8) _ _ (by simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow]; omega)
        (by simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow]; omega)
        (by simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow]; omega)]
      exact read64_write64 _ _ _
  have sw : StackW m m2 := by
    rcases mem2 with h | ⟨w, h⟩
    · exact .inr (.inl ⟨_, h⟩)
    · exact .inr (.inr ⟨_, w, by rw [h, sub88 h16]⟩)
  have body := (seg_movRR hdl h13).seq (seg_pop h13 (by decide))
  -- what the body leaves: Vd's register has the sum, the rest as at the start
  have post : ∀ m3 m5 : X, m3.reg = m2.reg → m3.mem = m2.mem →
      (∃ m4 : X, m4 = { m3 with rip := m4.rip, reg := upd m3.reg (dest d) (m3.reg 13) } ∧
      m5 = { m4 with rip := m5.rip, reg := upd (upd m4.reg 4 (m4.reg 4 + 8)) 13 (read64 m4.mem (m4.reg 4)) }) →
      m5.reg = upd m.reg (dest d) (chkVal ck (s.reg a) (s.reg b)) ∧ StackW m m5 := by
    rintro m3 m5 r3 mem3 ⟨m4, h4, h5⟩
    have r4 : m4.reg = upd m2.reg (dest d) (m2.reg 13) := by rw [h4]; simp only; rw [r3]
    have mem4 : m4.mem = m2.mem := by rw [h4]; exact mem3
    have r5 : m5.reg = upd (upd m4.reg 4 (m4.reg 4 + 8)) 13 (read64 m4.mem (m4.reg 4)) := by rw [h5]
    have mem5 : m5.mem = m4.mem := by rw [h5]
    have e4 : m4.reg 4 = m.reg 4 - 8 := by rw [r4, upd_ne (Ne.symm hdn.1), r2, upd_ne (by decide), upd_eq]
    have e13 : m2.reg 13 = chkVal ck (s.reg a) (s.reg b) := by rw [r2, upd_eq, va, vb]
    have sw5 : StackW m m5 := by
      unfold StackW at sw ⊢; rw [mem5, mem4]; exact sw
    refine ⟨?_, sw5⟩
    funext q
    rw [r5]
    by_cases q13 : q = 13
    · subst q13; rw [upd_eq, upd_ne (Ne.symm hdn.2.2), e4, mem4, rd13]
    rw [upd_ne q13]
    by_cases q4 : q = 4
    · subst q4; rw [upd_eq, e4, UInt64.sub_add_cancel, upd_ne (Ne.symm hdn.1)]
    rw [upd_ne q4, r4]
    by_cases qd : q = dest d
    · subst qd; rw [upd_eq, upd_eq, e13]
    rw [upd_ne qd, upd_ne qd, r2, upd_ne q13, upd_ne q4]
  unfold addPostT at h2
  cases hpd : phys d with
  | some pd =>
    have hdd : dest d = pd := by simp [dest, hpd]
    have hss : storeScratch d = [] := by simp [storeScratch, phys_some_not_spilled hpd]
    rw [hss, List.append_nil] at h2
    obtain ⟨hbe, hbl, rest2, hd2⟩ := h2
    refine (body code rest2 base e hbe hd2 _ hj).mono ?_
    rintro m5 ⟨hr5, H⟩
    rw [← hbl] at hr5
    obtain ⟨r5, w5⟩ := post _ m5 rfl rfl H
    rw [hdd] at r5
    have h5 : m5.reg 5 = m.reg 5 := by rw [r5, upd_ne (by have := (phys_ne hpd).2.1; omega)]
    refine ⟨hr5, ?_, clobbered _ _, Frame.stackw ?_ h5 ?_ w5⟩
    · exact vrep_mono (vrep_congr (vrep_reg (m' := { m with reg := m5.reg }) hr.1 hpd r5 rfl)
        fun v hv => vget_sw hso h5 w5 hv) fun _ _ => rfl
    · rw [r5, upd_ne (by have := (phys_ne hpd).1; omega)]
    · rw [r5, upd_ne (by have := (phys_ne hpd).2.2; omega)]
  | none =>
    have hsd := phys_none hd hpd
    have hdd : dest d = 0 := by simp [dest, hpd]
    have hss : storeScratch d = eStore (spillDisp d) 0 := by simp [storeScratch, storeV, hsd, hpd]
    rw [hss] at h2
    obtain ⟨hbe, hbl, rest2, hd2⟩ := h2
    refine ((body.seq (seg_store (by decide : R16 0) _)) code rest2 base e hbe hd2 _ hj).mono ?_
    rintro m6 ⟨hr6, m5, H, h6⟩
    rw [← hbl] at hr6
    obtain ⟨r5, w5⟩ := post _ m5 rfl rfl H
    rw [hdd] at r5
    have h5 : m5.reg 5 = m.reg 5 := by rw [r5, upd_ne (by decide)]
    have r6 : m6.reg = m5.reg := by rw [h6]
    have mem6 : m6.mem = write64 m5.mem (vslot m5 d) (chkVal ck (s.reg a) (s.reg b)) := by
      have e0 : m5.reg 0 = chkVal ck (s.reg a) (s.reg b) := by rw [r5, upd_eq]
      rw [h6]; show write64 _ _ (m5.reg 0) = _; rw [e0]; rfl
    have hv5 := vrep_congr (vrep_clob (m' := { m with reg := m5.reg }) hr.1
      (show phys 16 = some 0 from rfl) r5 rfl) fun v hv => vget_sw hso h5 w5 hv
    refine ⟨hr6, vrep_mono (vrep_slot hv5 hsd r6 mem6) (fun v hk => by simpa [clob, hsd] using hk),
      clobbered _ _, (Frame.stackw ?_ h5 ?_ w5).trans (Frame.slot hsd r6 mem6)⟩
    · rw [r5, upd_ne (by decide)]
    · rw [r5, upd_ne (by decide)]

end Mvmproof
