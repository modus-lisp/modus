import Mvmproof.Proofs.Move

/-!
# The three-operand ALU family: `add sub adds subs band bor bxor`

`aluRRR opc d a b` is `s1` (Va into `dd`, Vd's register or RAX), `s2` (`op dd, Vb`, through a
pushed temporary when Vb is spilled) and the spill store.  When Vb lives in `dd` and Va does
not, `s1` would overwrite Vb before `s2` reads it (bug 1 in `docs/divergence.md`), so that case
saves Vb in R13 first (`seg_alias`).
-/

namespace Mvmproof
variable [Gca]

/-! ## Field relations -/

/-- Register `p` gets `w`; memory and flags stay. -/
def Upd (p : Nat) (w : UInt64) (m m' : X) : Prop :=
  m'.reg = upd m.reg p w ∧ m'.mem = m.mem ∧ m'.zf = m.zf ∧ m'.sf = m.sf ∧ m'.cf = m.cf ∧ m'.of = m.of

/-- Memory is unchanged, or one or two words were pushed below RSP. -/
def StackW (m m' : X) : Prop := m'.mem = m.mem ∨ (∃ w, m'.mem = write64 m.mem (m.reg 4 - 8) w) ∨
  ∃ w1 w2, m'.mem = write64 (write64 m.mem (m.reg 4 - 8) w1) (m.reg 4 - 16) w2

theorem upd_self (f : Nat → UInt64) (p : Nat) : upd f p (f p) = f := by
  funext q; simp only [upd]; split <;> simp_all

theorem upd_upd (f : Nat → UInt64) (p : Nat) (a b : UInt64) : upd (upd f p a) p b = upd f p b := by
  funext q; simp only [upd]; split <;> simp_all

theorem upd_ne {f : Nat → UInt64} {p q : Nat} (h : q ≠ p) (w : UInt64) : upd f p w q = f q := by
  simp [upd, h]

theorem upd_eq (f : Nat → UInt64) (p : Nat) (w : UInt64) : upd f p w p = w := by simp [upd]

theorem StackOk.of_regs {m m' : X} (h : StackOk m) (h4 : m'.reg 4 = m.reg 4) (h5 : m'.reg 5 = m.reg 5) :
    StackOk m' := by
  intro v hv; unfold vslot; rw [h4, h5]; exact h v hv

/-- A push leaves every vreg where it was. -/
theorem vget_sw {m m' : X} (hst : StackOk m) (h5 : m'.reg 5 = m.reg 5) (hw : StackW m m') {v : Nat}
    (hv : okReg v) : vget m' v = vget { m with reg := m'.reg } v := by
  unfold vget
  cases h : phys v with
  | some p => rfl
  | none =>
    have hd := hst v (phys_none hv h)
    show read64 m'.mem (m'.reg 5 + _) = read64 m.mem (m'.reg 5 + _)
    rw [h5]
    rcases hw with hm | ⟨w, hm⟩ | ⟨w1, w2, hm⟩
    · rw [hm]
    · rw [hm]; exact read64_write64_dj _ _ hd.1
    · rw [hm]; exact (read64_write64_dj _ _ hd.2).trans (read64_write64_dj _ _ hd.1)

theorem vrep_congr {k : Nat → Bool} {s : S} {m m' : X} (h : VRep k s m)
    (he : ∀ v, okReg v → vget m' v = vget m v) : VRep k s m' := fun v hv hk => by
  rw [he v hv]; exact h v hv hk

theorem push_room (r x : UInt64) (h : 16 ≤ (x - (r - 16)).toNat) : 8 ≤ (x - (r - 8)).toNat := by
  simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow] at *
  have := toNat_lt64 r; have := toNat_lt64 x
  omega

theorem Frame.stackw {m m' : X} (h4 : m'.reg 4 = m.reg 4) (h5 : m'.reg 5 = m.reg 5)
    (h13 : m'.reg 13 = m.reg 13) (hw : StackW m m') : Frame m m' := by
  refine ⟨h4, h5, h13, fun x _ hk => ?_⟩
  rcases hw with hm | ⟨w, hm⟩ | ⟨w1, w2, hm⟩
  · rw [hm]
  · rw [hm]; exact write64_other _ _ _ x (push_room _ _ hk)
  · rw [hm, write64_other _ _ _ x (by omega)]; exact write64_other _ _ _ x (push_room _ _ hk)

theorem StackW.of {m m1 m2 : X} (hm : m1.mem = m.mem) (h4 : m1.reg 4 = m.reg 4) (h : StackW m1 m2) :
    StackW m m2 := by
  rcases h with h | ⟨w, h⟩ | ⟨w1, w2, h⟩
  · exact .inl (h.trans hm)
  · exact .inr (.inl ⟨w, by rw [h, hm, h4]⟩)
  · exact .inr (.inr ⟨w1, w2, by rw [h, hm, h4]⟩)

/-! ## The three parts of the template -/

/-- `s1`: Va into `dd`. -/
theorem seg_s1 {dd a : Nat} (hdd : dd < 16) :
    Seg (match phys a with
      | some q => if q = dd then [] else eMovRR dd q
      | none => loadV a dd) (fun m m1 => Upd dd (vget m a) m m1) := by
  split
  · rename_i q hq
    split
    · rename_i he; subst he
      refine Seg.nil.mono fun m m1 h => ?_
      subst h; rw [vget_phys hq]; exact ⟨(upd_self _ _).symm, rfl, rfl, rfl, rfl, rfl⟩
    · refine (seg_movRR hdd (phys_lt hq)).mono fun m m1 h => ?_
      rw [vget_phys hq]
      exact ⟨by rw [h], by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩
  · rename_i hq
    simp only [loadV, hq]
    refine (seg_load hdd _).mono fun m m1 h => ?_
    rw [vget_spill hq]
    exact ⟨by rw [h]; rfl, by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩

/-- What `s2` does: `dd op= Vb`. -/
def AluOut (op : Alu) (dd b : Nat) (m1 m2 : X) : Prop :=
  StackOk m1 → m2.reg = upd m1.reg dd (op.val (m1.reg dd) (vget m1 b)) ∧
    (m2.zf, m2.sf, m2.cf, m2.of) = op.flags (m1.reg dd) (vget m1 b) ∧ StackW m1 m2

/-- `s2` with Vb spilled: push a temporary, load Vb into it, operate, pop it back.  The memory
is the start's with the temporary's word below RSP. -/
theorem seg_s2sX {op : Alu} (hop : op ≠ .cmp) {dd b tmp : Nat} (hdd : dd < 16) (hd4 : dd ≠ 4)
    (ht : tmp < 16) (ht4 : tmp ≠ 4) (ht5 : tmp ≠ 5) (htd : tmp ≠ dd) (hb : phys b = none)
    (hbs : spilled b = true) :
    Seg (ePush tmp ++ loadV b tmp ++ eAlu op.opc dd tmp ++ ePop tmp) (fun m1 m2 =>
      StackOk m1 → m2.reg = upd m1.reg dd (op.val (m1.reg dd) (vget m1 b)) ∧
      (m2.zf, m2.sf, m2.cf, m2.of) = op.flags (m1.reg dd) (vget m1 b) ∧
      m2.mem = write64 m1.mem (m1.reg 4 - 8) (m1.reg tmp)) := by
  simp only [loadV, hb]
  refine ((((seg_push ht).seq (seg_load ht _)).seq (seg_alu hop hdd ht)).seq (seg_pop ht ht4)).mono ?_
  rintro m1 m2 ⟨mC, ⟨mB, ⟨mA, hA, hB⟩, hC⟩, hD⟩ hst
  have rA : mA.reg = upd m1.reg 4 (m1.reg 4 - 8) := by rw [hA]
  have memA : mA.mem = write64 m1.mem (m1.reg 4 - 8) (m1.reg tmp) := by rw [hA]
  have rB : mB.reg = upd mA.reg tmp (read64 mA.mem (mA.reg 5 + sx8 (spillDisp b))) := by rw [hB]
  have memB : mB.mem = mA.mem := by rw [hB]
  have rC : mC.reg = upd mB.reg dd (op.val (mB.reg dd) (mB.reg tmp)) := by rw [hC]; rfl
  have memC : mC.mem = mB.mem := by rw [hC]; rfl
  have fC : (mC.zf, mC.sf, mC.cf, mC.of) = op.flags (mB.reg dd) (mB.reg tmp) := by rw [hC]; rfl
  have rD : m2.reg = upd (upd mC.reg 4 (mC.reg 4 + 8)) tmp (read64 mC.mem (mC.reg 4)) := by rw [hD]
  have memD : m2.mem = mC.mem := by rw [hD]
  have fD : (m2.zf, m2.sf, m2.cf, m2.of) = (mC.zf, mC.sf, mC.cf, mC.of) := by rw [hD]
  have a5 : mA.reg 5 = m1.reg 5 := by rw [rA, upd_ne (by decide)]
  have vb : read64 mA.mem (mA.reg 5 + sx8 (spillDisp b)) = vget m1 b := by
    rw [memA, a5, vget_spill hb]; exact read64_write64_dj _ _ (hst b hbs).1
  have bdd : mB.reg dd = m1.reg dd := by rw [rB, upd_ne (Ne.symm htd), rA, upd_ne hd4]
  have btmp : mB.reg tmp = vget m1 b := by rw [rB, upd_eq, vb]
  have c4 : mC.reg 4 = m1.reg 4 - 8 := by
    rw [rC, upd_ne (Ne.symm hd4), rB, upd_ne (Ne.symm ht4), rA, upd_eq]
  have cmem : mC.mem = write64 m1.mem (m1.reg 4 - 8) (m1.reg tmp) := by rw [memC, memB, memA]
  refine ⟨?_, by rw [fD, fC, bdd, btmp], by rw [memD, cmem]⟩
  funext q
  rw [rD]
  by_cases hq : q = tmp
  · subst hq; rw [upd_eq, upd_ne htd, c4, cmem, read64_write64]
  · rw [upd_ne hq]
    by_cases h4 : q = 4
    · subst h4; rw [upd_eq, c4, UInt64.sub_add_cancel, upd_ne (Ne.symm hd4)]
    · rw [upd_ne h4, rC]
      by_cases hqd : q = dd
      · subst hqd; rw [upd_eq, upd_eq, bdd, btmp]
      · rw [upd_ne hqd, upd_ne hqd, rB, upd_ne hq, rA, upd_ne h4]

theorem seg_s2s {op : Alu} (hop : op ≠ .cmp) {dd b tmp : Nat} (hdd : dd < 16) (hd4 : dd ≠ 4)
    (ht : tmp < 16) (ht4 : tmp ≠ 4) (ht5 : tmp ≠ 5) (htd : tmp ≠ dd) (hb : phys b = none)
    (hbs : spilled b = true) :
    Seg (ePush tmp ++ loadV b tmp ++ eAlu op.opc dd tmp ++ ePop tmp) (AluOut op dd b) :=
  (seg_s2sX hop hdd hd4 ht ht4 ht5 htd hb hbs).mono fun _ _ h hst =>
    let ⟨r, f, mm⟩ := h hst; ⟨r, f, .inr (.inl ⟨_, mm⟩)⟩

/-- `s2`. -/
theorem seg_s2 {op : Alu} (hop : op ≠ .cmp) {dd b : Nat} (hdd : dd < 16) (hd4 : dd ≠ 4)
    (hb : okReg b) :
    Seg (match phys b with
      | some q => eAlu op.opc dd q
      | none =>
        let tmp := if dd = 0 then 13 else 0
        ePush tmp ++ loadV b tmp ++ eAlu op.opc dd tmp ++ ePop tmp) (AluOut op dd b) := by
  split
  · rename_i q hq
    refine (seg_alu hop hdd (phys_lt hq)).mono fun m1 m2 h _ => ?_
    rw [vget_phys hq]
    exact ⟨by rw [h]; rfl, by rw [h]; rfl, .inl (by rw [h]; rfl)⟩
  · rename_i hq
    exact seg_s2s hop hdd hd4 (by split <;> decide) (by split <;> decide) (by split <;> decide)
      (by split <;> omega) hq (phys_none hb hq)

/-- What the template body (before the spill store) does: `dd := op Va Vb`. -/
def BodyOut (op : Alu) (dd a b : Nat) (m m2 : X) : Prop :=
  StackOk m → m2.reg = upd m.reg dd (op.val (vget m a) (vget m b)) ∧
    (m2.zf, m2.sf, m2.cf, m2.of) = op.flags (vget m a) (vget m b) ∧ StackW m m2

/-- Vb lives in `dd` and Va does not: Vb is saved in R13, Va moved into `dd`, `dd op= r13`. -/
theorem seg_alias {op : Alu} (hop : op ≠ .cmp) {dd a b : Nat} (hdd : dd < 16)
    (hdn : dd ≠ 4 ∧ dd ≠ 5 ∧ dd ≠ 13) (ha : okReg a) (hb : phys b = some dd)
    (hna : phys a ≠ some dd) :
    Seg (ePush 13 ++ eMovRR 13 dd ++ (match phys a with
      | some q => if q = dd then [] else eMovRR dd q
      | none => loadV a dd) ++ eAlu op.opc dd 13 ++ ePop 13) (BodyOut op dd a b) := by
  have h13 : R16 13 := by decide
  refine (((((seg_push h13).seq (seg_movRR h13 hdd)).seq (seg_s1 hdd)).seq
    (seg_alu hop hdd h13)).seq (seg_pop h13 (by decide))).mono ?_
  rintro m m2 ⟨mD, ⟨mC, ⟨mB, ⟨mA, hA, hB⟩, hC⟩, hD⟩, hE⟩ hst
  have rA : mA.reg = upd m.reg 4 (m.reg 4 - 8) := by rw [hA]
  have memA : mA.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13) := by rw [hA]
  have rB : mB.reg = upd mA.reg 13 (mA.reg dd) := by rw [hB]
  have memB : mB.mem = mA.mem := by rw [hB]
  obtain ⟨rC, memC, -⟩ := hC
  have rD : mD.reg = upd mC.reg dd (op.val (mC.reg dd) (mC.reg 13)) := by rw [hD]; rfl
  have memD : mD.mem = mC.mem := by rw [hD]; rfl
  have fD : (mD.zf, mD.sf, mD.cf, mD.of) = op.flags (mC.reg dd) (mC.reg 13) := by rw [hD]; rfl
  have r2 : m2.reg = upd (upd mD.reg 4 (mD.reg 4 + 8)) 13 (read64 mD.mem (mD.reg 4)) := by rw [hE]
  have mem2 : m2.mem = mD.mem := by rw [hE]
  have f2 : (m2.zf, m2.sf, m2.cf, m2.of) = (mD.zf, mD.sf, mD.cf, mD.of) := by rw [hE]
  have vb : vget m b = m.reg dd := vget_phys hb
  have vaB : vget mB a = vget m a := by
    cases hpa : phys a with
    | some q =>
      have q4 := (phys_ne hpa).1
      have q13 := (phys_ne hpa).2.2
      rw [vget_phys hpa, vget_phys hpa, rB, upd_ne q13, rA, upd_ne q4]
    | none =>
      rw [vget_spill hpa, vget_spill hpa]
      unfold vslot
      rw [memB, memA, rB, upd_ne (by decide), rA, upd_ne (by decide)]
      exact read64_write64_dj _ _ (hst a (phys_none ha hpa)).1
  have cdd : mC.reg dd = vget m a := by rw [rC, upd_eq, vaB]
  have c13 : mC.reg 13 = vget m b := by
    rw [rC, upd_ne (Ne.symm hdn.2.2), rB, upd_eq, rA, upd_ne hdn.1, vb]
  have d4 : mD.reg 4 = m.reg 4 - 8 := by
    rw [rD, upd_ne (Ne.symm hdn.1), rC, upd_ne (Ne.symm hdn.1), rB, upd_ne (by decide), rA, upd_eq]
  have memD' : mD.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13) := by rw [memD, memC, memB, memA]
  refine ⟨?_, by rw [f2, fD, cdd, c13], .inr (.inl ⟨m.reg 13, by rw [mem2, memD']⟩)⟩
  funext q
  rw [r2]
  by_cases q13 : q = 13
  · subst q13; rw [upd_eq, upd_ne (Ne.symm hdn.2.2), d4, memD', read64_write64]
  rw [upd_ne q13]
  by_cases q4 : q = 4
  · subst q4; rw [upd_eq, d4, UInt64.sub_add_cancel, upd_ne (Ne.symm hdn.1)]
  rw [upd_ne q4, rD]
  by_cases qd : q = dd
  · subst qd; rw [upd_eq, upd_eq, cdd, c13]
  rw [upd_ne qd, upd_ne qd, rC, upd_ne qd, rB, upd_ne q13, rA, upd_ne q4]

/-! ## The whole template -/

/-- `aluRRR` computes `op Va Vb` into Vd, clobbering VR at most when Vd is spilled. -/
theorem aluRRR_ok {op : Alu} (hop : op ≠ .cmp) {d a b : Nat} (hd : okReg d) (ha : okReg a)
    (hb : okReg b) :
    Seg (aluRRR op.opc d a b) (fun m m' => ∀ s, Rep s m → StackOk m →
      VRep (clob d) (s.set d (op.val (s.reg a) (s.reg b))) m' ∧
      (m'.zf, m'.sf, m'.cf, m'.of) = op.flags (s.reg a) (s.reg b) ∧ Frame m m') := by
  have hdl := dest_lt d
  have hdn := dest_ne d
  -- the body, either way
  have hbody : Seg (if phys b = some (dest d) ∧ phys a ≠ some (dest d) then
      ePush 13 ++ eMovRR 13 (dest d) ++ (match phys a with
        | some q => if q = dest d then [] else eMovRR (dest d) q
        | none => loadV a (dest d)) ++ eAlu op.opc (dest d) 13 ++ ePop 13
    else (match phys a with
        | some q => if q = dest d then [] else eMovRR (dest d) q
        | none => loadV a (dest d)) ++ (match phys b with
        | some q => eAlu op.opc (dest d) q
        | none =>
          let tmp := if dest d = 0 then 13 else 0
          ePush tmp ++ loadV b tmp ++ eAlu op.opc (dest d) tmp ++ ePop tmp))
      (BodyOut op (dest d) a b) := by
    split
    · rename_i hc; exact seg_alias hop hdl hdn ha hc.1 hc.2
    · rename_i hc
      refine ((seg_s1 hdl).seq (seg_s2 hop hdl hdn.1 hb)).mono ?_
      rintro m m2 ⟨m1, ⟨r1, mem1, -, -, -, -⟩, h2⟩ hst
      have hst1 : StackOk m1 := hst.of_regs (by rw [r1, upd_ne (Ne.symm hdn.1)])
        (by rw [r1, upd_ne (Ne.symm hdn.2.1)])
      obtain ⟨r2, f2, w2⟩ := h2 hst1
      have vb1 : vget m1 b = vget m b := by
        rw [vget_of_reg hdn.2.1 r1 mem1 b]
        split
        · rename_i h
          have hpa : phys a = some (dest d) := Classical.byContradiction fun h' => hc ⟨h, h'⟩
          rw [phys_inj h hpa]
        · rfl
      have d1 : m1.reg (dest d) = vget m a := by rw [r1, upd_eq]
      exact ⟨by rw [r2, d1, vb1, r1, upd_upd], by rw [f2, d1, vb1],
        w2.of mem1 (by rw [r1, upd_ne (Ne.symm hdn.1)])⟩
  -- in terms of the MVM state
  have h12 : ∀ (m m2 : X) (s : S), Rep s m → StackOk m → BodyOut op (dest d) a b m m2 →
      m2.reg = upd m.reg (dest d) (op.val (s.reg a) (s.reg b)) ∧
      (m2.zf, m2.sf, m2.cf, m2.of) = op.flags (s.reg a) (s.reg b) ∧ StackW m m2 := by
    intro m m2 s hr hst h
    rw [← hr.1 a ha rfl, ← hr.1 b hb rfl]; exact h hst
  unfold aluRRR
  cases hpd : phys d with
  | some pd =>
    have hdd : dest d = pd := by simp [dest, hpd]
    have hss : storeScratch d = [] := by simp [storeScratch, phys_some_not_spilled hpd]
    rw [hss, List.append_nil]
    refine hbody.mono ?_
    rintro m m2 h s hr hst
    obtain ⟨r2, f2, w2⟩ := h12 m m2 s hr hst h
    rw [hdd] at r2
    have h5 : m2.reg 5 = m.reg 5 := by rw [r2, upd_ne (by have := (phys_ne hpd).2.1; omega)]
    refine ⟨?_, f2, Frame.stackw ?_ h5 ?_ w2⟩
    · refine vrep_mono (vrep_congr (vrep_reg (m' := { m with reg := m2.reg }) hr.1 hpd r2 rfl)
        fun v hv => vget_sw hst h5 w2 hv) fun _ _ => rfl
    · rw [r2, upd_ne (by have := (phys_ne hpd).1; omega)]
    · rw [r2, upd_ne (by have := (phys_ne hpd).2.2; omega)]
  | none =>
    have hsd := phys_none hd hpd
    have hdd : dest d = 0 := by simp [dest, hpd]
    have hss : storeScratch d = eStore (spillDisp d) 0 := by simp [storeScratch, storeV, hsd, hpd]
    rw [hss]
    refine (hbody.seq (seg_store (by decide : R16 0) _)).mono ?_
    rintro m m3 ⟨m2, h, h3⟩ s hr hst
    obtain ⟨r2, f2, w2⟩ := h12 m m2 s hr hst h
    rw [hdd] at r2
    have h5 : m2.reg 5 = m.reg 5 := by rw [r2, upd_ne (by decide)]
    have r3 : m3.reg = m2.reg := by rw [h3]
    have mem3 : m3.mem = write64 m2.mem (vslot m2 d) (op.val (s.reg a) (s.reg b)) := by
      have e0 : m2.reg 0 = op.val (s.reg a) (s.reg b) := by rw [r2, upd_eq]
      rw [h3]; show write64 _ _ (m2.reg 0) = _; rw [e0]; rfl
    have f3 : (m3.zf, m3.sf, m3.cf, m3.of) = (m2.zf, m2.sf, m2.cf, m2.of) := by rw [h3]
    have hv2 := vrep_congr (vrep_clob (m' := { m with reg := m2.reg }) hr.1
      (show phys 16 = some 0 from rfl) r2 rfl) fun v hv => vget_sw hst h5 w2 hv
    refine ⟨vrep_mono (vrep_slot hv2 hsd r3 mem3) (fun v hk => by simpa [clob, hsd] using hk),
      by rw [f3, f2], (Frame.stackw ?_ h5 ?_ w2).trans (Frame.slot hsd r3 mem3)⟩
    · rw [r2, upd_ne (by decide)]
    · rw [r2, upd_ne (by decide)]

/-! ## Against the spec -/

/-- The template for `o` implements `step` from any representing state with room below RSP,
up to the clobber set `k`. -/
def Impl (k : Nat → Bool) (o : Op) : Prop :=
  Seg (emit o) (fun m m' => ∀ s s', step s o = .next s' → Rep s m → StackOk m →
    VRep k s' m' ∧ FlagsOk s' m' ∧ Frame m m')

theorem mov_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : Impl (clob d) (.mov d r) :=
  (mov_ok hd hr).mono fun _ _ h s s' hs hr _ => by
    simp only [step, Res.next.injEq] at hs; subst hs; exact h s hr

theorem li_impl {d : Nat} (hd : okReg d) (imm : UInt64) : Impl (clob d) (.li d imm) :=
  (li_ok hd imm).mono fun _ _ h s s' hs hr _ => by
    simp only [step, Res.next.injEq] at hs; subst hs; exact h s hr

/-- The flag-clobbering ALU ops. -/
theorem alu_clob_impl {o : Op} {aop : Alu} (hop : aop ≠ .cmp) {d a b : Nat} (hd : okReg d)
    (ha : okReg a) (hb : okReg b)
    (he : emit o = aluRRR aop.opc d a b)
    (hs : ∀ s, step s o = .next (s.set d (aop.val (s.reg a) (s.reg b))).clobber) :
    Impl (clob d) o := by
  unfold Impl; rw [he]
  refine (aluRRR_ok hop hd ha hb).mono fun m m' h s s' hst hr hso => ?_
  rw [hs, Res.next.injEq] at hst; subst hst
  obtain ⟨hv, -, hf⟩ := h s hr hso
  refine ⟨hv, ?_, hf⟩
  unfold FlagsOk
  exact ⟨fun c hc => by simp [S.clobber] at hc, fun v hv' => by simp [S.clobber] at hv'⟩

theorem add_impl {d a b : Nat} (hd : okReg d) (ha : okReg a) (hb : okReg b) : Impl (clob d) (.add d a b) :=
  alu_clob_impl (aop := .add) (by decide) hd ha hb rfl fun _ => rfl
theorem sub_impl {d a b : Nat} (hd : okReg d) (ha : okReg a) (hb : okReg b) : Impl (clob d) (.sub d a b) :=
  alu_clob_impl (aop := .sub) (by decide) hd ha hb rfl fun _ => rfl
theorem band_impl {d a b : Nat} (hd : okReg d) (ha : okReg a) (hb : okReg b) : Impl (clob d) (.band d a b) :=
  alu_clob_impl (aop := .and) (by decide) hd ha hb rfl fun _ => rfl
theorem bor_impl {d a b : Nat} (hd : okReg d) (ha : okReg a) (hb : okReg b) : Impl (clob d) (.bor d a b) :=
  alu_clob_impl (aop := .or) (by decide) hd ha hb rfl fun _ => rfl
theorem bxor_impl {d a b : Nat} (hd : okReg d) (ha : okReg a) (hb : okReg b) : Impl (clob d) (.bxor d a b) :=
  alu_clob_impl (aop := .xor) (by decide) hd ha hb rfl fun _ => rfl

/-- `adds` / `subs` also define V (OF). -/
theorem alu_ov_impl {o : Op} {aop : Alu} (hop : aop ≠ .cmp) {d a b : Nat} (hd : okReg d)
    (ha : okReg a) (hb : okReg b)
    (he : emit o = aluRRR aop.opc d a b)
    (hs : ∀ s, step s o = .next { s.set d (aop.val (s.reg a) (s.reg b)) with
      cc := none, v := some (aop.flags (s.reg a) (s.reg b)).2.2.2 }) :
    Impl (clob d) o := by
  unfold Impl; rw [he]
  refine (aluRRR_ok hop hd ha hb).mono fun m m' h s s' hst hr hso => ?_
  rw [hs, Res.next.injEq] at hst; subst hst
  obtain ⟨hv, hfl, hf⟩ := h s hr hso
  refine ⟨hv, ?_, hf⟩
  unfold FlagsOk
  refine ⟨fun c hc => by simp at hc, fun v hv' => ?_⟩
  simp only [Option.some.injEq] at hv'; subst hv'; rw [← hfl]

theorem adds_impl {d a b : Nat} (hd : okReg d) (ha : okReg a) (hb : okReg b) : Impl (clob d) (.adds d a b) :=
  alu_ov_impl (aop := .add) (by decide) hd ha hb rfl fun _ => rfl
theorem subs_impl {d a b : Nat} (hd : okReg d) (ha : okReg a) (hb : okReg b) : Impl (clob d) (.subs d a b) :=
  alu_ov_impl (aop := .sub) (by decide) hd ha hb rfl fun _ => rfl

end Mvmproof
