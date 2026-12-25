import Mvmproof.Proofs.AddChk

/-!
# The closure environment: `set-cenv`, `get-cenv`

R13 carries a closure's environment across `call-ind`: the caller sets it (`set-cenv`), the
callee copies it to a vreg at entry (`get-cenv`).  Every other template keeps R13 (`Frame`), so
the activation's `cenv`, when known, is R13 (`ARep.cenv`).
-/
namespace Mvmproof
variable [Gca]

/-- R13 gets `w`: the environment is known. -/
theorem ARep.setR13 {c : Ctx} {k : Nat → Bool} {A : Act} {m m' : X} {w : UInt64} (h : ARep c k A m)
    (hr : m'.reg = upd m.reg 13 w) (hm : m'.mem = m.mem) (hf : Fl m' = Fl m) :
    ARep c k { A with cenv := some w } m' := by
  simp only [Fl, Prod.mk.injEq] at hf
  have r4 : m'.reg 4 = m.reg 4 := by rw [hr, upd_ne (by decide)]
  have r5 : m'.reg 5 = m.reg 5 := by rw [hr, upd_ne (by decide)]
  refine ⟨fun v hv hk => ?_, h.flags.same rfl rfl hf.1 hf.2.1 hf.2.2.2, r5 ▸ h.bp, r4 ▸ h.geo, r4 ▸ h.low, h.top,
    h.hi, by rw [hm]; exact h.heap, by rw [r4, hm]; exact h.stk, by rw [hm]; exact h.slots, by rw [hm]; exact h.rbx,
    by rw [hm]; exact h.up, h.args, fun w' hw => ?_, by rw [hm]; exact h.hw⟩
  · show vget m' v = A.s.reg v
    rw [← h.regs v hv hk, vget_of_reg (by decide) hr hm v, if_neg fun e => (phys_ne e).2.2 rfl]
  · simp only [Option.some.injEq] at hw
    rw [hr, upd_eq, hw]

theorem setCenv_seg {q : Nat} (hq : okReg q) :
    Seg (setCenvT q) (fun m m' => ∀ c K A, ARep c K A m → K q = false →
      ARep c (fun v => K v || spilled q && v == 16) { A with cenv := some (A.s.reg q) } m') := by
  unfold setCenvT
  cases hp : phys q with
  | some p =>
    refine (seg_movRR (by decide : R16 13) (phys_lt hp)).mono fun m m' h c K A hA hk => ?_
    have e : m.reg p = A.s.reg q := by rw [← vget_phys hp]; exact hA.regs q hq hk
    have hs : spilled q = false := phys_some_not_spilled hp
    refine (hA.setR13 (w := A.s.reg q)
      ((congrArg X.reg h).trans (by show upd m.reg 13 (m.reg p) = _; rw [e]))
      ((congrArg X.mem h).trans rfl) ((congrArg Fl h).trans rfl)).mono fun v _ hv => ?_
    simpa [hs] using hv
  | none =>
    have hs := phys_none hq hp
    refine ((seg_loadV (v := q) (by decide : (0 : Nat) < 16)).seq
      (seg_movRR (by decide : R16 13) (by decide : R16 0))).mono ?_
    rintro m m' ⟨m1, ⟨r1, mem1, z1, s1, c1, o1⟩, h2⟩ c K A hA hk
    have e : m1.reg 0 = A.s.reg q := by rw [r1, upd_eq]; exact hA.regs q hq hk
    have a1 := hA.rax (m' := m1) r1 mem1 (by simp only [Fl, z1, s1, c1, o1])
    refine (a1.setR13 (w := A.s.reg q)
      ((congrArg X.reg h2).trans (by show upd m1.reg 13 (m1.reg 0) = _; rw [e]))
      ((congrArg X.mem h2).trans rfl) ((congrArg Fl h2).trans rfl)).mono fun v _ hv => ?_
    simpa [hs] using hv

theorem getCenv_seg {d : Nat} (hd : okReg d) :
    Seg (getCenvT d) (fun m m' => ∀ s w, Rep s m → StackOk m → m.reg 13 = w →
      VRep (clob d) (s.set d w) m' ∧ FlagsOk (s.set d w) m' ∧ Frame m m') := by
  unfold getCenvT
  refine ((seg_movRR (dest_lt d) (by decide : R16 13)).seq (seg_finish hd)).mono ?_
  rintro m m3 ⟨m2, h2, h3⟩ s w hr hso hw
  obtain ⟨v, f, fr⟩ := h3 m s w hr hso
    ((congrArg X.reg h2).trans (by show upd m.reg (dest d) (m.reg 13) = _; rw [hw]))
    (.inl ((congrArg X.mem h2).trans rfl))
  simp only [Prod.mk.injEq] at f
  exact ⟨v, hr.2.same rfl rfl (f.1.trans ((congrArg X.zf h2).trans rfl))
    (f.2.1.trans ((congrArg X.sf h2).trans rfl)) (f.2.2.2.trans ((congrArg X.of h2).trans rfl)), fr⟩

end Mvmproof
