import Snpfw.Fwl.X64
import Snpfw.Halts

/-!
# Runs cut at the hand-over

The model's `call fw_prim_handover` returns (`IStep.callPrim`); the real one does not.
`ReachesH` is `Reaches` for runs that stop at a hand-over: no step leaves a `call
fw_prim_handover`.  `Reaches.cut`: if every run of the model reaches `P`, every run cut at
the hand-over either reaches `P` or stops at a hand-over from which every run of the model
reaches `P`.  Along the way the trace only grows, and the memory changes only with it (`Ext`).
-/

namespace Snpfw.Fwl

/-- `s'` comes after `s`: its trace and its record of bytes touched extend `s`'s, and if nothing
was added to the trace, the memory and the RMP are the same. -/
def Ext (s s' : St) : Prop :=
  (∃ t, s'.trace = s.trace ++ t ∧ (t = [] → s'.mem = s.mem ∧ s'.rmp = s.rmp)) ∧ s.seen <+: s'.seen

theorem Ext.refl (s : St) : Ext s s := ⟨⟨[], by simp, fun _ => ⟨rfl, rfl⟩⟩, List.prefix_rfl⟩

theorem Ext.trans {s1 s2 s3 : St} (h1 : Ext s1 s2) (h2 : Ext s2 s3) : Ext s1 s3 := by
  obtain ⟨⟨t1, e1, m1⟩, p1⟩ := h1
  obtain ⟨⟨t2, e2, m2⟩, p2⟩ := h2
  refine ⟨⟨t1 ++ t2, by rw [e2, e1, List.append_assoc], fun h => ?_⟩, p1.trans p2⟩
  rw [List.append_eq_nil_iff] at h
  exact ⟨(m2 h.2).1.trans (m1 h.1).1, (m2 h.2).2.trans (m1 h.1).2⟩

theorem prim_ext {p : PrimOp} {a : List UInt64} {s s' : St} {v : UInt64}
    (h : p.run a s = .ok v s') : Ext s s' := by
  cases p <;> simp only [PrimOp.run] at h
  case vmgexitMsr =>
    simp only [Prim.vmgexitMsr] at h; cases h
    exact ⟨⟨[_], rfl, fun h => nomatch h⟩, List.prefix_rfl⟩
  case pvalidate =>
    simp only [Prim.pvalidate] at h
    (repeat' split at h) <;> (cases h; exact ⟨⟨[_], rfl, fun h => nomatch h⟩, List.prefix_rfl⟩)
  case load8 =>
    simp only [Prim.load8] at h; cases h; exact ⟨⟨[], by simp, fun _ => ⟨rfl, rfl⟩⟩, List.prefix_append _ _⟩
  case load64 =>
    simp only [Prim.load64] at h; cases h; exact ⟨⟨[], by simp, fun _ => ⟨rfl, rfl⟩⟩, List.prefix_append _ _⟩
  all_goals first
    | (cases h; exact ⟨⟨[_], rfl, fun h => nomatch h⟩, List.prefix_rfl⟩)
    | (simp only [bind, EStateM.bind, Prim.store8, Prim.store64, Prim.ioOut, Prim.handover, pure,
        EStateM.pure] at h; cases h
       exact ⟨⟨[_], rfl, fun h => nomatch h⟩, by first | exact List.prefix_rfl | exact List.prefix_append _ _⟩)
    | (simp only [bind, EStateM.bind, Prim.ioIn] at h; cases h
       exact ⟨⟨[_], rfl, fun h => nomatch h⟩, List.prefix_rfl⟩)

theorem step_ext [AddrMap] {i : Instr} {x y : X} (h : IStep i x y) : Ext x.st y.st := by
  cases h with
  | @callPrim _ _ _ _ _ _ _ _ _ hrun _ _ _ => exact prim_ext hrun
  | _ => exact Ext.refl _

/-- After `s`, with no hand-over since. -/
def Quiet' (s s' : St) : Prop := ∃ t, s'.trace = s.trace ++ t ∧ NoHand t

theorem Quiet'.trans {s1 s2 s3 : St} (h1 : Quiet' s1 s2) (h2 : Quiet' s2 s3) : Quiet' s1 s3 := by
  obtain ⟨t1, e1, n1⟩ := h1
  obtain ⟨t2, e2, n2⟩ := h2
  exact ⟨t1 ++ t2, by rw [e2, e1, List.append_assoc], noHand_additive.append _ _ n1 n2⟩

theorem prim_quiet {p : PrimOp} (hh : p ≠ .handover) {a : List UInt64} {s s' : St} {v : UInt64}
    (h : p.run a s = .ok v s') : Quiet' s s' := by
  have hq : Quiet (p.run a) := by
    cases p <;> simp only [PrimOp.run]
    · exact Quiet.vmgexitMsr _
    · exact Quiet.pvalidate _ _ _
    · exact Quiet.load8 _
    · exact Quiet.load64 _
    · exact Quiet.bind (Quiet.store8 _ _) fun _ => Quiet.pure _
    · exact Quiet.bind (Quiet.store64 _ _) fun _ => Quiet.pure _
    · exact Quiet.bind (Quiet.ioOut _ _ _) fun _ => Quiet.pure _
    · exact Quiet.ioIn _ _
    · exact absurd rfl hh
  obtain ⟨t, ht, hn⟩ := hq s
  rw [h] at ht
  exact ⟨t, ht, hn⟩

theorem step_quiet [AddrMap] {i : Instr} (hi : i ≠ .callPrim .handover) {x y : X} (h : IStep i x y) :
    Quiet' x.st y.st := by
  cases h with
  | @callPrim _ p _ _ _ _ _ _ _ hrun _ _ _ => exact prim_quiet (fun e => hi (by rw [e])) hrun
  | _ => exact ⟨[], by simp, fun _ h => nomatch h⟩

/-- At a `call fw_prim_handover`. -/
def AtHand (c : Array Instr) (x : X) : Prop := c[x.pc]? = some (.callPrim .handover)

section
variable [AddrMap]

/-- Every run that stops at a hand-over reaches `P`. -/
inductive ReachesH (c : Array Instr) (P : X → Prop) : X → Prop where
  | done {x} : P x → ReachesH c P x
  | step {x} : ¬ AtHand c x → (∃ y, Step c x y) → (∀ y, Step c x y → ReachesH c P y) →
      ReachesH c P x

theorem ReachesH.mono {c : Array Instr} {P Q : X → Prop} {x : X} (h : ReachesH c P x)
    (hpq : ∀ y, P y → Q y) : ReachesH c Q x := by
  induction h with
  | done hp => exact .done (hpq _ hp)
  | step hn he _ ih => exact .step hn he ih

/-- Cut every run at its first hand-over: up to there the trace has grown without a hand-over,
and the memory has changed only with it. -/
theorem Reaches.cut {c : Array Instr} {P : X → Prop} {x : X} (h : Reaches c P x) (s0 : St)
    (he : Ext s0 x.st) (hq : Quiet' s0 x.st) :
    ReachesH c (fun z => Ext s0 z.st ∧ Quiet' s0 z.st ∧ (P z ∨ (AtHand c z ∧ Reaches c P z))) x := by
  induction h with
  | done hp => exact .done ⟨he, hq, .inl hp⟩
  | @step x hex hall ih =>
    by_cases ha : AtHand c x
    · exact .done ⟨he, hq, .inr ⟨ha, .step hex hall⟩⟩
    · refine .step ha hex fun y hy => ?_
      obtain ⟨i, hc, hi⟩ := hy
      have hni : i ≠ .callPrim .handover := fun e => ha (by rw [AtHand, hc, e])
      exact ih y ⟨i, hc, hi⟩ (he.trans (step_ext hi)) (hq.trans (step_quiet hni hi))

/-- Every run reaches `P`, and the state there comes after the start. -/
theorem Reaches.ext {c : Array Instr} {P : X → Prop} {x : X} (h : Reaches c P x) :
    Reaches c (fun z => P z ∧ Ext x.st z.st) x := by
  suffices ∀ s0, Ext s0 x.st → Reaches c (fun z => P z ∧ Ext s0 z.st) x from this _ (Ext.refl _)
  induction h with
  | done hp => exact fun s0 he => .done ⟨hp, he⟩
  | step hex _ ih =>
    intro s0 he
    refine .step hex fun y hy => ih y hy s0 ?_
    obtain ⟨i, _, hi⟩ := hy
    exact he.trans (step_ext hi)

/-- Some run reaches `P`. -/
theorem Reaches.exists {c : Array Instr} {P : X → Prop} {x : X} (h : Reaches c P x) :
    ∃ z, P z := by
  induction h with
  | done hp => exact ⟨_, hp⟩
  | step hex _ ih => obtain ⟨y, hy⟩ := hex; exact ih y hy

end

end Snpfw.Fwl
