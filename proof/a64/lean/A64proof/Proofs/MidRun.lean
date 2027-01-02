import A64proof.Proofs.OwnX

/-!
# A block that is under way, one step at a time

`RchK.among` (`TouchK.lean`) says where a run ends when others write into their bytes between its steps, for a list of steps that is given beforehand.  Here is the same as something that stays true from step to step:

* `Under D R κ code base Q k x`: the block has been begun, others have written into `D` meanwhile, and the `k` steps that are left lead to `Q` but for what is in `D`.
* `Under.oth`: others write into `D`.  `Under.own`: the machine makes a step; it is at the end (`Done`), or `Under` holds after it with one step less to go, and what is in `D` or `R` is as it was.  `Under.goes`: it can make one.
-/
namespace A64proof
open Mvmproof
variable {D R : Nat → Prop} {g M' : Nat → UInt8} {κ : Nat → Ans} {code : List UInt32} {base : Nat} {Q : A → List KEv → Prop} {x : A × List KEv} {v : UInt64} {y : (A × List KEv) × UInt64}

/-- At the end of the block, but for what others have written. -/
def Done (D : Nat → Prop) (Q : A → List KEv → Prop) (x : A × List KEv) : Prop := ∃ m l g, Q m l ∧ LogO D l x.2 ∧ x.1 = m.lay D g
/-- On the way there, at most `k` steps from it. -/
def Under (D R : Nat → Prop) (κ : Nat → Ans) (code : List UInt32) (base : Nat) (Q : A → List KEv → Prop) (k : Nat) (x : A × List KEv) : Prop :=
  ∃ m l g, RtK D R True κ code base Q k (m, l) ∧ LogO D l x.2 ∧ x.1 = m.lay D g

theorem lay_mem {m : A} (a : ∀ y, ¬ D y → M' y = m.mem y) : ({ m with mem := M' } : A) = m.lay D M' := by
  unfold A.lay; congr 1; funext y
  by_cases d : D y
  · exact (lay_in d).symm
  · rw [lay_out d]; exact a y d

theorem Gcr.RchK.mid [o : Gcr.Oth] {m : A} {l : List KEv} (h : Gcr.RchK κ code base m l Q) : ∃ k, Under o.D o.R κ code base Q k (m, l) := by
  obtain ⟨k, h⟩ := h
  exact ⟨k, m, l, m.mem, h.to, .refl l, (A.lay_self m).symm⟩

/-- **Others write.** -/
theorem Under.oth {k : Nat} (h : Under D R κ code base Q k x) (a : ∀ y, ¬ D y → M' y = x.1.mem y) : Under D R κ code base Q k ({ x.1 with mem := M' }, x.2) := by
  obtain ⟨m, l, g, q, h2, h3⟩ := h
  exact ⟨m, l, M', q, h2, by rw [lay_mem a, h3, A.lay_lay]⟩
theorem Done.oth (h : Done D Q x) (a : ∀ y, ¬ D y → M' y = x.1.mem y) : Done D Q ({ x.1 with mem := M' }, x.2) := by
  obtain ⟨m, l, g, h1, h2, h3⟩ := h
  exact ⟨m, l, M', h1, h2, by rw [lay_mem a, h3, A.lay_lay]⟩

theorem dec_clk9 : decode clkW9.toNat = none := by decide
theorem insAt_lay (m : A) : insAt code base (m.lay D g) = insAt code base m := rfl
/-- What is in `D` is not touched by a step that touches none of it. -/
theorem keep_lay {m m1 : A} (w : Keep R m.mem m1.mem) {b : Nat} (hb : D b ∨ R b) : (m1.lay D g).mem b = (m.lay D g).mem b := by
  show lay D g m1.mem b = lay D g m.mem b
  by_cases d : D b
  · rw [lay_in d, lay_in d]
  · rw [lay_out d, lay_out d]; exact w b (hb.resolve_left d)

/-- **It makes a step.**  (`hR`: others read something.) -/
theorem Under.own (hR : ∃ y, R y) {k : Nat} (h : Under D R κ code base Q k x) (o : OwnX κ code base (x, v) y) : Done D Q x ∨ ((∃ n, k = n + 1 ∧ Under D R κ code base Q n y.1) ∧ y.2 = v ∧ ∀ b, D b ∨ R b → y.1.1.mem b = x.1.mem b) := by
  obtain ⟨m, l, g, q, h2, h3⟩ := h
  obtain ⟨x1, L⟩ := x
  obtain rfl : x1 = m.lay D g := h3
  have only : ∀ {x' : A × List KEv}, stepK κ code base (m.lay D g, L) = some x' → (∀ i, insAt code base m = some i → isEx i = false) → fetch code base m.pc.toNat ≠ some wClrex → y = (x', v) := fun e n c => by
    cases o with
    | load f => exact absurd (n _ f) nofun
    | store f _ => exact absurd (n _ f) nofun
    | fail f => exact absurd (n _ f) nofun
    | clrex f => exact absurd f c
    | other e' _ => rw [e] at e'; cases e'; rfl
  cases q with
  | done h1 => exact .inl ⟨m, l, g, h1, h2, rfl⟩
  | step u e w n r =>
    refine .inr ?_
    obtain rfl := only (stepK_m (mstep_lay e u)) (n.resolve_left fun q => hR.elim q) fun f => by rw [mstep_none f dec_clrex (.inl (by decide))] at e; cases e
    exact ⟨⟨_, rfl, _, l, g, r, h2, rfl⟩, rfl, fun b hb => keep_lay w hb⟩
  | clk f r =>
    refine .inr ?_
    obtain rfl := only (stepK_clk9 (m := m.lay D g) f) (fun i hi => by unfold insAt at hi; rw [f] at hi; exact absurd hi (by rw [Option.bind_some, dec_clk9]; nofun)) (by rw [f]; decide)
    exact ⟨⟨_, rfl, _, _, g, r, ⟨⟨rfl, g, rfl⟩, h2⟩, by rw [show L.length = l.length from h2.len]; rfl⟩, rfl, fun b hb => rfl⟩
  | any _ i w =>
    refine .inr ?_
    obtain rfl := only (stepK_m (mstep_ldr (m := m.lay D g) i)) (fun j hj => by rw [i] at hj; cases hj; rfl) fun f => by rw [insAt, f] at i; cases i
    exact ⟨⟨_, rfl, _, l, g, w _, h2, by dsimp only; rw [wn_lay]⟩, rfl, fun b hb => by dsimp only; rw [A.wn_mem]⟩

/-- It is at the end, or it can go on. -/
theorem Under.goes (hR : ∃ y, R y) {k : Nat} (h : Under D R κ code base Q k x) (v : UInt64) : Done D Q x ∨ ∃ y, OwnX κ code base (x, v) y := by
  obtain ⟨m, l, g, q, h2, h3⟩ := h
  obtain ⟨x1, L⟩ := x
  obtain rfl : x1 = m.lay D g := h3
  cases q with
  | done h1 => exact .inl ⟨m, l, g, h1, h2, rfl⟩
  | step u e w n r => exact .inr ⟨_, .other (stepK_m (mstep_lay e u)) (n.resolve_left fun q => hR.elim q)⟩
  | clk f r => exact .inr ⟨_, .other (stepK_clk9 (m := m.lay D g) f) fun i hi => by
      have hi : insAt code base m = some i := hi
      unfold insAt at hi; rw [f] at hi; exact absurd hi (by rw [Option.bind_some, dec_clk9]; nofun)⟩
  | any _ i w => exact .inr ⟨_, .other (stepK_m (mstep_ldr (m := m.lay D g) i)) fun j hj => by rw [show insAt code base (m.lay D g) = _ from i] at hj; cases hj; rfl⟩
end A64proof
