import A64proof.Proofs.AmongPath

/-!
# One thread's own run, and the others: in the program, in a call, and back

The first thread's program, had it run alone, would make the run that `GoesG` speaks of: that is what is known of compiled code (`goesX`).  Here it runs among fifteen others, and calls a collector that has to wait for them.
`Run`: it is in its program, and its machine is that of the run alone, but for what is in the bytes that others write and it does not look at.  `In`: it is in a call; `Bk`: it is back.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- Word 1278 of the collector at `a`: where its first word goes. -/
def P1 (a : UInt64) : UInt64 := UInt64.ofNat (a.toNat + 4 + 4 * 1278)

section
variable {L : Wl} {c0 : Nat} {κ : Nat → Ans} {Z : Su} {r : Nat → Ws} {k : Nat → Nat} {w w' : Ws} {j : Nat} {x y z : Tst} {m m' m0 : A64proof.A} {W : Nat → Nat → Prop} {E : Env} {a : UInt64} {X : Cll} {H0 : List Ev}

/-- **It is in its program**, and its machine is `m` but for the others' bytes, `W h` after `h` calls have returned. -/
def Run (W : Nat → Nat → Prop) (m : A64proof.A) (w : Ws) (y : Tst) : Prop := y.p = .prog ∧ (∃ h, y.R 0 = .prog h) ∧ ∃ g, w.m 0 = m.lay (W y.H.length) g

/-- It goes on with its program, or another thread does something. -/
theorem Run.nx (h : Run W m w y) (N : Nx Z j y w x w') (c : j = 0 → Z.act w 0 = .on) (hm : ∃ g, w'.m 0 = m'.lay (W y.H.length) g) : Run W m' w' x ∧ x.H = y.H := by
  obtain ⟨hp, ⟨g, hr⟩, -⟩ := h
  obtain ⟨e1, e2⟩ : x.p = y.p ∧ x.H = y.H := by
    rcases N.p with q | ⟨j0, t⟩
    · exact q
    · have c := c j0
      rw [hp] at t
      generalize x.p = p' at t; generalize x.H = H' at t; generalize y.H = H at t
      cases t with
      | call q => rw [c] at q; cases q
  refine ⟨⟨e1.trans hp, ?_, by rw [e2]; exact hm⟩, e2⟩
  obtain ⟨r', e⟩ := N.R
  by_cases j0 : j = 0
  · subst j0
    have t := N.nt (.inr ⟨hp, e1.trans hp⟩)
    rw [hr, c rfl] at t
    generalize x.R 0 = q at t
    cases t with
    | to t => exact ⟨g, t⟩
    | «fin» n => exact absurd trivial n
    | enter e | leave e | look e => cases e
  · exact ⟨g, by rw [e, upt_ne (Ne.symm j0)]; exact hr⟩
theorem Run.tns (h : Run W m w y) (T : Tns L c0 κ Z j w w' y z) (c : j = 0 → Z.act w 0 = .on) : Run W m w z ∧ z.H = y.H := by
  induction T with
  | nil => exact ⟨h, rfl⟩
  | cons _ N _ _ ih =>
    obtain ⟨h1, e1⟩ := h.nx N c h.2.2
    obtain ⟨h2, e2⟩ := ih h1
    exact ⟨h2, e2.trans e1⟩

/-! ## In a call -/

/-- **It is in the call** of `X` made at `m0`.  Until the collection begins the bytes that the way leaves alone are as at the call; from then on it is known that they were so when it began, and what the collection is about. -/
def In (L : Wl) (E : Env) (X : Cll) (m0 : A64proof.A) (w : Ws) (y : Tst) : Prop :=
  match y.p with
  | .prog => False
  | .p1 X' m0' _ | .look X' m0' | .p2 X' m0' _ _ _ | .flag X' m0' _ | .p4 X' m0' _ _ _ => (X' = X ∧ m0' = m0) ∧ ∀ z, X.Kp z → w.mem z = m0.mem z
  | .coll X' m0' ρ g m1 _ _ | .give X' m0' ρ g m1 _ _ | .p3 X' m0' ρ g m1 _ _ _ _ => (X' = X ∧ m0' = m0) ∧ (∀ z, X.Kp z → m1.mem z = m0.mem z) ∧ g.Kn L X ρ m1 ∧ g.E = E ∧ ∀ x, Vis E m0.sp.toNat x → ¬ g.D x.toNat
/-- **It is back**, and `v` is what the list has of it. -/
def Bk (L : Wl) (E : Env) (X : Cll) (m0 : A64proof.A) (w : Ws) (v : Ev) : Prop :=
  (v = .none X m0 (w.m 0) ∧ ∀ z, X.Kp z → w.mem z = m0.mem z) ∨
  ∃ ρ g m1 m m5, v = .gc X ρ g m0 m1 m m5 (w.m 0) ∧ (∀ z, X.Kp z → m1.mem z = m0.mem z) ∧ g.Kn L X ρ m1 ∧ g.E = E ∧ ∀ x, Vis E m0.sp.toNat x → ¬ g.D x.toNat

theorem In.np (h : In L E X m0 w y) : y.p ≠ .prog := fun e => by unfold In at h; rw [e] at h; exact h
/-- Where it stays the bytes stay. -/
theorem In.go (h : In L E X m0 w y) (N : Nx Z j y w x w') (e : x.p = y.p) : In L E X m0 w' x := by
  have k := N.mem
  unfold In at h ⊢
  rw [e]
  cases hp : y.p <;> rw [hp] at h k <;> first
    | exact h.elim
    | (obtain ⟨⟨rfl, rfl⟩, b⟩ := h; exact ⟨⟨rfl, rfl⟩, fun z hz => (k z hz).trans (b z hz)⟩)
    | exact h
/-- **From one place to the next**, or back. -/
theorem In.nx (h : In L E X m0 w y) (N : Nx Z j y w x w) (T : Tour L c0 κ x w) (hD : j = 0 → ∀ X' m0' ρ, y.p = .flag X' m0' ρ → (Z.gb w).E = E ∧ ∀ x, Vis E m0'.sp.toNat x → ¬ (Z.gb w).D x.toNat) :
    (In L E X m0 w x ∧ x.H = y.H) ∨ ((x.p = .prog ∧ ∃ h, x.R 0 = .prog h) ∧ ∃ v, x.H = y.H ++ [v] ∧ Bk L E X m0 w v) := by
  rcases N.p with ⟨e, e'⟩ | ⟨j0, t⟩
  · exact .inl ⟨h.go N e, e'⟩
  · have at_ := T.at_
    have pr := N.pr j0 h.np
    have hD := hD j0
    unfold In at h ⊢
    generalize hp : y.p = p at t h hD
    generalize hp' : x.p = p' at t at_ pr ⊢
    generalize y.H = H at t ⊢; generalize x.H = H' at t ⊢
    cases t with
    | call => exact h.elim
    | look | back | wants | flag | give | out => exact .inl ⟨h, rfl⟩
    | coll =>
      obtain ⟨⟨rfl, rfl⟩, b⟩ := h
      obtain ⟨a1, a2⟩ := hD _ _ _ rfl
      exact .inl ⟨⟨⟨rfl, rfl⟩, b, ⟨at_.2.1.1, at_.2.1.2.1⟩, a1, a2⟩, rfl⟩
    | home =>
      obtain ⟨⟨rfl, rfl⟩, b⟩ := h
      exact .inr ⟨⟨rfl, pr rfl⟩, _, rfl, .inr ⟨_, _, _, _, _, rfl, b⟩⟩
    | none =>
      obtain ⟨⟨rfl, rfl⟩, b⟩ := h
      exact .inr ⟨⟨rfl, pr rfl⟩, _, rfl, .inl ⟨rfl, b⟩⟩
theorem In.tns (h : In L E X m0 w y) (A : Tour L c0 κ y w) (T : Tns L c0 κ Z j w w' y z) (hD : j = 0 → ∀ x X' m0' ρ, Tns L c0 κ Z j w w' y x → Tns L c0 κ Z j w w' x z → x.p = .flag X' m0' ρ → (Z.gb w).E = E ∧ ∀ x, Vis E m0'.sp.toNat x → ¬ (Z.gb w).D x.toNat) :
    (In L E X m0 w z ∧ z.H = y.H) ∨ ∃ x v, (Tour L c0 κ x w ∧ Tns L c0 κ Z j w w' y x ∧ Tns L c0 κ Z j w w' x z) ∧ (x.p = .prog ∧ ∃ h, x.R 0 = .prog h) ∧ x.H = y.H ++ [v] ∧ Bk L E X m0 w v := by
  induction T with
  | nil => exact .inl ⟨h, rfl⟩
  | cons a N B T ih =>
    rcases h.nx N B (fun j0 _ _ _ e => hD j0 _ _ _ _ .nil (.cons a N B T) e) with ⟨h1, e1⟩ | ⟨p, v, e1, b⟩
    · rcases ih h1 B (fun j0 x X' m0' ρ t => hD j0 x X' m0' ρ (.cons a N B t)) with ⟨h2, e2⟩ | ⟨x, v, ⟨q1, q2, q3⟩, p, e2, b⟩
      · exact .inl ⟨h2, e2.trans e1⟩
      · exact .inr ⟨x, v, ⟨q1, .cons a N B q2, q3⟩, p, by rw [e2, e1], b⟩
    · exact .inr ⟨_, v, ⟨B, .cons a N B .nil, T⟩, p, e1, b⟩

/-- **The call is made** before the thread's next step, where it is about to. -/
theorem Run.call (h : Run W m w y) (T : Tns L c0 κ Z 0 w w' y z) (ha : Z.act w 0 = .call X) : (z = y) ∨ ∃ x, (Tour L c0 κ x w ∧ Tns L c0 κ Z 0 w w' y x ∧ Tns L c0 κ Z 0 w w' x z) ∧ x.p = .p1 X (w.m 0) (w.lg 0) ∧ x.H = y.H ∧ X.Ok L ∧ X.Here (w.m 0) := by
  obtain ⟨hp, ⟨g, hr⟩, -⟩ := h
  cases T with
  | nil => exact .inl rfl
  | @cons _ x _ a N B T =>
    have c := a.call (fun _ => hp) g X hr ha
    right
    refine ⟨x, ⟨B, .cons a N B .nil, T⟩, ?_, ?_, c.2.2⟩ <;> rcases N.p with ⟨e, e'⟩ | ⟨-, t⟩
    · exact absurd ha (N.act rfl hp (e.trans hp) ⟨g, hr⟩ X)
    · rw [hp] at t; generalize x.p = p' at t ⊢; generalize x.H = H' at t; generalize y.H = H at t
      cases t with | call q => rw [ha] at q; cases q; rfl
    · exact e'
    · rw [hp] at t; generalize x.p = p' at t; generalize x.H = H' at t ⊢; generalize y.H = H at t ⊢
      cases t with | call q => rfl

end
end A64proof.Gcr
