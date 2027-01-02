import A64proof.Proofs.TourColl

/-!
# A whole run

* `Tour.step`: **whichever thread makes the next step, all is in order after it** (`Tour`), if what `Asks` says is so of the state that is there when it does.  Before the step the thread may have gone on to the next thing, without a step: such states are asked of too.
* `Rea`: the states that a run comes to, with what each thread is at.
* `Tour.run`: **so it is after any number of steps of a run**, of sixteen threads in any order, whatever the first one's calls of the collector; and every call that has returned has done what it should (`Ev.Ok`).
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

section
variable {L : Wl} {c0 k : Nat} {κ : Nat → Ans} {x : Tst} {w w' : Ws} {Z : Su} {P : Tst → Prop}

/-- A step of thread `k`'s from one of the states `P`, at `w`; all is in order before and after. -/
def Fd (L : Wl) (c0 : Nat) (κ : Nat → Ans) (Z : Su) (P : Tst → Prop) (k : Nat) (w w' : Ws) : Prop := ∃ y x', P y ∧ Tour L c0 κ y w ∧ Nx Z k y w x' w' ∧ Tour L c0 κ x' w' ∧ x'.p = y.p ∧ x'.H = y.H

/-- What stays the same while a step is looked at. -/
structure Stp (L : Wl) (c0 : Nat) (κ : Nat → Ans) (Z : Su) (P : Tst → Prop) (k : Nat) (w w' : Ws) : Prop where
  ok : L.Ok
  hκ : ∀ j M, (κ j).put M = M
  ns : ∀ a, a.ok → ∀ y, L.has a y → ¬ Shd y
  o : w.Own κ L k w'
  asks : ∀ y, P y → Tour L c0 κ y w → Asks L c0 Z y w k w'
  turn : ∀ y y', P y → Tour L c0 κ y w → Nx Z k y w y' w → Tour L c0 κ y' w → P y'

theorem St.fd (h : St L c0 κ Z x w w') (p : P x) (A : Tour L c0 κ x w) : Fd L c0 κ Z P 0 w w' := let ⟨x', ⟨a, b⟩, e⟩ := h; ⟨x, x', p, A, b, a, e⟩

/-! ## The first thread -/
namespace Stp
variable (q : Stp L c0 κ Z P 0 w w')
include q

theorem piece (A : Tour L c0 κ x w) (p : P x) (hp : x.p = .prog) (np : ¬ (x.R 0).Pr) (nf : ¬ (x.R 0).Fin (x.s.th 0).pc (w.m 0)) : Fd L c0 κ Z P 0 w w' := by
  obtain ⟨pl, s, R, μ, H⟩ := x
  obtain rfl : pl = .prog := hp
  rcases A.sPiece (Z := Z) q.ok q.hκ q.ns np q.o (q.asks _ p A).calm with ⟨-, h⟩ | ⟨f, -⟩
  · exact h.fd p A
  · exact absurd f nf
/-- In the program: a step of its own, or into a piece, or the call. -/
theorem prog1 (A : Tour L c0 κ x w) (p : P x) (hp : x.p = .prog) {h : Gh} (hr : x.R 0 = .prog h) : Fd L c0 κ Z P 0 w w' := by
  have f := q.asks _ p A
  obtain ⟨pl, s, R, μ, H⟩ := x
  obtain rfl : pl = .prog := hp
  rcases f.into A.all A.reach (by decide) hr (fun _ => rfl) with ha | ⟨X, ha⟩ | ⟨r, s', h', B, pc, np, nt, ⟨-, ot⟩, nf, z⟩
  · exact (A.sOn q.ok hr q.o ha f).fd p A
  · obtain ⟨-, run, oX, hh⟩ := f.call (fun _ => rfl) h X hr ha
    obtain ⟨⟨pl, s1, R1, μ1, H1⟩, ⟨A', n⟩, e⟩ := A.sCall (Z := Z) hr run ha oX hh
    obtain rfl : pl = _ := e
    rcases A'.sP1 (Z := Z) q.ok q.o with st | ⟨pc, -⟩
    · exact st.fd (q.turn _ _ p A n A') A'
    · exact absurd (pc_ne (hh.pc.symm.trans pc) (by decide) (by decide)) (by decide)
  · obtain ⟨C, g, rfl, hu⟩ := ot rfl
    have T := A.put0 (Z := Z) (p' := .prog) (u := μ 0) h' B pc ⟨A.at_.1, .inr ⟨C, g, upt_eq, hu⟩⟩ (fun _ => .same fun _ _ => rfl) (fun f => absurd trivial f) A.hist (.inl ⟨rfl, rfl⟩) (fun _ _ => nt) (fun _ q => q.elim) (fun _ _ _ => by rw [show (Tst.R ⟨.prog, s, R, μ, H⟩) 0 = _ from hr] at nt; exact nt.nc np)
      (tp := fun _ => ⟨fun _ _ => ⟨fun q => absurd q np, fun _ => rfl⟩, fun C g q => by rw [show R 0 = _ from hr] at q; cases q⟩)
    refine q.piece T.1 (q.turn _ _ p A T.2 T.1) rfl ?_ ?_
    · show ¬ (upt R 0 (Rl.sf C g) 0).Pr; rw [upt_eq]; exact np
    · show ¬ (upt R 0 (Rl.sf C g) 0).Fin _ _; rw [upt_eq]; exact nf
theorem prog (A : Tour L c0 κ x w) (p : P x) (hp : x.p = .prog) : Fd L c0 κ Z P 0 w w' := by
  by_cases np : (x.R 0).Pr
  · obtain ⟨h, hr⟩ : ∃ h, x.R 0 = .prog h := by cases hr : x.R 0 <;> first | exact ⟨_, rfl⟩ | (rw [hr] at np; exact np.elim)
    exact q.prog1 A p hp hr
  · obtain ⟨pl, s, R, μ, H⟩ := x
    obtain rfl : pl = .prog := hp
    rcases A.sPiece (Z := Z) q.ok q.hκ q.ns np q.o (q.asks _ p A).calm with ⟨-, h⟩ | ⟨-, x', h, ⟨A', n⟩, e, hr⟩
    · exact h.fd p A
    · exact q.prog1 A' (q.turn _ _ p A n A') e hr

theorem p4 (A : Tour L c0 κ x w) (p : P x) {X m0 M ρ l} (hp : x.p = .p4 X m0 M ρ l) : Fd L c0 κ Z P 0 w w' := by
  obtain ⟨pl, s, R, μ, H⟩ := x
  obtain rfl : pl = _ := hp
  rcases A.sP4 (Z := Z) q.ok q.o with h | ⟨x', ⟨A', n⟩, e, -⟩
  · exact h.fd p A
  · exact q.prog A' (q.turn _ _ p A n A') e
theorem p3 (A : Tour L c0 κ x w) (p : P x) {X m0 ρ g m1 m m5 M l} (hp : x.p = .p3 X m0 ρ g m1 m m5 M l) : Fd L c0 κ Z P 0 w w' := by
  obtain ⟨pl, s, R, μ, H⟩ := x
  obtain rfl : pl = _ := hp
  rcases A.sP3 (Z := Z) q.ok q.o with h | ⟨x', ⟨A', n⟩, e, -⟩
  · exact h.fd p A
  · exact q.prog A' (q.turn _ _ p A n A') e
theorem give (A : Tour L c0 κ x w) (p : P x) {X m0 ρ g m1 m m5} (hp : x.p = .give X m0 ρ g m1 m m5) : Fd L c0 κ Z P 0 w w' := by
  obtain ⟨pl, s, R, μ, H⟩ := x
  obtain rfl : pl = _ := hp
  rcases A.sGive (Z := Z) q.ok q.hκ q.ns q.o (q.asks _ p A).calm with h | ⟨x', ⟨A', n⟩, e⟩
  · exact h.fd p A
  · exact q.p3 A' (q.turn _ _ p A n A') e
theorem coll (A : Tour L c0 κ x w) (p : P x) {X m0 ρ g m1 n l} (hp : x.p = .coll X m0 ρ g m1 n l) : Fd L c0 κ Z P 0 w w' := by
  obtain ⟨pl, s, R, μ, H⟩ := x
  obtain rfl : pl = _ := hp
  rcases A.sColl (Z := Z) q.ok q.o with h | ⟨x', ⟨A', n⟩, _, _, e⟩
  · exact h.fd p A
  · exact q.give A' (q.turn _ _ p A n A') e
theorem flag (A : Tour L c0 κ x w) (p : P x) {X m0 ρ} (hp : x.p = .flag X m0 ρ) : Fd L c0 κ Z P 0 w w' := by
  obtain ⟨pl, s, R, μ, H⟩ := x
  obtain rfl : pl = _ := hp
  rcases A.sFlag (Z := Z) q.ok q.hκ q.ns q.o (q.asks _ p A) with h | ⟨x', ⟨A', n⟩, _, e⟩
  · exact h.fd p A
  · exact q.coll A' (q.turn _ _ p A n A') e
theorem p2 (A : Tour L c0 κ x w) (p : P x) {X m0 M ρ l} (hp : x.p = .p2 X m0 M ρ l) : Fd L c0 κ Z P 0 w w' := by
  obtain ⟨pl, s, R, μ, H⟩ := x
  obtain rfl : pl = _ := hp
  rcases A.sP2 (Z := Z) q.ok q.o (q.asks _ p A).calm with h | ⟨x', ⟨A', n⟩, e⟩
  · exact h.fd p A
  · exact q.flag A' (q.turn _ _ p A n A') e
theorem look (A : Tour L c0 κ x w) (p : P x) {X m0} (hp : x.p = .look X m0) : Fd L c0 κ Z P 0 w w' := by
  obtain ⟨pl, s, R, μ, H⟩ := x
  obtain rfl : pl = _ := hp
  rcases A.sLook (Z := Z) q.ok q.hκ q.ns q.o (q.asks _ p A).calm with h | ⟨x', ⟨A', n⟩, ⟨_, _, e⟩ | ⟨_, _, e⟩⟩
  · exact h.fd p A
  · exact q.p2 A' (q.turn _ _ p A n A') e
  · exact q.p4 A' (q.turn _ _ p A n A') e
theorem p1 (A : Tour L c0 κ x w) (p : P x) {X m0 l} (hp : x.p = .p1 X m0 l) : Fd L c0 κ Z P 0 w w' := by
  obtain ⟨pl, s, R, μ, H⟩ := x
  obtain rfl : pl = _ := hp
  rcases A.sP1 (Z := Z) q.ok q.o with h | ⟨-, x', ⟨A', n⟩, e⟩
  · exact h.fd p A
  · exact q.look A' (q.turn _ _ p A n A') e
/-- **The first thread makes a step**, wherever it is. -/
theorem first (A : Tour L c0 κ x w) (p : P x) : Fd L c0 κ Z P 0 w w' := by
  cases hp : x.p with
  | prog => exact q.prog A p hp
  | p1 => exact q.p1 A p hp
  | look => exact q.look A p hp
  | p2 => exact q.p2 A p hp
  | flag => exact q.flag A p hp
  | coll => exact q.coll A p hp
  | give => exact q.give A p hp
  | p3 => exact q.p3 A p hp
  | p4 => exact q.p4 A p hp
end Stp

/-! ## Another one -/
/-- **Another thread makes a step.** -/
theorem Stp.other (q : Stp L c0 κ Z P k w w') (k0 : k ≠ 0) (hk : k < 16) (A : Tour L c0 κ x w) (p : P x) : Fd L c0 κ Z P k w w' := by
  by_cases hf : x.p.Fr
  · -- in the program
    have one : ∀ {x : Tst}, Tour L c0 κ x w → P x → x.p.Fr → ∀ {h}, x.R k = .prog h → Fd L c0 κ Z P k w w' := fun {x} A p hf h hr => by
      have f := q.asks _ p A
      rcases f.into A.all A.reach hk hr (fun e => absurd e k0) with ha | ⟨X, ha⟩ | ⟨r, s', h', B, pc, np, nt, ⟨ot, -⟩, nf, z⟩
      · obtain ⟨Pr, ⟨u, c, z⟩, hD⟩ := f.on (fun e => absurd e k0) h hr ha
        obtain ⟨x', ⟨a, b⟩, e⟩ := A.othO (Z := Z) q.ok k0 hk hf hr q.o Pr c (fun e => z (.inr e)) (hD k0) ha
        exact ⟨x, x', p, A, b, a, e⟩
      · exact absurd (f.call (fun e => absurd e k0) h X hr ha).1 k0
      · obtain ⟨x1, ⟨a, b⟩, e1, -, e2, e3⟩ := A.othI (Z := Z) k0 hk hf h' B pc ot nt (by rw [hr]; trivial) np z
        have p1 := q.turn _ _ p A b a
        obtain ⟨x', ⟨a', b'⟩, e'⟩ := a.othP (Z := Z) q.ok q.hκ q.ns k0 hk (by rw [e1]; exact hf) (by rw [e2, e3]; exact nf) q.o (q.asks _ p1 a).calm
        exact ⟨x1, x', p1, a, b', a', e'⟩
    by_cases np : (x.R k).Pr
    · obtain ⟨h, hr⟩ : ∃ h, x.R k = .prog h := by cases hr : x.R k <;> first | exact ⟨_, rfl⟩ | (rw [hr] at np; exact np.elim)
      exact one A p hf hr
    · by_cases fi : (x.R k).Fin (x.s.th k).pc (w.m k)
      · obtain ⟨x1, h, ⟨a, b⟩, e1, -, e2⟩ := A.othF (Z := Z) k0 hk hf np fi
        exact one a (q.turn _ _ p A b a) (by rw [e1]; exact hf) e2
      · obtain ⟨x', ⟨a, b⟩, e⟩ := A.othP (Z := Z) q.ok q.hκ q.ns k0 hk hf fi q.o (q.asks _ p A).calm
        exact ⟨x, x', p, A, b, a, e⟩
  · rcases A.othC (Z := Z) q.ok q.hκ q.ns k0 hk hf q.o (q.asks _ p A) with ⟨x', ⟨a, b⟩, e⟩ | ⟨-, x1, h, ⟨a, b⟩, e1, -, e2⟩
    · exact ⟨x, x', p, A, b, a, e⟩
    · have p1 := q.turn _ _ p A b a
      rcases a.othC (Z := Z) q.ok q.hκ q.ns k0 hk (by rw [e1]; exact hf) q.o (q.asks _ p1 a) with ⟨x', ⟨a', b'⟩, e'⟩ | ⟨np, -⟩
      · exact ⟨x1, x', p1, a, b', a', e'⟩
      · rw [e2] at np; exact absurd trivial np

/-- **Whichever thread makes the next step, all is in order after it.** -/
theorem Tour.step (A : Tour L c0 κ x w) (hk : k < 16) (p : P x) (q : Stp L c0 κ Z P k w w') : Fd L c0 κ Z P k w w' := by
  by_cases k0 : k = 0
  · subst k0; exact q.first A p
  · exact q.other k0 hk A p
end

/-! ## A run -/
/-- **The states that a run comes to**: before step `n`, and when the thread that is to make it has gone from one thing to the next.  With a step the first thread's place stays, and so does the list. -/
inductive Rea (L : Wl) (c0 : Nat) (κ : Nat → Ans) (Z : Su) (r : Nat → Ws) (k : Nat → Nat) (x0 : Tst) : Nat → Tst → Prop
  | start : Rea L c0 κ Z r k x0 0 x0
  | turn {n x x'} : Rea L c0 κ Z r k x0 n x → Nx Z (k n) x (r n) x' (r n) → Tour L c0 κ x' (r n) → Rea L c0 κ Z r k x0 n x'
  | go {n x x'} : Rea L c0 κ Z r k x0 n x → Nx Z (k n) x (r n) x' (r (n + 1)) → Tour L c0 κ x' (r (n + 1)) → x'.p = x.p ∧ x'.H = x.H → Rea L c0 κ Z r k x0 (n + 1) x'

variable {L : Wl} {c0 : Nat} {κ : Nat → Ans} {Z : Su} {r : Nat → Ws} {k : Nat → Nat} {x0 : Tst}

/-- **All is in order as long as a run goes on.**  `r n` is memory and the machines after `n` steps, `k n` the thread that makes the next, any of the sixteen.  It is asked that it begins in order; and `Asks`, of each step in the states that the run comes to. -/
theorem Tour.run (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (ns : ∀ a, a.ok → ∀ y, L.has a y → ¬ Shd y) (start : Tour L c0 κ x0 (r 0)) (hk : ∀ n, k n < 16) (o : ∀ n, (r n).Own κ L (k n) (r (n + 1)))
    (asks : ∀ n x, Rea L c0 κ Z r k x0 n x → Tour L c0 κ x (r n) → Asks L c0 Z x (r n) (k n) (r (n + 1))) : ∀ n, ∃ x, Rea L c0 κ Z r k x0 n x ∧ Tour L c0 κ x (r n)
  | 0 => ⟨x0, .start, start⟩
  | n + 1 => by
    obtain ⟨x, h, A⟩ := Tour.run ok hκ ns start hk o asks n
    obtain ⟨y, x', a, -, b, c, e⟩ := A.step (Z := Z) (P := Rea L c0 κ Z r k x0 n) (hk n) h ⟨ok, hκ, ns, o n, asks n, fun y y' p _ n A' => p.turn n A'⟩
    exact ⟨x', a.go b c e, c⟩

/-- **Nothing is wrong at any moment**: no thread runs with an address that is out of date or while the objects move, and none faults. -/
theorem Tour.good {x : Tst} {w : Ws} (A : Tour L c0 κ x w) : x.s.Good := Stw.calm_good A.reach

/-- What has returned stays returned: the list grows at its end. -/
theorem Nx.hist {x x' : Tst} {w w' : Ws} {k : Nat} (h : Nx Z k x w x' w') : ∃ H, x'.H = x.H ++ H ∧ H.length ≤ 1 := by
  rcases h.p with ⟨-, e⟩ | ⟨-, t⟩
  · exact ⟨[], by rw [e, List.append_nil], Nat.zero_le _⟩
  · generalize x.p = p at t
    generalize x'.p = p' at t
    generalize x.H = H at t ⊢
    generalize x'.H = H' at t ⊢
    cases t <;> first | exact ⟨_, rfl, Nat.le_refl _⟩ | exact ⟨[], (List.append_nil _).symm, Nat.zero_le _⟩
/-- **So a call of the first thread's that is over has done what it should**: the list has it when the thread is in the program again. -/
theorem Pl.Tu.over {w : Ws} {p : Pl} {H H' : List Ev} (h : p.Tu Z w H .prog H') : ∃ v, H' = H ++ [v] ∧ ((∃ X m0, v = .none X m0 (w.m 0)) ∨ ∃ X ρ g m0 m1 m m5, v = .gc X ρ g m0 m1 m m5 (w.m 0)) := by
  cases h with
  | home => exact ⟨_, rfl, .inr ⟨_, _, _, _, _, _, _, rfl⟩⟩
  | none => exact ⟨_, rfl, .inl ⟨_, _, rfl⟩⟩
end A64proof.Gcr
