import A64proof.Proofs.AmongDid

/-!
# One thread's own run, and the others: a whole run as one path

`Tour.run` says that there is some state of affairs (`Tst`) at every moment.  `Pth`: one for each moment, each following on the one before (`Tour.path`).  With that a run settles what its calls did and what the first thread's program was answered: `Pth.gc` and `Pth.ans`, by how much that program would have in its log if it had run alone (`Pth.gl`), where a call counts two questions, as in `GoesG`.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- Before thread `k` makes its step from `w` to `w'` it goes from one thing to the next, any number of times; what is asked of a step is so all the while. -/
inductive Tns (L : Wl) (c0 : Nat) (κ : Nat → Ans) (Z : Su) (k : Nat) (w w' : Ws) : Tst → Tst → Prop
  | nil {x} : Tns L c0 κ Z k w w' x x
  | cons {x y z} : Asks L c0 Z x w k w' → Nx Z k x w y w → Tour L c0 κ y w → Tns L c0 κ Z k w w' y z → Tns L c0 κ Z k w w' x z

/-- **A run with how things stand at each moment**: `X n` before step `n`, `Y n` when the thread is about to make it. -/
structure Pth (L : Wl) (c0 : Nat) (κ : Nat → Ans) (Z : Su) (r : Nat → Ws) (k : Nat → Nat) where
  X : Nat → Tst
  Y : Nat → Tst
  tX : ∀ n, Tour L c0 κ (X n) (r n)
  tY : ∀ n, Tour L c0 κ (Y n) (r n)
  aY : ∀ n, Asks L c0 Z (Y n) (r n) (k n) (r (n + 1))
  tn : ∀ n, Tns L c0 κ Z (k n) (r n) (r (n + 1)) (X n) (Y n)
  go : ∀ n, Nx Z (k n) (Y n) (r n) (X (n + 1)) (r (n + 1))
  sp : ∀ n, (X (n + 1)).p = (Y n).p
  sH : ∀ n, (X (n + 1)).H = (Y n).H
  o : ∀ n, (r n).Own κ L (k n) (r (n + 1))

section
variable {L : Wl} {c0 : Nat} {κ : Nat → Ans} {Z : Su} {r : Nat → Ws} {k : Nat → Nat} {x0 x y z : Tst} {w w' : Ws} {j : Nat}

theorem Tns.trans (h : Tns L c0 κ Z j w w' x y) (h' : Tns L c0 κ Z j w w' y z) : Tns L c0 κ Z j w w' x z := by
  induction h with
  | nil => exact h'
  | cons a b c _ ih => exact .cons a b c (ih h')

/-- **Every run is one**, if what `Tour.run` asks is so. -/
theorem Tour.path (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (ns : ∀ a, a.ok → ∀ y, L.has a y → ¬ Shd y) (start : Tour L c0 κ x0 (r 0)) (hk : ∀ n, k n < 16) (o : ∀ n, (r n).Own κ L (k n) (r (n + 1)))
    (asks : ∀ n x, Rea L c0 κ Z r k x0 n x → Tour L c0 κ x (r n) → Asks L c0 Z x (r n) (k n) (r (n + 1))) : ∃ P : Pth L c0 κ Z r k, P.X 0 = x0 := by
  have one : ∀ n x, Rea L c0 κ Z r k x0 n x ∧ Tour L c0 κ x (r n) → ∃ y x', (Tns L c0 κ Z (k n) (r n) (r (n + 1)) x y ∧ Tour L c0 κ y (r n) ∧ Asks L c0 Z y (r n) (k n) (r (n + 1)) ∧ Nx Z (k n) y (r n) x' (r (n + 1)) ∧ x'.p = y.p ∧ x'.H = y.H) ∧
      Rea L c0 κ Z r k x0 (n + 1) x' ∧ Tour L c0 κ x' (r (n + 1)) := fun n x ⟨h, A⟩ => by
    obtain ⟨y, x', ⟨a, t⟩, T, b, c, e1, e2⟩ := A.step (Z := Z) (P := fun y => Rea L c0 κ Z r k x0 n y ∧ Tns L c0 κ Z (k n) (r n) (r (n + 1)) x y) (hk n) ⟨h, .nil⟩
      ⟨ok, hκ, ns, o n, fun y p T => asks n y p.1 T, fun y y' p T N T' => ⟨p.1.turn N T', p.2.trans (.cons (asks n y p.1 T) N T' .nil)⟩⟩
    exact ⟨y, x', ⟨t, T, asks n y a T, b, e1, e2⟩, a.go b c, c⟩
  let G : (n : Nat) → {x // Rea L c0 κ Z r k x0 n x ∧ Tour L c0 κ x (r n)} := fun n =>
    Nat.rec ⟨x0, .start, start⟩ (fun n s => ⟨Classical.choose (Classical.choose_spec (one n s.1 s.2)), (Classical.choose_spec (Classical.choose_spec (one n s.1 s.2))).2⟩) n
  have S := fun n => (Classical.choose_spec (Classical.choose_spec (one n (G n).1 (G n).2))).1
  exact ⟨⟨fun n => (G n).1, fun n => Classical.choose (one n (G n).1 (G n).2), fun n => (G n).2.2, fun n => (S n).2.1, fun n => (S n).2.2.1, fun n => (S n).1, fun n => (S n).2.2.2.1, fun n => (S n).2.2.2.2.1, fun n => (S n).2.2.2.2.2, o⟩, rfl⟩

theorem Tns.hist (h : Tns L c0 κ Z j w w' x y) : ∃ H, y.H = x.H ++ H := by
  induction h with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons _ n _ _ ih =>
    obtain ⟨H, e⟩ := ih
    obtain ⟨H', e', -⟩ := n.hist
    exact ⟨H' ++ H, by rw [e, e', List.append_assoc]⟩

namespace Pth
variable (P : Pth L c0 κ Z r k)

theorem hY (n : Nat) : (P.X n).H.length ≤ (P.Y n).H.length := by
  obtain ⟨H, e⟩ := (P.tn n).hist; rw [e, List.length_append]; exact Nat.le_add_right _ _
theorem hX {n n' : Nat} (h : n < n') : (P.Y n).H.length ≤ (P.X n').H.length := by
  obtain ⟨d, rfl⟩ : ∃ d, n' = n + 1 + d := ⟨n' - (n + 1), by omega⟩
  induction d with
  | zero => rw [Nat.add_zero, P.sH]; exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (ih (by omega)) (Nat.le_trans (P.hY _) (by rw [← Nat.add_assoc, P.sH]; exact Nat.le_refl _))

/-- The first thread's program asks the kernel something at step `n`, or the clock. -/
def Sys (n : Nat) : Prop := (k n = 0 ∧ (P.Y n).p = .prog) ∧ ((r (n + 1)).lg 0).length ≠ ((r n).lg 0).length
open Classical in
/-- How often it has done so before step `n`. -/
noncomputable def sc : Nat → Nat
  | 0 => 0
  | n + 1 => sc n + if P.Sys n then 1 else 0
theorem sc_le {n n' : Nat} (h : n ≤ n') : P.sc n ≤ P.sc n' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
open Classical in
theorem sc_lt {n n' : Nat} (s : P.Sys n) (h : n < n') : P.sc n < P.sc n' := by
  refine Nat.lt_of_lt_of_le ?_ (P.sc_le h)
  show _ < P.sc n + if P.Sys n then 1 else 0
  rw [if_pos s]; exact Nat.lt_succ_self _

/-- What the program would have in its log at `y`, before step `n`, had it run alone with `c` in it at first: two for each call of the collector that has returned. -/
noncomputable def gl (c n : Nat) (y : Tst) : Nat := c + 2 * y.H.length + P.sc n

/-- Call number `i` has returned before step `n`, and that is what the list has of it. -/
def Rt (n i : Nat) (v : Ev) : Prop := (P.X n).H.length ≤ i ∧ (P.Y n).H[i]? = some v
theorem Rt.lt {P : Pth L c0 κ Z r k} {n i : Nat} {v : Ev} (h : P.Rt n i v) : i < (P.Y n).H.length := (List.getElem?_eq_some_iff.mp h.2).1

open Classical in
/-- **What a call did**, by what the log had when it was made. -/
noncomputable def gc (c l : Nat) : Gc := if h : ∃ v, ∃ n i, P.Rt n i v ∧ l = c + 2 * i + P.sc n then (Classical.choose h).gcf else {}
open Classical in
/-- **What was answered.** -/
noncomputable def ans (c l : Nat) : Ans := if h : ∃ a, ∃ n, P.Sys n ∧ l = P.gl c n (P.Y n) ∧ a = κ ((r n).lg 0).length then Classical.choose h else κ 0

theorem gc_at {c n i : Nat} {v : Ev} (h : P.Rt n i v) : P.gc c (c + 2 * i + P.sc n) = v.gcf := by
  have q : ∃ v, ∃ n' i', P.Rt n' i' v ∧ c + 2 * i + P.sc n = c + 2 * i' + P.sc n' := ⟨v, n, i, h, rfl⟩
  unfold gc; rw [dite_eq_left q]
  obtain ⟨n', i', h', e⟩ := Classical.choose_spec q
  generalize Classical.choose q = v' at h'
  have key : ∀ {n n' i i' : Nat} {v v' : Ev}, P.Rt n i v → P.Rt n' i' v' → n < n' → c + 2 * i + P.sc n = c + 2 * i' + P.sc n' → False := fun h h' lt e => by
    have := h.lt; have := P.hX lt; have := h'.1; have := P.sc_le (Nat.le_of_lt lt); omega
  rcases Nat.lt_trichotomy n n' with lt | rfl | lt
  · exact (key h h' lt e).elim
  · obtain rfl : i = i' := by omega
    rw [Option.some.inj (h.2.symm.trans h'.2)]
  · exact (key h' h lt e.symm).elim
theorem ans_at {c n : Nat} (h : P.Sys n) : P.ans c (P.gl c n (P.Y n)) = κ ((r n).lg 0).length := by
  have q : ∃ a, ∃ n', P.Sys n' ∧ P.gl c n (P.Y n) = P.gl c n' (P.Y n') ∧ a = κ ((r n').lg 0).length := ⟨_, n, h, rfl, rfl⟩
  unfold ans; rw [dite_eq_left q]
  obtain ⟨n', h', e, e'⟩ := Classical.choose_spec q
  rw [e']
  have key : ∀ {n n' : Nat}, P.Sys n → n < n' → P.gl c n (P.Y n) = P.gl c n' (P.Y n') → False := fun {n n'} h lt e => by
    have := P.sc_lt h lt; have := P.hX lt; have := P.hY n'; unfold gl at e; omega
  rcases Nat.lt_trichotomy n n' with lt | rfl | lt
  · exact (key h lt e).elim
  · rfl
  · exact (key h' lt e.symm).elim
/-- What `gc` says is `Ev.gcf` of a call that has returned, or nothing. -/
theorem gc_cases (c l : Nat) : (∃ n i v, P.Rt n i v ∧ P.gc c l = v.gcf) ∨ P.gc c l = {} := by
  unfold gc; split
  · rename_i h
    obtain ⟨n, i, a, -⟩ := Classical.choose_spec h
    exact .inl ⟨n, i, _, a, rfl⟩
  · exact .inr rfl
end Pth
end
end A64proof.Gcr
