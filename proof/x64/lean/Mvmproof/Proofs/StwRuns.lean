import Mvmproof.Proofs.Stw

/-!
# Runs of the handshake that go wrong

With one of the four points of `V` as it was before it was repaired.  Each is a list of who steps next; that it ends badly is found by doing it.  The runs are those that a search through all interleavings found, or shorter.
-/
namespace Mvmproof.Stw

/-- Is there an end, and is it so there? -/
def ends (v : V) (n m : Nat) (l : List (Nat × Act)) (p : S → Bool) : Bool := ((steps v n (init m) l).map p).getD false

/-- `k` steps of thread `i`. -/
def go (i k : Nat) : List (Nat × Act) := List.replicate k (i, .go)

/-- `scan3`: thread 1 leaves a safe region while thread 0 collects, says RUNNING, and is passed over. -/
def wakes : List (Nat × Act) := (0, .collect) :: go 0 2 ++ (1, .sleep) :: go 1 3 ++ go 0 2 ++ go 0 1 ++ go 1 2 ++ go 0 4 ++ go 1 2
/-- `recheck`: thread 1 leaves its park after one collection, and runs in the next. -/
def goesOn : List (Nat × Act) := (0, .collect) :: go 0 2 ++ (1, .park) :: go 1 3 ++ go 0 7 ++ go 1 1 ++ (0, .collect) :: go 0 5 ++ go 1 3
/-- `early`: thread 0 sees the count of a second collection with the frontier of the first. -/
def halfWritten : List (Nat × Act) :=
  (0, .sleep) :: go 0 4 ++ (1, .collect) :: go 1 1 ++ go 0 1 ++ go 0 1 ++ go 0 1 ++ go 1 8 ++ [(0, .go), (1, .collect)] ++ go 1 7 ++ go 0 3 ++ go 1 2 ++ go 0 2
/-- `lim0`: a new thread polls while the flag is set. -/
def polls : List (Nat × Act) := go 2 1 ++ (0, .collect) :: go 0 1 ++ [(2, .poll)]
/-- What a list of steps comes to is what a run can come to. -/
theorem Reach.steps {v : V} {n : Nat} : ∀ {l : List (Nat × Act)} {s s' : S}, Reach v n s → Stw.steps v n s l = some s' → Reach v n s'
  | [], _, _, h, e => by cases e; exact h
  | (i, a) :: l, s, s', h, e => by
    unfold Stw.steps at e
    cases x : next v n s i a with
    | none => rw [x] at e; cases e
    | some t => rw [x] at e; exact Reach.steps (h.step i a x) e

theorem ends.reach {v : V} {n m : Nat} {l : List (Nat × Act)} {p : S → Bool} (h0 : 0 < m) (h : m ≤ n) (e : ends v n m l p = true) : ∃ s, Reach v n s ∧ p s = true := by
  unfold ends at e
  cases x : steps v n (init m) l with
  | none => rw [x] at e; cases e
  | some s => rw [x] at e; exact ⟨s, (Reach.init m h0 h).steps x, e⟩

/-! ## Each of the four points is needed -/

theorem needs_recheck : ∃ s, Reach { now with recheck := false } 2 s ∧ s.during 1 0 := by
  obtain ⟨s, h, e⟩ := ends.reach (l := goesOn) (p := fun s => decide (s.during 1 0)) (by decide) (Nat.le_refl 2) (by decide : ends { now with recheck := false } 2 2 _ _ = true)
  exact ⟨s, h, of_decide_eq_true e⟩
theorem needs_scan3 : ∃ s, Reach { now with scan3 := false } 2 s ∧ s.lost 1 := by
  obtain ⟨s, h, e⟩ := ends.reach (l := wakes) (p := fun s => decide (s.lost 1)) (by decide) (Nat.le_refl 2) (by decide : ends { now with scan3 := false } 2 2 _ _ = true)
  exact ⟨s, h, of_decide_eq_true e⟩
theorem needs_late : ∃ s, Reach { now with early := true } 2 s ∧ s.stale := by
  obtain ⟨s, h, e⟩ := ends.reach (l := halfWritten) (p := fun s => decide s.stale) (by decide) (Nat.le_refl 2) (by decide : ends { now with early := true } 2 2 _ _ = true)
  exact ⟨s, h, of_decide_eq_true e⟩
theorem needs_lim0 : ∃ s, Reach { now with lim0 := false } 3 s ∧ s.flt = true := ends.reach (l := polls) (by decide) (by decide : 2 ≤ 3) (by decide)

end Mvmproof.Stw
