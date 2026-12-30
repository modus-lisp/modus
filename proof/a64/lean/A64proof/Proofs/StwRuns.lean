import A64proof.Proofs.Stw

/-!
# Runs of the handshake that go wrong

Each is a list of who steps next; that it ends badly is found by doing it.  The lists are those of the search in `gen/stw-model.py`, or shorter.
-/
namespace A64proof.Stw

/-- Is there an end, and is it so there? -/
def ends (v : V) (n m : Nat) (l : List (Nat × Act)) (p : S → Bool) : Bool := ((steps v n (init m) l).map p).getD false

/-- `k` steps of thread `i`. -/
def go (i k : Nat) : List (Nat × Act) := List.replicate k (i, .go)

/-- a3a12c59: thread 1 leaves a safe region while thread 0 collects, says RUNNING, and is passed over. -/
def wakes : List (Nat × Act) := (0, .collect) :: go 0 2 ++ (1, .sleep) :: go 1 3 ++ go 0 2 ++ go 0 1 ++ go 1 2 ++ go 0 4 ++ go 1 2
/-- a3a12c59: thread 1 leaves its park after one collection, and runs in the next. -/
def goesOn : List (Nat × Act) := (0, .collect) :: go 0 2 ++ (1, .park) :: go 1 3 ++ go 0 7 ++ go 1 1 ++ (0, .collect) :: go 0 5 ++ go 1 3
/-- a3a12c59 and 788fc779: thread 0 sees the count of a second collection with the frontier of the first. -/
def halfWritten : List (Nat × Act) :=
  (0, .sleep) :: go 0 4 ++ (1, .collect) :: go 1 1 ++ go 0 1 ++ go 0 1 ++ go 0 1 ++ go 1 8 ++ [(0, .go), (1, .collect)] ++ go 1 7 ++ go 0 3 ++ go 1 2 ++ go 0 2
/-- a3a12c59 and 788fc779: a new thread polls while the flag is set. -/
def polls : List (Nat × Act) := go 2 1 ++ (0, .collect) :: go 0 1 ++ [(2, .poll)]
/-- a3a12c59: a new thread says SAFE before it has published a stack, and is scanned from address 0. -/
def newborn : List (Nat × Act) := (0, .collect) :: go 0 1 ++ go 2 5 ++ (1, .sleep) :: go 1 3 ++ go 0 7

/-- What a list of steps comes to is what a run can come to. -/
theorem Reach.steps {v : V} {n : Nat} : ∀ {l : List (Nat × Act)} {s s' : S}, Reach v n false s → Stw.steps v n s l = some s' → Reach v n false s'
  | [], _, _, h, e => by cases e; exact h
  | (i, a) :: l, s, s', h, e => by
    unfold Stw.steps at e
    cases x : next v n s i a with
    | none => rw [x] at e; cases e
    | some t => rw [x] at e; exact Reach.steps (h.step i a (fun y => by cases y) x) e

theorem ends.reach {v : V} {n m : Nat} {l : List (Nat × Act)} {p : S → Bool} (h0 : 0 < m) (h : m ≤ n) (e : ends v n m l p = true) : ∃ s, Reach v n false s ∧ p s = true := by
  unfold ends at e
  cases x : steps v n (init m) l with
  | none => rw [x] at e; cases e
  | some s => rw [x] at e; exact ⟨s, (Reach.init m h0 h).steps x, e⟩

/-! ## a3a12c59 -/

/-- A thread's stack is passed over. -/
theorem old_lost : ∃ s, Reach old 2 false s ∧ s.lost 1 := by
  obtain ⟨s, h, e⟩ := ends.reach (l := wakes) (p := fun s => decide (s.lost 1)) (by decide) (Nat.le_refl 2) (by decide : ends old 2 2 _ _ = true)
  exact ⟨s, h, of_decide_eq_true e⟩
/-- A thread runs while the objects move. -/
theorem old_during : ∃ s, Reach old 2 false s ∧ s.during 1 0 := by
  obtain ⟨s, h, e⟩ := ends.reach (l := goesOn) (p := fun s => decide (s.during 1 0)) (by decide) (Nat.le_refl 2) (by decide : ends old 2 2 _ _ = true)
  exact ⟨s, h, of_decide_eq_true e⟩
/-- The first thread goes on with an old frontier. -/
theorem old_stale : ∃ s, Reach old 2 false s ∧ s.stale := by
  obtain ⟨s, h, e⟩ := ends.reach (l := halfWritten) (p := fun s => decide s.stale) (by decide) (Nat.le_refl 2) (by decide : ends old 2 2 _ _ = true)
  exact ⟨s, h, of_decide_eq_true e⟩
/-- A new thread is scanned from address 0. -/
theorem old_newborn : ∃ s, Reach old 3 false s ∧ s.flt = true := ends.reach (l := newborn) (by decide) (by decide : 2 ≤ 3) (by decide)
/-- A new thread's poll faults. -/
theorem old_polls : ∃ s, Reach old 3 false s ∧ s.flt = true := ends.reach (l := polls) (by decide) (by decide : 2 ≤ 3) (by decide)

/-! ## 788fc779 -/

theorem main1224_stale : ∃ s, Reach main1224 2 false s ∧ s.stale := by
  obtain ⟨s, h, e⟩ := ends.reach (l := halfWritten) (p := fun s => decide s.stale) (by decide) (Nat.le_refl 2) (by decide : ends main1224 2 2 _ _ = true)
  exact ⟨s, h, of_decide_eq_true e⟩
theorem main1224_polls : ∃ s, Reach main1224 3 false s ∧ s.flt = true := ends.reach (l := polls) (by decide) (by decide : 2 ≤ 3) (by decide)

/-! ## Each of the four points is needed

6fcf4e45 with one of them as it was. -/

theorem needs_recheck : ∃ s, Reach { now with recheck := false } 2 false s ∧ s.during 1 0 := by
  obtain ⟨s, h, e⟩ := ends.reach (l := goesOn) (p := fun s => decide (s.during 1 0)) (by decide) (Nat.le_refl 2) (by decide : ends { now with recheck := false } 2 2 _ _ = true)
  exact ⟨s, h, of_decide_eq_true e⟩
theorem needs_scan3 : ∃ s, Reach { now with scan3 := false } 2 false s ∧ s.lost 1 := by
  obtain ⟨s, h, e⟩ := ends.reach (l := wakes) (p := fun s => decide (s.lost 1)) (by decide) (Nat.le_refl 2) (by decide : ends { now with scan3 := false } 2 2 _ _ = true)
  exact ⟨s, h, of_decide_eq_true e⟩
theorem needs_late : ∃ s, Reach { now with early := true } 2 false s ∧ s.stale := by
  obtain ⟨s, h, e⟩ := ends.reach (l := halfWritten) (p := fun s => decide s.stale) (by decide) (Nat.le_refl 2) (by decide : ends { now with early := true } 2 2 _ _ = true)
  exact ⟨s, h, of_decide_eq_true e⟩
theorem needs_lim0 : ∃ s, Reach { now with lim0 := false } 3 false s ∧ s.flt = true := ends.reach (l := polls) (by decide) (by decide : 2 ≤ 3) (by decide)

/-! ## `Calm` is no empty condition

In a3a12c59, thread 1 sleeps, thread 0 collects, both go on; then thread 1 collects while thread 0 is parked, and thread 0 takes the new frontier. -/

/-- `Calm`, by looking. -/
def calmB (s : S) (i : Nat) (a : Act) : Bool :=
  decide (s.flag = none) || decide (s.flag = some i) ||
  match (s.th i).pc with
  | .l3 | .j3 | .p3 _ | .rCnt true | .rFr true => false
  | .born => decide (a ≠ .poll)
  | .lFlag => !(s.th i).emp
  | _ => true

theorem calmB_sound {s : S} {i : Nat} {a : Act} (h : calmB s i a = true) : Calm s i a := by
  unfold Calm; intro ⟨t1, t2⟩
  simp only [calmB, t1, t2, decide_false, Bool.false_or] at h
  split at h <;> simp_all

def calmSteps (v : V) (n : Nat) : S → List (Nat × Act) → Option S
  | s, [] => some s
  | s, (i, a) :: l => if calmB s i a then (next v n s i a).bind fun s => calmSteps v n s l else none

theorem Reach.calmSteps {v : V} {n : Nat} : ∀ {l : List (Nat × Act)} {s s' : S}, Reach v n true s → Stw.calmSteps v n s l = some s' → Reach v n true s'
  | [], _, _, h, e => by cases e; exact h
  | (i, a) :: l, s, s', h, e => by
    unfold Stw.calmSteps at e
    split at e
    · rename_i cb
      cases x : next v n s i a with
      | none => rw [x] at e; cases e
      | some t => rw [x] at e; exact Reach.calmSteps (h.step i a (fun _ => calmB_sound cb) x) e
    · cases e

def twice : List (Nat × Act) :=
  (1, .sleep) :: go 1 3 ++ (0, .collect) :: go 0 9 ++ (0, .alloc) :: go 1 4 ++ (1, .collect) :: go 1 1 ++ (0, .park) :: go 0 3 ++ go 1 8 ++ go 0 5

theorem old_twice : ∃ s, Reach old 2 true s ∧ s.gen = 2 ∧ s.flag = none ∧ (s.th 0).pc = .run ∧ (s.th 1).pc = .run ∧ (s.th 0).x = 2 := by
  have e : ((calmSteps old 2 (init 2) twice).map fun s => decide (s.gen = 2 ∧ s.flag = none ∧ (s.th 0).pc = .run ∧ (s.th 1).pc = .run ∧ (s.th 0).x = 2)).getD false = true := by decide
  cases x : calmSteps old 2 (init 2) twice with
  | none => rw [x] at e; cases e
  | some s => rw [x] at e; exact ⟨s, (Reach.init 2 (by decide) (Nat.le_refl 2)).calmSteps x, of_decide_eq_true e⟩

end A64proof.Stw
