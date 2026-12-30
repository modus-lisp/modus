import A64proof.Stw

/-!
# The handshake is right

Of the machine in `Stw.lean`, by an invariant (`Inv`) that every step keeps:

* `now_good`: the handshake of 6fcf4e45, for any number of threads.  No thread runs with an address that is out of date, none runs while the objects move, none faults.
* `calm_good`: that of any version, a3a12c59 among them, in runs where nobody wakes, joins or polls anew while another holds the flag.
* `Inv.aside`: a thread that has been waited for changes nothing but its place until the flag is given back.  This is what lets the others' steps be moved out of a collection's way.

The runs that go wrong without all this are in `StwRuns.lean`.
Nothing is said of whether a collection comes about: a thread that never stops, or a wait that never ends, breaks none of it.
-/
namespace A64proof.Stw

/-- What the holder of the flag is about to do; `run` if there is none. -/
def S.ph (s : S) : Pc := match s.flag with | none => .run | some i => (s.th i).pc

/-- Thread `k` has been waited for. -/
def Pc.passed : Pc → Nat → Bool
  | .wait j, k => decide (k < j)
  | .scan _, _ | .front, _ | .clear, _ => true
  | _, _ => false

/-- Where a thread may be that has been waited for.  Without `c` it may be turning back, and say RUNNING. -/
def Pc.quiet (c : Bool) : Pc → Bool
  | .out | .born | .j3 | .asleep | .l3 | .lWait | .pWait _ | .p3 _ | .rCnt true | .rFr true => true
  | .lFlag | .l2 | .pChk _ | .pBack _ => !c
  | _ => false

/-- Where a thread may be that has never run. -/
def Pc.new (c : Bool) : Pc → Bool
  | .out | .born | .j3 | .lFlag | .rCnt false | .rFr false => true
  | .l3 | .l2 | .lWait | .rCnt true | .rFr true => !c
  | _ => false

/-- The count is behind the objects by one while they move. -/
def Pc.lag : Pc → Nat
  | .scan _ => 1
  | _ => 0

/-- By how much the stack of thread `k` is behind. -/
def Pc.late : Pc → Nat → Nat
  | .scan j, k => if j ≤ k then 1 else 0
  | _, _ => 0

/-- What the first thread knows of its frontier, by where it is.  `f`: the frontier in the block; `w`: a collector is about to write it. -/
def Known (count gen : Nat) (f : Option Nat) (w : Prop) (t : Th) : Prop :=
  match t.pc with
  | .run | .sSnap | .pSnap | .clear => t.x = gen
  | .sPub | .pPub false => t.x = gen ∧ t.snap = gen
  | .sSt | .p1 false => t.x = gen ∧ t.snap = gen ∧ f = some gen
  | .asleep | .l3 | .lFlag | .l2 | .lWait | .pWait false | .p3 false | .pChk false | .pBack false | .pOut false | .rCnt _ =>
    t.snap ≤ count ∧ (t.snap = count → t.x = t.snap) ∧ (f = some count ∨ w)
  | .rFr _ => t.snap ≤ count ∧ (f = some count ∨ w)
  | .out | .born | .j3 => False
  | _ => True

/-- What holds of thread `k`, whose record is `t`.  `q`: it has been waited for; `d`: its stack is that much behind. -/
structure Own (c : Bool) (count gen : Nat) (f : Option Nat) (w : Prop) (q : Bool) (d k : Nat) (t : Th) : Prop where
  past : q = true → t.pc.quiet c = true
  stk : t.emp = false → t.stk + d = gen
  gone : t.pc.st = 0 → t.emp = true
  new : t.emp = true → t.pc.new c = true
  look : c = false → t.pc ≠ .rCnt true ∧ t.pc ≠ .rFr true
  one : k = 0 → t.emp = false
  first : ∀ e, t.pc = .rFr e → k = 0
  main : k = 0 → Known count gen f w t

def S.q (s : S) (k : Nat) : Bool := s.ph.passed k && decide (s.flag ≠ some k)
def S.d (s : S) (k : Nat) : Nat := if s.flag = some k then 0 else s.ph.late k

/-- What every run keeps. -/
structure Inv (n : Nat) (c : Bool) (s : S) : Prop where
  flt : s.flt = false
  hold : ∀ i, (s.th i).pc.holds = true ↔ s.flag = some i
  far : ∀ i, n ≤ i → (s.th i).pc = .out
  cnt : s.count + s.ph.lag = s.gen
  own : ∀ k, Own c s.count s.gen s.front (s.ph = .front) (s.q k) (s.d k) k (s.th k)

theorem Inv.init {n m : Nat} (c : Bool) (h0 : 0 < m) (h : m ≤ n) : Inv n c (init m) := by
  constructor
  · rfl
  · intro i; simp only [Stw.init]; split <;> simp [Pc.holds]
  · intro i hi; simp only [Stw.init]; rw [if_neg (by omega)]
  · rfl
  · intro k; constructor <;> simp only [Stw.init, S.ph, S.q, S.d, Known] <;> grind [Pc.passed, Pc.late, Pc.st, Pc.new]

theorem S.put_same (s : S) (i : Nat) (t : Th) : (s.put i t).th i = t := by simp [S.put, upd]
theorem S.put_other (s : S) {i k : Nat} (t : Th) (h : k ≠ i) : (s.put i t).th k = s.th k := by simp [S.put, upd, h]

/-- A step by which only the thread's own record changes, and, if it is the first, the frontier in the block. -/
theorem Inv.mine {n : Nat} {c : Bool} {s : S} {i : Nat} {t : Th} {f : Option Nat} (h : Inv n c s) (hi : i < n) (hh : (s.th i).pc.holds = false) (ht : t.pc.holds = false)
    (hf : i ≠ 0 → f = s.front)
    (o : s.flag ≠ some i → Own c s.count s.gen f (s.ph = .front) (s.q i) (s.d i) i t) : Inv n c { s.put i t with front := f } := by
  have ne : s.flag ≠ some i := fun e => by have := (h.hold i).2 e; rw [hh] at this; cases this
  have ph : S.ph { s.put i t with front := f } = s.ph := by
    unfold S.ph; show (match s.flag with | none => _ | some j => ((s.put i t).th j).pc) = _
    split
    · rfl
    · rename_i j e; rw [S.put_other]; rintro rfl; exact ne e
  refine ⟨h.flt, fun k => ?_, fun k hk => ?_, ?_, fun k => ?_⟩
  · by_cases e : k = i
    · subst e; show ((s.put k t).th k).pc.holds = true ↔ s.flag = some k; rw [S.put_same, ht]; simp [ne]
    · show ((s.put i t).th k).pc.holds = true ↔ _; rw [S.put_other _ _ e]; exact h.hold k
  · show ((s.put i t).th k).pc = _; rw [S.put_other _ _ (by omega)]; exact h.far k hk
  · rw [ph]; exact h.cnt
  · unfold S.q S.d; rw [ph]
    show Own c s.count s.gen f (s.ph = .front) (s.q k) (s.d k) k ((s.put i t).th k)
    by_cases e : k = i
    · subst e; rw [S.put_same]; exact o ne
    · rw [S.put_other _ _ e]
      by_cases e0 : k = 0
      · rw [hf (by omega)]; exact h.own k
      · have o := h.own k
        exact ⟨o.past, o.stk, o.gone, o.new, o.look, o.one, o.first, fun x => absurd x e0⟩

theorem S.put_self (s : S) (i : Nat) : s.put i (s.th i) = s := by
  have : upd s.th i (s.th i) = s.th := by funext k; unfold upd; split <;> simp_all
  unfold S.put; rw [this]

/-- A step of the holder of the flag (it may be taking it, or giving it back), which may move the objects and set what the others have to go by. -/
theorem Inv.holder {n : Nat} {c : Bool} {s s' : S} {i : Nat} (h : Inv n c s) (hi : i < n) (hfl : s'.flt = false)
    (hs : s.flag = none ∨ s.flag = some i) (hs' : (s'.th i).pc.holds = true ∧ s'.flag = some i ∨ (s'.th i).pc.holds = false ∧ s'.flag = none)
    (hpc : ∀ k, k ≠ i → (s'.th k).pc = (s.th k).pc) (cnt : s'.count + s'.ph.lag = s'.gen)
    (own : Own c s'.count s'.gen s'.front (s'.ph = .front) false 0 i (s'.th i))
    (oth : ∀ k, k < n → k ≠ i → Own c s'.count s'.gen s'.front (s'.ph = .front) (s'.ph.passed k) (s'.ph.late k) k (s'.th k))
    (out : ∀ k, n ≤ k → (s'.th k).emp = (s.th k).emp) : Inv n c s' := by
  have hq : ∀ k, s'.q k = (s'.ph.passed k && decide (k ≠ i)) := by
    intro k; unfold S.q S.ph; rcases hs' with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · simp [eq_comm]
    · simp [Pc.passed]
  have hd : ∀ k, s'.d k = if k = i then 0 else s'.ph.late k := by
    intro k; unfold S.d S.ph; rcases hs' with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · simp [eq_comm]
    · simp [Pc.late]
  have far : ∀ k, n ≤ k → (s'.th k).pc = .out := fun k hk => by rw [hpc k (by omega)]; exact h.far k hk
  refine ⟨hfl, fun k => ?_, far, cnt, fun k => ?_⟩
  · by_cases e : k = i
    · subst e; rcases hs' with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
    · rw [hpc k e, h.hold k]; rcases hs with a | a <;> rcases hs' with ⟨_, b⟩ | ⟨_, b⟩ <;> rw [a, b] <;> simp <;> omega
  · by_cases hk : k < n
    · rw [hq, hd]
      by_cases e : k = i
      · subst e; simpa using own
      · simpa [e] using oth k hk e
    · have hk : n ≤ k := by omega
      have p := far k hk; have o := h.own k; have em := o.gone (by rw [h.far k hk]; rfl)
      constructor <;> grind [Pc.quiet, Pc.st, Pc.new]

theorem Inv.held {n : Nat} {c : Bool} {s : S} {i : Nat} {p : Pc} (h : Inv n c s) (hp : (s.th i).pc = p) (e : p.holds = true) :
    s.flag = some i ∧ s.count + p.lag = s.gen ∧ Own c s.count s.gen s.front (p = .front) false 0 i (s.th i) ∧
      ∀ k, k ≠ i → (s.th k).pc.holds = false ∧ Own c s.count s.gen s.front (p = .front) (p.passed k) (p.late k) k (s.th k) := by
  subst hp
  have fl := (h.hold i).1 e
  have ph : s.ph = (s.th i).pc := by unfold S.ph; rw [fl]
  have o := h.own
  unfold S.q S.d at o; rw [ph, fl] at o
  refine ⟨fl, by rw [← ph]; exact h.cnt, by simpa using o i, fun k hk => ⟨?_, ?_⟩⟩
  · cases hx : (s.th k).pc.holds
    · rfl
    · have := (h.hold k).1 hx; rw [fl] at this; cases this; exact absurd rfl hk
  · have := o k; simpa [Ne.symm hk] using this

/-- A thread that has been waited for has no claim on the objects' present place, so they may move, and the block be written. -/
theorem Known.move {c : Bool} {count gen count' gen' : Nat} {f f' : Option Nat} {w w' : Prop} {t t' : Th} (q : t.pc.quiet c = true) (h : Known count gen f w t)
    (e : t'.pc = t.pc ∧ t'.x = t.x ∧ t'.snap = t.snap) (h1 : count ≤ count') (h2 : f = some count ∨ w → f' = some count' ∨ w') : Known count' gen' f' w' t' := by
  obtain ⟨e1, e2, e3⟩ := e
  unfold Known at h ⊢; rw [e1, e2, e3]
  cases hp : t.pc <;> rw [hp] at q h <;> simp only [Pc.quiet, Bool.false_eq_true] at q h ⊢ <;> (try rename_i b; cases b) <;> (try simp only [Bool.false_eq_true] at q h ⊢) <;> (try trivial) <;>
    first
      | exact ⟨Nat.le_trans h.1 h1, fun x => h.2.1 (by omega), h2 h.2.2⟩
      | exact ⟨Nat.le_trans h.1 h1, h2 h.2⟩
      | (simp at q; done)

section
variable {v : V} {n : Nat} {c : Bool} {s : S} {i j : Nat}

theorem Inv.take (h : Inv n c s) (hi : i < n) (hp : (s.th i).pc = .cas) (fl : s.flag = none) :
    Inv n c { s.put i { s.th i with pc := .wait 0 } with flag := some i } := by
  have ph : s.ph = .run := by unfold S.ph; rw [fl]
  have o := h.own; unfold S.q S.d at o; rw [ph, fl] at o
  have cnt := h.cnt; rw [ph] at cnt
  have ph' : S.ph { s.put i { s.th i with pc := .wait 0 } with flag := some i } = .wait 0 := by unfold S.ph; simp [S.put, upd]
  refine h.holder hi h.flt (.inl fl) (.inl ⟨by simp [S.put, upd, Pc.holds], rfl⟩) (fun k hk => congrArg Th.pc (s.put_other _ hk)) (by rw [ph']; exact cnt) ?_ (fun k _ e => ?_)
    (fun k hk => congrArg Th.emp (s.put_other _ (by omega))) <;> rw [ph']
  · show Own c s.count s.gen s.front _ _ _ i ((s.put i _).th i); rw [S.put_same]
    have o := o i; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := o; rw [hp] at a4
    constructor <;> grind [Pc.st, Pc.new, Known, Pc.late]
  · show Own c s.count s.gen s.front _ _ _ k ((s.put i _).th k); rw [S.put_other _ _ e]
    have o := o k; simpa [Pc.passed, Pc.late] using o

theorem Inv.move (h : Inv n c s) (hi : i < n) (hp : (s.th i).pc = .wait j) (hj : n ≤ j) :
    Inv n c { s.put i { s.th i with pc := .scan 0, stk := if (s.th i).stk = s.gen then s.gen + 1 else (s.th i).stk } with gen := s.gen + 1 } := by
  obtain ⟨fl, cnt, oi, ok⟩ := h.held hp rfl
  have ph' : S.ph { s.put i { s.th i with pc := .scan 0, stk := if (s.th i).stk = s.gen then s.gen + 1 else (s.th i).stk } with gen := s.gen + 1 } = .scan 0 := by
    unfold S.ph; show (match s.flag with | none => _ | some k => ((s.put i _).th k).pc) = _; rw [fl]; simp [S.put, upd]
  refine h.holder hi h.flt (.inr fl) (.inl ⟨by simp [S.put, upd, Pc.holds], fl⟩) (fun k hk => congrArg Th.pc (s.put_other _ hk)) (by rw [ph']; simp only [Pc.lag] at cnt ⊢; show s.count + 1 = s.gen + 1; omega) ?_
    (fun k hk e => ?_) (fun k hk => congrArg Th.emp (s.put_other _ (by omega))) <;> rw [ph']
  · show Own c s.count (s.gen + 1) s.front _ _ _ i ((s.put i _).th i); rw [S.put_same]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := oi; rw [hp] at a4
    constructor <;> grind [Pc.st, Pc.new, Known, Pc.late]
  · show Own c s.count (s.gen + 1) s.front _ _ _ k ((s.put i _).th k); rw [S.put_other _ _ e]
    obtain ⟨_, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ok k e
    have q := a1 (by simp [Pc.passed]; omega)
    exact ⟨fun _ => q, fun x => by have := a2 x; simp [Pc.late] at this ⊢; omega, a3, a4, a5, a6, a7, fun x => (a8 x).move q ⟨rfl, rfl, rfl⟩ (Nat.le_refl _) (by simp)⟩

theorem Inv.wait1 (h : Inv n c s) (hi : i < n) (hp : (s.th i).pc = .wait j) (hs : j = i ∨ (s.th j).pc.st ≠ 3) :
    Inv n c (s.put i { s.th i with pc := .wait (j + 1) }) := by
  obtain ⟨fl, cnt, oi, ok⟩ := h.held hp rfl
  have ph' : S.ph (s.put i { s.th i with pc := .wait (j + 1) }) = .wait (j + 1) := by
    unfold S.ph; show (match s.flag with | none => _ | some k => ((s.put i _).th k).pc) = _; rw [fl]; simp [S.put, upd]
  refine h.holder hi h.flt (.inr fl) (.inl ⟨by simp [S.put, upd, Pc.holds], fl⟩) (fun k hk => congrArg Th.pc (s.put_other _ hk)) (by rw [ph']; exact cnt) ?_
    (fun k hk e => ?_) (fun k hk => congrArg Th.emp (s.put_other _ (by omega))) <;> rw [ph']
  · show Own c s.count s.gen s.front _ _ _ i ((s.put i _).th i); rw [S.put_same]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := oi; rw [hp] at a4
    constructor <;> grind [Pc.st, Pc.new, Known, Pc.late]
  · show Own c s.count s.gen s.front _ _ _ k ((s.put i _).th k); rw [S.put_other _ _ e]
    obtain ⟨ho, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ok k e
    refine ⟨fun x => ?_, a2, a3, a4, a5, a6, a7, by simpa using a8⟩
    by_cases kj : k = j
    · subst kj; rcases hs with x | x
      · exact absurd x e
      · clear a1 a2 a3 a4 a6 a7 a8; revert x ho a5; cases (s.th k).pc <;> cases c <;> simp [Pc.st, Pc.quiet, Pc.holds] <;> rename_i e <;> cases e <;> simp
    · exact a1 (by simp [Pc.passed] at x ⊢; omega)

theorem Inv.scanned (h : Inv n c s) (hi : i < n) (hp : (s.th i).pc = .scan j) (hj : n ≤ j) :
    Inv n c { s.put i { s.th i with pc := .front } with count := s.count + 1 } := by
  obtain ⟨fl, cnt, oi, ok⟩ := h.held hp rfl
  have ph' : S.ph { s.put i { s.th i with pc := .front } with count := s.count + 1 } = .front := by
    unfold S.ph; show (match s.flag with | none => _ | some k => ((s.put i _).th k).pc) = _; rw [fl]; simp [S.put, upd]
  refine h.holder hi h.flt (.inr fl) (.inl ⟨by simp [S.put, upd, Pc.holds], fl⟩) (fun k hk => congrArg Th.pc (s.put_other _ hk)) (by rw [ph']; exact cnt) ?_
    (fun k hk e => ?_) (fun k hk => congrArg Th.emp (s.put_other _ (by omega))) <;> rw [ph']
  · show Own c (s.count + 1) s.gen s.front _ _ _ i ((s.put i _).th i); rw [S.put_same]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := oi; rw [hp] at a4
    constructor <;> grind [Pc.st, Pc.new, Known, Pc.late]
  · show Own c (s.count + 1) s.gen s.front _ _ _ k ((s.put i _).th k); rw [S.put_other _ _ e]
    obtain ⟨_, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ok k e
    have q := a1 rfl
    exact ⟨fun _ => q, fun x => by have := a2 x; simp only [Pc.late] at this ⊢; rw [if_neg (by omega)] at this; exact this, a3, a4, a5, a6, a7,
      fun x => (a8 x).move q ⟨rfl, rfl, rfl⟩ (Nat.le_succ _) (fun _ => .inr rfl)⟩

/-- Thread `j` is passed over: it has nothing to be seen to. -/
theorem Inv.skip (h : Inv n c s) (hi : i < n) (hp : (s.th i).pc = .scan j) (hs : j = i ∨ (s.th j).emp = true) :
    Inv n c (s.put i { s.th i with pc := .scan (j + 1) }) := by
  obtain ⟨fl, cnt, oi, ok⟩ := h.held hp rfl
  have ph' : S.ph (s.put i { s.th i with pc := .scan (j + 1) }) = .scan (j + 1) := by
    unfold S.ph; show (match s.flag with | none => _ | some k => ((s.put i _).th k).pc) = _; rw [fl]; simp [S.put, upd]
  refine h.holder hi h.flt (.inr fl) (.inl ⟨by simp [S.put, upd, Pc.holds], fl⟩) (fun k hk => congrArg Th.pc (s.put_other _ hk)) (by rw [ph']; exact cnt) ?_
    (fun k hk e => ?_) (fun k hk => congrArg Th.emp (s.put_other _ (by omega))) <;> rw [ph']
  · show Own c s.count s.gen s.front _ _ _ i ((s.put i _).th i); rw [S.put_same]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := oi; rw [hp] at a4
    constructor <;> grind [Pc.st, Pc.new, Known, Pc.late]
  · show Own c s.count s.gen s.front _ _ _ k ((s.put i _).th k); rw [S.put_other _ _ e]
    obtain ⟨_, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ok k e
    refine ⟨a1, fun x => ?_, a3, a4, a5, a6, a7, by simpa using a8⟩
    have z := a2 x
    have kj : k ≠ j := by rintro rfl; rcases hs with y | y; exact e y; rw [y] at x; cases x
    simp only [Pc.late] at z ⊢; split at z <;> split <;> omega

theorem Inv.see (h : Inv n c s) (hi : i < n) (hp : (s.th i).pc = .scan j) (ji : j ≠ i) (em : (s.th j).emp = false) :
    Inv n c ((s.put i { s.th i with pc := .scan (j + 1) }).put j ((s.th j).seen s.gen)) := by
  obtain ⟨fl, cnt, oi, ok⟩ := h.held hp rfl
  have t1 : (((s.put i { s.th i with pc := .scan (j + 1) }).put j ((s.th j).seen s.gen)).th i) = { s.th i with pc := .scan (j + 1) } := by rw [S.put_other _ _ (Ne.symm ji), S.put_same]
  have t2 : ∀ k, k ≠ i → (((s.put i { s.th i with pc := .scan (j + 1) }).put j ((s.th j).seen s.gen)).th k) = if k = j then (s.th j).seen s.gen else s.th k := by
    intro k hk; split
    · subst k; rw [S.put_same]
    · rename_i e; rw [S.put_other _ _ e, S.put_other _ _ hk]
  have ph' : S.ph ((s.put i { s.th i with pc := .scan (j + 1) }).put j ((s.th j).seen s.gen)) = .scan (j + 1) := by
    unfold S.ph; show (match s.flag with | none => _ | some k => (S.th _ k).pc) = _; rw [fl]; show (S.th _ i).pc = _; rw [t1]
  refine h.holder hi h.flt (.inr fl) (.inl ⟨by rw [t1]; rfl, fl⟩) (fun k hk => by rw [t2 k hk]; split <;> simp_all [Th.seen]) (by rw [ph']; exact cnt) ?_
    (fun k hk e => ?_) (fun k hk => by rw [t2 k (by omega)]; split <;> simp_all [Th.seen]) <;> rw [ph']
  · rw [t1]; show Own c s.count s.gen s.front _ _ _ i _
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := oi; rw [hp] at a4
    constructor <;> grind [Pc.st, Pc.new, Known, Pc.late]
  · rw [t2 k e]; show Own c s.count s.gen s.front _ _ _ k _
    obtain ⟨_, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ok k e
    have q := a1 rfl
    split
    · subst k
      have := a2 em; simp only [Pc.late, Nat.le_refl, if_true] at this
      refine ⟨a1, fun _ => ?_, a3, a4, a5, a6, a7, fun x => (a8 x).move q ⟨rfl, rfl, rfl⟩ (Nat.le_refl _) (by simp)⟩
      simp [Th.seen, Pc.late, this]
    · rename_i kj
      refine ⟨a1, fun x => ?_, a3, a4, a5, a6, a7, by simpa using a8⟩
      have := a2 x; simp only [Pc.late] at this ⊢; split at this <;> split <;> first | assumption | omega

theorem Inv.wrote (h : Inv n c s) (hi : i < n) (hp : (s.th i).pc = .front) :
    Inv n c { s.put i { s.th i with pc := .clear, x := if i = 0 then s.gen else (s.th i).x, snap := s.count } with front := some s.gen } := by
  obtain ⟨fl, cnt, oi, ok⟩ := h.held hp rfl
  have ph' : S.ph { s.put i { s.th i with pc := .clear, x := if i = 0 then s.gen else (s.th i).x, snap := s.count } with front := some s.gen } = .clear := by
    unfold S.ph; show (match s.flag with | none => _ | some k => ((s.put i _).th k).pc) = _; rw [fl]; simp [S.put, upd]
  refine h.holder hi h.flt (.inr fl) (.inl ⟨by simp [S.put, upd, Pc.holds], fl⟩) (fun k hk => congrArg Th.pc (s.put_other _ hk)) (by rw [ph']; exact cnt) ?_
    (fun k hk e => ?_) (fun k hk => congrArg Th.emp (s.put_other _ (by omega))) <;> rw [ph']
  · show Own c s.count s.gen (some s.gen) _ _ _ i ((s.put i _).th i); rw [S.put_same]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := oi; rw [hp] at a4
    constructor <;> grind [Pc.st, Pc.new, Known, Pc.late]
  · show Own c s.count s.gen (some s.gen) _ _ _ k ((s.put i _).th k); rw [S.put_other _ _ e]
    obtain ⟨_, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ok k e
    have q := a1 rfl
    exact ⟨fun _ => q, a2, a3, a4, a5, a6, a7, fun x => (a8 x).move q ⟨rfl, rfl, rfl⟩ (Nat.le_refl _) (fun _ => .inl (by simp only [Pc.lag] at cnt; rw [← cnt]; rfl))⟩

theorem Inv.gave (h : Inv n c s) (hi : i < n) (hp : (s.th i).pc = .clear) : Inv n c { s.put i { s.th i with pc := .run } with flag := none } := by
  obtain ⟨fl, cnt, oi, ok⟩ := h.held hp rfl
  have ph' : S.ph { s.put i { s.th i with pc := .run } with flag := none } = .run := rfl
  refine h.holder hi h.flt (.inr fl) (.inr ⟨by simp [S.put, upd, Pc.holds], rfl⟩) (fun k hk => congrArg Th.pc (s.put_other _ hk)) (by rw [ph']; exact cnt) ?_
    (fun k hk e => ?_) (fun k hk => congrArg Th.emp (s.put_other _ (by omega))) <;> rw [ph']
  · show Own c s.count s.gen s.front _ _ _ i ((s.put i _).th i); rw [S.put_same]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := oi; rw [hp] at a4
    constructor <;> grind [Pc.st, Pc.new, Known, Pc.late]
  · show Own c s.count s.gen s.front _ _ _ k ((s.put i _).th k); rw [S.put_other _ _ e]
    obtain ⟨_, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ok k e
    exact ⟨fun x => (by cases x), a2, a3, a4, a5, a6, a7, by simpa using a8⟩
end

/-- Such a step, from the facts about the thread before it. -/
macro "mine " h:ident hn:ident hp:ident : tactic => `(tactic|
  (refine Inv.mine $h $hn (by rw [$hp:ident]; rfl) (by first | rfl | (simp only [Th.looked, Th.runs]; rfl)) (fun _ => by first | rfl | simp_all) fun ne => ?_
   constructor <;> grind [Pc.quiet, Pc.st, Pc.new, Known, Th.looked, Th.runs, now, S.taken]))

theorem Inv.step {v : V} {n : Nat} {c : Bool} {s s' : S} {i : Nat} {a : Act} (hv : c = true ∨ v = now) (h : Inv n c s)
    (hc : c = true → Calm s i a) (e : next v n s i a = some s') : Inv n c s' := by
  have o := h.own i
  have cnt := h.cnt
  unfold next at e
  simp only [] at e
  split at e
  · cases e
  rename_i hn
  have hn : i < n := by omega
  have hq : s.taken i ∨ (s.q i = false ∧ s.d i = 0 ∧ (s.flag = none ∨ s.flag = some i)) := by
    unfold S.taken S.q S.d S.ph; cases s.flag <;> grind [Pc.passed, Pc.late]
  have hw : s.q i = false → s.flag ≠ some i → s.count = s.gen ∧ s.ph ≠ .front ∧ s.d i = 0 := by
    revert cnt; unfold S.q S.d; cases s.ph <;> grind [Pc.passed, Pc.late, Pc.lag]
  have ne0 : (s.th i).pc.holds = false → s.flag ≠ some i := fun x y => by rw [(h.hold i).2 y] at x; cases x
  obtain ⟨past, stk, gone, new, look, one, first, main⟩ := o
  unfold Calm at hc
  cases hp : (s.th i).pc <;> rw [hp] at e hc past gone new look first <;> (try simp only [] at e) <;> (try simp only [] at hc) <;> (try simp only [Known, hp] at main)
  case wait j =>
    split at e
    · cases e; exact h.move hn hp ‹_›
    · split at e <;> cases e; exact h.wait1 hn hp ‹_›
  case scan j =>
    split at e
    · cases e; exact h.scanned hn hp ‹_›
    · by_cases ji : j = i
      · rw [if_pos (.inl ji)] at e; cases e; exact h.skip hn hp (.inl ji)
      · obtain ⟨ho, o⟩ := (h.held hp rfl).2.2.2 j ji
        have q := o.past rfl
        split at e
        · cases e; rename_i x
          refine h.skip hn hp (.inr ?_)
          rcases x with x | x | ⟨x, y⟩
          · exact absurd x ji
          · exact o.gone x
          · rcases hv with rfl | rfl
            · revert x q; cases (s.th j).pc <;> simp [Pc.st, Pc.quiet] <;> rename_i b <;> cases b <;> simp
            · cases y
        · rename_i x; split at e <;> cases e
          · rename_i em
            have : (s.flt || !v.scan3) = s.flt := by
              rcases hv with rfl | rfl
              · have n := o.new em
                exfalso; revert x q n; cases (s.th j).pc <;> simp [Pc.st, Pc.quiet, Pc.new, ji] <;> rename_i b <;> cases b <;> simp
              · simp [now]
            rw [this]; exact h.skip hn hp (.inr em)
          · rename_i em; exact h.see hn hp ji (by simpa using em)
  case front => cases e; exact h.wrote hn hp
  case clear => cases e; exact h.gave hn hp
  case cas =>
    split at e
    · rename_i fl; cases e; exact h.take hn hp fl
    · cases e; mine h hn hp
  case run =>
    have ne : s.flag ≠ some i := fun x => by have := (h.hold i).2 x; rw [hp] at this; cases this
    split at e
    · cases e
      have := h.mine (t := s.th i) (f := if i = 0 then none else s.front) hn (by rw [hp]; rfl) (by rw [hp]; rfl) (fun x => if_neg x) fun ne => by constructor <;> grind [Pc.quiet, Pc.st, Pc.new, Known]
      rwa [S.put_self] at this
    · cases e; mine h hn hp
    · split at e <;> cases e; mine h hn hp
    · cases e; mine h hn hp
    · split at e <;> cases e; mine h hn hp
    · cases e; exact h
  case born =>
    split at e
    · cases e
      have ne : s.flag ≠ some i := fun x => by have := (h.hold i).2 x; rw [hp] at this; cases this
      have : (s.flt || (s.flag.isSome && !v.lim0)) = false := by
        rw [h.flt]; rcases hv with x | x
        · have := hc x; unfold S.taken at this; cases hf : s.flag <;> simp_all
        · subst x; simp [now]
      rw [this, ← h.flt]; exact h
    · cases e; mine h hn hp
  case rFr e0 =>
    have i0 := first e0 rfl
    cases hf : s.front with
    | none => exact absurd main (by have := ne0 (by rw [hp]; rfl); cases e0 <;> grind [Pc.quiet, S.taken])
    | some g => rw [hf] at e; cases e0 <;> cases e <;> mine h hn hp
  case out => (cases e; mine h hn hp)
  case j3 => cases e; mine h hn hp
  case sSnap => cases e; mine h hn hp
  case sPub => cases e; mine h hn hp
  case sSt => cases e; mine h hn hp
  case asleep => cases e; mine h hn hp
  case l3 => cases e; mine h hn hp
  case lFlag => split at e <;> cases e <;> mine h hn hp
  case l2 => cases e; mine h hn hp
  case lWait => (split at e; split at e) <;> cases e <;> mine h hn hp
  case rCnt e0 => cases e0 <;> split at e <;> cases e <;> mine h hn hp
  case pSnap => cases e; mine h hn hp
  case pPub b => cases b <;> cases e <;> mine h hn hp
  case p1 b => cases b <;> cases e <;> mine h hn hp
  case pWait b => cases b <;> split at e <;> cases e <;> mine h hn hp
  case p3 b => cases b <;> split at e <;> cases e <;> mine h hn hp
  case pChk b => cases b <;> split at e <;> cases e <;> mine h hn hp
  case pBack b => cases b <;> cases e <;> mine h hn hp
  case pOut b => cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at e <;> cases e <;> mine h hn hp
/-! ## Of all runs -/

section
variable {v : V} {n : Nat} {c : Bool} {s s' : S}

theorem Reach.pos (h : Reach v n c s) : 0 < n := by
  induction h with
  | init m h0 h => omega
  | step _ _ _ _ _ ih => exact ih

theorem Reach.inv (hv : c = true ∨ v = now) (h : Reach v n c s) : Inv n c s := by
  induction h with
  | init m h0 h => exact .init c h0 h
  | step i a _ hc e ih => exact ih.step hv hc e

theorem Inv.good (h : Inv n c s) : s.Good := by
  have run : ∀ i, (s.th i).pc = .run → s.q i = false := fun i e => by
    cases q : s.q i
    · rfl
    · have := (h.own i).past q; rw [e] at this; cases this
  have still : ∀ i, (s.th i).pc = .run → (s.th i).stk = s.gen := fun i e => by
    have o := h.own i; have q := run i e; have ne : s.flag ≠ some i := fun x => by have := (h.hold i).2 x; rw [e] at this; cases this
    have em : (s.th i).emp = false := by
      cases x : (s.th i).emp
      · rfl
      · have := o.new x; rw [e] at this; cases this
    have := o.stk em
    have d : s.d i = 0 := by unfold S.q at q; unfold S.d; cases x : s.ph <;> simp_all [Pc.passed, Pc.late]
    omega
  refine ⟨h.flt, fun i ⟨a, b⟩ => b (still i a), fun ⟨a, b⟩ => b ?_, fun i j ⟨a, b⟩ => ?_⟩
  · have := (h.own 0).main rfl; unfold Known at this; rw [a] at this; exact this
  · have hj : (s.th j).pc.holds = true := by revert b; cases (s.th j).pc <;> simp [Pc.moves, Pc.holds]
    have fl := (h.hold j).1 hj
    have q := run i a
    unfold S.q S.ph at q; rw [fl] at q
    have ij : j ≠ i := by rintro rfl; rw [a] at b; cases b
    revert b q; cases x : (s.th j).pc <;> simp [Pc.moves, Pc.passed, ij, x]

/-- **The handshake of 6fcf4e45 is right**, for any number of threads, whoever is next: no thread ever runs with an address that is out of date, or while the objects move, and none faults. -/
theorem now_good (h : Reach now n false s) : s.Good := (h.inv (.inr rfl)).good

/-- **That of a3a12c59 is right in a run where no thread wakes, joins or polls anew while another holds the flag** (`Calm`).  So is every version. -/
theorem calm_good (h : Reach v n true s) : s.Good := (h.inv (.inl rfl)).good

/-- **Once a thread has been waited for, and until the flag is given back, whatever it does changes nothing but its place** (and with it the state in its record): not the count, not the block, not its stack, not its frontier. -/
theorem Inv.aside {i j : Nat} {a : Act} (h : Inv n c s) (fl : s.flag = some j) (ij : i ≠ j) (hp : (s.th j).pc.passed i = true)
    (hc : c = true → Calm s i a) (hv : c = true ∨ v = now) (e : next v n s i a = some s') :
    ∃ p : Pc, s' = s.put i { s.th i with pc := p } ∧ p.quiet c = true := by
  have h' := h.step hv hc e
  have q : (s.th i).pc.quiet c = true := (h.own i).past (by unfold S.q S.ph; rw [fl]; simp [hp, Ne.symm ij])
  have tk : s.taken i := by unfold S.taken; rw [fl]; simp [Ne.symm ij]
  have self : s = s.put i { s.th i with pc := (s.th i).pc } := (s.put_self i).symm
  have look := (h.own i).look
  have hflt := h.flt; have hflt' := h'.flt
  unfold Calm at hc
  unfold next at e; simp only [] at e
  split at e
  · cases e
  cases c
  · have hv : v = now := by simpa using hv
    subst hv
    cases hq : (s.th i).pc <;> rw [hq] at e q look self <;> (try (simp [Pc.quiet] at q; done)) <;> (try simp only [fl] at e)
    case born =>
      split at e <;> cases e
      · have z : (s.flt || ((some j : Option Nat).isSome && !now.lim0)) = s.flt := by simp [now]
        exact ⟨.born, by rw [z, ← fl]; exact self, rfl⟩
      · exact ⟨_, rfl, rfl⟩
    case rCnt b => cases b; cases q; exact absurd rfl (look rfl).1
    case rFr b => cases b; cases q; exact absurd rfl (look rfl).2
    all_goals first
      | (cases e; exact ⟨_, rfl, rfl⟩)
      | (simp at e; subst e; exact ⟨_, rfl, rfl⟩)
      | (simp at e; done)
  · have hc := hc rfl tk
    cases hq : (s.th i).pc <;> rw [hq] at e q hc self <;> (try (simp [Pc.quiet] at q; done)) <;> (try simp only [fl] at e)
    case born =>
      split at e
      · rename_i x; exact absurd x hc
      · cases e; exact ⟨_, rfl, rfl⟩
    case rCnt b => cases b; cases q; exact hc.elim
    case rFr b => cases b; cases q; exact hc.elim
    all_goals first
      | exact hc.elim
      | (cases e; exact ⟨_, rfl, rfl⟩)
      | (simp at e; done)

/-- In a `Calm` run not even its record's state changes. -/
theorem Inv.aside_st {i j : Nat} {a : Act} (h : Inv n true s) (fl : s.flag = some j) (ij : i ≠ j) (hp : (s.th j).pc.passed i = true)
    (hc : Calm s i a) (e : next v n s i a = some s') : (s'.th i).pc.st = (s.th i).pc.st := by
  have q : (s.th i).pc.quiet true = true := (h.own i).past (by unfold S.q S.ph; rw [fl]; simp [hp, Ne.symm ij])
  have tk : s.taken i := by unfold S.taken; rw [fl]; simp [Ne.symm ij]
  have hc := hc tk
  unfold next at e; simp only [] at e
  split at e
  · cases e
  cases hq : (s.th i).pc <;> rw [hq] at e q hc <;> (try (simp [Pc.quiet] at q; done)) <;> (try simp only [fl] at e)
  case born =>
    split at e
    · rename_i x; exact absurd x hc
    · cases e; rw [S.put_same]; rfl
  case rCnt b => cases b; cases q; exact hc.elim
  case rFr b => cases b; cases q; exact hc.elim
  all_goals first
    | exact hc.elim
    | (cases e; rw [S.put_same]; rfl)
    | (simp at e; done)
end
end A64proof.Stw
