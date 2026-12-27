import Snpfw.Machine

/-!
# Reusable reasoning about FWL programs

The proofs of each module are about one thing: what the module adds to the trace.  This file
is the small amount of machinery that lets those proofs follow the program's structure -- a
lemma per construct (bind, if, loop, primitive) -- so that the cost of a new procedure is the
cost of its own body, not of everything it calls.

`TraceProp m P`: from any state, `m` ends (returning or stopping) having appended to the trace
a list satisfying `P`.  For a `P` that holds of `[]` and is closed under `++`, it composes.
-/

namespace Snpfw

def stateOf {ε σ α : Type} : EStateM.Result ε σ α → σ
  | .ok _ s => s
  | .error _ s => s

def isOk {ε σ α : Type} : EStateM.Result ε σ α → Bool
  | .ok _ _ => true
  | .error _ _ => false

theorem bind_ok {α β : Type} {m : M α} {f : α → M β} {s s1 : St} {a : α}
    (h : m s = .ok a s1) : (m >>= f) s = f a s1 := by
  show EStateM.bind m f s = _
  simp [EStateM.bind, h]

theorem bind_err {α β : Type} {m : M α} {f : α → M β} {s s1 : St} {e : UInt64}
    (h : m s = .error e s1) : (m >>= f) s = .error e s1 := by
  show EStateM.bind m f s = _
  simp [EStateM.bind, h]

/-- A property of trace extensions that holds of nothing done and of doing two things. -/
structure Additive (P : List Ev → Prop) : Prop where
  nil : P []
  append : ∀ a b, P a → P b → P (a ++ b)

def TraceProp {α : Type} (m : M α) (P : List Ev → Prop) : Prop :=
  ∀ s, ∃ t, (stateOf (m s)).trace = s.trace ++ t ∧ P t

theorem TraceProp.mono {α : Type} {m : M α} {P Q : List Ev → Prop}
    (h : TraceProp m P) (hpq : ∀ t, P t → Q t) : TraceProp m Q := by
  intro s
  obtain ⟨t, ht, hp⟩ := h s
  exact ⟨t, ht, hpq t hp⟩

theorem TraceProp.pure {α : Type} {P : List Ev → Prop} (hP : Additive P) (a : α) :
    TraceProp (Pure.pure a : M α) P :=
  fun s => ⟨[], by simp [Pure.pure, EStateM.pure, stateOf], hP.nil⟩

theorem TraceProp.fail {α : Type} {P : List Ev → Prop} (hP : Additive P) (c : Nat) :
    TraceProp (Prim.fail c : M α) P :=
  fun s => ⟨[], by simp [Prim.fail, throw, throwThe, MonadExceptOf.throw, EStateM.throw,
    stateOf], hP.nil⟩

/-- After a `fail` nothing runs, so what would have run does not matter. -/
theorem TraceProp.fail_bind {α β : Type} {P : List Ev → Prop} (hP : Additive P) (c : Nat)
    (f : α → M β) : TraceProp (Prim.fail c >>= f) P :=
  fun s => ⟨[], by simp [bind, EStateM.bind, Prim.fail, throw, throwThe, MonadExceptOf.throw,
    EStateM.throw, stateOf], hP.nil⟩

theorem TraceProp.bind {α β : Type} {P : List Ev → Prop} (hP : Additive P)
    {m : M α} {f : α → M β} (hm : TraceProp m P) (hf : ∀ a, TraceProp (f a) P) :
    TraceProp (m >>= f) P := by
  intro s
  obtain ⟨t1, ht1, hp1⟩ := hm s
  cases h : m s with
  | error e s1 =>
    rw [bind_err h]
    simp only [h, stateOf] at ht1
    exact ⟨t1, by simpa [stateOf] using ht1, hp1⟩
  | ok a s1 =>
    rw [bind_ok h]
    simp only [h, stateOf] at ht1
    obtain ⟨t2, ht2, hp2⟩ := hf a s1
    exact ⟨t1 ++ t2, by rw [ht2, ht1, List.append_assoc], hP.append _ _ hp1 hp2⟩

theorem TraceProp.ite {α : Type} {P : List Ev → Prop} (c : Prop) [Decidable c]
    {m1 m2 : M α} (h1 : c → TraceProp m1 P) (h2 : ¬c → TraceProp m2 P) :
    TraceProp (if c then m1 else m2) P := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1 hc
  · simp only [hc, ↓reduceIte]; exact h2 hc

/-- A counted loop: if every iteration whose index is in range satisfies `P`, so does the loop.
Indices are compared as numbers; the range must not wrap. -/
theorem TraceProp.loop {P : List Ev → Prop} (hP : Additive P) (f : UInt64 → M Unit) :
    ∀ (k : Nat) (i : UInt64), i.toNat + k < 2^64 →
      (∀ j : UInt64, i.toNat ≤ j.toNat → j.toNat < i.toNat + k → TraceProp (f j) P) →
      TraceProp (forRange.loop f k i) P := by
  intro k
  induction k with
  | zero => intro i _ _; exact TraceProp.pure hP ()
  | succ k ih =>
    intro i hb hf
    have hi : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]
      show (i.toNat + 1) % 2^64 = _
      exact Nat.mod_eq_of_lt (by omega)
    exact TraceProp.bind hP (hf i (Nat.le_refl _) (by omega)) fun _ =>
      ih (i + 1) (by rw [hi]; omega) fun j h1 h2 => hf j (by omega) (by omega)

theorem TraceProp.forRange {P : List Ev → Prop} (hP : Additive P) (f : UInt64 → M Unit)
    (a b : UInt64)
    (hf : ∀ j : UInt64, a.toNat ≤ j.toNat → j.toNat < b.toNat → TraceProp (f j) P) :
    TraceProp (Snpfw.forRange a b f) P := by
  apply TraceProp.loop hP f
  · have := b.toNat_lt; have := a.toNat_lt; omega
  · intro j h1 h2; exact hf j h1 (by omega)

/-! Primitives that do not touch the trace. -/

theorem TraceProp.load8 {P : List Ev → Prop} (hP : Additive P) (a : UInt64) :
    TraceProp (Prim.load8 a) P :=
  fun s => ⟨[], by simp [Prim.load8, stateOf], hP.nil⟩

theorem TraceProp.load64 {P : List Ev → Prop} (hP : Additive P) (a : UInt64) :
    TraceProp (Prim.load64 a) P :=
  fun s => ⟨[], by simp [Prim.load64, stateOf], hP.nil⟩

theorem TraceProp.store8 {P : List Ev → Prop} (a v : UInt64) (h : P [.store a 1]) :
    TraceProp (Prim.store8 a v) P :=
  fun s => ⟨[.store a 1], by simp [Prim.store8, stateOf], h⟩

/-! ## Read-only code: `Ret`

Code that only reads private memory (and computes) returns a value determined by that memory,
and changes nothing that matters: memory, which bytes are shared, and the trace stay as they
were.  (The load counter moves.)  `Ret R m v` says so for the frame `R`. -/

/-- What read-only code leaves alone. -/
structure Frame where
  mem : UInt64 → UInt8
  shared : UInt64 → Bool
  trace : List Ev

def Frame.holds (R : Frame) (s : St) : Prop :=
  s.mem = R.mem ∧ s.shared = R.shared ∧ s.trace = R.trace

def Ret {α : Type} (R : Frame) (m : M α) (v : α) : Prop :=
  ∀ s, R.holds s → ∃ s', m s = .ok v s' ∧ R.holds s'

theorem Ret.pure {α : Type} (R : Frame) (v : α) : Ret R (Pure.pure v : M α) v :=
  fun s h => ⟨s, rfl, h⟩

theorem Ret.bind {α β : Type} {R : Frame} {m : M α} {f : α → M β} {a : α} {b : β}
    (hm : Ret R m a) (hf : Ret R (f a) b) : Ret R (m >>= f) b := by
  intro s h
  obtain ⟨s1, h1, hs1⟩ := hm s h
  obtain ⟨s2, h2, hs2⟩ := hf s1 hs1
  exact ⟨s2, by rw [bind_ok h1, h2], hs2⟩

theorem Ret.of_eq {α : Type} {R : Frame} {m : M α} {v w : α} (h : Ret R m v) (e : v = w) :
    Ret R m w := e ▸ h

theorem Ret.load8 (R : Frame) (a : UInt64) (h : R.shared a = false) :
    Ret R (Prim.load8 a) (R.mem a).toUInt64 := by
  intro s ⟨hm, hs, ht⟩
  refine ⟨{ s with nload := s.nload + 1, seen := s.seen ++ Prim.touch s false a 1 }, ?_, hm, hs, ht⟩
  simp [Prim.load8, Prim.byteSeen, hs, h, hm]

/-- The pure counterpart of a counted loop. -/
def pfold {σ : Type} (g : UInt64 → σ → σ) : Nat → UInt64 → σ → σ
  | 0, _, x => x
  | k+1, i, x => pfold g k (i + 1) (g i x)

/-- A carried-variable loop whose iterations take a known sequence of values `E 0, E 1, ...`
(the loop invariant, stated as "the carried values are exactly these"). -/
theorem Ret.foldSeq {σ : Type} (R : Frame) (f : UInt64 → σ → M σ) (E : Nat → σ) :
    ∀ (k : Nat) (i0 : UInt64) (j0 : Nat),
      (∀ j, j < k → Ret R (f (i0 + UInt64.ofNat j) (E (j0 + j))) (E (j0 + j + 1))) →
      Ret R (forFold.loop f k i0 (E j0)) (E (j0 + k)) := by
  intro k
  induction k with
  | zero => intro i0 j0 _; exact Ret.pure R _
  | succ k ih =>
    intro i0 j0 hstep
    simp only [forFold.loop]
    refine Ret.bind (hstep 0 (by omega) |>.of_eq rfl |> fun h => by simpa using h) ?_
    have := ih (i0 + 1) (j0 + 1) fun j hj => by
      have h := hstep (j + 1) (by omega)
      have e : i0 + 1 + UInt64.ofNat j = i0 + UInt64.ofNat (j + 1) := by
        rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1]; rfl
      have e2 : j0 + 1 + j = j0 + (j + 1) := by omega
      rw [e, e2]; exact h
    have e3 : j0 + 1 + k = j0 + (k + 1) := by omega
    rw [e3] at this; exact this

/-! ## A loop of byte stores -/

theorem ofNat_ne_of_lt {i j : Nat} (hi : i < 2^64) (hj : j < 2^64) (h : i ≠ j) :
    UInt64.ofNat i ≠ UInt64.ofNat j := fun e => h (by
  have := congrArg UInt64.toNat e
  rwa [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at this)

/-- `for k below n: store8 (dst + k) (f k)`: byte `dst + k` ends up `f k`, nothing else in memory
changes, and the trace records exactly those stores. -/
theorem forRange_store8 (dst : UInt64) (f : UInt64 → UInt64) (g : UInt64 → M Unit)
    (hg : ∀ k, g k = (do let _ ← Prim.store8 (dst + k) (f k); Pure.pure ())) :
    ∀ (n i : Nat) (s : St), i + n < 2^64 →
      ∃ s', forRange.loop g n (UInt64.ofNat i) s = .ok () s' ∧
        (∀ j, i ≤ j → j < i + n → s'.mem (dst + UInt64.ofNat j) = (f (UInt64.ofNat j)).toUInt8) ∧
        (∀ x, (∀ j, i ≤ j → j < i + n → x ≠ dst + UInt64.ofNat j) → s'.mem x = s.mem x) ∧
        s'.trace = s.trace ++ (List.range' i n).map (fun j => .store (dst + UInt64.ofNat j) 1) ∧
        s'.shared = s.shared := by
  intro n
  induction n with
  | zero =>
    intro i s _
    exact ⟨s, rfl, fun j h1 h2 => by omega, fun x _ => rfl, by simp, rfl⟩
  | succ n ih =>
    intro i s hb
    let s1 : St := { s with mem := fun x => if x == dst + UInt64.ofNat i then
                                            (f (UInt64.ofNat i)).toUInt8 else s.mem x,
                            trace := s.trace ++ [.store (dst + UInt64.ofNat i) 1],
                            seen := s.seen ++ Prim.touch s true (dst + UInt64.ofNat i) 1 }
    have hg1 : g (UInt64.ofNat i) s = .ok () s1 := by
      rw [hg]; rfl
    obtain ⟨s', h', hset, hkeep, htr, hsh⟩ := ih (i + 1) s1 (by omega)
    refine ⟨s', ?_, ?_, ?_, ?_, hsh⟩
    · simp only [forRange.loop]
      have e : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by rw [UInt64.ofNat_add]; rfl
      rw [bind_ok hg1, e]; exact h'
    · intro j h1 h2
      by_cases hj : j = i
      · subst hj
        rw [hkeep _ fun j' h1' h2' e => ofNat_ne_of_lt (by omega) (by omega) (by omega : j ≠ j')
          ((UInt64.add_right_inj dst).mp e)]
        simp [s1]
      · exact hset j (by omega) (by omega)
    · intro x hx
      rw [hkeep x fun j h1 h2 => hx j (by omega) (by omega)]
      simp only [s1]
      rw [ite_cond_eq_false _ _ (by simpa using hx i (by omega) (by omega))]
    · rw [htr, List.range'_succ]; simp [s1]

end Snpfw
