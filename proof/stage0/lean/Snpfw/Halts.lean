import Snpfw.Lib

/-!
# How a procedure can stop

`Stops m L`: every run of `m` that stops (`Prim.fail`) stops with a code in `L`.  A run of an
FWL procedure either returns or stops -- `M` has no third outcome, and every loop is counted,
so every definition here is total -- and `Stops` names the codes.  One lemma per construct, as
in `Lib.lean` and `Mod.lean`, and `stops_step` applies them, so a procedure's codes follow its
text: the codes of a procedure are those of its `fail`s and of the procedures it calls.
-/

namespace Snpfw

def Stops {α : Type} (m : M α) (L : List UInt64) : Prop :=
  ∀ s c s', m s = .error c s' → c ∈ L

theorem Stops.mono {α : Type} {m : M α} {L L' : List UInt64} (h : Stops m L)
    (hl : ∀ c ∈ L, c ∈ L') : Stops m L' :=
  fun s c s' e => hl c (h s c s' e)

theorem Stops.nil {α : Type} {m : M α} {L : List UInt64} (h : Stops m []) : Stops m L :=
  h.mono fun _ h => nomatch h

theorem Stops.pure {α : Type} (L : List UInt64) (a : α) : Stops (Pure.pure a : M α) L := by
  intro s c s' e; cases e

theorem Stops.fail {α : Type} {L : List UInt64} (n : Nat) (h : UInt64.ofNat n ∈ L) :
    Stops (Prim.fail n : M α) L := by
  intro s c s' e; cases e; exact h

theorem Stops.bind {α β : Type} {L : List UInt64} {m : M α} {f : α → M β} (hm : Stops m L)
    (hf : ∀ a, Stops (f a) L) : Stops (m >>= f) L := by
  intro s c s' e
  change EStateM.bind m f s = _ at e
  unfold EStateM.bind at e
  split at e
  · exact hf _ _ _ _ e
  · cases e; exact hm _ _ _ (by assumption)

theorem Stops.load8 (L : List UInt64) (a : UInt64) : Stops (Prim.load8 a) L := by
  intro s c s' e; cases e

theorem Stops.load64 (L : List UInt64) (a : UInt64) : Stops (Prim.load64 a) L := by
  intro s c s' e; cases e

theorem Stops.store8 (L : List UInt64) (a v : UInt64) : Stops (Prim.store8 a v) L := by
  intro s c s' e; cases e

theorem Stops.store64 (L : List UInt64) (a v : UInt64) : Stops (Prim.store64 a v) L := by
  intro s c s' e; cases e

theorem Stops.ioIn (L : List UInt64) (w p : UInt64) : Stops (Prim.ioIn w p) L := by
  intro s c s' e; cases e

theorem Stops.ioOut (L : List UInt64) (w p v : UInt64) : Stops (Prim.ioOut w p v) L := by
  intro s c s' e; cases e

theorem Stops.handover (L : List UInt64) (a b : UInt64) : Stops (Prim.handover a b) L := by
  intro s c s' e; cases e

theorem Stops.vmgexitMsr (L : List UInt64) (r : UInt64) : Stops (Prim.vmgexitMsr r) L := by
  intro s c s' e; cases e

theorem Stops.pvalidate (L : List UInt64) (g z v : UInt64) : Stops (Prim.pvalidate g z v) L := by
  intro s c s' e
  simp only [Prim.pvalidate] at e
  (repeat' split at e) <;> cases e

theorem Stops.forRange {L : List UInt64} (a b : UInt64) (f : UInt64 → M Unit)
    (hf : ∀ i, Stops (f i) L) : Stops (Snpfw.forRange a b f) L := by
  unfold Snpfw.forRange
  generalize b.toNat - a.toNat = n
  induction n generalizing a with
  | zero => exact Stops.pure L ()
  | succ n ih => exact Stops.bind (hf a) fun _ => ih (a + 1)

theorem Stops.forFold {σ : Type} {L : List UInt64} (a b : UInt64) (x : σ)
    (f : UInt64 → σ → M σ) (hf : ∀ i y, Stops (f i y) L) : Stops (Snpfw.forFold a b x f) L := by
  unfold Snpfw.forFold
  generalize b.toNat - a.toNat = n
  induction n generalizing a x with
  | zero => exact Stops.pure L x
  | succ n ih => exact Stops.bind (hf a x) fun y => ih (a + 1) y

/-- One construct of an FWL body.  Calls to other procedures are left to the caller's own
lemmas (`first | stops_step | exact callee_stops ...`). -/
macro "stops_step" : tactic => `(tactic| first
  | with_reducible refine Stops.bind ?_ fun _ => ?_
  | with_reducible exact Stops.pure _ _
  | with_reducible exact Stops.fail _ (by decide)
  | with_reducible exact Stops.load8 _ _ | with_reducible exact Stops.load64 _ _
  | with_reducible exact Stops.store8 _ _ _ | with_reducible exact Stops.store64 _ _ _
  | with_reducible exact Stops.ioIn _ _ _ | with_reducible exact Stops.ioOut _ _ _ _
  | with_reducible exact Stops.handover _ _ _ | with_reducible exact Stops.vmgexitMsr _ _
  | with_reducible exact Stops.pvalidate _ _ _ _
  | with_reducible refine Stops.forRange _ _ _ fun _ => ?_
  | with_reducible refine Stops.forFold _ _ _ _ fun _ _ => ?_
  | split
  | (dsimp only))


/-! ## No hand-over before a stop

`Quiet m`: whatever `m` does, returning or stopping, it does not hand over.  `StopQuiet m`: a
run of `m` that stops has not handed over.  A procedure whose hand-over is its last act
(`handover a b >>= fun _ => pure x`) is `StopQuiet` though not `Quiet`. -/

def NoHand (t : List Ev) : Prop := ∀ e ∈ t, ∀ a b, e ≠ .handover a b

theorem noHand_additive : Additive NoHand where
  nil := fun _ h => nomatch h
  append := fun a b ha hb e he => (List.mem_append.mp he).elim (ha e) (hb e)

def Quiet {α : Type} (m : M α) : Prop := TraceProp m NoHand

def StopQuiet {α : Type} (m : M α) : Prop :=
  ∀ s c s', m s = .error c s' → ∃ t, s'.trace = s.trace ++ t ∧ NoHand t

private theorem quiet_of {α : Type} {m : M α} (t : St → List Ev) (ht : ∀ s, NoHand (t s))
    (h : ∀ s, (stateOf (m s)).trace = s.trace ++ t s) : Quiet m :=
  fun s => ⟨t s, h s, ht s⟩

theorem Quiet.pure {α : Type} (a : α) : Quiet (Pure.pure a : M α) := TraceProp.pure noHand_additive a
theorem Quiet.fail {α : Type} (n : Nat) : Quiet (Prim.fail n : M α) := TraceProp.fail noHand_additive n
theorem Quiet.bind {α β : Type} {m : M α} {f : α → M β} (hm : Quiet m) (hf : ∀ a, Quiet (f a)) :
    Quiet (m >>= f) := TraceProp.bind noHand_additive hm hf
theorem Quiet.load8 (a : UInt64) : Quiet (Prim.load8 a) := TraceProp.load8 noHand_additive a
theorem Quiet.load64 (a : UInt64) : Quiet (Prim.load64 a) := TraceProp.load64 noHand_additive a
theorem Quiet.store8 (a v : UInt64) : Quiet (Prim.store8 a v) :=
  quiet_of (fun _ => [.store a 1]) (fun _ e he x y => by simp at he; subst he; simp)
    (fun s => by simp [Prim.store8, stateOf])
theorem Quiet.store64 (a v : UInt64) : Quiet (Prim.store64 a v) :=
  quiet_of (fun _ => [.store a 8]) (fun _ e he x y => by simp at he; subst he; simp)
    (fun s => by simp [Prim.store64, stateOf])
theorem Quiet.ioOut (w p v : UInt64) : Quiet (Prim.ioOut w p v) :=
  quiet_of (fun _ => [.ioOut (Prim.ioWidth w) (p &&& 0xFFFF) (v &&& Prim.ioMask w)]) (fun _ e he x y => by simp at he; subst he; simp)
    (fun s => by simp [Prim.ioOut, stateOf])
theorem Quiet.ioIn (w p : UInt64) : Quiet (Prim.ioIn w p) :=
  quiet_of (fun _ => [.ioIn (Prim.ioWidth w) (p &&& 0xFFFF)]) (fun _ e he x y => by simp at he; subst he; simp)
    (fun s => by simp [Prim.ioIn, stateOf])
theorem Quiet.vmgexitMsr (r : UInt64) : Quiet (Prim.vmgexitMsr r) :=
  quiet_of (fun _ => [.msr r]) (fun _ e he x y => by simp at he; subst he; simp)
    (fun s => by simp [Prim.vmgexitMsr, stateOf])
theorem Quiet.pvalidate (g z v : UInt64) : Quiet (Prim.pvalidate g z v) :=
  quiet_of (fun _ => [.pvalidate g z v]) (fun _ e he x y => by simp at he; subst he; simp)
    (fun s => by simp only [Prim.pvalidate]; (repeat' split) <;> simp [stateOf])

theorem Quiet.ite {α : Type} (c : Prop) [Decidable c] {a b : M α} (ha : Quiet a) (hb : Quiet b) :
    Quiet (if c then a else b) := TraceProp.ite c (fun _ => ha) (fun _ => hb)

theorem Quiet.forRange (a b : UInt64) (f : UInt64 → M Unit) (hf : ∀ i, Quiet (f i)) :
    Quiet (Snpfw.forRange a b f) :=
  TraceProp.forRange noHand_additive f a b fun j _ _ => hf j

theorem Quiet.forFold {σ : Type} (a b : UInt64) (x : σ) (f : UInt64 → σ → M σ)
    (hf : ∀ i y, Quiet (f i y)) : Quiet (Snpfw.forFold a b x f) := by
  unfold Snpfw.forFold
  generalize b.toNat - a.toNat = n
  induction n generalizing a x with
  | zero => exact Quiet.pure x
  | succ n ih => exact Quiet.bind (hf a x) fun y => ih (a + 1) y

theorem StopQuiet.of_quiet {α : Type} {m : M α} (h : Quiet m) : StopQuiet m := by
  intro s c s' e
  obtain ⟨t, ht, hn⟩ := h s
  rw [e] at ht
  exact ⟨t, ht, hn⟩

theorem StopQuiet.bind {α β : Type} {m : M α} {f : α → M β} (hm : Quiet m)
    (hf : ∀ a, StopQuiet (f a)) : StopQuiet (m >>= f) := by
  intro s c s' e
  obtain ⟨t1, ht1, hn1⟩ := hm s
  change EStateM.bind m f s = _ at e
  unfold EStateM.bind at e
  split at e
  · rename_i a s1 h
    rw [h] at ht1
    obtain ⟨t2, ht2, hn2⟩ := hf a s1 c s' e
    simp only [stateOf] at ht1
    exact ⟨t1 ++ t2, by rw [ht2, ht1, List.append_assoc], noHand_additive.append _ _ hn1 hn2⟩
  · rename_i c' s1 h
    cases e
    rw [h] at ht1
    exact ⟨t1, by simpa [stateOf] using ht1, hn1⟩

/-- The hand-over as a last act: what follows it cannot stop. -/
theorem StopQuiet.handover_last {β : Type} (a b : UInt64) (f : Unit → M β)
    (hf : ∀ u, Stops (f u) []) : StopQuiet (Prim.handover a b >>= f) := by
  intro s c s' e
  have := Stops.bind (Stops.handover [] a b) hf s c s' e
  nomatch this

theorem StopQuiet.ite {α : Type} (c : Prop) [Decidable c] {a b : M α} (ha : StopQuiet a)
    (hb : StopQuiet b) : StopQuiet (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha
  · simp only [h, ↓reduceIte]; exact hb

/-- After `s`, `s'` has handed over once, as its last event. -/
def HandLast (s s' : St) : Prop := ∃ t a b, s'.trace = s.trace ++ t ++ [.handover a b] ∧ NoHand t

/-- A run of `m` that returns has handed over exactly once, as its last event. -/
def OkLast {α : Type} (m : M α) : Prop := ∀ s v s', m s = .ok v s' → HandLast s s'

theorem OkLast.bind {α β : Type} {m : M α} {f : α → M β} (hm : Quiet m)
    (hf : ∀ a, OkLast (f a)) : OkLast (m >>= f) := by
  intro s v s' e
  obtain ⟨t1, ht1, hn1⟩ := hm s
  change EStateM.bind m f s = _ at e
  unfold EStateM.bind at e
  split at e
  · rename_i a s1 h
    rw [h] at ht1
    obtain ⟨t2, x, y, ht2, hn2⟩ := hf a s1 v s' e
    simp only [stateOf] at ht1
    exact ⟨t1 ++ t2, x, y, by rw [ht2, ht1]; simp, noHand_additive.append _ _ hn1 hn2⟩
  · cases e

theorem OkLast.handover_pure {β : Type} (a b : UInt64) (x : β) :
    OkLast (Prim.handover a b >>= fun _ => (pure x : M β)) := by
  intro s v s' e
  cases e
  exact ⟨[], a, b, by simp, fun _ h => nomatch h⟩

macro "quiet_step" : tactic => `(tactic| first
  | with_reducible refine Quiet.bind ?_ fun _ => ?_
  | with_reducible exact Quiet.pure _
  | with_reducible exact Quiet.fail _
  | with_reducible exact Quiet.load8 _ | with_reducible exact Quiet.load64 _
  | with_reducible exact Quiet.store8 _ _ | with_reducible exact Quiet.store64 _ _
  | with_reducible exact Quiet.ioIn _ _ | with_reducible exact Quiet.ioOut _ _ _
  | with_reducible exact Quiet.vmgexitMsr _ | with_reducible exact Quiet.pvalidate _ _ _
  | with_reducible refine Quiet.forRange _ _ _ fun _ => ?_
  | with_reducible refine Quiet.forFold _ _ _ _ fun _ _ => ?_
  | split
  | (dsimp only))

end Snpfw
