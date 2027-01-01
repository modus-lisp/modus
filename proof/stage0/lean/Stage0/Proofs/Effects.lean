import Snpfw.Lib
import Stage0.Statement

/-!
# What a piece of the program may do

`Eff V W m`: started with the pages of `V` validated, `m` stores only to `W`, touches only what stage 0 may touch (`AOK`), and neither
validates a page nor hands over, whether it ends or stops.  One lemma for each construct, as in snpfw's `Lib.lean`.  `Spec`
is for the steps whose result matters.
-/

namespace Stage0.Proofs
open Snpfw

set_option autoImplicit false

/-- The goals, one by one. -/
macro "exacts " "[" ts:term,* "]" : tactic => `(tactic| ($[exact $ts];*))

/-- `x` is in `[a, a + n)`. -/
def In (a n : Nat) (x : UInt64) : Prop := a ≤ x.toNat ∧ x.toNat < a + n

/-- What stage 0's program may load and store: the pages it shares with the host; and, on a validated page, the hand-off's page, the
blob's place, and, to load, the hash in the ROM. -/
def AOK (a : Access) : Prop :=
  In 0x600000 0x20000 a.addr ∨ (a.valid = true ∧
    (In 0x806000 0x1000 a.addr ∨ In 0x1000000 0x6000000 a.addr ∨ (a.write = false ∧ In 0xFFFFFF00 0x20 a.addr)))

/-- Not a PVALIDATE, not the hand-over. -/
def Plain : Ev → Prop
  | .pvalidate .. | .handover .. => False
  | _ => True

structure Fr (W : UInt64 → Prop) (s s' : St) : Prop where
  shared : s'.shared = s.shared
  rmp : s'.rmp = s.rmp
  mem : ∀ x, ¬ W x → s'.mem x = s.mem x
  seen : ∃ l, s'.seen = s.seen ++ l ∧ ∀ a ∈ l, AOK a
  trace : ∃ t, s'.trace = s.trace ++ t ∧ ∀ e ∈ t, Plain e

theorem Fr.refl {W : UInt64 → Prop} (s : St) : Fr W s s := ⟨rfl, rfl, fun _ _ => rfl, ⟨[], by simp, by simp⟩, ⟨[], by simp, by simp⟩⟩

theorem Fr.trans {W : UInt64 → Prop} {a b c : St} (h : Fr W a b) (h' : Fr W b c) : Fr W a c := by
  obtain ⟨l, e, hl⟩ := h.seen; obtain ⟨l', e', hl'⟩ := h'.seen
  obtain ⟨t, f, ht⟩ := h.trace; obtain ⟨t', f', ht'⟩ := h'.trace
  refine ⟨h'.shared.trans h.shared, h'.rmp.trans h.rmp, fun x hx => (h'.mem x hx).trans (h.mem x hx), ⟨l ++ l', by rw [e', e, List.append_assoc], ?_⟩,
    ⟨t ++ t', by rw [f', f, List.append_assoc], ?_⟩⟩
  · intro a ha; rcases List.mem_append.mp ha with h | h; exacts [hl a h, hl' a h]
  · intro a ha; rcases List.mem_append.mp ha with h | h; exacts [ht a h, ht' a h]

theorem Fr.mono {W W' : UInt64 → Prop} {a b : St} (h : Fr W a b) (hw : ∀ x, W x → W' x) : Fr W' a b :=
  ⟨h.shared, h.rmp, fun x hx => h.mem x fun h' => hx (hw x h'), h.seen, h.trace⟩

def Valid (V : UInt64 → Prop) (s : St) : Prop := ∀ p, V p → s.rmp p = true

def Eff {α : Type} (V W : UInt64 → Prop) (m : M α) : Prop := ∀ s, Valid V s → Fr W s (stateOf (m s))

variable {α β : Type} {V W : UInt64 → Prop}

theorem Eff.mono {W' : UInt64 → Prop} {m : M α} (h : Eff V W m) (hw : ∀ x, W x → W' x) : Eff V W' m := fun s hs => (h s hs).mono hw

theorem Eff.pure (a : α) : Eff V W (Pure.pure a : M α) := fun s _ => .refl s
theorem Eff.fail (c : Nat) : Eff V W (Prim.fail c : M α) := fun s _ => .refl s

theorem Eff.bind {m : M α} {f : α → M β} (hm : Eff V W m) (hf : ∀ a, Eff V W (f a)) : Eff V W (m >>= f) := by
  intro s hs
  have h1 := hm s hs
  cases h : m s with
  | error e s1 => rw [bind_err h]; rw [h] at h1; exact h1
  | ok a s1 =>
    rw [bind_ok h]; rw [h] at h1
    have e : s1.rmp = s.rmp := h1.rmp
    exact h1.trans (hf a s1 fun p hp => (congrFun e p).trans (hs p hp))

theorem Eff.ite (c : Prop) [Decidable c] {a b : M α} (ha : c → Eff V W a) (hb : ¬ c → Eff V W b) : Eff V W (if c then a else b) := by
  by_cases h : c
  · simp only [h, ite_true]; exact ha h
  · simp only [h, ite_false]; exact hb h

theorem succ_toNat {i : UInt64} {k : Nat} (h : i.toNat + (k + 1) < 2 ^ 64) : (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by have : (1 : UInt64).toNat = 1 := rfl; omega)

theorem Eff.forRange {f : UInt64 → M Unit} {a b : UInt64} (hf : ∀ j : UInt64, a.toNat ≤ j.toNat → j.toNat < b.toNat → Eff V W (f j)) :
    Eff V W (Snpfw.forRange a b f) := by
  have key : ∀ (k : Nat) (i : UInt64), a.toNat ≤ i.toNat → i.toNat + k < 2 ^ 64 → (k ≠ 0 → i.toNat + k ≤ b.toNat) → Eff V W (forRange.loop f k i) := by
    intro k
    induction k with
    | zero => intro i _ _ _; exact .pure ()
    | succ k ih =>
      intro i h0 h1 h2
      have hi := succ_toNat h1
      have h2 := h2 (by omega)
      exact .bind (hf i h0 (by omega)) fun _ => ih _ (by omega) (by omega) (by omega)
  have := b.toNat_lt; have := a.toNat_lt
  exact key _ _ (Nat.le_refl _) (by omega) (by omega)

theorem Eff.forFold {σ : Type} {f : UInt64 → σ → M σ} {a b : UInt64} {x : σ} (hf : ∀ (j : UInt64) x, a.toNat ≤ j.toNat → j.toNat < b.toNat → Eff V W (f j x)) :
    Eff V W (Snpfw.forFold a b x f) := by
  have key : ∀ (k : Nat) (i : UInt64) x, a.toNat ≤ i.toNat → i.toNat + k < 2 ^ 64 → (k ≠ 0 → i.toNat + k ≤ b.toNat) → Eff V W (forFold.loop f k i x) := by
    intro k
    induction k with
    | zero => intro i x _ _ _; exact .pure x
    | succ k ih =>
      intro i x h0 h1 h2
      have hi := succ_toNat h1
      have h2 := h2 (by omega)
      exact .bind (hf i x h0 (by omega)) fun _ => ih _ _ (by omega) (by omega) (by omega)
  have := b.toNat_lt; have := a.toNat_lt
  exact key _ _ _ (Nat.le_refl _) (by omega) (by omega)

theorem forRange_eq (f : UInt64 → M Unit) (a b : UInt64) : Snpfw.forRange a b f = forRange.loop f (b.toNat - a.toNat) a := rfl

/-! ## The primitives -/

/-- Where a load may be: shared, or on a page of `V`. -/
def LoadOK (V : UInt64 → Prop) (x : UInt64) : Prop :=
  In 0x600000 0x20000 x ∨ (V (pageOf x) ∧ (In 0x806000 0x1000 x ∨ In 0x1000000 0x6000000 x ∨ In 0xFFFFFF00 0x20 x))
def StoreOK (V : UInt64 → Prop) (x : UInt64) : Prop :=
  In 0x600000 0x20000 x ∨ (V (pageOf x) ∧ (In 0x806000 0x1000 x ∨ In 0x1000000 0x6000000 x))

theorem touch_load {s : St} {a : UInt64} {n : Nat} (hs : Valid V s) (h : ∀ i < n, LoadOK V (a + .ofNat i)) :
    ∀ x ∈ Prim.touch s false a n, AOK x := by
  intro x hx
  simp only [Prim.touch, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rcases h i hi with h | ⟨hv, h⟩
  · exact .inl h
  · refine .inr ⟨hs _ hv, ?_⟩
    rcases h with h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr ⟨rfl, h⟩)]

theorem touch_store {s : St} {a : UInt64} {n : Nat} (hs : Valid V s) (h : ∀ i < n, StoreOK V (a + .ofNat i)) :
    ∀ x ∈ Prim.touch s true a n, AOK x := by
  intro x hx
  simp only [Prim.touch, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rcases h i hi with h | ⟨hv, h⟩
  · exact .inl h
  · refine .inr ⟨hs _ hv, ?_⟩
    rcases h with h | h
    exacts [.inl h, .inr (.inl h)]

theorem Eff.load8 {a : UInt64} (h : LoadOK V a) : Eff V W (Prim.load8 a) := fun s hs =>
  ⟨rfl, rfl, fun _ _ => rfl, ⟨_, rfl, touch_load hs fun i hi => by
    have : i = 0 := by omega
    subst this; simpa using h⟩, ⟨[], by simp [Prim.load8, stateOf], by simp⟩⟩

theorem Eff.store8 {a v : UInt64} (h : StoreOK V a) (hw : W a) : Eff V W (Prim.store8 a v) := fun s hs =>
  ⟨rfl, rfl, fun x hx => by
    show (if (x == a) = true then _ else _) = _
    rw [ite_eq_right]; intro e; exact hx (by rw [beq_iff_eq.mp e]; exact hw),
  ⟨_, rfl, touch_store hs fun i hi => by
    have : i = 0 := by omega
    subst this; simpa using h⟩, ⟨_, rfl, by simp [Plain]⟩⟩

theorem Eff.store64 {a v : UInt64} (h : ∀ i < 8, StoreOK V (a + .ofNat i)) (hw : ∀ x, (x - a).toNat < 8 → W x) : Eff V W (Prim.store64 a v) := fun s hs =>
  ⟨rfl, rfl, fun x hx => by
    show (if (x - a).toNat < 8 then _ else _) = _
    rw [ite_eq_right]; exact fun e => hx (hw x e),
  ⟨_, rfl, touch_store hs h⟩, ⟨_, rfl, by simp [Plain]⟩⟩

theorem Eff.vmgexit (r : UInt64) : Eff V W (Prim.vmgexitMsr r) := fun s _ =>
  ⟨rfl, rfl, fun _ _ => rfl, ⟨[], by simp [Prim.vmgexitMsr, stateOf], by simp⟩, ⟨_, rfl, by simp [Plain]⟩⟩

theorem near {x a : UInt64} (h : (x - a).toNat < 8) (ha : a.toNat + 8 ≤ 2 ^ 64) : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8 := by
  rw [UInt64.toNat_sub] at h
  have := x.toNat_lt; have := a.toNat_lt
  omega

/-- `store64` at a fixed address of the shared pages. -/
theorem Eff.store_shared {a v : UInt64} (ha : 0x600000 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x620000) (hw : ∀ x, In 0x600000 0x20000 x → W x) :
    Eff V W (Prim.store64 a v) :=
  .store64 (fun i hi => .inl (by
    unfold In; rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega)) fun x hx => hw x (by have := near hx (by omega); unfold In; omega)

/-! ## Results -/

def Spec (m : M α) (s : St) (Q : α → St → Prop) (E : St → Prop) : Prop :=
  match m s with
  | .ok v s' => Q v s'
  | .error _ s' => E s'

theorem Spec.bind {m : M α} {f : α → M β} {s : St} {Q : β → St → Prop} {E : St → Prop} (h : Spec m s (fun a s1 => Spec (f a) s1 Q E) E) :
    Spec (m >>= f) s Q E := by
  unfold Spec at h ⊢
  cases hm : m s with
  | error e s1 => rw [bind_err hm]; rw [hm] at h; exact h
  | ok a s1 => rw [bind_ok hm]; rw [hm] at h; exact h

theorem Spec.pure {v : α} {s : St} {Q : α → St → Prop} {E : St → Prop} (h : Q v s) : Spec (Pure.pure v : M α) s Q E := h
theorem Spec.fail {c : Nat} {s : St} {Q : α → St → Prop} {E : St → Prop} (h : E s) : Spec (Prim.fail c : M α) s Q E := h

theorem Spec.ite (c : Prop) [Decidable c] {a b : M α} {s : St} {Q : α → St → Prop} {E : St → Prop} (ha : c → Spec a s Q E) (hb : ¬ c → Spec b s Q E) :
    Spec (if c then a else b) s Q E := by
  by_cases h : c
  · simp only [h, ite_true]; exact ha h
  · simp only [h, ite_false]; exact hb h

theorem Spec.mono {m : M α} {s : St} {Q Q' : α → St → Prop} {E E' : St → Prop} (h : Spec m s Q E) (hq : ∀ v s', Q v s' → Q' v s') (he : ∀ s', E s' → E' s') :
    Spec m s Q' E' := by
  unfold Spec at h ⊢
  cases hm : m s <;> rw [hm] at h
  exacts [hq _ _ h, he _ h]

theorem Eff.spec {m : M α} (h : Eff V W m) {s : St} (hs : Valid V s) : Spec m s (fun _ s' => Fr W s s') (fun s' => Fr W s s') := by
  have := h s hs
  unfold Spec
  cases hm : m s <;> rw [hm] at this <;> exact this

/-- `(when c (fail k)) rest`, as Lean has it. -/
theorem Spec.check {c : Bool} {k : Nat} {m : M α} {s : St} {Q : α → St → Prop} {E : St → Prop} (he : c = true → E s) (hq : c = false → Spec m s Q E) :
    Spec (if c = true then Prim.fail k >>= fun _ : Unit => m else m) s Q E := by
  cases c
  · exact hq rfl
  · exact he rfl

theorem Eff.check {c : Bool} {k : Nat} {m : M α} (h : Eff V W m) : Eff V W (if c = true then Prim.fail k >>= fun _ : Unit => m else m) :=
  .ite _ (fun _ => .bind (.fail k) fun _ => h) fun _ => h

end Stage0.Proofs
