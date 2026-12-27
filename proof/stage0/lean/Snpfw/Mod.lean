import Snpfw.Lib

/-!
# Where a procedure can write

`Mod m S`: on every run of `m` that returns, memory changed only at addresses in `S`, and which
bytes are shared did not change.  Unlike `Ret` it says nothing about values, and unlike
`TraceProp` nothing about runs that stop; it is what "if the firmware hands over, then the
bytes it checked are still the bytes it hands over" needs.  One lemma per construct, as in
`Lib.lean`, so a procedure's `Mod` follows its text (`mod_step` below applies them).
-/

namespace Snpfw

def Unchanged (s s' : St) (S : UInt64 → Prop) : Prop :=
  s'.shared = s.shared ∧ ∀ x, ¬ S x → s'.mem x = s.mem x

theorem Unchanged.trans {s1 s2 s3 : St} {S : UInt64 → Prop} (h1 : Unchanged s1 s2 S)
    (h2 : Unchanged s2 s3 S) : Unchanged s1 s3 S :=
  ⟨h2.1.trans h1.1, fun x hx => (h2.2 x hx).trans (h1.2 x hx)⟩

theorem Unchanged.mono {s1 s2 : St} {S T : UInt64 → Prop} (h : Unchanged s1 s2 S)
    (hst : ∀ x, S x → T x) : Unchanged s1 s2 T :=
  ⟨h.1, fun x hx => h.2 x fun h' => hx (hst x h')⟩

def Mod {α : Type} (m : M α) (S : UInt64 → Prop) : Prop :=
  ∀ s v s', m s = .ok v s' → Unchanged s s' S

theorem bind_ok_inv {α β : Type} {m : M α} {f : α → M β} {s s' : St} {b : β}
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  change EStateM.bind m f s = _ at h
  unfold EStateM.bind at h
  split at h
  · exact ⟨_, _, by assumption, h⟩
  · cases h

theorem Mod.mono {α : Type} {m : M α} {S T : UInt64 → Prop} (h : Mod m S)
    (hst : ∀ x, S x → T x) : Mod m T :=
  fun s v s' e => (h s v s' e).mono hst

theorem Mod.pure {α : Type} (S : UInt64 → Prop) (a : α) : Mod (Pure.pure a : M α) S := by
  intro s v s' e; cases e; exact ⟨rfl, fun _ _ => rfl⟩

theorem Mod.fail {α : Type} (S : UInt64 → Prop) (c : Nat) : Mod (Prim.fail c : M α) S := by
  intro s v s' e; cases e

theorem Mod.bind {α β : Type} {S : UInt64 → Prop} {m : M α} {f : α → M β} (hm : Mod m S)
    (hf : ∀ a, Mod (f a) S) : Mod (m >>= f) S := by
  intro s v s' e
  obtain ⟨a, s1, e1, e2⟩ := bind_ok_inv e
  exact (hm s a s1 e1).trans (hf a s1 v s' e2)

theorem Mod.ite {α : Type} {S : UInt64 → Prop} (c : Prop) [Decidable c] {a b : M α}
    (ha : c → Mod a S) (hb : ¬ c → Mod b S) : Mod (if c then a else b) S := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem Mod.load8 (S : UInt64 → Prop) (a : UInt64) : Mod (Prim.load8 a) S := by
  intro s v s' e; cases e; exact ⟨rfl, fun _ _ => rfl⟩

theorem Mod.load64 (S : UInt64 → Prop) (a : UInt64) : Mod (Prim.load64 a) S := by
  intro s v s' e; cases e; exact ⟨rfl, fun _ _ => rfl⟩

theorem Mod.ioIn (S : UInt64 → Prop) (w p : UInt64) : Mod (Prim.ioIn w p) S := by
  intro s v s' e; cases e; exact ⟨rfl, fun _ _ => rfl⟩

theorem Mod.ioOut (S : UInt64 → Prop) (w p v : UInt64) : Mod (Prim.ioOut w p v) S := by
  intro s v s' e; cases e; exact ⟨rfl, fun _ _ => rfl⟩

theorem Mod.handover (S : UInt64 → Prop) (a b : UInt64) : Mod (Prim.handover a b) S := by
  intro s v s' e; cases e; exact ⟨rfl, fun _ _ => rfl⟩

theorem Mod.vmgexitMsr (S : UInt64 → Prop) (r : UInt64) : Mod (Prim.vmgexitMsr r) S := by
  intro s v s' e; cases e; exact ⟨rfl, fun _ _ => rfl⟩

theorem Mod.pvalidate (S : UInt64 → Prop) (g z v : UInt64) : Mod (Prim.pvalidate g z v) S := by
  intro s w s' e
  simp only [Prim.pvalidate] at e
  (repeat' split at e) <;> (cases e; exact ⟨rfl, fun _ _ => rfl⟩)

theorem Mod.store8 {S : UInt64 → Prop} (a v : UInt64) (h : S a) : Mod (Prim.store8 a v) S := by
  intro s w s' e; cases e
  refine ⟨rfl, fun x hx => ?_⟩
  have : x ≠ a := fun e => hx (e ▸ h)
  simp [this]

theorem Mod.forRange_loop {S : UInt64 → Prop} (f : UInt64 → M Unit) :
    ∀ (n : Nat) (i : UInt64), (∀ k, k < n → Mod (f (i + UInt64.ofNat k)) S) →
      Mod (forRange.loop f n i) S := by
  intro n
  induction n with
  | zero => intro i _; exact Mod.pure S ()
  | succ n ih =>
    intro i hf
    simp only [forRange.loop]
    refine Mod.bind (by simpa using hf 0 (by omega)) fun _ => ih (i + 1) fun k hk => ?_
    have e : i + 1 + UInt64.ofNat k = i + UInt64.ofNat (k + 1) := by
      rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1]; rfl
    rw [e]; exact hf (k + 1) (by omega)

/-- `for i from a below b`: each iteration, with `i`'s range known. -/
theorem Mod.forRange {S : UInt64 → Prop} (a b : UInt64) (f : UInt64 → M Unit)
    (hf : ∀ k, k < b.toNat - a.toNat → Mod (f (a + UInt64.ofNat k)) S) :
    Mod (Snpfw.forRange a b f) S :=
  Mod.forRange_loop f _ a hf

theorem Mod.forFold {σ : Type} {S : UInt64 → Prop} (a b : UInt64) (x : σ)
    (f : UInt64 → σ → M σ) (hf : ∀ i y, Mod (f i y) S) : Mod (Snpfw.forFold a b x f) S := by
  unfold Snpfw.forFold
  generalize b.toNat - a.toNat = n
  induction n generalizing a x with
  | zero => exact Mod.pure S x
  | succ n ih => exact Mod.bind (hf a x) fun y => ih (a + 1) y

theorem ite_pure {α : Type} (c : Prop) [Decidable c] (x y : α) :
    (if c then (Pure.pure x : M α) else Pure.pure y) = Pure.pure (if c then x else y) := by
  split <;> rfl

theorem pure_bind' {α β : Type} (a : α) (f : α → M β) : (Pure.pure a >>= f) = f a := rfl

/-- One step of taking a procedure apart for `Mod`. -/
macro "mod_step" : tactic => `(tactic| first
  | exact Mod.pure _ _ | exact Mod.fail _ _ | exact Mod.load8 _ _ | exact Mod.load64 _ _
  | exact Mod.ioIn _ _ _ | exact Mod.ioOut _ _ _ _ | exact Mod.handover _ _ _
  | exact Mod.vmgexitMsr _ _ | exact Mod.pvalidate _ _ _ _
  | refine Mod.bind ?_ fun _ => ?_
  | refine Mod.ite _ (fun _ => ?_) (fun _ => ?_)
  | split
  | (intro _)
  | (dsimp only))

/-! ## Carrying a fact about the value: `ModP` -/

/-- `Mod`, and the value returned satisfies `P`. -/
def ModP {α : Type} (m : M α) (S : UInt64 → Prop) (P : α → Prop) : Prop :=
  ∀ s v s', m s = .ok v s' → Unchanged s s' S ∧ P v

theorem Mod.toModP {α : Type} {m : M α} {S : UInt64 → Prop} (h : Mod m S) :
    ModP m S fun _ => True :=
  fun s v s' e => ⟨h s v s' e, trivial⟩

theorem ModP.toMod {α : Type} {m : M α} {S : UInt64 → Prop} {P : α → Prop} (h : ModP m S P) :
    Mod m S :=
  fun s v s' e => (h s v s' e).1

theorem ModP.pure {α : Type} (S : UInt64 → Prop) {P : α → Prop} (a : α) (h : P a) :
    ModP (Pure.pure a : M α) S P := by
  intro s v s' e; cases e; exact ⟨⟨rfl, fun _ _ => rfl⟩, h⟩

theorem ModP.bind {α β : Type} {S : UInt64 → Prop} {P : α → Prop} {Q : β → Prop} {m : M α}
    {f : α → M β} (hm : ModP m S P) (hf : ∀ a, P a → ModP (f a) S Q) : ModP (m >>= f) S Q := by
  intro s v s' e
  obtain ⟨a, s1, e1, e2⟩ := bind_ok_inv e
  obtain ⟨u1, pa⟩ := hm s a s1 e1
  obtain ⟨u2, qb⟩ := hf a pa s1 v s' e2
  exact ⟨u1.trans u2, qb⟩

/-- A `fold` keeps an invariant of what it carries. -/
theorem ModP.forFold {σ : Type} {S : UInt64 → Prop} (P : σ → Prop) (a b : UInt64) (x : σ)
    (f : UInt64 → σ → M σ) (hx : P x) (hf : ∀ i y, P y → ModP (f i y) S P) :
    ModP (Snpfw.forFold a b x f) S P := by
  unfold Snpfw.forFold
  generalize b.toNat - a.toNat = n
  induction n generalizing a x with
  | zero => exact ModP.pure S x hx
  | succ n ih => exact ModP.bind (hf a x hx) fun y hy => ih (a + 1) y hy

end Snpfw
