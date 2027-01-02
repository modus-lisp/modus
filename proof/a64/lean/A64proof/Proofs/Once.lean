import A64proof.Proofs.Gc

/-!
# What the collections of a run do, settled from the run itself

A run says of a collection what `Env.gc` says, and `Env.gc` has to be there before the run.  Here it is got from the machine: it has one run, so when its log has `n` entries it calls the
collector at most once (a collection adds two), and what that call does is `gcOf n`.

The program's own steps must not be taken for a call of the collector.  They are not where the program's code is shown to do without the collector's first word: `blank code k` has nothing
there (`step_blank`, `step_blank0`).
-/
namespace A64proof
open Mvmproof

/-- The code without word `k`. -/
def blank (code : List UInt32) (k : Nat) : List UInt32 := code.set k 0

section
variable {κ : Nat → Ans} {code : List UInt32} {base k : Nat} {m : A} {l : List KEv}

theorem fetch_blank {pc : Nat} (h : pc ≠ base + 4 * k) : fetch (blank code k) base pc = fetch code base pc := by
  unfold fetch blank; split
  · rw [List.getElem?_set_ne (by omega)]
  · rfl
theorem fetch_at0 (hk : k < code.length) : fetch (blank code k) base (base + 4 * k) = some 0 := by
  unfold fetch blank
  rw [ite_eq_left ⟨by omega, by omega⟩, show (base + 4 * k - base) / 4 = k by omega, List.getElem?_set_self hk]

theorem step_blank (hk : k < code.length) (hw : code[k]? ≠ some wLit17) (h : m.pc.toNat ≠ base + 4 * k) : stepK κ (blank code k) base (m, l) = stepK κ code base (m, l) := by
  have e1 := fetch_blank (code := code) h
  have e2 : (fetch (blank code k) base (m.pc.toNat - 4) = some wLit17) = (fetch code base (m.pc.toNat - 4) = some wLit17) := by
    by_cases c : m.pc.toNat - 4 = base + 4 * k
    · rw [c, fetch_at0 hk]
      refine propext ⟨fun q => absurd q (by decide), fun q => ?_⟩
      unfold fetch at q; rw [ite_eq_left ⟨by omega, by omega⟩, show (base + 4 * k - base) / 4 = k by omega] at q; exact absurd q hw
    · rw [fetch_blank c]
  have e : mstep (blank code k) base m = mstep code base m := by unfold mstep; rw [e1]; simp only [e2]
  unfold stepK; simp only [e, e1]

theorem dec0 : decode (0 : UInt32).toNat = none := Option.isNone_iff_eq_none.mp (by decide +kernel)
theorem decF0 : decodeF (0 : UInt32).toNat = none := Option.isNone_iff_eq_none.mp (by decide +kernel)
theorem step_blank0 (hk : k < code.length) (h : m.pc.toNat = base + 4 * k) : stepK κ (blank code k) base (m, l) = none := by
  have e : fetch (blank code k) base m.pc.toNat = some 0 := by rw [h]; exact fetch_at0 hk
  have e1 : mstep (blank code k) base m = none := by
    unfold mstep; rw [e]; dsimp only; rw [dec0]; dsimp only
    rw [ite_eq_right (fun q => absurd q.1 (by decide))]
  have n : ∀ {w : UInt32}, 0 ≠ w → some (0 : UInt32) ≠ some w := fun q c => q (Option.some.inj c)
  unfold stepK; dsimp only; rw [e1, e]; dsimp only
  rw [ite_eq_right (fun q => n (by unfold wSvc; decide) q.1), ite_eq_right (n (by unfold clkW; decide)), ite_eq_right (n (by unfold clkW; decide)), ite_eq_right (n (by unfold wTp; decide)),
    ite_eq_right (n (by unfold wAway; decide)), ite_eq_right (n (by unfold clkW9; decide)), Option.bind_some, decF0]; rfl

theorem step_len {s s' : A × List KEv} (h : stepK κ code base s = some s') : s.2.length ≤ s'.2.length := by
  unfold stepK at h
  repeat' split at h
  all_goals first
    | (cases h; first | exact Nat.le_refl _ | exact Nat.le_succ _)
    | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact Nat.le_refl _)
end

open Classical

section
variable (κ : Nat → Ans) (code' : List UInt32) (base : Nat) (a : UInt64) (Cl : A → List KEv → A × List KEv × Gc → Prop) (Pre : (Nat → UInt8) → UInt64 → UInt64 → Prop) (d : Gc)

/-- A step of the program, or one whole collection. -/
noncomputable def nxt (s : A × List KEv) : Option (A × List KEv) :=
  match stepK κ code' base s with
  | some s' => some s'
  | none => if h : s.1.pc = a ∧ ∃ x, Cl s.1 s.2 x then some ((choose h.2).1, (choose h.2).2.1) else none
noncomputable def mac (s0 : A × List KEv) : Nat → Option (A × List KEv)
  | 0 => some s0
  | i + 1 => (mac s0 i).bind (nxt κ code' base a Cl)

/-- The run calls the collector, there being `n` entries in the log, and it comes back. -/
def Calls1 (s0 : A × List KEv) (n : Nat) (s : A × List KEv) : Prop := ∃ i, mac κ code' base a Cl s0 i = some s ∧ stepK κ code' base s = none ∧ s.1.pc = a ∧ s.2.length = n ∧ ∃ x, Cl s.1 s.2 x

/-- What the collection does that the run comes to with `n` entries in the log; `d` if there is none. -/
noncomputable def gcOf (s0 : A × List KEv) (n : Nat) : Gc :=
  if h : ∃ s, Calls1 κ code' base a Cl s0 n s then { (choose (choose_spec h).choose_spec.2.2.2.2).2.2 with pre := Pre, tr := False, lk := none, stp := False, tm := False } else { d with pre := Pre, tr := False, lk := none, stp := False, tm := False }
end

section
variable {E : Env} {κ : Nat → Ans} {code code' : List UInt32} {base : Nat} {a : UInt64} {Cl : A → List KEv → A × List KEv × Gc → Prop} {Pre : (Nat → UInt8) → UInt64 → UInt64 → Prop}
  {d : Gc} {s0 s s' : A × List KEv} {i j n : Nat} {m : A} {l : List KEv} {Q : A → List KEv → Prop}

local notation "𝐦" => mac κ code' base a Cl s0
local notation "𝐠" => gcOf κ code' base a Cl Pre d s0

theorem mac_add : ∀ d {s'}, 𝐦 i = some s → 𝐦 (i + d) = some s' → mac κ code' base a Cl s d = some s'
  | 0, _, h, h' => h.symm.trans h'
  | d + 1, _, h, h' => by
    have h' : (𝐦 (i + d)).bind _ = some _ := h'
    obtain ⟨s1, e, q⟩ := Option.bind_eq_some_iff.mp h'
    show (mac κ code' base a Cl s d).bind _ = _
    rw [mac_add d h e]; exact q

variable (len : ∀ m l x, Cl m l x → l.length < x.2.1.length)
include len

theorem nxt_len (h : nxt κ code' base a Cl s = some s') : s.2.length ≤ s'.2.length := by
  unfold nxt at h; split at h
  · rename_i e; cases h; exact step_len e
  · split at h
    · rename_i q; cases h; exact Nat.le_of_lt (len _ _ _ (choose_spec q.2))
    · cases h
theorem mac_len : ∀ d {s'}, mac κ code' base a Cl s d = some s' → s.2.length ≤ s'.2.length
  | 0, _, h => by cases h; exact Nat.le_refl _
  | d + 1, _, h => by
    obtain ⟨s1, e, q⟩ := Option.bind_eq_some_iff.mp (show (mac κ code' base a Cl s d).bind _ = some _ from h)
    exact Nat.le_trans (mac_len d e) (nxt_len len q)

/-- There is one such call. -/
theorem calls1_eq (h : Calls1 κ code' base a Cl s0 n s) (h' : Calls1 κ code' base a Cl s0 n s') : s = s' := by
  have key : ∀ {i j s s'}, i < j → 𝐦 i = some s → stepK κ code' base s = none → s.1.pc = a → (∃ x, Cl s.1 s.2 x) → 𝐦 j = some s' → s.2.length < s'.2.length := fun {i j s s'} lt e1 e2 e3 e4 e5 => by
    obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
    have st : 𝐦 (i + 1) = some ((choose e4).1, (choose e4).2.1) := by
      show (𝐦 i).bind _ = _
      rw [e1, Option.bind_some]; unfold nxt; rw [e2]; exact dite_eq_left ⟨e3, e4⟩
    exact Nat.lt_of_lt_of_le (len _ _ _ (choose_spec e4)) (mac_len len d (mac_add d st e5))
  obtain ⟨i, a1, a2, a3, a4, a5⟩ := h; obtain ⟨j, b1, b2, b3, b4, b5⟩ := h'
  rcases Nat.lt_trichotomy i j with c | c | c
  · have := key c a1 a2 a3 a5 b1; omega
  · subst c; exact Option.some.inj (a1.symm.trans b1)
  · have := key c b1 b2 b3 b5 a1; omega

/-- **At a call**: what `gcOf` says is what happens next. -/
theorem gcOf_at (h : Calls1 κ code' base a Cl s0 n s) : ∃ x, Cl s.1 s.2 x ∧ nxt κ code' base a Cl s = some (x.1, x.2.1) ∧ 𝐠 n = { x.2.2 with pre := Pre, tr := False, lk := none, stp := False, tm := False } := by
  have hx : ∃ s, Calls1 κ code' base a Cl s0 n s := ⟨s, h⟩
  have e := calls1_eq len (choose_spec hx) h
  obtain ⟨i, a1, a2, a3, a4, a5⟩ := h
  refine ⟨choose a5, choose_spec a5, ?_, ?_⟩
  · unfold nxt; rw [a2]; exact dite_eq_left ⟨a3, a5⟩
  · unfold gcOf; rw [dite_eq_left hx]
    congr 1
    all_goals (congr 3 <;> first | rfl | (subst e; rfl) | (rw [e]))
end
end A64proof
