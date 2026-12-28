import Keyproof.Proof.Basic

/-! # Runs: the model's steps are a function, and a run the proof follows is the only one -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false

/-- One step, as a function. -/
def step1 (H : Hw) (c : C) : Option (C × List Acc) :=
  match decode c.rip c.fetch with
  | some (ins, len) => if (List.range len).all (fun i => c.ok (c.rip + .ofNat i)) then exec H (c.rip + .ofNat len) c ins else none
  | none => none

theorem known_iff (H : Hw) (c c' : C) (e : List Acc) : Known H c e c' ↔ step1 H c = some (c', e) := by
  constructor
  · rintro ⟨hd, hok, hx⟩
    simp only [step1, hd]
    rw [if_pos (List.all_eq_true.mpr fun i hi => hok i (List.mem_range.mp hi))]
    exact hx
  · intro h
    simp only [step1] at h
    split at h
    · rename_i ins len hd
      split at h
      · rename_i hall
        exact ⟨hd, fun i hi => List.all_eq_true.mp hall i (List.mem_range.mpr hi), h⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)

theorem known_det {H : Hw} {c c1 c2 : C} {e1 e2 : List Acc} (h1 : Known H c e1 c1) (h2 : Known H c e2 c2) : e1 = e2 ∧ c1 = c2 := by
  rw [known_iff] at h1 h2
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl⟩

/-- A run the proof follows: every state but the last in the block, with a step the model has a rule for, and `G` of it. -/
inductive Run (H : Hw) (G : C → Prop) : C → List (List Acc × C) → Prop where
  | nil {c} : Run H G c []
  | cons {c e c' t} : Inside c → G c → Known H c e c' → Run H G c' t → Run H G c ((e, c') :: t)

theorem Run.append {H : Hw} {G : C → Prop} {c : C} {t1 t2 : List (List Acc × C)} (h1 : Run H G c t1)
    (h2 : Run H G (last c t1) t2) : Run H G c (t1 ++ t2) := by
  induction h1 with
  | nil => simpa [last, states] using h2
  | cons hi hg hk _ ih =>
    refine Run.cons hi hg hk (ih ?_)
    simpa [last, states, List.getLast_cons] using h2

theorem last_cons (c c' : C) (e : List Acc) (t : List (List Acc × C)) : last c ((e, c') :: t) = last c' t := by
  simp [last, states, List.getLast_cons]

theorem last_nil (c : C) : last c [] = c := by simp [last, states]

theorem last_append (c : C) (t1 t2 : List (List Acc × C)) : last c (t1 ++ t2) = last (last c t1) t2 := by
  induction t1 generalizing c with
  | nil => simp [last_nil]
  | cons p t ih => obtain ⟨e, c'⟩ := p; simp only [List.cons_append, last_cons]; exact ih c'

/-- Every run the model allows from `c`, while in the block, is a beginning of one the proof follows. -/
theorem steps_prefix {H : Hw} {G : C → Prop} {c : C} {T t : List (List Acc × C)} (hT : Run H G c T)
    (hout : ¬ Inside (last c T)) (ht : Steps H c t) : t <+: T := by
  induction ht generalizing T with
  | nil => exact List.nil_prefix
  | @cons c e c' t hin hs _ ih =>
    cases hT with
    | nil => exact absurd hin (by simpa [last_nil] using hout)
    | @cons _ e0 c0 T' _ _ hk hT' =>
      have : e = e0 ∧ c' = c0 := by
        cases hs with
        | known hk' => exact known_det hk' hk
        | wild hno => exact absurd hk (hno e0 c0)
      obtain ⟨rfl, rfl⟩ := this
      rw [last_cons] at hout
      exact List.prefix_cons_inj _ |>.mpr (ih hT' hout)

/-- A run that is a beginning of one the proof follows, and leaves the block, is all of it. -/
theorem steps_whole {H : Hw} {G : C → Prop} {c : C} {T t : List (List Acc × C)} (hT : Run H G c T)
    (hout : ¬ Inside (last c T)) (ht : Steps H c t) (hend : ¬ Inside (last c t)) : t = T := by
  obtain ⟨u, rfl⟩ := steps_prefix hT hout ht
  cases u with
  | nil => simp
  | cons p u =>
    exfalso
    -- the state after t is the state the next step of T starts from: in the block
    have key : ∀ (c : C) (t : List (List Acc × C)) p u, Run H G c (t ++ p :: u) → Inside (last c t) := by
      intro c t
      induction t generalizing c with
      | nil => intro p u h; cases h with | cons hin _ _ _ => simpa [last_nil] using hin
      | cons q t ih =>
        intro p u h
        obtain ⟨e, c'⟩ := q
        cases h with
        | cons _ _ _ h' => rw [last_cons]; exact ih c' p u h'
    exact hend (key c t p u hT)

end Keyproof.Proof
