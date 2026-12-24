import A64proof.Sys
import A64proof.Proofs.Jump

/-!
# Runs with the kernel

`GoesK`: from a state and what was asked before, some number of steps lead to a state and a log that `Q` holds of.  A run
without calls is one with the kernel (`Goes.k`, `Reach.k`), and the machine is still deterministic, so
nothing proved before changes.
-/
namespace A64proof
open Mvmproof

variable {κ : Nat → Ans} {code : List UInt32} {base : Nat}

def GoesK (κ : Nat → Ans) (code : List UInt32) (base : Nat) (m : A) (l : List KEv) (Q : A → List KEv → Prop) : Prop :=
  ∃ n m' l', runK κ code base n (m, l) = some (m', l') ∧ Q m' l'

theorem runK_add (a b : Nat) (x : A × List KEv) : runK κ code base (a + b) x = (runK κ code base a x).bind (runK κ code base b) := by
  induction a generalizing x with
  | zero => simp [runK]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [runK]
    cases stepK κ code base x with
    | none => rfl
    | some y => simp only [Option.bind_some]; exact ih y

theorem run_k {l : List KEv} : ∀ {n : Nat} {m m' : A}, run code base n m = some m' → runK κ code base n (m, l) = some (m', l)
  | 0, m, m', h => by simp only [run, Option.some.injEq] at h; rw [h]; rfl
  | n + 1, m, m', h => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨m1, h1, h2⟩ := h
    simp only [runK, stepK, h1, Option.bind_some]
    exact run_k h2

theorem GoesK.bind {m : A} {l : List KEv} {Q Q' : A → List KEv → Prop} (h : GoesK κ code base m l Q)
    (h' : ∀ m1 l1, Q m1 l1 → GoesK κ code base m1 l1 Q') : GoesK κ code base m l Q' := by
  obtain ⟨n1, m1, l1, hr1, hq1⟩ := h
  obtain ⟨n2, m2, l2, hr2, hq2⟩ := h' m1 l1 hq1
  exact ⟨n1 + n2, m2, l2, by rw [runK_add, hr1]; exact hr2, hq2⟩

theorem GoesK.mono {m : A} {l : List KEv} {Q Q' : A → List KEv → Prop} (h : GoesK κ code base m l Q)
    (h' : ∀ m1 l1, Q m1 l1 → Q' m1 l1) : GoesK κ code base m l Q' := by
  obtain ⟨n1, m1, l1, hr1, hq1⟩ := h; exact ⟨n1, m1, l1, hr1, h' m1 l1 hq1⟩

theorem GoesK.here {m : A} {l : List KEv} {Q : A → List KEv → Prop} (h : Q m l) : GoesK κ code base m l Q := ⟨0, m, l, rfl, h⟩

theorem Goes.k {m : A} {l : List KEv} {Q : A → Prop} (h : Goes code base m Q) : GoesK κ code base m l (fun m' l' => Q m' ∧ l' = l) := by
  obtain ⟨n, m', hr, hq⟩ := h; exact ⟨n, m', l, run_k hr, hq, rfl⟩

theorem Reach.goesK {j : Nat} {m : A} {l : List KEv} {Q : A → Prop} {Q' : A → List KEv → Prop} (h : Reach code base j m Q)
    (h' : ∀ m1, m1.pc.toNat = base + 4 * j → Q m1 → GoesK κ code base m1 l Q') : GoesK κ code base m l Q' := by
  obtain ⟨n1, m1, hr1, hp1, hq1⟩ := h
  exact GoesK.bind (Q := fun m' l' => m' = m1 ∧ l' = l) ⟨n1, m1, l, run_k hr1, rfl, rfl⟩ fun m' l' ⟨e1, e2⟩ => by subst e1 e2; exact h' _ hp1 hq1

theorem mstep_tp {m m' : A} (h : mstep code base m = some m') : m'.tp = m.tp :=
  run_tp (code := code) (base := base) (n := 1) (by simp only [run, h, Option.bind_some])

theorem runK_tp : ∀ {n : Nat} {x y : A × List KEv}, runK κ code base n x = some y → y.1.tp = x.1.tp
  | 0, x, y, h => by simp only [runK, Option.some.injEq] at h; rw [h]
  | n + 1, x, y, h => by
    simp only [runK, Option.bind_eq_some_iff] at h
    obtain ⟨z, h1, h2⟩ := h
    rw [runK_tp h2]
    unfold stepK at h1
    split at h1
    · rename_i m' hs; cases h1; exact mstep_tp hs
    · split at h1
      · cases h1; rfl
      · cases h1

theorem GoesK.tp {m : A} {l : List KEv} {Q : A → List KEv → Prop} (h : GoesK κ code base m l Q) :
    GoesK κ code base m l (fun m' l' => Q m' l' ∧ m'.tp = m.tp) := by
  obtain ⟨n, m', l', hr, hq⟩ := h; exact ⟨n, m', l', hr, hq, runK_tp hr⟩

theorem fetch_at {i : Nat} {m : A} {w : UInt32} {c : List UInt32} (hp : m.pc.toNat = base + 4 * i) (hc : (w :: c) <+: code.drop i) :
    fetch code base m.pc.toNat = some w := by
  have hw : code[i]? = some w := by
    obtain ⟨t, ht⟩ := hc
    have := congrArg (·[0]?) ht
    simp only [List.cons_append, List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at this
    exact this.symm
  unfold fetch; rw [if_pos (by omega)]
  rw [show (m.pc.toNat - base) / 4 = i by omega]; exact hw

theorem dec_svc : decode wSvc.toNat = none := by decide

/-- One system call. -/
theorem svc_goes {i : Nat} {m : A} {l : List KEv} {c : List UInt32} (hp : m.pc.toNat = base + 4 * i) (hc : (wSvc :: c) <+: code.drop i)
    (hn : nrOkA (m.reg 8) = true) : GoesK κ code base m l (fun m' l' => m' = m.sysret (κ l.length) ∧ l' = ⟨m.kcall, m.mem⟩ :: l) := by
  refine ⟨1, _, _, ?_, rfl, rfl⟩
  have hf := fetch_at hp hc
  have hs : mstep code base m = none := by
    unfold mstep; rw [hf]; simp [dec_svc]
  simp only [runK, stepK, hs]
  rw [if_pos ⟨hf, hn⟩]; rfl

end A64proof
