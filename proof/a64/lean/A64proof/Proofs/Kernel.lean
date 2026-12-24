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

theorem execF_tp (i : FA) (m : A) : (execF i m).tp = m.tp := by
  cases i <;> simp only [execF, A.setV, A.setNZCV, A.wz] <;> (try split) <;> rfl

theorem execF_pc (i : FA) (m : A) : (execF i m).pc = m.pc + 4 := by
  cases i <;> simp only [execF, A.setV, A.setNZCV, A.wz] <;> (try split) <;> rfl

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
      split at h1
      · cases h1; rfl
      split at h1
      · cases h1; rfl
      · obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp h1; exact execF_tp i x.1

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

theorem dec_clk (b : Bool) : decode (clkW b).toNat = none := by cases b <;> decide

/-- The clock read. -/
theorem clk_goes {b : Bool} {i : Nat} {m : A} {l : List KEv} {c : List UInt32} (hp : m.pc.toNat = base + 4 * i) (hc : (clkW b :: c) <+: code.drop i) :
    GoesK κ code base m l (fun m' l' => m' = m.clkret (κ l.length) ∧ l' = ⟨clkCall b, m.mem⟩ :: l) := by
  refine ⟨1, _, _, ?_, rfl, rfl⟩
  have hf := fetch_at hp hc
  have hs : mstep code base m = none := by unfold mstep; rw [hf]; simp [dec_clk]
  simp only [runK, stepK, hs]
  rw [if_neg (fun h => by rw [hf] at h; have := Option.some.inj h.1; revert this; cases b <;> decide)]
  cases b with
  | false => rw [if_pos hf]; rfl
  | true => rw [if_neg (fun h => by rw [hf] at h; have := Option.some.inj h; revert this; decide), if_pos hf]; rfl

/-! ## Segments with floating-point instructions -/

/-- `Seg` for them: the kernel is not asked. -/
def SegF (c : List UInt32) (R : A → A → Prop) : Prop :=
  ∀ (κ : Nat → Ans) (l : List KEv) (code : List UInt32) (base i : Nat) (m : A), m.pc.toNat = base + 4 * i →
    base + 4 * (i + c.length) < 2 ^ 64 → c <+: code.drop i →
    ∃ n m', runK κ code base n (m, l) = some (m', l) ∧ m'.pc.toNat = base + 4 * (i + c.length) ∧ R m m'

theorem SegF.mono {c : List UInt32} {R Q : A → A → Prop} (h : SegF c R) (hq : ∀ m m', R m m' → Q m m') : SegF c Q :=
  fun κ l code base i m hp hb hc => by
    obtain ⟨n, m', hr, hp', hR⟩ := h κ l code base i m hp hb hc
    exact ⟨n, m', hr, hp', hq _ _ hR⟩

theorem SegF.seq {c1 c2 : List UInt32} {R1 R2 : A → A → Prop} (h1 : SegF c1 R1) (h2 : SegF c2 R2) :
    SegF (c1 ++ c2) (fun m m'' => ∃ m', R1 m m' ∧ R2 m' m'') := fun κ l code base i m hp hb hc => by
  letI := Loc.of 1 (by decide)
  simp only [List.length_append] at hb ⊢
  obtain ⟨n1, m1, hr1, hp1, hR1⟩ := h1 κ l code base i m hp (by omega) ((List.prefix_append c1 c2).trans hc)
  obtain ⟨n2, m2, hr2, hp2, hR2⟩ := h2 κ l code base (i + c1.length) m1 hp1 (by omega) (prefix_right hc)
  exact ⟨n1 + n2, m2, by rw [runK_add, hr1]; exact hr2, by rw [hp2]; omega, m1, hR1, hR2⟩

/-- The others, which leave the V registers alone. -/
theorem Seg.toF {c : List UInt32} {R : A → A → Prop} (h : Seg c R) : SegF c (fun m m' => R m m' ∧ m'.q = m.q) :=
  fun κ l code base i m hp hb hc => by
    obtain ⟨n, m', hr, hp', hR⟩ := h code base i m hp hb hc
    exact ⟨n, m', run_k hr, hp', hR, run_q hr⟩

/-- What a word is: a floating-point instruction, and no other. -/
def IsF (w : UInt32) (i : FA) : Prop := (decode w.toNat).isNone = true ∧ decodeF w.toNat = some i ∧ w ≠ wSvc ∧ w ≠ clkW false ∧ w ≠ clkW true
instance (w : UInt32) (i : FA) : Decidable (IsF w i) := by unfold IsF; infer_instance

theorem segF_w {w : UInt32} {i : FA} (h : IsF w i) : SegF [w] (fun m m' => m' = execF i m) := fun κ l code base j m hp hb hc => by
  letI := Loc.of 1 (by decide)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h1 := Option.isNone_iff_eq_none.mp h1
  have hf := fetch_at hp hc
  refine ⟨1, execF i m, ?_, ?_, rfl⟩
  · have hs : mstep code base m = none := by unfold mstep; rw [hf]; simp [h1]
    simp only [runK, stepK, hs]
    rw [if_neg (fun h => h3 (by rw [hf] at h; exact Option.some.inj h.1)), if_neg (fun h => h4 (by rw [hf] at h; exact Option.some.inj h)),
      if_neg (fun h => h5 (by rw [hf] at h; exact Option.some.inj h)), hf]
    simp [h2]
  · rw [execF_pc]; exact pc_next hp hb

theorem SegF.goes {c : List UInt32} {R : A → A → Prop} (h : SegF c R) {i : Nat} {m : A} {l : List KEv} (hp : m.pc.toNat = base + 4 * i)
    (hb : base + 4 * (i + c.length) < 2 ^ 64) (hc : c <+: code.drop i) :
    GoesK κ code base m l (fun m' l' => (m'.pc.toNat = base + 4 * (i + c.length) ∧ R m m' ∧ m'.tp = m.tp) ∧ l' = l) := by
  obtain ⟨n, m', hr, hp', hR⟩ := h κ l code base i m hp hb hc
  exact ⟨n, m', l, hr, ⟨hp', hR, runK_tp hr⟩, rfl⟩

end A64proof
