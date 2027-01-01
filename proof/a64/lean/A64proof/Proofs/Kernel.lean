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

/-- A step leaves the log and the window as they are, or adds one question to the log, and the log says where the window is then. -/
theorem stepK_tp {x y : A × List KEv} (h : stepK κ code base x = some y) :
    (y.1.tp = x.1.tp ∧ y.2 = x.2) ∨ (y.2.length = x.2.length + 1 ∧ ∀ fs, x.1.tp = tpL κ fs x.2 → y.1.tp = tpL κ fs y.2) := by
  unfold stepK at h
  split at h
  · rename_i m' hs; cases h; exact .inl ⟨mstep_tp hs, rfl⟩
  have no : ∀ (e : KEv) (fs : UInt64), e.c.nr ≠ 0x100000002 → e.c.nr ≠ 0x100000003 → tpL κ fs (e :: x.2) = tpL κ fs x.2 := fun e fs h1 h2 => by
    rw [tpL, if_neg h1, if_neg h2]
  split at h
  · rename_i hc
    have h2 : x.1.reg 8 ≠ 0x100000002 ∧ x.1.reg 8 ≠ 0x100000003 := by
      rcases hc.2 with h | h
      · simp only [nrOkA, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h; exact ⟨h.1.2, h.2⟩
      · rw [h.1]; decide
    cases h; exact .inr ⟨rfl, fun fs h => by rw [no _ _ h2.1 h2.2]; exact h⟩
  split at h
  · cases h; exact .inr ⟨rfl, fun fs h => by rw [no _ _ (show (clkCall false).nr ≠ _ by decide) (show (clkCall false).nr ≠ _ by decide)]; exact h⟩
  split at h
  · cases h; exact .inr ⟨rfl, fun fs h => by rw [no _ _ (show (clkCall true).nr ≠ _ by decide) (show (clkCall true).nr ≠ _ by decide)]; exact h⟩
  split at h
  · cases h; exact .inr ⟨rfl, fun fs h => (if_pos rfl).symm⟩
  split at h
  · cases h; exact .inr ⟨rfl, fun fs h => ((if_neg (show ¬ (0x100000003 : UInt64) = 0x100000002 by decide)).trans (if_pos rfl)).symm⟩
  split at h
  · cases h; exact .inr ⟨rfl, fun fs h => by rw [no _ _ (show (clkCall false).nr ≠ _ by decide) (show (clkCall false).nr ≠ _ by decide)]; exact h⟩
  · obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact .inl ⟨execF_tp i x.1, rfl⟩

/-- The window is where the log says. -/
theorem runK_tpl {fs : UInt64} : ∀ {n : Nat} {x y : A × List KEv}, runK κ code base n x = some y → x.1.tp = tpL κ fs x.2 → y.1.tp = tpL κ fs y.2
  | 0, x, y, h, ht => by simp only [runK, Option.some.injEq] at h; rw [← h]; exact ht
  | n + 1, x, y, h, ht => by
    simp only [runK, Option.bind_eq_some_iff] at h
    obtain ⟨z, h1, h2⟩ := h
    refine runK_tpl h2 ?_
    rcases stepK_tp h1 with ⟨a, b⟩ | ⟨_, b⟩
    · rw [a, b]; exact ht
    · exact b fs ht

theorem runK_len : ∀ {n : Nat} {x y : A × List KEv}, runK κ code base n x = some y → x.2.length ≤ y.2.length
  | 0, x, y, h => by simp only [runK, Option.some.injEq] at h; rw [h]; exact Nat.le_refl _
  | n + 1, x, y, h => by
    simp only [runK, Option.bind_eq_some_iff] at h
    obtain ⟨z, h1, h2⟩ := h
    have := runK_len h2
    rcases stepK_tp h1 with ⟨_, b⟩ | ⟨b, _⟩
    · rw [b] at this; exact this
    · omega

/-- With nothing asked it has not moved. -/
theorem runK_tp : ∀ {n : Nat} {x y : A × List KEv}, runK κ code base n x = some y → y.2.length = x.2.length → y.1.tp = x.1.tp
  | 0, x, y, h, _ => by simp only [runK, Option.some.injEq] at h; rw [h]
  | n + 1, x, y, h, hl => by
    simp only [runK, Option.bind_eq_some_iff] at h
    obtain ⟨z, h1, h2⟩ := h
    have := runK_len h2
    rcases stepK_tp h1 with ⟨a, b⟩ | ⟨b, _⟩
    · rw [runK_tp h2 (by rw [b]; exact hl), a]
    · omega

theorem GoesK.tpl {fs : UInt64} {m : A} {l : List KEv} {Q : A → List KEv → Prop} (h : GoesK κ code base m l Q) (ht : m.tp = tpL κ fs l) :
    GoesK κ code base m l (fun m' l' => Q m' l' ∧ m'.tp = tpL κ fs l') := by
  obtain ⟨n, m', l', hr, hq⟩ := h; exact ⟨n, m', l', hr, hq, runK_tpl hr ht⟩

/-- The translator's table leaves the log's own numbers alone, and gives them to no call. -/
theorem remap_own (nr : UInt64) : (remap nr = 0x100000002 ↔ nr = 0x100000002) ∧ (remap nr = 0x100000003 ↔ nr = 0x100000003) := by
  have key : ∀ (l : List (Nat × Nat)) (x : UInt64), (∀ p ∈ l, (UInt64.ofNat p.1 ≠ 0x100000002 ∧ UInt64.ofNat p.1 ≠ 0x100000003) ∧
      UInt64.ofNat p.2 ≠ 0x100000002 ∧ UInt64.ofNat p.2 ≠ 0x100000003) → ((x = 0x100000002 ↔ nr = 0x100000002) ∧ (x = 0x100000003 ↔ nr = 0x100000003)) →
      ((l.foldl (fun x p => if nr = UInt64.ofNat p.1 then UInt64.ofNat p.2 else x) x = 0x100000002 ↔ nr = 0x100000002) ∧
       (l.foldl (fun x p => if nr = UInt64.ofNat p.1 then UInt64.ofNat p.2 else x) x = 0x100000003 ↔ nr = 0x100000003)) := by
    intro l
    induction l with
    | nil => intro x _ h; exact h
    | cons p l ih =>
      intro x hl h
      refine ih _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) ?_
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hl p List.mem_cons_self
      show ((if nr = UInt64.ofNat p.1 then UInt64.ofNat p.2 else x) = 0x100000002 ↔ _) ∧ ((if nr = UInt64.ofNat p.1 then UInt64.ofNat p.2 else x) = 0x100000003 ↔ _)
      split
      · rename_i e; subst e; exact ⟨⟨fun h => absurd h h3, fun h => absurd h h1⟩, ⟨fun h => absurd h h4, fun h => absurd h h2⟩⟩
      · exact h
  exact key sysMap nr (by decide +kernel) ⟨Iff.rfl, Iff.rfl⟩

/-- The machine's log and the program's put the window in the same place. -/
theorem tpL_eq {O : UInt64 → Prop} {fs : UInt64} : ∀ {w : List Ev} {l : List KEv}, LogOkA O w l → tpL κ fs l = tpW κ fs w
  | [], [], _ => rfl
  | .call c M :: w, e :: l, h => by
    obtain ⟨h1 | h1, hl⟩ := h
    rotate_left
    · rcases h1.1 with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> rw [tpL, tpW, a, b, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)] <;> exact tpL_eq hl
    obtain ⟨h1, h2, _⟩ := h1
    obtain ⟨r2, r3⟩ := remap_own c.nr
    rw [tpL, tpW, h1]
    by_cases c2 : c.nr = 0x100000002
    · rw [if_pos (r2.mpr c2), if_pos c2]
      exact h2 0 (by rw [r2.mpr c2]; decide +kernel)
    rw [if_neg (fun h => c2 (r2.mp h)), if_neg c2]
    by_cases c3 : c.nr = 0x100000003
    · rw [if_pos (r3.mpr c3), if_pos c3, hl.length]
    · rw [if_neg (fun h => c3 (r3.mp h)), if_neg c3]; exact tpL_eq hl
  | .out b :: w, e :: l, h => by
    obtain ⟨⟨h1, _⟩, hl⟩ := h
    rw [tpL, tpW, h1, if_neg (by decide), if_neg (by decide)]; exact tpL_eq hl

/-- So the window is known from the program's log at both ends of a run. -/
theorem GoesK.tpw {O : UInt64 → Prop} {fs : UInt64} {w : List Ev} {m : A} {l : List KEv} {Q : A → List KEv → Prop} (h : GoesK κ code base m l Q)
    (ht : m.tp = tpW κ fs w) (hl : LogOkA O w l) :
    GoesK κ code base m l (fun m' l' => Q m' l' ∧ ∀ w', LogOkA O w' l' → m'.tp = tpW κ fs w') :=
  (h.tpl (ht.trans (tpL_eq hl).symm)).mono fun _ _ ⟨a, b⟩ => ⟨a, fun _ hl => b.trans (tpL_eq hl)⟩

theorem dec_svc : decode wSvc.toNat = none := by decide

/-- One system call. -/
theorem svc_goes {i : Nat} {m : A} {l : List KEv} {c : List UInt32} (hp : m.pc.toNat = base + 4 * i) (hc : (wSvc :: c) <+: code.drop i)
    (hn : nrOkA (m.reg 8) = true) : GoesK κ code base m l (fun m' l' => m' = m.sysret (κ l.length) ∧ l' = ⟨m.kcall, m.mem⟩ :: l) := by
  refine ⟨1, _, _, ?_, rfl, rfl⟩
  have hf := fetch_at hp hc
  have hs : mstep code base m = none := mstep_none hf dec_svc (.inl (by decide))
  simp only [runK, stepK, hs]
  rw [if_pos ⟨hf, .inl hn⟩]; rfl

/-- `clone`, as the parent sees it. -/
theorem clone_goes {i : Nat} {m : A} {l : List KEv} {c : List UInt32} (hp : m.pc.toNat = base + 4 * i) (hc : (wSvc :: c) <+: code.drop i)
    (hn : cloneOk m (κ l.length)) : GoesK κ code base m l (fun m' l' => m' = m.sysret (κ l.length) ∧ l' = ⟨m.kcall, m.mem⟩ :: l) := by
  refine ⟨1, _, _, ?_, rfl, rfl⟩
  have hf := fetch_at hp hc
  have hs : mstep code base m = none := mstep_none hf dec_svc (.inl (by decide))
  simp only [runK, stepK, hs]
  rw [if_pos ⟨hf, .inr hn⟩]; rfl

theorem dec_tp : decode wTp.toNat = none := by decide
theorem dec_away : decode wAway.toNat = none := by decide

/-- The window moves. -/
theorem tp_goes {i : Nat} {m : A} {l : List KEv} {c : List UInt32} (hp : m.pc.toNat = base + 4 * i) (hc : (wTp :: c) <+: code.drop i) :
    GoesK κ code base m l (fun m' l' => m' = m.tpset ∧ l' = ⟨tpCall (m.reg 0), m.mem⟩ :: l) := by
  refine ⟨1, _, _, ?_, rfl, rfl⟩
  have hf := fetch_at hp hc
  have hs : mstep code base m = none := mstep_none hf dec_tp (.inl (by decide))
  have ne : ∀ {w : UInt32}, wTp ≠ w → fetch code base m.pc.toNat ≠ some w := fun h e => h (Option.some.inj (hf.symm.trans e))
  simp only [runK, stepK, hs]
  rw [if_neg (fun h => ne (by decide) h.1), if_neg (ne (by decide)), if_neg (ne (by decide)), if_pos hf]; rfl

/-- A switch away, and back. -/
theorem away_goes {i : Nat} {m : A} {l : List KEv} {c : List UInt32} (hp : m.pc.toNat = base + 4 * i) (hc : (wAway :: c) <+: code.drop i)
    (hv : fetch code base (m.pc.toNat - 4) ≠ some wLit17) :
    GoesK κ code base m l (fun m' l' => m' = m.back (κ l.length) ∧ l' = ⟨m.away, m.mem⟩ :: l) := by
  refine ⟨1, _, _, ?_, rfl, rfl⟩
  have hf := fetch_at hp hc
  have hs : mstep code base m = none := mstep_none hf dec_away (.inr hv)
  have ne : ∀ {w : UInt32}, wAway ≠ w → fetch code base m.pc.toNat ≠ some w := fun h e => h (Option.some.inj (hf.symm.trans e))
  simp only [runK, stepK, hs]
  rw [if_neg (fun h => ne (by decide) h.1), if_neg (ne (by decide)), if_neg (ne (by decide)), if_neg (ne (by decide)), if_pos hf]; rfl

theorem dec_clk (b : Bool) : decode (clkW b).toNat = none := by cases b <;> decide

/-- The clock read. -/
theorem clk_goes {b : Bool} {i : Nat} {m : A} {l : List KEv} {c : List UInt32} (hp : m.pc.toNat = base + 4 * i) (hc : (clkW b :: c) <+: code.drop i) :
    GoesK κ code base m l (fun m' l' => m' = m.clkret (κ l.length) ∧ l' = ⟨clkCall b, m.mem⟩ :: l) := by
  refine ⟨1, _, _, ?_, rfl, rfl⟩
  have hf := fetch_at hp hc
  have hs : mstep code base m = none := mstep_none hf (dec_clk b) (.inl (by cases b <;> decide))
  simp only [runK, stepK, hs]
  rw [if_neg (fun h => by rw [hf] at h; have := Option.some.inj h.1; revert this; cases b <;> decide)]
  cases b with
  | false => rw [if_pos hf]; rfl
  | true => rw [if_neg (fun h => by rw [hf] at h; have := Option.some.inj h; revert this; decide), if_pos hf]; rfl

/-- The clock read into x9. -/
theorem clk9_goes {m : A} {l : List KEv} (hf : fetch code base m.pc.toNat = some clkW9) :
    GoesK κ code base m l (fun m' l' => m' = m.clkret9 (κ l.length) ∧ l' = ⟨clkCall false, m.mem⟩ :: l) := by
  refine ⟨1, _, _, ?_, rfl, rfl⟩
  have hs : mstep code base m = none := mstep_none hf (by decide) (.inl (by decide))
  have ne : ∀ {w : UInt32}, clkW9 ≠ w → fetch code base m.pc.toNat ≠ some w := fun h e => h (Option.some.inj (hf.symm.trans e))
  simp only [runK, stepK, hs]
  rw [if_neg (fun h => ne (by decide) h.1), if_neg (ne (by decide)), if_neg (ne (by decide)), if_neg (ne (by decide)), if_neg (ne (by decide)), if_pos hf]; rfl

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
def IsF (w : UInt32) (i : FA) : Prop := (decode w.toNat).isNone = true ∧ decodeF w.toNat = some i ∧ w ≠ wSvc ∧ w ≠ clkW false ∧ w ≠ clkW true ∧ w ≠ wTp ∧ w ≠ wAway ∧ w ≠ clkW9
instance (w : UInt32) (i : FA) : Decidable (IsF w i) := by unfold IsF; infer_instance

theorem segF_w {w : UInt32} {i : FA} (h : IsF w i) : SegF [w] (fun m m' => m' = execF i m) := fun κ l code base j m hp hb hc => by
  letI := Loc.of 1 (by decide)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have h1 := Option.isNone_iff_eq_none.mp h1
  have hf := fetch_at hp hc
  refine ⟨1, execF i m, ?_, ?_, rfl⟩
  · have hs : mstep code base m = none := mstep_none hf h1 (.inl h7)
    simp only [runK, stepK, hs]
    rw [if_neg (fun h => h3 (by rw [hf] at h; exact Option.some.inj h.1)), if_neg (fun h => h4 (by rw [hf] at h; exact Option.some.inj h)),
      if_neg (fun h => h5 (by rw [hf] at h; exact Option.some.inj h)),
      if_neg (fun h => h6 (by rw [hf] at h; exact Option.some.inj h)), if_neg (fun h => h7 (by rw [hf] at h; exact Option.some.inj h)),
      if_neg (fun h => h8 (by rw [hf] at h; exact Option.some.inj h)), hf]
    simp [h2]
  · rw [execF_pc]; exact pc_next hp hb

theorem SegF.goes {c : List UInt32} {R : A → A → Prop} (h : SegF c R) {i : Nat} {m : A} {l : List KEv} (hp : m.pc.toNat = base + 4 * i)
    (hb : base + 4 * (i + c.length) < 2 ^ 64) (hc : c <+: code.drop i) :
    GoesK κ code base m l (fun m' l' => (m'.pc.toNat = base + 4 * (i + c.length) ∧ R m m' ∧ m'.tp = m.tp) ∧ l' = l) := by
  obtain ⟨n, m', hr, hp', hR⟩ := h κ l code base i m hp hb hc
  exact ⟨n, m', l, hr, ⟨hp', hR, runK_tp hr rfl⟩, rfl⟩

end A64proof
