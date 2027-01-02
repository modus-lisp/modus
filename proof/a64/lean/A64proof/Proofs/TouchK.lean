import A64proof.Proofs.CollGeo
import A64proof.Proofs.Kernel

/-!
# The clock read, among others at work

`Rch` says that no step on the way touches the others' bytes.  `RchK` says it of a run that also asks the time: that is no load and no store.  `RchK.among`: others may write into their bytes
between the steps, and into the question's too; the same is asked, in the same order, and it comes to the same machine but for what is in those bytes.
-/
namespace A64proof
open Mvmproof
variable {D R : Nat → Prop} {κ : Nat → Ans} {code : List UInt32} {base : Nat}

/-- `k` steps, none of which touches `D` or changes what is in `R`; some of them ask the time. -/
inductive QtK (D R : Nat → Prop) (κ : Nat → Ans) (code : List UInt32) (base : Nat) : Nat → A × List KEv → A × List KEv → Prop
  | refl (x : A × List KEv) : QtK D R κ code base 0 x x
  | step {k : Nat} {m m1 : A} {l : List KEv} {y : A × List KEv} (h : Off D (mtouch code base m)) (e : mstep code base m = some m1) (w : Keep R m.mem m1.mem) (n : NoX R code base m) (r : QtK D R κ code base k (m1, l) y) : QtK D R κ code base (k + 1) (m, l) y
  | clk {k : Nat} {m : A} {l : List KEv} {y : A × List KEv} (h : fetch code base m.pc.toNat = some clkW9) (r : QtK D R κ code base k (m.clkret9 (κ l.length), ⟨clkCall false, m.mem⟩ :: l) y) :
      QtK D R κ code base (k + 1) (m, l) y

theorem stepK_clk9 {m : A} {l : List KEv} (hf : fetch code base m.pc.toNat = some clkW9) : stepK κ code base (m, l) = some (m.clkret9 (κ l.length), ⟨clkCall false, m.mem⟩ :: l) := by
  have hs : mstep code base m = none := mstep_none hf (by decide) (.inl (by decide))
  have ne : ∀ {w : UInt32}, clkW9 ≠ w → fetch code base m.pc.toNat ≠ some w := fun h e => h (Option.some.inj (hf.symm.trans e))
  simp only [stepK, hs]
  rw [if_neg (fun h => ne (by decide) h.1), if_neg (ne (by decide)), if_neg (ne (by decide)), if_neg (ne (by decide)), if_neg (ne (by decide)), if_pos hf]
theorem stepK_m {m m1 : A} {l : List KEv} (e : mstep code base m = some m1) : stepK κ code base (m, l) = some (m1, l) := by simp only [stepK, e]

theorem QtK.run {k : Nat} {x y : A × List KEv} (h : QtK D R κ code base k x y) : runK κ code base k x = some y := by
  induction h with
  | refl => rfl
  | step _ e _ _ _ ih => simp only [runK, stepK_m e, Option.bind_some]; exact ih
  | clk f _ ih => simp only [runK, stepK_clk9 f, Option.bind_some]; exact ih
theorem QtK.trans {k l : Nat} {a b c : A × List KEv} (h : QtK D R κ code base k a b) (h' : QtK D R κ code base l b c) : QtK D R κ code base (k + l) a c := by
  induction h with
  | refl => rw [Nat.zero_add]; exact h'
  | step o e w n _ ih => rw [Nat.add_right_comm]; exact .step o e w n (ih h')
  | clk f _ ih => rw [Nat.add_right_comm]; exact .clk f (ih h')
theorem QtK.sub {D' R' : Nat → Prop} (hD : ∀ x, D' x → D x) (hR : ∀ x, R' x → R x) {k : Nat} {x y : A × List KEv} (h : QtK D R κ code base k x y) : QtK D' R' κ code base k x y := by
  induction h with
  | refl => exact .refl _
  | step o e w n _ ih => exact .step (fun p hp i hi x => o p hp i hi (hD _ x)) e (fun y r => w y (hR y r)) (n.imp_left fun n y r => n y (hR y r)) ih
  | clk f _ ih => exact .clk f ih
theorem Qt.k {k : Nat} {m m' : A} {l : List KEv} (h : Qt D R code base k m m') : QtK D R κ code base k (m, l) (m', l) := by
  induction h with
  | refl => exact .refl _
  | step o e w n _ ih => exact .step o e w n ih

/-- `Rt`, and some of the steps ask the time. -/
inductive RtK (D R : Nat → Prop) (F : Prop) (κ : Nat → Ans) (code : List UInt32) (base : Nat) (Q : A → List KEv → Prop) : Nat → A × List KEv → Prop
  | done {k : Nat} {m : A} {l : List KEv} (h : Q m l) : RtK D R F κ code base Q k (m, l)
  | step {k : Nat} {m m1 : A} {l : List KEv} (h : Off D (mtouch code base m)) (e : mstep code base m = some m1) (w : Keep R m.mem m1.mem) (n : NoX R code base m) (r : RtK D R F κ code base Q k (m1, l)) : RtK D R F κ code base Q (k + 1) (m, l)
  | clk {k : Nat} {m : A} {l : List KEv} (h : fetch code base m.pc.toNat = some clkW9) (r : RtK D R F κ code base Q k (m.clkret9 (κ l.length), ⟨clkCall false, m.mem⟩ :: l)) : RtK D R F κ code base Q (k + 1) (m, l)
  | any {k : Nat} {m : A} {l : List KEv} {t n off : Nat} (f : F) (i : insAt code base m = some (.ldr t n off)) (w : ∀ u, RtK D R F κ code base Q k (m.wn t u, l)) : RtK D R F κ code base Q (k + 1) (m, l)
section
variable {F : Prop} {Q Q' : A → List KEv → Prop}
theorem RtK.le {k : Nat} {x : A × List KEv} (h : RtK D R F κ code base Q k x) : ∀ {l : Nat}, k ≤ l → RtK D R F κ code base Q l x := by
  induction h with
  | done h => exact fun _ => .done h
  | step o e w n _ ih => exact fun {l} q => match l, q with | l + 1, q => .step o e w n (ih (Nat.le_of_succ_le_succ q))
  | clk f _ ih => exact fun {l} q => match l, q with | l + 1, q => .clk f (ih (Nat.le_of_succ_le_succ q))
  | any f i _ ih => exact fun {l} q => match l, q with | l + 1, q => .any f i fun u => ih u (Nat.le_of_succ_le_succ q)
theorem RtK.mono {k : Nat} {x : A × List KEv} (h : RtK D R F κ code base Q k x) (f : ∀ m' l', Q m' l' → Q' m' l') : RtK D R F κ code base Q' k x := by
  induction h with
  | done h => exact .done (f _ _ h)
  | step o e w n _ ih => exact .step o e w n ih
  | clk g _ ih => exact .clk g ih
  | any g i _ ih => exact .any g i ih
/-- It may be allowed to load what others write. -/
theorem RtK.to {k : Nat} {x : A × List KEv} (h : RtK D R F κ code base Q k x) : RtK D R True κ code base Q k x := by
  induction h with
  | done h => exact .done h
  | step o e w n _ ih => exact .step o e w n ih
  | clk g _ ih => exact .clk g ih
  | any _ i _ ih => exact .any trivial i ih
theorem RtK.of_qt {k : Nat} {x y : A × List KEv} (h : QtK D R κ code base k x y) (q : Q y.1 y.2) : RtK D R F κ code base Q k x := by
  induction h with
  | refl => exact .done q
  | step o e w n _ ih => exact .step o e w n (ih q)
  | clk f _ ih => exact .clk f (ih q)
theorem RtK.qt (hF : ¬ F) {k : Nat} {x : A × List KEv} (h : RtK D R F κ code base Q k x) : ∃ l y, QtK D R κ code base l x y ∧ Q y.1 y.2 := by
  induction h with
  | done h => exact ⟨0, _, .refl _, h⟩
  | step o e w n _ ih => obtain ⟨l, y, a, b⟩ := ih; exact ⟨l + 1, y, .step o e w n a, b⟩
  | clk f _ ih => obtain ⟨l, y, a, b⟩ := ih; exact ⟨l + 1, y, .clk f a, b⟩
  | any f => exact absurd f hF
/-- The run alone. -/
theorem RtK.run {k : Nat} {x : A × List KEv} (h : RtK D R F κ code base Q k x) : ∃ l y, runK κ code base l x = some y ∧ Q y.1 y.2 := by
  induction h with
  | done h => exact ⟨0, _, rfl, h⟩
  | step _ e _ _ _ ih => obtain ⟨l, y, a, b⟩ := ih; exact ⟨l + 1, y, by simp only [runK, stepK_m e, Option.bind_some]; exact a, b⟩
  | clk f _ ih => obtain ⟨l, y, a, b⟩ := ih; exact ⟨l + 1, y, by simp only [runK, stepK_clk9 f, Option.bind_some]; exact a, b⟩
  | any _ i _ ih => obtain ⟨l, y, a, b⟩ := ih _; exact ⟨l + 1, y, by simp only [runK, stepK_m (mstep_ldr i), Option.bind_some]; exact a, b⟩
theorem Rt.k {P : A → Prop} {k : Nat} {m : A} {l : List KEv} (h : Rt D R F code base P k m) : RtK D R F κ code base (fun m' l' => P m' ∧ l' = l) k (m, l) := by
  induction h with
  | done h => exact .done ⟨h, rfl⟩
  | step o e w n _ ih => exact .step o e w n ih
  | any f i _ ih => exact .any f i ih
end

/-- This machine, its questions, and others that write into `D`. -/
noncomputable def runOK (D : Nat → Prop) (κ : Nat → Ans) (code : List UInt32) (base : Nat) : List (Option (Nat → UInt8)) → A × List KEv → Option (A × List KEv)
  | [], x => some x
  | none :: l, x => (stepK κ code base x).bind (runOK D κ code base l)
  | some g :: l, x => runOK D κ code base l (x.1.lay D g, x.2)

/-- The same was asked, in the same order, in memories that are the same but on `D`. -/
def LogO (D : Nat → Prop) : List KEv → List KEv → Prop
  | [], [] => True
  | a :: l, b :: L => (b.c = a.c ∧ ∃ g, b.mem = lay D g a.mem) ∧ LogO D l L
  | _, _ => False
theorem LogO.len : ∀ {l l' : List KEv}, LogO D l l' → l'.length = l.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (LogO.len h.2)
theorem LogO.refl : ∀ l : List KEv, LogO D l l
  | [] => trivial
  | a :: l => ⟨⟨rfl, a.mem, lay_self.symm⟩, LogO.refl l⟩

/-- **What others write into `D` in between can as well be written at the end.** -/
theorem QtK.among : ∀ {l : List (Option (Nat → UInt8))} {k : Nat} {x y : A × List KEv} (g : Nat → UInt8) {L : List KEv}, QtK D R κ code base k x y → LogO D x.2 L → l.countP (·.isNone) = k →
    ∃ L', LogO D y.2 L' ∧ runOK D κ code base l (x.1.lay D g, L) = some (y.1.lay D (lastO g l), L')
  | [], k, x, y, g, L, h, hL, hk => by cases hk; cases h; exact ⟨L, hL, rfl⟩
  | some g1 :: l, k, x, y, g, L, h, hL, hk => by
    rw [List.countP_cons_of_neg (by simp)] at hk
    obtain ⟨L', a, b⟩ := QtK.among (l := l) g1 h hL hk
    refine ⟨L', a, ?_⟩
    unfold runOK; dsimp only; rw [A.lay_lay]; exact b
  | none :: l, k, x, y, g, L, h, hL, hk => by
    rw [List.countP_cons_of_pos (by rfl)] at hk
    cases h with
    | refl => cases hk
    | step o e _ _ r =>
      obtain ⟨L', a, b⟩ := QtK.among (l := l) g r hL (Nat.succ.inj hk)
      exact ⟨L', a, by unfold runOK; rw [stepK_m (mstep_lay e o)]; exact b⟩
    | @clk _ m l0 _ f r =>
      obtain ⟨L', a, b⟩ := QtK.among (l := l) g (L := ⟨clkCall false, (m.lay D g).mem⟩ :: L) r ⟨⟨rfl, g, rfl⟩, hL⟩ (Nat.succ.inj hk)
      refine ⟨L', a, ?_⟩
      unfold runOK; rw [stepK_clk9 (m := m.lay D g) f, hL.len]; exact b

namespace Gcr
/-- **The machine gets to where `Q` holds**, asking the time on the way, and touches none of the others' bytes (but to load one, if `Oth.F`, and whatever it finds). -/
def RchK [Oth] (κ : Nat → Ans) (code : List UInt32) (base : Nat) (m : A) (l : List KEv) (Q : A → List KEv → Prop) : Prop := ∃ k, RtK Oth.D Oth.R Oth.F κ code base Q k (m, l)
section
variable [Oth] {Q Q' : A → List KEv → Prop} {m : A} {l : List KEv}
theorem RchK.mono (h : RchK κ code base m l Q) (f : ∀ m' l', Q m' l' → Q' m' l') : RchK κ code base m l Q' := h.imp fun _ h => h.mono f
theorem RchK.bind (h : RchK κ code base m l Q) (f : ∀ m' l', Q m' l' → RchK κ code base m' l' Q') : RchK κ code base m l Q' := by
  obtain ⟨k, h⟩ := h
  generalize hx : (m, l) = x at h
  suffices ∃ k, RtK Oth.D Oth.R Oth.F κ code base Q' k x by subst hx; exact this
  clear hx
  induction h with
  | done h => exact f _ _ h
  | step o e w n _ ih => obtain ⟨j, r⟩ := ih; exact ⟨_, .step o e w n r⟩
  | clk g _ ih => obtain ⟨j, r⟩ := ih; exact ⟨_, .clk g r⟩
  | any g i _ ih =>
    obtain ⟨K, le⟩ := all_le fun u => (ih u).choose
    exact ⟨K + 1, .any g i fun u => (ih u).choose_spec.le (le u)⟩
/-- What has been said of such runs without the others. -/
theorem RchK.go (h : RchK κ code base m l Q) : GoesK κ code base m l Q := by
  obtain ⟨k, h⟩ := h
  obtain ⟨n, y, a, b⟩ := h.run
  exact ⟨n, y.1, y.2, a, b⟩
theorem RchK.of_qt {k : Nat} {m' : A} {l' : List KEv} (h : QtK Oth.D Oth.R κ code base k (m, l) (m', l')) (q : Q m' l') : RchK κ code base m l Q := ⟨k, .of_qt h q⟩
theorem RchK.pre {k : Nat} {m' : A} {l' : List KEv} (h : QtK Oth.D Oth.R κ code base k (m, l) (m', l')) (r : RchK κ code base m' l' Q) : RchK κ code base m l Q :=
  (RchK.of_qt (Q := fun a b => a = m' ∧ b = l') h ⟨rfl, rfl⟩).bind fun _ _ ⟨e, e'⟩ => by rw [e, e']; exact r
theorem RchK.qt (hF : ¬ Oth.F) (h : RchK κ code base m l Q) : ∃ k m' l', QtK Oth.D Oth.R κ code base k (m, l) (m', l') ∧ Q m' l' := by
  obtain ⟨k, h⟩ := h
  obtain ⟨n, y, a, b⟩ := h.qt hF
  exact ⟨n, y.1, y.2, a, b⟩
theorem Rch.kt {Q : A → Prop} (h : Rch code base Q m) : RchK κ code base m l (fun m' l' => Q m' ∧ l' = l) := h.imp fun _ h => h.k
theorem RchK.clk9 (hf : fetch code base m.pc.toNat = some clkW9) : RchK κ code base m l (fun m' l' => m' = m.clkret9 (κ l.length) ∧ l' = ⟨clkCall false, m.mem⟩ :: l) :=
  ⟨1, .clk hf (.done ⟨rfl, rfl⟩)⟩
/-- **A load of what others write.** -/
theorem RchK.any (hF : Oth.F) {t n off : Nat} (i : insAt code base m = some (.ldr t n off)) (w : ∀ u, RchK κ code base (m.wn t u) l Q) : RchK κ code base m l Q := by
  obtain ⟨K, le⟩ := all_le fun u => (w u).choose
  exact ⟨K + 1, .any hF i fun u => (w u).choose_spec.le (le u)⟩
/-- **Others at work meanwhile**, as `Rch.among`. -/
theorem RchK.among (hF : ¬ Oth.F) (h : RchK κ code base m l Q) :
    ∃ k m' l', Q m' l' ∧ ∀ w : List (Option (Nat → UInt8)), w.countP (·.isNone) = k → ∃ L, LogO Oth.D l' L ∧ runOK Oth.D κ code base w (m, l) = some (m'.lay Oth.D (lastO m.mem w), L) := by
  obtain ⟨k, m', l', h1, h2⟩ := h.qt hF
  refine ⟨k, m', l', h2, fun w hw => ?_⟩
  have e := h1.among (l := w) m.mem (.refl l) hw
  rwa [A.lay_self] at e
end
end Gcr
end A64proof
