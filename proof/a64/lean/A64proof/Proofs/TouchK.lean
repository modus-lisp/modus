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
/-- **The machine gets to where `Q` holds**, asking the time on the way, and touches none of the others' bytes. -/
def RchK [Oth] (κ : Nat → Ans) (code : List UInt32) (base : Nat) (m : A) (l : List KEv) (Q : A → List KEv → Prop) : Prop := ∃ k m' l', QtK Oth.D Oth.R κ code base k (m, l) (m', l') ∧ Q m' l'
section
variable [Oth] {Q Q' : A → List KEv → Prop} {m : A} {l : List KEv}
theorem RchK.mono (h : RchK κ code base m l Q) (f : ∀ m' l', Q m' l' → Q' m' l') : RchK κ code base m l Q' := by
  obtain ⟨k, m1, l1, h1, h2⟩ := h; exact ⟨k, m1, l1, h1, f _ _ h2⟩
theorem RchK.bind (h : RchK κ code base m l Q) (f : ∀ m' l', Q m' l' → RchK κ code base m' l' Q') : RchK κ code base m l Q' := by
  obtain ⟨k, m1, l1, h1, h2⟩ := h
  obtain ⟨n, m2, l2, h3, h4⟩ := f _ _ h2
  exact ⟨_, m2, l2, h1.trans h3, h4⟩
/-- What has been said of such runs without the others. -/
theorem RchK.go (h : RchK κ code base m l Q) : GoesK κ code base m l Q := by
  obtain ⟨k, m1, l1, h1, h2⟩ := h; exact ⟨k, m1, l1, h1.run, h2⟩
theorem Rch.kt {Q : A → Prop} (h : Rch code base Q m) : RchK κ code base m l (fun m' l' => Q m' ∧ l' = l) := by
  obtain ⟨k, m1, h1, h2⟩ := h; exact ⟨k, m1, l, h1.k, h2, rfl⟩
theorem RchK.clk9 (hf : fetch code base m.pc.toNat = some clkW9) : RchK κ code base m l (fun m' l' => m' = m.clkret9 (κ l.length) ∧ l' = ⟨clkCall false, m.mem⟩ :: l) :=
  ⟨1, _, _, .clk hf (.refl _), rfl, rfl⟩
/-- **Others at work meanwhile**, as `Rch.among`. -/
theorem RchK.among (h : RchK κ code base m l Q) :
    ∃ k m' l', Q m' l' ∧ ∀ w : List (Option (Nat → UInt8)), w.countP (·.isNone) = k → ∃ L, LogO Oth.D l' L ∧ runOK Oth.D κ code base w (m, l) = some (m'.lay Oth.D (lastO m.mem w), L) := by
  obtain ⟨k, m', l', h1, h2⟩ := h
  refine ⟨k, m', l', h2, fun w hw => ?_⟩
  have e := h1.among (l := w) m.mem (.refl l) hw
  rwa [A.lay_self] at e
end
end Gcr
end A64proof
