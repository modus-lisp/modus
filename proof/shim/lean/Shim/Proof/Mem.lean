import Shim.Proof.Points

/-!
# Memory at the points: frame lemmas

`ovl` and the phases of `memAt`: what a phase leaves alone (`memAt_quiet`), the blob's code where the shim runs it.
-/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

theorem ovl_in {m : UInt64 → UInt8} {a n : Nat} {f : Nat → UInt8} {x : UInt64} (h : a ≤ x.toNat ∧ x.toNat < a + n) :
    ovl m a n f x = f (x.toNat - a) := ite_eq_left h
theorem ovl_out {m : UInt64 → UInt8} {a n : Nat} {f : Nat → UInt8} {x : UInt64} (h : x.toNat < a ∨ a + n ≤ x.toNat) :
    ovl m a n f x = m x := if_neg (by omega)

/-- The bytes no store of steps 0 to 5 writes: what is not low RAM, not a range TAKE zeroes, not the secrets page, not the
stack.  (The blob's code, stage 0's tables, the CPUID page, the shared regions, the ROM among them.) -/
def Quiet (x : Nat) : Prop :=
  (0xA0000 ≤ x ∧ x < 0x100000) ∨ (0x800000 ≤ x ∧ x < 0x811000) ∨ (blobAt ≤ x ∧ x < stkTop - 24) ∨
  (stkTop ≤ x ∧ x < validEnd) ∨ (0xC000000 ≤ x ∧ x < 0xC200000) ∨ 0xA8000000 ≤ x

theorem ite_app {α β : Type} {c : Prop} [Decidable c] (f g : α → β) (x : α) : (if c then f else g) x = if c then f x else g x := by
  split <;> rfl

theorem ite_q {α : Type} {c : Prop} [Decidable c] {a a' b : α} (h1 : a = b) (h2 : a' = b) : (if c then a else a') = b := by
  split <;> assumption

theorem validEnd_eq : validEnd = 0x3710000 := by decide

/-- A store-free step through one layer of `memAt` at a quiet byte. -/
syntax "qstep" : tactic
macro_rules
  | `(tactic| qstep) => `(tactic| first
      | rw [ovl_out (by unfold Quiet at *; simp only [stkTop, blobAt, validEnd_eq, TakeC.lo, TakeC.hi, kernelAt, wipeEndAt, low] at *; omega)]
      | rw [if_neg (by unfold Quiet at *; simp only [stkTop, blobAt, validEnd_eq] at *; omega)])

theorem pages_size (t : TakeC) : 0x1000 * t.pages = t.hi - t.lo := by
  cases t <;> simp [TakeC.pages, TakeC.hi, TakeC.lo, kernelAt, validEnd_eq, blobAt]

theorem memAt_of {c : Nat} {m0 : UInt64 → UInt8} {p : Pt} (hp : posOf p ≤ 0x1DA) :
    memAt c p m0 = stkOv (stkAt p) (phaseMem c m0 p) := by
  cases p <;> first | rfl | (simp [posOf] at hp)

section
variable {c : Nat} {m0 : UInt64 → UInt8} {x : UInt64} (h : Quiet x.toNat)
include h

theorem m3_q : m3 m0 x = m0 x := by simp only [m3, mC, m3b, mZ, m3a, mS, m2, mL, m1, mT0, zr]; repeat qstep
theorem m2_q : m2 m0 x = m0 x := by simp only [m2, mL, m1, mT0, zr]; repeat qstep
theorem m1_q : m1 m0 x = m0 x := by simp only [m1, mT0, zr]; repeat qstep
theorem mT0_q {n : Nat} (hn : n ≤ 0xA0000) : mT0 m0 n x = m0 x := by simp only [mT0, zr]; repeat qstep
theorem mL_q {n : Nat} (hn : n ≤ 0xA000) : mL m0 n x = m0 x := by simp only [mL, m1, mT0, zr]; repeat qstep
theorem mS_q {n : Nat} (hn : n ≤ 0x1000) : mS m0 n x = m0 x := by simp only [mS, m2, mL, m1, mT0, zr]; repeat qstep
theorem mZ_q {n : Nat} (hn : n ≤ 0x1000) : mZ m0 n x = m0 x := by simp only [mZ, m3a, mS, m2, mL, m1, mT0, zr]; repeat qstep
theorem mC_q {n : Nat} (hn : n ≤ 0x1000) : mC m0 n x = m0 x := by simp only [mC, m3b, mZ, m3a, mS, m2, mL, m1, mT0, zr]; repeat qstep
theorem mTb_q (t : Nat) : mTb c m0 t x = m0 x := by simp only [mTb]; qstep; exact m3_q h
theorem m4_q : m4 c m0 x = m0 x := by simp only [m4]; qstep; exact mTb_q h _
theorem mR1_q {n : Nat} (hn : n ≤ TakeC.r1.hi - TakeC.r1.lo) : mR1 c m0 n x = m0 x := by
  simp only [mR1, zr]; qstep; exact m4_q h
theorem mR2_q {n : Nat} (hn : n ≤ TakeC.r2.hi - TakeC.r2.lo) : mR2 c m0 n x = m0 x := by
  simp only [mR2, zr]; qstep; exact mR1_q h (Nat.le_refl _)
theorem mR3_q {n : Nat} (hn : n ≤ TakeC.r3.hi - TakeC.r3.lo) : mR3 c m0 n x = m0 x := by
  simp only [mR3, zr]; qstep; exact mR2_q h (Nat.le_refl _)
theorem mR4_q {n : Nat} (hn : n ≤ TakeC.r4.hi - TakeC.r4.lo) : mR4 c m0 n x = m0 x := by
  simp only [mR4, zr]; qstep; exact mR3_q h (Nat.le_refl _)
theorem mT5_q {t : TakeC} {n : Nat} (hn : n ≤ t.hi - t.lo) : mT5 c m0 t n x = m0 x := by
  cases t
  · exact mT0_q h hn
  · exact mR1_q h hn
  · exact mR2_q h hn
  · exact mR3_q h hn
  · exact mR4_q h hn
theorem m5_q : m5 c m0 x = m0 x := mR4_q h (Nat.le_refl _)
theorem mW_q : mW c m0 x = m0 x := by simp only [mW]; qstep; exact m5_q h
theorem stkOv_q {w : Nat × Nat × Nat} {m : UInt64 → UInt8} : stkOv w m x = m x := by simp only [stkOv]; repeat qstep

theorem mainMem_q (o : Nat) : mainMem c m0 o x = m0 x := by
  have e1 := m1_q (m0 := m0) h
  have e2 := m2_q (m0 := m0) h
  have e3 := mS_q (m0 := m0) h (Nat.le_refl 0x1000)
  have e4 := mZ_q (m0 := m0) h (Nat.le_refl 0x1000)
  have et : ∀ t, mTb c m0 t x = m0 x := fun t => mTb_q h t
  have e5 := m4_q (c := c) (m0 := m0) h
  have e6 : ∀ t n, n ≤ t.hi - t.lo → mT5 c m0 t n x = m0 x := fun _ _ hn => mT5_q h hn
  have e9 := m5_q (c := c) (m0 := m0) h
  have e10 := mW_q (c := c) (m0 := m0) h
  unfold mainMem m3a m3b
  generalize m1 m0 = A1 at e1 ⊢
  generalize m2 m0 = A2 at e2 ⊢
  generalize mS m0 0x1000 = A3 at e3 ⊢
  generalize mZ m0 0x1000 = A4 at e4 ⊢
  generalize mTb c m0 = T at et ⊢
  generalize m4 c m0 = A5 at e5 ⊢
  generalize m5 c m0 = A9 at e9 ⊢
  generalize mW c m0 = A10 at e10 ⊢
  generalize mT5 c m0 = F at e6 ⊢
  simp only [ite_app]
  repeat' apply ite_q
  all_goals first | rfl | assumption | exact et _ | exact e6 _ _ (Nat.le_refl _)

theorem phaseMem_q {p : Pt} (hp : p.valid = true) : phaseMem c m0 p x = m0 x := by
  induction p with
  | main o => exact mainMem_q h o
  | low i => simp only [Pt.valid, decide_eq_true_eq] at hp; exact mL_q h hp
  | sec i => simp only [Pt.valid, decide_eq_true_eq] at hp; exact mS_q h (by omega)
  | zsec i => simp only [Pt.valid, decide_eq_true_eq] at hp; exact mZ_q h (by omega)
  | cpuid i => simp only [Pt.valid, decide_eq_true_eq] at hp; exact mC_q h (by omega)
  | pd j o => exact mTb_q h _
  | zap j o => exact mTb_q h _
  | take t k o =>
    have e := pages_size t
    have hv : k < t.pages ∨ (k ≤ t.pages ∧ (o = 0x226 ∨ o = 0x229 ∨ o = 0x22F)) := by simp [Pt.valid] at hp; omega
    refine mT5_q h ?_
    split <;> omega
  | pv t k o ok =>
    have e := pages_size t
    have hv : k < t.pages := by simp [Pt.valid] at hp; omega
    exact mT5_q h (by omega)
  | zpage t k i =>
    have e := pages_size t
    have hv : k < t.pages ∧ i ≤ 512 := by simp [Pt.valid] at hp; omega
    exact mT5_q h (by omega)
  | share => exact m2_q h
  | psc cc k o =>
    cases cc with
    | take t =>
      have e := pages_size t
      have hv : k < t.pages := by simp [Pt.valid, PscC.pages, PscC.hi, PscC.lo] at hp; exact of_decide_eq_true hp.1
      exact mT5_q h (by omega)
    | share => exact m2_q h
  | msr cc k o =>
    cases cc with
    | psc cc =>
      cases cc with
      | take t =>
        have e := pages_size t
        have hv : k < t.pages := by simp [Pt.valid, PscC.pages, PscC.hi, PscC.lo] at hp; exact of_decide_eq_true hp.1
        exact mT5_q h (by omega)
      | share => exact m2_q h
    | ghcb => exact m2_q h
  | puts | putc | io | exit => exact m5_q h
  | tail | kmov | kzero => exact mW_q h
  | refuse q cd o ih =>
    simp only [Pt.valid, Bool.and_eq_true] at hp
    exact ih hp.1.1

/-- **What steps 0 to 5 leave alone**: at a point not in the last step, a quiet byte is the start's. -/
theorem memAt_q {p : Pt} (hp : p.valid = true) (ht : posOf p ≤ 0x1DA) : memAt c p m0 x = m0 x := by
  rw [memAt_of ht, stkOv_q h]; exact phaseMem_q h hp

end

end Shim.Proof
