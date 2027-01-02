import A64proof.Proofs.ParkExBase

/-!
# A whole run in which another thread's cons moves, 3: the way to the collection, computed

The second thread polls, finds the flag up, comes to the GC check, calls the collector and there waits: 158 steps to where it loads the flag to see whether it may go on (`c t`).  Then the first one looks at the 16 records: 274 steps to where it has waited for all (`a t`).  The kernel computes them.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoWt
attribute [local instance] Gcr.anyLoc

abbrev κ0 : Nat → Ans := DemoCo.κ0
abbrev Sx := (A × List KEv) × UInt64
/-- The next step: a STLXR stores; the one word that is no instruction here reads the clock. -/
def nxt (x : Sx) : Sx :=
  match insAt code 0x400000 x.1.1 with
  | some (.ldaxr t n) => ((exec (.ldaxr t n) x.1.1, x.1.2), read64 x.1.1.mem (x.1.1.rs n))
  | some i => ((exec i x.1.1, x.1.2), x.2)
  | none => ((x.1.1.clkret9 (κ0 x.1.2.length), ⟨clkCall false, x.1.1.mem⟩ :: x.1.2), x.2)
/-- A STLXR finds what the LDAXR did; what is no instruction reads the clock. -/
def good (x : Sx) : Bool :=
  match insAt code 0x400000 x.1.1 with
  | some (.stlxr _ _ n) => read64 x.1.1.mem (x.1.1.rs n) == x.2
  | some _ => true
  | none => fetch code 0x400000 x.1.1.pc.toNat == some clkW9
theorem nxt_own {x : Sx} (h : good x = true) : OwnX κ0 code 0x400000 x (nxt x) := by
  obtain ⟨⟨m, l⟩, v⟩ := x
  unfold good at h; unfold nxt
  dsimp only at h ⊢
  cases hi : insAt code 0x400000 m with
  | none =>
    rw [hi] at h; dsimp only at h ⊢
    exact .other (stepK_clk9 (eq_of_beq h)) fun i q => by rw [hi] at q; cases q
  | some i =>
    rw [hi] at h
    have st : stepK κ0 code 0x400000 (m, l) = some (exec i m, l) := stepK_m (mstep_ins hi)
    by_cases e : isEx i = true
    · cases i with
      | ldaxr t n => exact .load hi
      | stlxr s t n => dsimp only at h ⊢; exact .store hi (eq_of_beq h)
      | _ => cases e
    · have q : OwnX κ0 code 0x400000 ((m, l), v) ((exec i m, l), v) := .other st fun j q => by rw [hi] at q; cases q; exact Bool.eq_false_iff.mpr e
      cases i with
      | ldaxr t n => exact absurd rfl e
      | _ => exact q

/-- **The second thread after `t` steps.** -/
def c : Nat → Sx | 0 => ((c0, []), 0) | t + 1 => nxt (c t)
theorem c_0 : c 0 = ((c0, []), 0) := rfl
theorem c_s (t : Nat) : c (t + 1) = nxt (c t) := rfl
attribute [local irreducible] c
/-- The words that it goes through, by number: the function's; the poll's tail; the check, the collector's first word, its entry, and the look at the flag; `park`. -/
def pcC : List Nat := List.range' 40 15 ++ (List.range' 68 18 ++ (List.range' 88 3 ++ (List.range' 93 4 ++ (List.range' 55 4 ++ (256 :: (List.range' 1535 55 ++ (List.range' 1415 20 ++ (List.range' 1437 3 ++ (List.range' 1442 22 ++ List.range' 1470 14)))))))))
def wc (t : Nat) : Nat := pcC.getD t 0
/-- After `t` steps it is there, and can go on. -/
def CAt (t : Nat) : Prop := (c t).1.1.pc = UInt64.ofNat (0x400000 + 4 * wc t) ∧ good (c t) = true
instance (t : Nat) : Decidable (CAt t) := inferInstanceAs (Decidable (_ ∧ _))
theorem cT : ∀ t, t ≤ 158 → CAt t := by decide +kernel

/-- **The first one after `t` steps more.** -/
def a : Nat → Sx | 0 => (({ a0 with mem := (c 158).1.1.mem }, []), 0) | t + 1 => nxt (a t)
theorem a_0 : a 0 = (({ a0 with mem := (c 158).1.1.mem }, []), 0) := rfl
theorem a_s (t : Nat) : a (t + 1) = nxt (a t) := rfl
attribute [local irreducible] a
def pcA : List Nat := List.range' 1779 13 ++ ((List.replicate 15 (List.range' 1779 17)).flatten ++ (List.range' 1779 3 ++ List.range' 1840 4))
def wa (t : Nat) : Nat := pcA.getD t 0
def AAt (t : Nat) : Prop := (a t).1.1.pc = UInt64.ofNat (0x400000 + 4 * wa t) ∧ good (a t) = true
instance (t : Nat) : Decidable (AAt t) := inferInstanceAs (Decidable (_ ∧ _))
theorem aT : ∀ t, t ≤ 274 → AAt t := by decide +kernel
theorem wEnd : wc 158 = 1483 ∧ wa 273 = 1842 ∧ wa 274 = 1843 := by decide +kernel
end DemoWt
end A64proof
