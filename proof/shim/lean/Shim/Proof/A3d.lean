import Shim.Proof.A3c

/-! # STOP armed from LIDT on: `Armed` from the invariant at every point after it

What `Armed` asks of memory is below 1 MB (the descriptor tables, STOP's code, the page tables) or the original secrets page; after
LIDT the shim's stores there are `WIPE-END` (0x1CD) only, and the routines' and the last step's are all above 1 MB.  So at every
point after LIDT, those bytes are what LTR left (`m4`), but `WIPE-END` after 0x1CD (`memAt_late`). -/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

/-- The bytes `Armed` speaks of, but `WIPE-END`. -/
def Late (x : Nat) : Prop := (x < 0x100000 ∨ (0x811000 ≤ x ∧ x < 0x812000)) ∧ ¬ (wipeEndAt ≤ x ∧ x < wipeEndAt + 8)

section
variable {c : Nat} {m0 : UInt64 → UInt8} {x : UInt64}

theorem mT5_late (h : x.toNat < 0x100000 ∨ (0x811000 ≤ x.toNat ∧ x.toNat < 0x812000)) {t : TakeC} (ht : t ≠ .low) {n : Nat}
    (hn : n ≤ t.hi - t.lo) : mT5 c m0 t n x = m4 c m0 x := by
  cases t
  · exact absurd rfl ht
  · simp only [mT5, mR1, zr]; rw [ovl_out (by simp only [TakeC.lo, TakeC.hi, kernelAt] at *; omega)]
  · simp only [mT5, mR2, zr]; rw [ovl_out (by simp only [TakeC.lo, TakeC.hi] at *; omega)]
    simp only [mR1, zr]; rw [ovl_out (by simp only [TakeC.lo, TakeC.hi, kernelAt] at *; omega)]
  · simp only [mT5, mR3, zr]; rw [ovl_out (by simp only [TakeC.lo, TakeC.hi, validEnd_eq] at *; omega)]
    simp only [mR2, zr]; rw [ovl_out (by simp only [TakeC.lo, TakeC.hi] at *; omega)]
    simp only [mR1, zr]; rw [ovl_out (by simp only [TakeC.lo, TakeC.hi, kernelAt] at *; omega)]
  · simp only [mT5, mR4, zr]; rw [ovl_out (by simp only [TakeC.lo, TakeC.hi] at *; omega)]
    simp only [mR3, zr]; rw [ovl_out (by simp only [TakeC.lo, TakeC.hi, validEnd_eq] at *; omega)]
    simp only [mR2, zr]; rw [ovl_out (by simp only [TakeC.lo, TakeC.hi] at *; omega)]
    simp only [mR1, zr]; rw [ovl_out (by simp only [TakeC.lo, TakeC.hi, kernelAt] at *; omega)]

theorem m5_late (h : x.toNat < 0x100000 ∨ (0x811000 ≤ x.toNat ∧ x.toNat < 0x812000)) : m5 c m0 x = m4 c m0 x :=
  mT5_late h (by decide) (Nat.le_refl _)

theorem mW_late (h : x.toNat < 0x100000 ∨ (0x811000 ≤ x.toNat ∧ x.toNat < 0x812000)) :
    mW c m0 x = if wipeEndAt ≤ x.toNat ∧ x.toNat < wipeEndAt + 8 then wb ramEnd (x.toNat - wipeEndAt) else m4 c m0 x := by
  unfold mW ovl; split
  · rfl
  · exact m5_late h

theorem stkOv_late (h : x.toNat < 0x100000 ∨ (0x811000 ≤ x.toNat ∧ x.toNat < 0x812000)) {w : Nat × Nat × Nat}
    {m : UInt64 → UInt8} : stkOv w m x = m x := by
  rw [stkOv_out _ _ (by unfold stkTop; omega)]
end

theorem posOf_le {p : Pt} (hv : p.valid = true) (hq : ¬ p.isTail = true) : posOf p ≤ 0x1DA := by
  induction p with
  | main o =>
    simp only [Pt.valid, mainOffs, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv
    simp only [posOf]; omega
  | refuse q cd o ih =>
    simp only [Pt.valid, Bool.and_eq_true] at hv
    simp only [posOf]; exact ih hv.1.1 (by cases q <;> simp_all [Pt.isTail, RefuseFrom])
  | take t | pv t | zpage t => cases t <;> simp [posOf, TakeC.at]
  | share c => cases c <;> simp [posOf, ShareC.at]
  | psc c => cases c with
    | take t => cases t <;> simp [posOf, TakeC.at]
    | share c => cases c <;> simp [posOf, ShareC.at]
  | msr c => cases c with
    | psc c => cases c with
      | take t => cases t <;> simp [posOf, TakeC.at]
      | share c => cases c <;> simp [posOf, ShareC.at]
    | ghcb => simp [posOf]
  | _ => simp_all [posOf, Pt.isTail]

theorem phaseMem_late {c : Nat} {m0 : UInt64 → UInt8} {p : Pt} (hv : p.valid = true) (hp : 0x170 < posOf p) {x : UInt64}
    (h : x.toNat < 0x100000 ∨ (0x811000 ≤ x.toNat ∧ x.toNat < 0x812000)) :
    phaseMem c m0 p x = if 0x1CD < posOf p ∧ wipeEndAt ≤ x.toNat ∧ x.toNat < wipeEndAt + 8 then wb ramEnd (x.toNat - wipeEndAt)
      else m4 c m0 x := by
  have nt : ∀ {t : TakeC}, 0x170 < t.at → t ≠ .low := fun {t} ht e => by subst e; simp [TakeC.at] at ht
  have lt : ∀ {t : TakeC}, t.at ≤ 0x1CD := fun {t} => by cases t <;> simp [TakeC.at]
  induction p with
  | main o =>
    simp only [Pt.valid, mainOffs, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv
    simp only [posOf] at hp ⊢
    simp only [phaseMem, mainMem]
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (exfalso; omega) | skip
    all_goals simp (config := { decide := true }) only [if_true, if_false, false_and, and_false, true_and]
    all_goals first | rfl | exact m5_late h | exact mT5_late h (by decide) (Nat.le_refl _) | exact mW_late h
  | take t k o =>
    simp only [posOf] at hp
    have e := pages_size t
    have hk : k < t.pages ∨ (k ≤ t.pages ∧ (o = 0x226 ∨ o = 0x229 ∨ o = 0x22F)) := by simp [Pt.valid] at hv; omega
    simp only [posOf, phaseMem, takeMem, show ¬ (0x1CD < t.at) from by have := @lt t; omega, false_and, ite_false]
    exact mT5_late h (nt hp) (by split <;> omega)
  | pv t k o ok =>
    simp only [posOf] at hp
    have e := pages_size t
    have hk : k < t.pages := by simp [Pt.valid] at hv; omega
    simp only [posOf, phaseMem, takeMem, show ¬ (0x1CD < t.at) from by have := @lt t; omega, false_and, ite_false]
    exact mT5_late h (nt hp) (by omega)
  | zpage t k i =>
    simp only [posOf] at hp
    have e := pages_size t
    have hk : k < t.pages ∧ i ≤ 512 := by simp [Pt.valid] at hv; omega
    simp only [posOf, phaseMem, takeMem, show ¬ (0x1CD < t.at) from by have := @lt t; omega, false_and, ite_false]
    exact mT5_late h (nt hp) (by omega)
  | share c => cases c <;> simp [posOf, ShareC.at] at hp
  | psc cc k o =>
    cases cc with
    | take t =>
      simp only [posOf] at hp
      have e := pages_size t
      have hk : k < t.pages := by simp [Pt.valid, PscC.pages, PscC.hi, PscC.lo] at hv; exact of_decide_eq_true hv.1
      simp only [posOf, phaseMem, takeMem, show ¬ (0x1CD < t.at) from by have := @lt t; omega, false_and, ite_false]
      exact mT5_late h (nt hp) (by omega)
    | share c => cases c <;> simp [posOf, ShareC.at] at hp
  | msr cc k o =>
    cases cc with
    | psc cc =>
      cases cc with
      | take t =>
        simp only [posOf] at hp
        have e := pages_size t
        have hk : k < t.pages := by simp [Pt.valid, PscC.pages, PscC.hi, PscC.lo] at hv; exact of_decide_eq_true hv.1
        simp only [posOf, phaseMem, takeMem, show ¬ (0x1CD < t.at) from by have := @lt t; omega, false_and, ite_false]
        exact mT5_late h (nt hp) (by omega)
      | share c => cases c <;> simp [posOf, ShareC.at] at hp
    | ghcb => simp [posOf] at hp
  | puts | putc | io | exit =>
    simp only [posOf, phaseMem, show ¬ ((0x1CD : Nat) < 0x1C3) from by decide, false_and, ite_false]; exact m5_late h
  | tail | kmov | kzero =>
    simp only [posOf, phaseMem, show ((0x1CD : Nat) < 0x1DB) from by decide, true_and]; exact mW_late h
  | refuse q cd o ih =>
    simp only [Pt.valid, Bool.and_eq_true] at hv
    simp only [posOf, phaseMem] at hp ⊢
    exact ih hv.1.1 hp
  | _ => simp [posOf] at hp

/-- At a point after LIDT, the bytes below 1 MB and the original secrets page: what LTR left, but `WIPE-END` once it is set. -/
theorem memAt_late {c : Nat} {m0 : UInt64 → UInt8} {p : Pt} (hv : p.valid = true) (hp : 0x170 < posOf p) {x : UInt64}
    (h' : x.toNat < 0x100000 ∨ (0x811000 ≤ x.toNat ∧ x.toNat < 0x812000 ∧ p.isTail = false)) :
    memAt c p m0 x = if 0x1CD < posOf p ∧ wipeEndAt ≤ x.toNat ∧ x.toNat < wipeEndAt + 8 then wb ramEnd (x.toNat - wipeEndAt)
      else m4 c m0 x := by
  have h : x.toNat < 0x100000 ∨ (0x811000 ≤ x.toNat ∧ x.toNat < 0x812000) := by omega
  have hE : mE c m0 x = if wipeEndAt ≤ x.toNat ∧ x.toNat < wipeEndAt + 8 then wb ramEnd (x.toNat - wipeEndAt) else m4 c m0 x := by
    unfold mE; rw [stkOv_late h, mW_late h]
  by_cases hq : p.isTail = true
  · rw [hq] at h'
    have hx : x.toNat < 0x100000 := by simp at h'; omega
    have hK : ∀ i, mK c m0 i x = mE c m0 x := fun i => by
      unfold mK; rw [ovl_out (by unfold kernelAt; omega)]
    have hKZ : ∀ i, mKZ c m0 i x = mE c m0 x := fun i => by
      unfold mKZ zr; rw [ovl_out (by simp only [kernelSize_eq, kernelAt]; omega), hK]
    have e : (if 0x1CD < posOf p ∧ wipeEndAt ≤ x.toNat ∧ x.toNat < wipeEndAt + 8 then wb ramEnd (x.toNat - wipeEndAt)
        else m4 c m0 x) = mE c m0 x := by rw [posOf_tail hq, hE]; simp
    rw [e]
    cases p <;> simp [Pt.isTail] at hq
    · simp only [memAt]; split
      · rfl
      · split
        · exact hK _
        · exact hKZ _
    · exact hK _
    · exact hKZ _
  have h2 : posOf p ≤ 0x1DA := posOf_le hv hq
  rw [memAt_of h2, stkOv_late h]
  exact phaseMem_late hv hp h

end Shim.Proof
