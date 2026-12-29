import Shim.Proof.C.DecTab
import Shim.Proof.A3b

/-!
# C: every point of the run is at one of the instructions `DecTab` has
-/

namespace Shim.Proof.C
open Shim Shim.Proof

set_option autoImplicit false

theorem mem_of_contains {l : List Nat} {o : Nat} (h : l.contains o = true) : o ∈ l := by
  simpa using h

theorem sub_of {l L : List Nat} {o : Nat} (h : l.contains o = true) (hs : ∀ x ∈ l, x ∈ L) : o ∈ L := hs o (mem_of_contains h)

theorem mem_two {L : List Nat} {o a b : Nat} (h : (o == a) = true ∨ (o == b) = true) (ha : a ∈ L) (hb : b ∈ L) : o ∈ L := by
  simp only [beq_iff_eq] at h
  rcases h with rfl | rfl <;> assumption

/-- A point but the last step's is at `blobAt + o`, `o` one of `offsAL`. -/
theorem pt_offs {p : Pt} (hv : p.valid = true) (ht : p.isTail = false) : ∃ o ∈ offsAL, addrOf p = blobAt + o := by
  cases p with
  | main o => exact ⟨o, sub_of (by simpa [Pt.valid] using hv) (by decide), rfl⟩
  | low i => exact ⟨0x3F, by decide, rfl⟩
  | sec i => exact ⟨0x93, by decide, rfl⟩
  | zsec i => exact ⟨0xA2, by decide, rfl⟩
  | cpuid i => exact ⟨0xB4, by decide, rfl⟩
  | pd j o =>
    simp only [Pt.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact ⟨o, sub_of hv.2 (by decide), rfl⟩
  | zap j o =>
    simp only [Pt.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact ⟨o, sub_of hv.2 (by decide), rfl⟩
  | take t k o =>
    refine ⟨o, ?_, rfl⟩
    simp only [Pt.valid, Bool.or_eq_true, Bool.and_eq_true] at hv
    rcases hv with (⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩
    · exact sub_of h (by decide)
    · exact mem_two h (by decide) (by decide)
    · simp only [beq_iff_eq] at h; rw [h]; decide
  | pv t k o ok =>
    simp only [Pt.valid, Bool.and_eq_true] at hv
    exact ⟨o, sub_of hv.2 (by decide), rfl⟩
  | zpage t k i => exact ⟨0x21C, by decide, rfl⟩
  | share c k o =>
    refine ⟨o, ?_, rfl⟩
    simp only [Pt.valid, Bool.or_eq_true, Bool.and_eq_true] at hv
    rcases hv with (⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩
    · exact sub_of h (by decide)
    · exact sub_of h (by decide)
    · simp only [beq_iff_eq] at h; rw [h]; decide
  | psc c k o =>
    simp only [Pt.valid, Bool.and_eq_true] at hv
    exact ⟨o, sub_of hv.2 (by decide), rfl⟩
  | msr c k o =>
    cases c with
    | psc c =>
      simp only [Pt.valid, Bool.and_eq_true] at hv
      exact ⟨o, sub_of hv.2 (by decide), rfl⟩
    | ghcb =>
      simp only [Pt.valid, Bool.and_eq_true] at hv
      exact ⟨o, sub_of hv.2 (by decide), rfl⟩
  | puts n o =>
    refine ⟨o, ?_, rfl⟩
    simp only [Pt.valid, Bool.or_eq_true, Bool.and_eq_true] at hv
    rcases hv with ((⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩) | ⟨-, h⟩
    · exact sub_of h (by decide)
    · simp only [beq_iff_eq] at h; rw [h]; decide
    · exact mem_two h (by decide) (by decide)
    · simp only [beq_iff_eq] at h; rw [h]; decide
  | putc n o =>
    simp only [Pt.valid, Bool.and_eq_true] at hv
    exact ⟨o, sub_of hv.2 (by decide), rfl⟩
  | io n o =>
    simp only [Pt.valid, Bool.and_eq_true] at hv
    exact ⟨o, sub_of hv.2 (by decide), rfl⟩
  | exit n o =>
    simp only [Pt.valid, Bool.and_eq_true] at hv
    exact ⟨o, sub_of hv.2 (by decide), rfl⟩
  | tail o => simp [Pt.isTail] at ht
  | kmov i => simp [Pt.isTail] at ht
  | kzero i => simp [Pt.isTail] at ht
  | refuse q c o =>
    simp only [Pt.valid, Bool.and_eq_true] at hv
    exact ⟨o, sub_of hv.2 (by decide), rfl⟩

/-- A point of the last step is at `low o`, `o` one of `offsTL`. -/
theorem pt_offsT {p : Pt} (hv : p.valid = true) (ht : p.isTail = true) : ∃ o ∈ offsTL, addrOf p = low o := by
  cases p with
  | tail o => exact ⟨o, sub_of (by simpa [Pt.valid] using hv) (by decide), rfl⟩
  | kmov i => exact ⟨0x900F, by decide, rfl⟩
  | kzero i => exact ⟨0x9018, by decide, rfl⟩
  | _ => simp [Pt.isTail] at ht

/-- The two points whose instruction is a MOV CR3 or an LTR. -/
theorem pt_spec {p : Pt} (hv : p.valid = true) {o : Nat} (ho : addrOf p = blobAt + o) (h : o = 0x15D ∨ o = 0x16D) :
    p = .main o := by
  have hne : ∀ (l : List Nat), (∀ x ∈ l, x ≠ 0x15D ∧ x ≠ 0x16D) → l.contains o = true → False := fun l hl hc =>
    by have := hl o (mem_of_contains hc); omega
  cases p with
  | main o' => simp only [addrOf] at ho; rw [show o' = o by omega]
  | low i | sec i | zsec i | cpuid i | zpage t k i => simp only [addrOf, blobAt] at ho; omega
  | pd j o' | zap j o' | psc _ j o' | putc j o' | io j o' | exit j o' =>
    simp only [addrOf] at ho
    have e : o' = o := by omega
    subst e
    simp only [Pt.valid, Bool.and_eq_true] at hv
    exact (hne _ (by decide) hv.2).elim
  | pv t k o' ok =>
    simp only [Pt.valid, Bool.and_eq_true] at hv; simp only [addrOf] at ho
    exact (hne _ (by decide) ((by omega : o' = o) ▸ hv.2)).elim
  | msr c k o' =>
    simp only [addrOf] at ho
    have e : o' = o := by omega
    subst e
    cases c <;> simp only [Pt.valid, Bool.and_eq_true] at hv <;> exact (hne _ (by decide) hv.2).elim
  | refuse q c o' =>
    simp only [Pt.valid, Bool.and_eq_true] at hv; simp only [addrOf] at ho
    have e : o' = o := by omega
    subst e
    exact (hne _ (by decide) hv.2).elim
  | take t k o' | share t k o' | puts k o' =>
    simp only [addrOf] at ho
    have e : o' = o := by omega
    subst e
    rcases h with rfl | rfl <;> simp [Pt.valid] at hv
  | tail o' =>
    have hb : o' < 0x10000 := (show ∀ x ∈ tailOffs, x < 0x10000 by decide) o' (mem_of_contains (by simpa [Pt.valid] using hv))
    revert ho; simp [addrOf, low, blobAt]; omega
  | kmov o' | kzero o' => revert ho; simp [addrOf, low, blobAt]; omega

end Shim.Proof.C
