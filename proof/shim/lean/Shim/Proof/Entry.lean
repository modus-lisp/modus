import Shim.Proof.Mem
import Shim.Proof.Closure

/-!
# A1: from the blob's first instruction to LIDT

What a start gives (`SF`), the start as the point `main 0` (`inv_start`), and the steps of steps 0 to 4.
-/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

/-- What the proof uses of a start. -/
structure SF (H : Hw) (s0 : S) : Prop where
  cpos : 32 ≤ H.cpos ∧ H.cpos < 52
  blob : ∀ o < 0x10000, s0.st.mem (.ofNat (blobAt + o)) = Bytes.byte o
  rip : s0.rip = .ofNat blobAt
  rdi : s0.reg 7 = .ofNat Stage0.handoffAt
  handoff : ∀ i < 14, Stage0.word s0.st.mem (Stage0.handoffAt + 8 * i) = (Stage0.handoff H.cpos Bytes.blobSize).getD i 0
  pages : ∀ p, s0.st.rmp p = true ↔ Stage0.launched p ∨ (p.toNat % 0x1000 = 0 ∧ blobAt ≤ p.toNat ∧ p.toNat < validEnd)
  own : ∀ i < Bytes.blobSize, s0.st.shared (.ofNat (blobAt + i)) = false
  shared : ∀ x : UInt64, x.toNat < 2 ^ 32 → (s0.st.shared x = true ↔ 0x600000 ≤ x.toNat ∧ x.toNat < 0x800000)
  tables : Stage0.Tables H.cpos s0.st.mem
  mapped : Mapped H s0
  asked : ∀ p, Ev.pvalidate p 0 1 ∈ s0.st.trace → p.toNat % 0x1000 = 0 ∧ blobAt ≤ p.toNat ∧ p.toNat < validEnd
  idt : s0.idtr.limit = 0
  log : s0.log = []
  cr3 : s0.cr3 = 0x800000
  cr0 : s0.cr0.toNat < 2 ^ 32
  cr4 : s0.cr4.toNat < 2 ^ 32
  flags : s0.intr = false ∧ s0.df = false ∧ s0.tf = false
  cs : s0.cs.2 = true

theorem sf_of_start {H : Hw} {s0 : S} (h : Start H s0) : SF H s0 := by
  obtain ⟨H0, cr0, cr4, efer, c, hA, hO, hc, hF⟩ := h
  have hcp : 32 ≤ H.cpos ∧ H.cpos < 52 := hc ▸ hA.cpos
  have m : s0.st = c.st := hF.st
  have cr3e : s0.cr3 = 0x800000 := by rw [hF.cr3, hA.cr3]; rfl
  refine ⟨hcp, fun o ho => by rw [m]; exact hO o ho, by rw [hF.rip, hA.rip]; rfl, by rw [hF.reg, hA.rdi],
    fun i hi => by rw [m, hc]; exact hA.handoff i hi, fun p => by rw [m]; exact hA.pages p,
    fun i hi => by rw [m]; exact (hA.own i hi).1, fun x hx => by rw [m]; exact hA.shared x hx, by rw [m, hc]; exact hA.tables,
    ?_, fun p hp => by rw [m] at hp; exact hA.asked p hp, by rw [hF.idtr]; exact hA.idt, hF.log, cr3e,
    by rw [hF.cr0]; exact UInt32.toNat_lt _, by rw [hF.cr4]; exact UInt32.toNat_lt _, ?_, by rw [hF.cs, hA.mode]; rfl⟩
  · intro x hx
    have e : (UInt32.ofNat (s0.cr3.toNat % 2 ^ H.cpos)) = c.cr3 := by
      rw [hF.cr3, hA.cr3]
      have : 2 ^ 32 ≤ 2 ^ H.cpos := Nat.pow_le_pow_right (by decide) hcp.1
      apply UInt32.toNat_inj.mp
      simp only [UInt32.toNat_ofNat', UInt32.toNat_toUInt64]
      have h8 : (0x800000 : UInt32).toNat = 0x800000 := rfl
      rw [h8, Nat.mod_eq_of_lt (by omega : 0x800000 < 2 ^ H.cpos)]
    rw [e, m, hc]
    exact hA.mapped x hx
  · rw [hF.intr, hF.df, hF.tf, hA.mode]; simp only [Stage0.modeAt]; decide

/-- The blob's zeros under RSP. -/
theorem stack_zero {H : Hw} {s0 : S} (hs : SF H s0) {x : UInt64} (h1 : stkTop - 24 ≤ x.toNat) (h2 : x.toNat < stkTop) :
    s0.st.mem x = 0 := by
  have e : x = .ofNat (blobAt + (x.toNat - blobAt)) := by
    apply UInt64.toNat_inj.mp; rw [UInt64.toNat_ofNat']; unfold stkTop blobAt at *; omega
  rw [e, hs.blob _ (by unfold stkTop blobAt at *; omega)]
  have : x.toNat - blobAt < 0xFFE8 + 24 ∧ 0xFFE8 ≤ x.toNat - blobAt := by unfold stkTop blobAt at *; omega
  revert this; generalize x.toNat - blobAt = o; intro ho
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < 24 ∧ o = 0xFFE8 + j := ⟨o - 0xFFE8, by omega, by omega⟩
  revert j; decide +kernel

theorem wb_zero (j : Nat) : wb 0 j = 0 := by simp [wb]

/-- **The start is the point `main 0`.** -/
theorem inv_start' {H : Hw} {s0 : S} (h : Start H s0) : Inv H s0 (.main 0) s0 := by
  have hs := sf_of_start h
  refine ⟨rfl, by rw [hs.rip]; rfl, fun h => absurd rfl h, fun h => by simp [posOf] at h, by simp [RegsAt, mainRegs, hs.rdi],
    fun x _ => ?_, ?_, ?_, by simp [kOf, mainK, extraAt], ⟨rfl, rfl⟩, hs.mapped, by simp [posOf], by simp [posOf],
    by simp [posOf], by simp [posOf], by simp [posOf], by simp [posOf], by simp [posOf], by simp [posOf],
    ⟨rfl, rfl, rfl, rfl, rfl⟩, by simp [SharedStores, hs.log], by simp [SecretLoads, hs.log], by simp [secLoaded, secAt, posOf, hs.log]⟩
  · show s0.st.mem x = stkOv (stkAt (.main 0)) (phaseMem H.cpos s0.st.mem (.main 0)) x
    simp only [stkAt, phaseMem, mainMem, stkOv, ovl, show (0 : Nat) ≤ 0x2B from by decide, if_true]
    repeat' split
    all_goals first | rfl | (rw [wb_zero, stack_zero hs (by unfold stkTop at *; omega) (by unfold stkTop at *; omega)])
  · funext g; simp [rmpAt, vAt, takes, TakeC.rank]; omega
  · simp [sharedAt, posOf]

end Shim.Proof
