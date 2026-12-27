import A64proof.Proofs.CollExMem
import A64proof.Proofs.CollExCode

/-!
# A collection, used: what comes of it
-/
namespace A64proof.Gcr.Use
open Mvmproof A64proof A64proof.Gcr
attribute [local instance] anyLoc

/-- **This machine collects.** -/
theorem swept : GoesK κ C.code C.base m [] (fun m' _ => ∃ ρ q p, Swept C m m' ρ q p) :=
  (coll_call (l := []) ent all at_ fin_ pg codE cod codF (by decide) (by decide +kernel) rfl).mono fun _ _ h => h.2

/-! ## What the program has then -/

theorem i1 : Isp G (mm ws) 0x2000001001 0x2000001000 true := ⟨by decide, by decide, .inl (by decide), by decide +kernel, by decide +kernel⟩
theorem i2 : Isp G (mm ws) 0x2000001019 0x2000001010 false := ⟨by decide, by decide, .inl (by decide), by decide +kernel, by decide +kernel⟩
theorem i3 : Isp G (mm ws) 0x2000001039 0x2000001030 false := ⟨by decide, by decide, .inl (by decide), by decide +kernel, by decide +kernel⟩
theorem r1 : Reach G (mm ws) (C.Kn m) 0x2000001001 := .kn (.inl ⟨10, by decide, rfl⟩)
theorem r2 : Reach G (mm ws) (C.Kn m) 0x2000001019 := by
  have := Reach.wd (i := 0) r1 i1 (by decide +kernel) (.inl rfl)
  rwa [show read64 (mm ws) (UInt64.ofNat (0x2000001000 + 8 * 0)) = 0x2000001019 by decide +kernel] at this
theorem r3 : Reach G (mm ws) (C.Kn m) 0x2000001039 := by
  have := Reach.wd (i := 3) r2 i2 (by decide +kernel) (.inr (by decide +kernel))
  rwa [show read64 (mm ws) (UInt64.ofNat (0x2000001010 + 8 * 3)) = 0x2000001039 by decide +kernel] at this
theorem ten : ∀ x k, ¬ Isp G (mm ws) 10 x k := fun x k h => by have := h.eq; have := h.src; have t : (10 : UInt64).toNat = 10 := rfl; unfold Geo.F at this; simp only [G] at this; omega

/-- **What x10, the stack, the value and the binding have become**: pointers to one cons `a`, one vector `b` and one string `s`, in the other space; the vector is still the CAR of the cons it
holds, and the string's words, which look like a pointer and a number, have not changed. -/
theorem got : GoesK κ C.code C.base m [] (fun m' _ => ∃ a b s : Nat, (G.ts ≤ a ∧ G.ts ≤ b ∧ G.ts ≤ s) ∧ (a ≠ b ∧ b ≠ s ∧ a ≠ s) ∧ m'.reg 10 = UInt64.ofNat (a + 1) ∧
    read64 m'.mem 0x7FFC736FC130 = UInt64.ofNat (b + 9) ∧ read64 m'.mem 0x10000098 = UInt64.ofNat (s + 9) ∧ read64 m'.mem 0x10100C78 = UInt64.ofNat (b + 9) ∧
    read64 m'.mem (UInt64.ofNat a) = UInt64.ofNat (b + 9) ∧ read64 m'.mem (UInt64.ofNat (a + 8)) = 10 ∧
    read64 m'.mem (UInt64.ofNat b) = 0x232 ∧ read64 m'.mem (UInt64.ofNat (b + 16)) = UInt64.ofNat (a + 1) ∧ read64 m'.mem (UInt64.ofNat (b + 24)) = UInt64.ofNat (s + 9) ∧
    read64 m'.mem (UInt64.ofNat s) = 0x231 ∧ read64 m'.mem (UInt64.ofNat (s + 16)) = 0x2000001001 ∧ read64 m'.mem (UInt64.ofNat (s + 24)) = 14 ∧ (m'.reg 24).toNat ≤ G.te ∧ m'.pc = 0x1F00000) := by
  refine swept.mono fun m' _ ⟨ρ, q, p, h⟩ => ?_
  have v := h.mv
  have w1 : szs (mm ws) 0x2000001000 true = 16 := rfl
  have w2 : szs (mm ws) 0x2000001010 false = 32 := by decide +kernel
  have w3 : szs (mm ws) 0x2000001030 false = 32 := by decide +kernel
  have o1 := v.obj _ _ _ r1 i1; have o2 := v.obj _ _ _ r2 i2; have o3 := v.obj _ _ _ r3 i3
  have p1 := of_n (v.ptr _ _ _ r1 i1).eq; have p2 := of_n (v.ptr _ _ _ r2 i2).eq; have p3 := of_n (v.ptr _ _ _ r3 i3).eq
  have j1 := v.inj _ _ _ _ _ _ r1 r2 i1 i2 (by decide); have j2 := v.inj _ _ _ _ _ _ r2 r3 i2 i3 (by decide); have j3 := v.inj _ _ _ _ _ _ r1 r3 i1 i3 (by decide)
  have P0 : m.mem = mm ws := rfl
  rw [P0] at o1 o2 o3 j1 j2 j3
  rw [w1] at o1 j1 j3; rw [w2] at o2 j1 j2; rw [w3] at o3 j2 j3
  have s2 : ∀ i, i < 4 → (Sw (mm ws) 0x2000001010 false i ↔ 2 ≤ i) := by unfold Sw; decide +kernel
  have s3 : ∀ i, i < 4 → ¬ Sw (mm ws) 0x2000001030 false i := by unfold Sw; decide +kernel
  have rt : ∀ c, c ∈ [0x7FFC736FC130, 0x10000098, 0x10100C78] → C.Pd c := fun c hc => by
    refine ⟨?_, fun i hi e => (by decide +kernel : ∀ c ∈ [0x7FFC736FC130, 0x10000098, 0x10100C78], ∀ i, i < 40 → c ≠ (C.ea i).toNat) c hc i hi e⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact dst (i := 38) (by decide)
    · exact .inr (.inr (.inl ⟨0, by decide +kernel, by decide +kernel⟩))
    · exact .inr (.inr (.inr ⟨0, by decide +kernel, by decide +kernel⟩))
  refine ⟨q 0x2000001000, q 0x2000001010, q 0x2000001030, ⟨o1.1, o2.1, o3.1⟩, ⟨by omega, by omega, by omega⟩, (h.reg 10 (by decide)).trans p1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((h.rt _ (rt _ (by decide))).trans (congrArg ρ (by decide +kernel))).trans p2
  · exact ((h.rt _ (rt _ (by decide))).trans (congrArg ρ (by decide +kernel))).trans p3
  · exact ((h.rt _ (rt _ (by decide))).trans (congrArg ρ (by decide +kernel))).trans p2
  · exact (((o1.2.2.2 0 (by decide)).1 (.inl rfl)).trans (congrArg ρ (by decide +kernel))).trans p2
  · exact (((o1.2.2.2 1 (by decide)).1 (.inl rfl)).trans (congrArg ρ (show _ = (10 : UInt64) by decide +kernel))).trans (v.non _ ten)
  · exact ((o2.2.2.2 0 (by decide)).2 fun s => absurd ((s2 0 (by decide)).mp s) (by decide)).trans (by decide +kernel)
  · exact (((o2.2.2.2 2 (by decide)).1 ((s2 2 (by decide)).mpr (by decide))).trans (congrArg ρ (by decide +kernel))).trans p1
  · exact (((o2.2.2.2 3 (by decide)).1 ((s2 3 (by decide)).mpr (by decide))).trans (congrArg ρ (by decide +kernel))).trans p3
  · exact ((o3.2.2.2 0 (by decide)).2 (s3 0 (by decide))).trans (by decide +kernel)
  · exact ((o3.2.2.2 2 (by decide)).2 (s3 2 (by decide))).trans (by decide +kernel)
  · exact ((o3.2.2.2 3 (by decide)).2 (s3 3 (by decide))).trans (by decide +kernel)
  · rw [h.x24]; exact (v.wf rfl).wf.hi
  · exact h.pc.trans (v.non _ fun x k q => by have := q.eq; have := q.src; have t : (m.reg 30).toNat = 0x1F00000 := rfl; unfold Geo.F at this; simp only [C, C0, G] at this; omega)
end A64proof.Gcr.Use
