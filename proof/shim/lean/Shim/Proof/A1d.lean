import Shim.Proof.A1c

/-! # A1, step 4: the PD loop's register steps, the patches, CR3 -/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

variable {H : Hw} {s0 s s' : S}

theorem after_store4 (s : S) (a : UInt64) (w : Nat → UInt8) (x : UInt64) :
    (s.after ((List.range 4).map fun i => (⟨a + .ofNat i, true, w i⟩ : Keyproof.Acc))).st.mem x =
      if (x - a).toNat < 4 then w (x - a).toNat else s.st.mem x := by
  unfold S.after
  simp only [List.range, List.range.loop, List.map, List.filter, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.find?]
  have e : ∀ i : Nat, i < 4 → (a + UInt64.ofNat i = x ↔ (x - a).toNat = i) := fun i hi => by
    constructor
    · rintro rfl
      have := a.toNat_lt
      rw [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
      omega
    · intro h
      have := a.toNat_lt; have := x.toNat_lt
      rw [UInt64.toNat_sub] at h
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
      omega
  have f : ∀ i : Nat, i < 4 → ((a + UInt64.ofNat i == x) = ((x - a).toNat == i)) := fun i hi => by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact e i hi
  have f0 : (a == x) = ((x - a).toNat == 0) := by rw [← f 0 (by decide)]; simp
  have f1 : (a + 1 == x) = ((x - a).toNat == 1) := f 1 (by decide)
  have f2 : (a + 2 == x) = ((x - a).toNat == 2) := f 2 (by decide)
  have f3 : (a + 3 == x) = ((x - a).toNat == 3) := f 3 (by decide)
  by_cases h0 : (x - a).toNat < 4
  · rw [if_pos h0]
    have : (x - a).toNat = 0 ∨ (x - a).toNat = 1 ∨ (x - a).toNat = 2 ∨ (x - a).toNat = 3 := by omega
    rcases this with g | g | g | g <;> simp [f0, f1, f2, f3, g]
  · rw [if_neg h0]
    have g0 : ((x - a).toNat == 0) = false := by simp; omega
    have g1 : ((x - a).toNat == 1) = false := by simp; omega
    have g2 : ((x - a).toNat == 2) = false := by simp; omega
    have g3 : ((x - a).toNat == 3) = false := by simp; omega
    simp [f0, f1, f2, f3, g0, g1, g2, g3]



theorem a1_pd_11C (hs : SF H s0) {j : Nat} (hj : j < 2048) (hI : Inv H s0 (.pd j 0x11C) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.pd j 0x120) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_011C]; exact dec_b_011C f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h7, h0, h1, -⟩ := hR
  simp (config := { decide := true }) only [if_false, if_true, Nat.add_zero] at h7 h0 h1
  exec_simp at he
  subst he
  refine inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩
    (by simp [Pt.valid, pdOffs]; omega) ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl
    (by first | exact intr_keep hs hI rfl | exact intr_keep hs hI (by simp [S.after]))
    (by first | exact df_keep hs hI rfl | exact df_keep hs hI (by simp [S.after])) (by simp [posOf])
  · show s.rip + _ = _; rw [hI.rip]; simp only [addrOf]; decide
  · intro _; simp [depthOf, S.after]; exact hI.rsp (by simp)
  · intro _ _; simp [S.after]; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp only [RegsAt]
    simp (config := { decide := true }) only [if_false, if_true, Nat.add_zero]
    refine ⟨?_, h0, h1, fun h => h.elim⟩
    rw [h7]; apply UInt64.toNat_inj.mp; simp <;> omega
  · simp (config := { decide := true }) only [memAt, phaseMem, stkAt, if_true, if_false]

theorem a1_pd_120 (hs : SF H s0) {j : Nat} (hj : j < 2048) (hI : Inv H s0 (.pd j 0x120) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.pd j 0x126) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_0120]; exact dec_b_0120 f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h7, h0, h1, -⟩ := hR
  simp (config := { decide := true }) only [if_false, if_true, Nat.add_zero] at h7 h0 h1
  exec_simp at he
  subst he
  refine inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩
    (by simp [Pt.valid, pdOffs]; omega) ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl
    (by first | exact intr_keep hs hI rfl | exact intr_keep hs hI (by simp [S.after]))
    (by first | exact df_keep hs hI rfl | exact df_keep hs hI (by simp [S.after])) (by simp [posOf])
  · show s.rip + _ = _; rw [hI.rip]; simp only [addrOf]; decide
  · intro _; simp [depthOf, S.after]; exact hI.rsp (by simp)
  · intro _ _; simp [S.after]; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp only [RegsAt]
    simp (config := { decide := true }) only [if_false, if_true, Nat.add_zero]
    have hp : 2 ^ H.cpos < 4503599627370496 := Nat.pow_lt_pow_right (by decide : 1 < 2) hs.cpos.2
    refine ⟨h7, ?_, h1, fun h => h.elim⟩
    have e1 : 227 + 2097152 * j + 2 ^ H.cpos < 2 ^ 64 := by omega
    have e2 : 227 + 2097152 * j + 2 ^ H.cpos + 2097152 < 2 ^ 64 := by omega
    rw [h0]; apply UInt64.toNat_inj.mp; simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt e1, Nat.mod_eq_of_lt e2, Nat.mod_mod]
  · simp (config := { decide := true }) only [memAt, phaseMem, stkAt, if_true, if_false]

/-- DEC ECX.  Stated, not proved: computing this instruction's flags (`Keyproof.aluVal .sub .d`) makes the kernel recurse too
deep; the fix is a lemma about INC/DEC with the width and register left abstract, then instantiated (the STOP agent's way). -/
theorem a1_pd_126 (hs : SF H s0) {j : Nat} (hj : j < 2048) (hI : Inv H s0 (.pd j 0x126) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.pd j 0x128) s' := by
  sorry

end Shim.Proof
