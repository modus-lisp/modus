import Shim.Proof.A1d

/-! # A1, step 4: the PD loop's DEC ECX and JNZ

DEC's flags are left as they come (`x_incdec`): only ZF is named, and only that the result's being zero is what it says. -/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

/-- INC/DEC of a register (not a byte one): the register, and flags whose ZF is the result's being zero. -/
theorem x_incdec {H : Hw} {s : S} {next : UInt64} (inc : Bool) (w : Keyproof.W) (d : Nat) (hw : w ≠ .b) :
    ∃ f : Keyproof.Flags,
      f.zf = decide ((if inc then ((s.reg d).toNat % Keyproof.mask w + 1) % Keyproof.mask w
          else ((s.reg d).toNat % Keyproof.mask w + Keyproof.mask w - 1) % Keyproof.mask w) = 0) ∧
      exec H next s (.k (.incdec inc w (.reg d))) =
        some { (s.after []) with rip := next, fl := f, reg := fun q => if q = d then .ofNat ((if inc then ((s.reg d).toNat % Keyproof.mask w + 1) % Keyproof.mask w
            else ((s.reg d).toNat % Keyproof.mask w + Keyproof.mask w - 1) % Keyproof.mask w) % Keyproof.mask w) else s.reg q } := by
  cases inc
  · refine ⟨{ (Keyproof.aluVal .sub w ((s.reg d).toNat % Keyproof.mask w) 1 false).2 with cf := s.fl.cf }, ?_, ?_⟩
    · simp only [Keyproof.aluVal, Keyproof.szp]; rfl
    · simp only [exec, isSse, Bool.false_and, Bool.false_eq_true, ite_false, Keyproof.exec, Keyproof.C.get, S.kc,
        Option.bind_eq_bind, Option.bind_some, Keyproof.C.put, hw, Keyproof.C.flags, Keyproof.C.set]
      rfl
  · refine ⟨{ (Keyproof.aluVal .add w ((s.reg d).toNat % Keyproof.mask w) 1 false).2 with cf := s.fl.cf }, ?_, ?_⟩
    · simp only [Keyproof.aluVal, Keyproof.szp]; rfl
    · simp only [exec, isSse, Bool.false_and, Bool.false_eq_true, ite_false, Keyproof.exec, Keyproof.C.get, S.kc,
        Option.bind_eq_bind, Option.bind_some, Keyproof.C.put, hw, Keyproof.C.flags, Keyproof.C.set]
      rfl

/-- DEC ECX of a count `n` with `1 ≤ n < 2^32`: `n - 1`, and ZF whether that is 0. -/
theorem x_dec32 {H : Hw} {s : S} {next : UInt64} {n : Nat} (h1 : s.reg 1 = .ofNat n) (hn : 1 ≤ n ∧ n < 2 ^ 32) :
    ∃ f : Keyproof.Flags, f.zf = decide (n - 1 = 0) ∧
      exec H next s (.k (.incdec false .d (.reg 1))) =
        some { (s.after []) with rip := next, fl := f, reg := fun q => if q = 1 then .ofNat (n - 1) else s.reg q } := by
  obtain ⟨f, hf, hx⟩ := x_incdec (H := H) (s := s) (next := next) false .d 1 (by decide)
  have e : ((s.reg 1).toNat % Keyproof.mask .d + Keyproof.mask .d - 1) % Keyproof.mask .d = n - 1 := by
    rw [h1, UInt64.toNat_ofNat']; simp only [Keyproof.mask, Keyproof.W.bits]; omega
  refine ⟨f, ?_, ?_⟩
  · rw [hf]; simp only [Bool.false_eq_true, ite_false]; rw [e]
  · rw [hx]; simp only [Bool.false_eq_true, ite_false]; rw [e, Nat.mod_eq_of_lt (by simp only [Keyproof.mask, Keyproof.W.bits]; omega)]

variable {H : Hw} {s0 s s' : S}

/-- The PD loop's DEC ECX. -/
theorem a1_pd_126 (hs : SF H s0) {j : Nat} (hj : j < 2048) (hI : Inv H s0 (.pd j 0x126) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.pd j 0x128) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_0126]; exact dec_b_0126 f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h7, h0, h1, -⟩ := hR
  simp (config := { decide := true }) only [if_false, if_true, Nat.add_zero, Nat.sub_zero] at h7 h0 h1
  obtain ⟨f, hf, hx⟩ := x_dec32 (H := H) (s := s) (next := s.rip + .ofNat 2) h1 (by omega)
  rw [hx] at he
  cases he
  refine inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩
    (by simp [Pt.valid, pdOffs]; omega) ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl
    (intr_keep hs hI (by simp [S.after])) (df_keep hs hI (by simp [S.after])) (by simp [posOf])
  · show s.rip + _ = _; rw [hI.rip]; simp only [addrOf]; decide
  · intro _; simp [depthOf, S.after]; exact hI.rsp (by simp)
  · intro _ _; simp [S.after]; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp only [RegsAt]
    simp (config := { decide := true }) only [if_false, if_true, Nat.add_zero, Nat.sub_zero]
    refine ⟨?_, ?_, ?_, fun _ => ?_⟩
    · exact h7
    · exact h0
    · trivial
    · rw [hf]; simp only [decide_eq_decide]; omega
  · simp (config := { decide := true }) only [memAt, phaseMem, stkAt, if_true, if_false]

/-- The PD loop's JNZ: the next entry, or out of the loop after the last. -/
theorem a1_pd_128 (hs : SF H s0) {j : Nat} (hj : j < 2048) (hI : Inv H s0 (.pd j 0x128) s) (hk : Known H (.run s) (.run s')) :
    (j + 1 < 2048 ∧ Inv H s0 (.pd (j + 1) 0x119) s') ∨ (j + 1 = 2048 ∧ Inv H s0 (.main 0x12E) s') := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_0128]; exact dec_b_0128 f)
  have he := known_exec hd (by intro q; simp) hk
  exec_simp at he
  subst he
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h7, h0, h1, hz⟩ := hR
  simp (config := { decide := true }) only [if_false, if_true] at h7 h0 h1
  have hz := hz trivial
  have hc : Keyproof.cond s.fl 5 = !decide (j + 1 = 2048) := by
    simp only [Keyproof.cond]; rw [hz]; rfl
  by_cases hl : j + 1 = 2048
  · right
    refine ⟨hl, inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩ rfl ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl
      rfl (intr_keep hs hI (by simp [S.after])) (df_keep hs hI (by simp [S.after])) (by simp [posOf])⟩
    · simp only [hc, hl, decide_true, Bool.not_true]; simp; rw [hI.rip]; simp only [addrOf]; rw [show (6 : UInt64) = UInt64.ofNat 6 from rfl, u64_ofNat_add]
    · intro _; simp [depthOf, S.after]; exact hI.rsp (by simp)
    · intro _ _; simp [S.after]; exact hI.r15 (by simp [posOf]) (by simp [posOf])
    · simp [RegsAt, mainRegs]
    · simp only [memAt, phaseMem, stkAt, mainMem]
      simp (config := { decide := true }) only [if_true, if_false]
      rw [show 5 + j + 1 = 2053 by omega]
  · left
    refine ⟨by omega, inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩
      (by simp [Pt.valid, pdOffs]; omega) ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl
      rfl (intr_keep hs hI (by simp [S.after])) (df_keep hs hI (by simp [S.after])) (by simp [posOf])⟩
    · simp only [hc, hl, decide_false, Bool.not_false]; simp [addrOf]; rfl
    · intro _; simp [depthOf, S.after]; exact hI.rsp (by simp)
    · intro _ _; simp [S.after]; exact hI.r15 (by simp [posOf]) (by simp [posOf])
    · simp only [RegsAt]
      simp (config := { decide := true }) only [if_false, if_true, Nat.add_zero]
      refine ⟨?_, ?_, ?_, fun h => absurd h (by decide)⟩
      · rw [h7]; congr 1
      · rw [h0]; congr 1; omega
      · rw [h1]; congr 1
    · simp only [memAt, phaseMem, stkAt]
      simp (config := { decide := true }) only [if_true, if_false, Nat.add_zero]
      rw [show 5 + (j + 1) = 5 + j + 1 by omega]

end Shim.Proof
