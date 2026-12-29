import Shim.Proof.A1

/-!
# A1, step 3: the secrets page copied and zeroed, the CPUID page copied

Three REP loops of 512 quadwords each.  The copy of the secrets page is the one place the shim loads it (`SecretLoads`), each
byte once (`secAt`).
-/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

variable {H : Hw} {s0 s s' : S}

/-- A quadword REP's memory: `n + 8` bytes from `a` are `f`'s, the rest as at `n`. -/
theorem ovl_succ8 (m : UInt64 → UInt8) (a n : Nat) (f : Nat → UInt8) (ha : a + n + 8 < 2 ^ 64) (x : UInt64) :
    ovl m a (n + 8) f x = if (x - .ofNat (a + n)).toNat < 8 then f (n + (x - .ofNat (a + n)).toNat) else ovl m a n f x := by
  have hb : (UInt64.ofNat (a + n)).toNat = a + n := by rw [UInt64.toNat_ofNat']; omega
  by_cases h : (x - UInt64.ofNat (a + n)).toNat < 8
  · rw [if_pos h]
    have h' := (sub_toNat_lt (by rw [hb]; omega)).mp h
    rw [hb] at h'
    rw [sub_toNat_eq (by rw [hb]; omega), hb]
    unfold ovl; rw [if_pos (by omega)]; congr 1; omega
  · rw [if_neg h]
    have h' : ¬ (a + n ≤ x.toNat ∧ x.toNat < a + n + 8) := by rw [← hb]; exact fun g => h ((sub_toNat_lt (by rw [hb]; omega)).mpr g)
    unfold ovl
    by_cases g : a ≤ x.toNat ∧ x.toNat < a + n
    · rw [if_pos (by omega), if_pos g]
    · rw [if_neg (by omega), if_neg g]

/-- Memory at a step of a quadword REP: the eight bytes at `a`, the rest as before; with the same stack words. -/
theorem memAt_q8 {c : Nat} {m0 : UInt64 → UInt8} {p p' : Pt} (h1 : posOf p ≤ 0x1DA) (h2 : posOf p' ≤ 0x1DA)
    (hw : stkAt p' = stkAt p) (a : UInt64) (ha : a.toNat + 8 ≤ stkTop - 24) (g : Nat → UInt8)
    (hph : ∀ x : UInt64, phaseMem c m0 p' x = if (x - a).toNat < 8 then g (x - a).toNat else phaseMem c m0 p x) (x : UInt64) :
    memAt c p' m0 x = if (x - a).toNat < 8 then g (x - a).toNat else memAt c p m0 x := by
  rw [memAt_of h2, memAt_of h1, hw]
  by_cases gx : x.toNat < stkTop - 24 ∨ stkTop ≤ x.toNat
  · rw [stkOv_out _ _ gx, stkOv_out _ _ gx]; exact hph x
  · have hn : ¬ (x - a).toNat < 8 := fun h => by
      have := (sub_toNat_lt (by unfold stkTop at ha; omega)).mp h; omega
    rw [if_neg hn]; exact stkOv_in _ _ _ (by omega)

/-- One quadword of the CPUID page copied to 0x1E000. -/
theorem a1_cpuid (hs : SF H s0) {i : Nat} (hi : i < 512) (hI : Inv H s0 (.cpuid i) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.cpuid (i + 1)) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_00B4]; exact dec_b_00B4 f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h6, h7, h1⟩ := hR
  have e6 : ∀ j < 8, s.reg 6 + UInt64.ofNat j = .ofNat (0x810000 + 8 * i + j) := fun j hj => by rw [h6, u64_ofNat_add]
  have e7 : ∀ j < 8, s.reg 7 + UInt64.ofNat j = .ofNat (0x1E000 + 8 * i + j) := fun j hj => by rw [h7, u64_ofNat_add]
  have hld : ∀ j < Str.movsq.size, s.priv (s.reg 6 + .ofNat j) = true := fun j hj => by
    simp [Str.size] at hj; rw [e6 j hj]
    exact priv_stage0 hs hI (by simp [posOf]) (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega)
  have hst : ∀ j < Str.movsq.size, s.priv (s.reg 7 + .ofNat j) = true := fun j hj => by
    simp [Str.size] at hj; rw [e7 j hj]
    exact priv_low hs hI (by simp [posOf]) (by rw [UInt64.toNat_ofNat']; omega)
  rw [exec_rep _ (hI.df_false hs) (by rw [h1]; intro e; have := congrArg UInt64.toNat e; simp at this; omega)
    (fun _ => hld) hst] at he
  cases he
  have hbyte : ∀ j < 8, UInt8.ofNat (ldVal s (s.reg 6) 8 / 256 ^ j) = s0.st.mem (.ofNat (0x810000 + 8 * i + j)) := fun j hj => by
    rw [ldVal_byte _ _ hj, e6 j hj, hI.mem _ (ghcb_out (by rw [UInt64.toNat_ofNat']; unfold ghcb; omega)),
      memAt_q (by unfold Quiet; rw [UInt64.toNat_ofNat']; omega) hI.valid (by simp [posOf])]
  have ha : s.reg 7 = UInt64.ofNat (0x1E000 + 8 * i) := h7
  refine inv_store hs hI (fun x hx => ?_) (by simp [posOf]) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, fun r hr => ?_⟩ (by simp [Pt.valid]; omega) ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl)
    (by simp [posOf])
  · simp only [repNext, repVal, Str.moves, Str.size, if_true, S.set_st]
    rw [after_loads (ldAcc_reads _ _), show stAcc (s.reg 7) 8 (ldVal s (s.reg 6) 8) =
      (List.range 8).map fun j => (⟨s.reg 7 + .ofNat j, true, UInt8.ofNat (ldVal s (s.reg 6) 8 / 256 ^ j)⟩ : Keyproof.Acc) from rfl,
      after_store8, ha,
      memAt_q8 (p := .cpuid i) (p' := .cpuid (i + 1)) (by simp [posOf]) (by simp [posOf]) rfl (UInt64.ofNat (0x1E000 + 8 * i)) (by rw [UInt64.toNat_ofNat']; unfold stkTop; omega)
        (fun k => s0.st.mem (.ofNat (0x810000 + 8 * i + k))) (fun y => by
          simp only [phaseMem, mC]
          rw [show 8 * (i + 1) = 8 * i + 8 by omega, ovl_succ8 _ _ _ _ (by omega), show 0x1E000 + 8 * i = 0x1E000 + 8 * i from rfl]
          split
          · rw [show 0x810000 + (8 * i + (y - UInt64.ofNat (0x1E000 + 8 * i)).toNat) =
              0x810000 + 8 * i + (y - UInt64.ofNat (0x1E000 + 8 * i)).toNat by omega]
          · rfl)]
    split
    · rename_i h; exact hbyte _ h
    · exact hI.mem x hx
  · obtain ⟨acc, hacc, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp hacc with h | h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      have hj : j < 8 := by have := List.mem_range.mp hj; simpa [Str.size] using this
      refine ⟨fun h => by simp at h, fun _ => ?_⟩
      simp only [Secret0, CopyPage]; rw [e6 j hj, UInt64.toNat_ofNat']; omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      have := hst j (List.mem_range.mp hj); unfold S.priv at this; simp at this; exact this.1.2
  · simp only [repNext, S.set_rip, S.after_rip]; exact hI.rip
  · intro _; simp [repNext, depthOf]; exact hI.rsp (by simp)
  · intro _ _; simp [repNext]; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp only [RegsAt, repNext, S.set, Str.size, Str.moves, if_true, S.after_reg]
    simp only [h6, h7, h1]
    simp (config := { decide := true }) only [if_false, if_true]
    refine ⟨?_, ?_, ?_⟩
    · rw [u64_ofNat_add]; congr 1
    · rw [u64_ofNat_add]; congr 1
    · apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat']; simp; omega)]
      simp only [UInt64.toNat_ofNat', UInt64.toNat_one]; omega

/-- One quadword of the original secrets page zeroed. -/
theorem a1_zsec (hs : SF H s0) {i : Nat} (hi : i < 512) (hI : Inv H s0 (.zsec i) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.zsec (i + 1)) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_00A2]; exact dec_b_00A2 f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h7, h0, h1⟩ := hR
  have e7 : ∀ j < 8, s.reg 7 + UInt64.ofNat j = .ofNat (0x811000 + 8 * i + j) := fun j hj => by rw [h7, u64_ofNat_add]
  have hst : ∀ j < Str.stosq.size, s.priv (s.reg 7 + .ofNat j) = true := fun j hj => by
    simp [Str.size] at hj; rw [e7 j hj]
    exact priv_stage0 hs hI (by simp [posOf]) (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega)
  rw [exec_rep _ (hI.df_false hs) (by rw [h1]; intro e; have := congrArg UInt64.toNat e; simp at this; omega)
    (fun h => by simp [Str.moves] at h) hst] at he
  cases he
  have ha : s.reg 7 = UInt64.ofNat (0x811000 + 8 * i) := h7
  refine inv_store hs hI (fun x hx => ?_) (by simp [posOf]) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, fun r hr => ?_⟩ (by simp [Pt.valid]; omega) ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl)
    (by simp [posOf])
  · simp only [repNext, repVal, Str.moves, Str.size, Bool.false_eq_true, if_false, S.set_st, List.nil_append, h0]
    rw [show stAcc (s.reg 7) 8 ((0 : UInt64).toNat % 256 ^ 8) =
      (List.range 8).map fun j => (⟨s.reg 7 + .ofNat j, true, (fun _ => (0 : UInt8)) j⟩ : Keyproof.Acc) from rfl,
      after_store8, ha,
      memAt_q8 (p := .zsec i) (p' := .zsec (i + 1)) (by simp [posOf]) (by simp [posOf]) rfl (UInt64.ofNat (0x811000 + 8 * i))
        (by rw [UInt64.toNat_ofNat']; unfold stkTop; omega) (fun _ => 0) (fun y => by
          simp only [phaseMem, mZ, zr]
          rw [show 8 * (i + 1) = 8 * i + 8 by omega, ovl_succ8 _ _ _ _ (by omega)])]
    split
    · rfl
    · exact hI.mem x hx
  · obtain ⟨acc, hacc, rfl⟩ := List.mem_map.mp hr
    simp only [List.nil_append] at hacc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hacc
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    have := hst j (List.mem_range.mp hj); unfold S.priv at this; simp at this; exact this.1.2
  · simp only [repNext, S.set_rip, S.after_rip]; exact hI.rip
  · intro _; simp [repNext, depthOf]; exact hI.rsp (by simp)
  · intro _ _; simp [repNext]; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp only [RegsAt, repNext, S.set, Str.size, Str.moves, S.after_reg]
    simp only [h7, h0, h1]
    simp (config := { decide := true }) only [if_false, if_true, Bool.false_eq_true]
    refine ⟨?_, trivial, ?_⟩
    · rw [u64_ofNat_add]; congr 1
    · apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat']; simp; omega)]
      simp only [UInt64.toNat_ofNat', UInt64.toNat_one]; omega

end Shim.Proof
