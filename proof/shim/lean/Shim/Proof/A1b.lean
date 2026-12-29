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

theorem secAddrs_nodup {n : Nat} (hn : n ≤ 0x1000) :
    ((List.range n).map fun j => (UInt64.ofNat (0x811000 + j))).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  refine List.pairwise_lt_range.imp_of_mem (fun {a b} ha hb hab h => ?_)
  have ha := List.mem_range.mp ha; have hb := List.mem_range.mp hb
  have := congrArg UInt64.toNat h
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The secrets page at step 3, before it is zeroed: the PSP's. -/
theorem memAt_sec_src {c : Nat} {m0 : UInt64 → UInt8} {i : Nat} (hi : i ≤ 512) {x : UInt64}
    (hx : 0x811000 ≤ x.toNat ∧ x.toNat < 0x812000) : memAt c (.sec i) m0 x = m0 x := by
  rw [memAt_of (by simp [posOf]), stkOv_out _ _ (by unfold stkTop; omega)]
  simp only [phaseMem, mS, m2, mL, m1, mT0, zr]
  rw [ovl_out (by omega), ovl_out (by omega), ovl_out (by omega)]

/-- One quadword of the secrets page copied to 0x1C000: the only load of it, each byte once. -/
theorem a1_sec (hs : SF H s0) {i : Nat} (hi : i < 512) (hI : Inv H s0 (.sec i) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.sec (i + 1)) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_0093]; exact dec_b_0093 f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h6, h7, h1⟩ := hR
  have e6 : ∀ j < 8, s.reg 6 + UInt64.ofNat j = .ofNat (0x811000 + 8 * i + j) := fun j hj => by rw [h6, u64_ofNat_add]
  have e7 : ∀ j < 8, s.reg 7 + UInt64.ofNat j = .ofNat (0x1C000 + 8 * i + j) := fun j hj => by rw [h7, u64_ofNat_add]
  have hld : ∀ j < Str.movsq.size, s.priv (s.reg 6 + .ofNat j) = true := fun j hj => by
    simp [Str.size] at hj; rw [e6 j hj]
    exact priv_stage0 hs hI (by simp [posOf]) (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega)
  have hst : ∀ j < Str.movsq.size, s.priv (s.reg 7 + .ofNat j) = true := fun j hj => by
    simp [Str.size] at hj; rw [e7 j hj]
    exact priv_low hs hI (by simp [posOf]) (by rw [UInt64.toNat_ofNat']; omega)
  rw [exec_rep _ (hI.df_false hs) (by rw [h1]; intro e; have := congrArg UInt64.toNat e; simp at this; omega)
    (fun _ => hld) hst] at he
  cases he
  have hbyte : ∀ j < 8, UInt8.ofNat (ldVal s (s.reg 6) 8 / 256 ^ j) = s0.st.mem (.ofNat (0x811000 + 8 * i + j)) := fun j hj => by
    rw [ldVal_byte _ _ hj, e6 j hj, hI.mem _ (ghcb_out (by rw [UInt64.toNat_ofNat']; unfold ghcb; omega)),
      memAt_sec_src (by omega) (by rw [UInt64.toNat_ofNat']; omega)]
  have ha : s.reg 7 = UInt64.ofNat (0x1C000 + 8 * i) := h7
  -- the record: eight loads of the secrets page, at the copy's own RIP, and eight stores to the copy
  have hrip : s.rip = .ofNat copyInsn := hI.rip
  have hnew : ∀ r ∈ (ldAcc (s.reg 6) 8 ++ stAcc (s.reg 7) 8 (ldVal s (s.reg 6) 8)).map
      (fun a => (⟨s.rip, a.addr, a.write, a.val, s.st.shared a.addr⟩ : Rec)),
      (r.write = true → r.shared = false) ∧ (r.write = false → Secret0 r.addr.toNat ∧ r.rip = .ofNat copyInsn) := by
    intro r hr
    obtain ⟨acc, hacc, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp hacc with h | h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      have hj := List.mem_range.mp hj
      refine ⟨fun h => by simp at h, fun _ => ⟨?_, hrip⟩⟩
      simp only [Secret0]; rw [e6 j hj, UInt64.toNat_ofNat']; omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      have := hst j (by simpa [Str.size] using List.mem_range.mp hj); unfold S.priv at this; simp at this; exact this.1.2
  have hsl : secLoaded (repNext s .movsq) = secAt (.sec (i + 1)) := by
    unfold secLoaded
    simp only [repNext, repVal, Str.moves, Str.size, if_true, S.set_log]
    show List.map (·.addr) (List.filter _ (s.log ++ _)) = _
    rw [List.filter_append, List.map_append]
    have h0 := hI.secLoads; unfold secLoaded at h0; rw [h0]
    rw [List.map_append, List.filter_append]
    have hl : List.filter (fun r => !r.write && decide (Secret0 r.addr.toNat))
        ((stAcc (s.reg 7) 8 (ldVal s (s.reg 6) 8)).map (fun a => (⟨s.rip, a.addr, a.write, a.val, s.st.shared a.addr⟩ : Rec))) = [] :=
      List.filter_eq_nil_iff.mpr fun r h => by
        obtain ⟨acc, hacc, rfl⟩ := List.mem_map.mp h; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hacc; simp
    have hk : List.filter (fun r => !r.write && decide (Secret0 r.addr.toNat))
        ((ldAcc (s.reg 6) 8).map (fun a => (⟨s.rip, a.addr, a.write, a.val, s.st.shared a.addr⟩ : Rec))) =
        (ldAcc (s.reg 6) 8).map (fun a => (⟨s.rip, a.addr, a.write, a.val, s.st.shared a.addr⟩ : Rec)) :=
      List.filter_eq_self.mpr fun r h => by
        obtain ⟨acc, hacc, rfl⟩ := List.mem_map.mp h; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hacc
        have hj := List.mem_range.mp hj
        simp only [Bool.not_false, Bool.true_and, Secret0]; rw [e6 j hj, UInt64.toNat_ofNat']; exact decide_eq_true (by omega)
    rw [hl, hk, List.append_nil]
    simp only [secAt, ldAcc, List.map_map]
    rw [show 8 * (i + 1) = 8 * i + 8 by omega, List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j hj; simp only [Function.comp]; rw [e6 j (List.mem_range.mp hj)]; congr 1; omega
  refine inv_secret hs hI (fun x hx => ?_) (by simp [posOf]) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ?_ ?_ hsl (by simp [Pt.valid]; omega) ?_ ?_ ?_ ?_ rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
  · simp only [repNext, repVal, Str.moves, Str.size, if_true, S.set_st]
    rw [after_loads (ldAcc_reads _ _), show stAcc (s.reg 7) 8 (ldVal s (s.reg 6) 8) =
      (List.range 8).map fun j => (⟨s.reg 7 + .ofNat j, true, UInt8.ofNat (ldVal s (s.reg 6) 8 / 256 ^ j)⟩ : Keyproof.Acc) from rfl,
      after_store8, ha,
      memAt_q8 (p := .sec i) (p' := .sec (i + 1)) (by simp [posOf]) (by simp [posOf]) rfl (UInt64.ofNat (0x1C000 + 8 * i))
        (by rw [UInt64.toNat_ofNat']; unfold stkTop; omega)
        (fun k => s0.st.mem (.ofNat (0x811000 + 8 * i + k))) (fun y => by
          simp only [phaseMem, mS]
          rw [show 8 * (i + 1) = 8 * i + 8 by omega, ovl_succ8 _ _ _ _ (by omega)]
          split
          · rw [show 0x811000 + (8 * i + (y - UInt64.ofNat (0x1C000 + 8 * i)).toNat) =
              0x811000 + 8 * i + (y - UInt64.ofNat (0x1C000 + 8 * i)).toNat by omega]
          · rfl)]
    split
    · rename_i h; exact hbyte _ h
    · exact hI.mem x hx
  · intro r hr hw hsr
    simp only [repNext, S.set_log, S.after] at hr
    rcases List.mem_append.mp hr with h | h
    · exact hI.shStores r h hw hsr
    · rw [(hnew r h).1 hw] at hsr; cases hsr
  · obtain ⟨g1, g2, g3⟩ := hI.secrets
    refine ⟨fun r hr hw _ => ?_, fun r hr hw hc => ?_, ?_⟩
    · simp only [repNext, S.set_log, S.after] at hr
      rcases List.mem_append.mp hr with h | h
      · exact g1 r h hw (by assumption)
      · exact ((hnew r h).2 hw).2
    · simp only [repNext, S.set_log, S.after] at hr
      rcases List.mem_append.mp hr with h | h
      · exact g2 r h hw hc
      · have := ((hnew r h).2 hw).1; unfold Secret0 at this; unfold CopyPage at hc; omega
    · have := hsl; unfold secLoaded at this; rw [this]; exact secAddrs_nodup (by omega)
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

theorem a1_0084 (hs : SF H s0) (hI : Inv H s0 (.main 0x84) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x89) s' := by
  rstep (fun f => by rw [code_0084]; exact dec_b_0084 f)
theorem a1_0089 (hs : SF H s0) (hI : Inv H s0 (.main 0x89) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x8E) s' := by
  rstep (fun f => by rw [code_0089]; exact dec_b_0089 f)
theorem a1_008E (hs : SF H s0) (hI : Inv H s0 (.main 0x8E) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.sec 0) s' := by
  rstep (fun f => by rw [code_008E]; exact dec_b_008E f)
theorem a1_0096 (hs : SF H s0) (hI : Inv H s0 (.main 0x96) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x9B) s' := by
  rstep (fun f => by rw [code_0096]; exact dec_b_0096 f)
theorem a1_009B (hs : SF H s0) (hI : Inv H s0 (.main 0x9B) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x9D) s' := by
  rstep (fun f => by rw [code_009B]; exact dec_b_009B f)
theorem a1_009D (hs : SF H s0) (hI : Inv H s0 (.main 0x9D) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.zsec 0) s' := by
  rstep (fun f => by rw [code_009D]; exact dec_b_009D f)
theorem a1_00A5 (hs : SF H s0) (hI : Inv H s0 (.main 0xA5) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0xAA) s' := by
  rstep (fun f => by rw [code_00A5]; exact dec_b_00A5 f)
theorem a1_00AA (hs : SF H s0) (hI : Inv H s0 (.main 0xAA) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0xAF) s' := by
  rstep (fun f => by rw [code_00AA]; exact dec_b_00AA f)
theorem a1_00AF (hs : SF H s0) (hI : Inv H s0 (.main 0xAF) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.cpuid 0) s' := by
  rstep (fun f => by rw [code_00AF]; exact dec_b_00AF f)

/-- The copy of the secrets page done: RCX 0. -/
theorem a1_sec_done (hs : SF H s0) (hI : Inv H s0 (.sec 512) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.main 0x96) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_0093]; exact dec_b_0093 f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  have h1 : s.reg 1 = 0 := hR.2.2
  rw [exec_rep_done _ (hI.df_false hs) h1] at he
  cases he
  refine inv_reg hI ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨[], by simp, by simp⟩
    rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
  · show s.rip + _ = _; rw [hI.rip]; decide
  · intro _; exact hI.rsp (by simp)
  · intro _ _; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp [RegsAt, mainRegs]

/-- The zeroing done: RCX 0. -/
theorem a1_zsec_done (hs : SF H s0) (hI : Inv H s0 (.zsec 512) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.main 0xA5) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_00A2]; exact dec_b_00A2 f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  have h1 : s.reg 1 = 0 := hR.2.2
  rw [exec_rep_done _ (hI.df_false hs) h1] at he
  cases he
  refine inv_reg hI ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨[], by simp, by simp⟩
    rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
  · show s.rip + _ = _; rw [hI.rip]; decide
  · intro _; exact hI.rsp (by simp)
  · intro _ _; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp [RegsAt, mainRegs]

/-- Before step 4's first store, the tables' place is step 1's zeros. -/
theorem mTb_zero (c : Nat) (m0 : UInt64 → UInt8) : mTb c m0 0 = m3 m0 := by
  funext x
  unfold mTb
  split
  · rename_i h
    have hw : tbWord c 0 (x.toNat / 8 * 8) = 0 := by
      unfold tbWord; split
      · simp
      · split
        · rw [if_neg (by omega)]
        · split
          · simp only; rw [if_neg (by omega)]
          · rfl
    rw [hw]
    simp only [m3, mC, m3b, mZ, m3a, mS, m2, mL, m1, mT0, zr]
    rw [ovl_out (by omega), ovl_out (by omega), ovl_out (by omega), ovl_out (by omega), ovl_in (by omega)]
    exact wb_zero _
  · rfl

/-- The copy of the CPUID page done: RCX 0. -/
theorem a1_cpuid_done (hs : SF H s0) (hI : Inv H s0 (.cpuid 512) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.main 0xB7) s' := by
  have hm : memAt H.cpos (.main 0xB7) s0.st.mem = memAt H.cpos (.cpuid 512) s0.st.mem := by
    show stkOv _ (mTb H.cpos s0.st.mem 0) = stkOv _ (mC s0.st.mem (8 * 512)); rw [mTb_zero]; rfl
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_00B4]; exact dec_b_00B4 f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  have h1 : s.reg 1 = 0 := hR.2.2
  rw [exec_rep_done _ (hI.df_false hs) h1] at he
  cases he
  refine inv_reg hI ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨[], by simp, by simp⟩
    rfl ?_ ?_ ?_ ?_ hm rfl rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
  · show s.rip + _ = _; rw [hI.rip]; decide
  · intro _; exact hI.rsp (by simp)
  · intro _ _; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp [RegsAt, mainRegs]

end Shim.Proof
