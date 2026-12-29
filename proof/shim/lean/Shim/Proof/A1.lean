import Shim.Proof.Rep
import Shim.Proof.Bits

/-!
# A1: steps 0 to 4, instruction by instruction

`a1_XXXX`: at the point of the instruction at blob offset XXXX, its rule goes to the next point.
-/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

variable {H : Hw} {s0 s s' : S}

theorem a1_0000 (hs : SF H s0) (hI : Inv H s0 (.main 0) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x5) s' := by
  rstep (fun f => by rw [code_0000]; exact dec_b_0000 f)
theorem a1_0005 (hs : SF H s0) (hI : Inv H s0 (.main 0x5) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x6) s' := by
  rstep (fun f => by rw [code_0005]; exact dec_b_0005 f)
theorem a1_0006 (hs : SF H s0) (hI : Inv H s0 (.main 0x6) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x7) s' := by
  rstep (fun f => by rw [code_0006]; exact dec_b_0006 f)

/-- R15 from the hand-off: the C-bit. -/
theorem a1_0007 (hs : SF H s0) (hI : Inv H s0 (.main 0x7) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0xB) s' := by
  have hd := decode_main hs hI (by decide) hI.rip (by decide) (fun f => by rw [code_0007]; exact dec_b_0007 f)
  have he := known_exec hd (by intro q; simp) hk
  have h7 : s.reg 7 = .ofNat Stage0.handoffAt := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
  have hea : ∀ next : UInt64, Keyproof.C.ea { rip := next, reg := s.reg, xmm := s.xmm, fl := s.fl, mem := s.see, ok := s.ok } next
      { base := some 7, index := none, disp := 16, rel := false } = .ofNat (Stage0.handoffAt + 16) := by
    intro next; simp [Keyproof.C.ea, h7]
  have hp : ∀ i < 8, s.priv (UInt64.ofNat (Stage0.handoffAt + 16) + .ofNat i) = true := fun i hi =>
    priv_stage0 hs hI (by decide) (by rw [u64_ofNat_add, UInt64.toNat_ofNat']; unfold Stage0.handoffAt; omega)
      (by rw [u64_ofNat_add, UInt64.toNat_ofNat']; unfold Stage0.handoffAt; omega)
  exec_simp at he
  rw [hea, ld_priv rfl rfl hp] at he
  simp at he
  subst he
  have hv : (List.range 8).foldr (fun i acc => (s.st.mem (UInt64.ofNat Stage0.handoffAt + 16 + UInt64.ofNat i)).toNat + 256 * acc) 0
      = 2 ^ H.cpos := by
    rw [show UInt64.ofNat Stage0.handoffAt + 16 = UInt64.ofNat (Stage0.handoffAt + 16) from rfl]
    rw [foldr_congr (g := fun i acc => (s0.st.mem (UInt64.ofNat (Stage0.handoffAt + 16) + UInt64.ofNat i)).toNat + 256 * acc)
      (fun i hi acc => by
        have hi := List.mem_range.mp hi
        rw [u64_ofNat_add]
        have hx : (UInt64.ofNat (Stage0.handoffAt + 16 + i)).toNat = Stage0.handoffAt + 16 + i := by
          rw [UInt64.toNat_ofNat']; unfold Stage0.handoffAt; omega
        rw [hI.mem _ (ghcb_out (by rw [hx]; unfold ghcb Stage0.handoffAt; omega)),
          memAt_q (by unfold Quiet; rw [hx]; unfold Stage0.handoffAt; omega) hI.valid (by decide)])]
    rw [fold_word, hs.handoff 2 (by decide)]; rfl
  rw [hv] at hk ⊢
  refine inv_reg hI ⟨by funext x; dsimp only; exact S.after_mem_off (fun a ha hw => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; cases hw), rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, fun r hr => ?_⟩ rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl)
    (by simp [posOf])
  · simp at hr; obtain ⟨i, hi, rfl⟩ := hr
    have hx : (UInt64.ofNat Stage0.handoffAt + 16 + UInt64.ofNat i).toNat = Stage0.handoffAt + 16 + i := by
      rw [show UInt64.ofNat Stage0.handoffAt + 16 = UInt64.ofNat (Stage0.handoffAt + 16) from rfl, u64_ofNat_add, UInt64.toNat_ofNat']
      unfold Stage0.handoffAt; omega
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [Secret0, CopyPage] <;> rw [hx] <;> unfold Stage0.handoffAt <;> omega
  · show s.rip + 4 = _; rw [hI.rip]; decide
  · intro _; simp; exact hI.rsp (by simp)
  · intro _ _; simp [cbit]
    have : 2 ^ H.cpos < 18446744073709551616 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by have h := hs.cpos; omega : H.cpos < 64)
    rw [Nat.mod_eq_of_lt this]
  · simp [RegsAt, mainRegs]

theorem a1_000B (hs : SF H s0) (hI : Inv H s0 (.main 0xB) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0xE) s' := by
  rstep (fun f => by rw [code_000B]; exact dec_b_000B f)
  have := hI.cr0; simp [posOf] at this; exact this
theorem a1_000E (hs : SF H s0) (hI : Inv H s0 (.main 0xE) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x11) s' := by
  rstep (fun f => by rw [code_000E]; exact dec_b_000E f)
  exact and32 hs.cr0 _ (by decide)
theorem a1_0011 (hs : SF H s0) (hI : Inv H s0 (.main 0x11) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x14) s' := by
  rstep (fun f => by rw [code_0011]; exact dec_b_0011 f)
  rw [show s0.cr0.toNat &&& 4294967283 = (s0.cr0 &&& 4294967283).toNat by rw [UInt64.toNat_and]; rfl]
  exact or32 (and_lt32 hs.cr0 _) _ (by decide)

/-- MOV CR0, RAX: SSE's MP set, EM and TS clear. -/
theorem a1_0014 (hs : SF H s0) (hI : Inv H s0 (.main 0x14) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x17) s' := by
  have hd := decode_main hs hI (by decide) hI.rip (by decide) (fun f => by rw [code_0014]; exact dec_b_0014 f)
  have he := known_exec hd (by intro q; simp) hk
  have hR : s.reg 0 = (s0.cr0 &&& 0xFFFFFFF3) ||| 2 := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
  have hc : s.cr0 = s0.cr0 := by have := hI.cr0; simp [posOf] at this; exact this
  simp only [exec, hR, hc, cr0x hs.cr0, and_self, if_true, Option.some.injEq] at he
  subst he
  refine inv_cr04 hI ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨[], by simp, by simp⟩
    rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl)
    (by simp [posOf])
  · simp [posOf]; exact cr0y hs.cr0
  · have := hI.cr4; simp [posOf] at this ⊢; exact this
  · show s.rip + _ = _; rw [hI.rip]; decide
  · intro _; exact hI.rsp (by simp)
  · intro _ _; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp [RegsAt, mainRegs]

theorem a1_0017 (hs : SF H s0) (hI : Inv H s0 (.main 0x17) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x1A) s' := by
  rstep (fun f => by rw [code_0017]; exact dec_b_0017 f)
  have := hI.cr4; simp [posOf] at this; exact this
theorem a1_001A (hs : SF H s0) (hI : Inv H s0 (.main 0x1A) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x1F) s' := by
  rstep (fun f => by rw [code_001A]; exact dec_b_001A f)
  rw [Nat.mod_eq_of_lt hs.cr4, UInt64.ofNat_toNat]

/-- MOV CR4, RAX: OSFXSR and OSXMMEXCPT set. -/
theorem a1_001F (hs : SF H s0) (hI : Inv H s0 (.main 0x1F) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x22) s' := by
  have hd := decode_main hs hI (by decide) hI.rip (by decide) (fun f => by rw [code_001F]; exact dec_b_001F f)
  have he := known_exec hd (by intro q; simp) hk
  have hR : s.reg 0 = s0.cr4 ||| 0x600 := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
  have hc : s.cr4 = s0.cr4 := by have := hI.cr4; simp [posOf] at this; exact this
  simp (config := { decide := true }) only [exec, hR, hc, cr4x, and_self, if_true, if_false, false_and, Option.some.injEq] at he
  subst he
  refine inv_cr04 hI ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨[], by simp, by simp⟩
    rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
  · have := hI.cr0; simp [posOf] at this ⊢; exact this
  · simp [posOf]
  · show s.rip + _ = _; rw [hI.rip]; decide
  · intro _; exact hI.rsp (by simp)
  · intro _ _; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp [RegsAt, mainRegs]
theorem a1_0022 (hs : SF H s0) (hI : Inv H s0 (.main 0x22) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x25) s' := by
  rstep (fun f => by rw [code_0022]; exact dec_b_0022 f)
theorem a1_0025 (hs : SF H s0) (hI : Inv H s0 (.main 0x25) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x2B) s' := by
  rstep (fun f => by rw [code_0025]; exact dec_b_0025 f)

/-- CALL TAKE, for low RAM. -/
theorem a1_002B (hs : SF H s0) (hI : Inv H s0 (.main 0x2B) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.take .low 0 0x1DC) s' := by
  have hd := decode_main hs hI (by decide) hI.rip (by decide) (fun f => by rw [code_002B]; exact dec_b_002B f)
  have he := known_exec hd (by intro q; simp) hk
  have h4 : s.reg 4 = 0x1010000 := hI.rsp (by simp)
  have hrip : s.rip = .ofNat (blobAt + 0x2B) := hI.rip
  have ea : ∀ i < 8, (s.reg 4 - 8 + UInt64.ofNat i).toNat = 0x100FFF8 + i := fun i hi => by
    rw [h4]; simp; omega
  have hp : ∀ i < 8, s.priv (s.reg 4 - 8 + .ofNat i) = true := fun i hi =>
    priv_blob hs hI (by rw [ea i hi]; unfold blobAt; omega) (by rw [ea i hi]; unfold blobAt; omega)
  exec_simp at he
  rw [st_some (fun i hi => ⟨ok_priv (hp i hi), by rw [ea i hi]; unfold Keyproof.codePage; omega⟩)] at he
  simp at he
  subst he
  have hripn : s.rip.toNat = blobAt + 0x2B := by rw [hrip, UInt64.toNat_ofNat']; unfold blobAt; omega
  have ha : s.reg 4 - 8 = UInt64.ofNat (stkTop - 8) := by rw [h4]; rfl
  have hz : zr s0.st.mem 0 0 = s0.st.mem := by funext x; unfold zr ovl; rw [if_neg (by omega)]
  refine inv_store hs hI (fun x hx => ?_) (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, fun r hr => ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf, TakeC.at])
  · rw [after_store8, ha, show memAt H.cpos (.take .low 0 0x1DC) s0.st.mem = stkOv (blobAt + 0x30, 0, 0) (zr s0.st.mem 0 0) from rfl,
      hz, stkOv_w1 0, hripn]
    split
    · rfl
    · rw [hI.mem x hx]; rfl
  · simp at hr; obtain ⟨i, hi, rfl⟩ := hr
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    rw [ha]; simp only
    have : s.st.shared (UInt64.ofNat (stkTop - 8) + UInt64.ofNat i) = false := by
      have := hp i hi; rw [ha] at this; unfold S.priv at this; simp at this; exact this.1.2
    exact this
  · rfl
  · intro _; simp [depthOf, h4]; rfl
  · intro _ _; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp [RegsAt, TakeC.lo, TakeC.hi]
    have := hI.regs; simp [RegsAt, mainRegs, TakeC.lo, TakeC.hi] at this; exact this
  · funext g; simp [rmpAt, vAt, takes, TakeC.rank]

theorem a1_0030 (hs : SF H s0) (hI : Inv H s0 (.main 0x30) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x35) s' := by
  rstep (fun f => by rw [code_0030]; exact dec_b_0030 f)
theorem a1_0035 (hs : SF H s0) (hI : Inv H s0 (.main 0x35) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x3A) s' := by
  rstep (fun f => by rw [code_0035]; exact dec_b_0035 f)
theorem a1_003A (hs : SF H s0) (hI : Inv H s0 (.main 0x3A) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.low 0) s' := by
  rstep (fun f => by rw [code_003A]; exact dec_b_003A f)

theorem stkOv_upd (w : Nat × Nat × Nat) (m : UInt64 → UInt8) (a : UInt64) (b : UInt8) (ha : a.toNat < stkTop - 24 ∨ stkTop ≤ a.toNat)
    (x : UInt64) : stkOv w (fun y => if y = a then b else m y) x = if x = a then b else stkOv w m x := by
  by_cases h : x = a
  · subst h
    have n1 : ¬ (stkTop - 24 ≤ x.toNat ∧ x.toNat < stkTop - 24 + 8) := by unfold stkTop at *; omega
    have n2 : ¬ (stkTop - 16 ≤ x.toNat ∧ x.toNat < stkTop - 16 + 8) := by unfold stkTop at *; omega
    have n3 : ¬ (stkTop - 8 ≤ x.toNat ∧ x.toNat < stkTop - 8 + 8) := by unfold stkTop at *; omega
    simp only [stkOv, ovl, n1, n2, n3, if_false, if_true]
  · simp only [stkOv, ovl, if_neg h]

theorem mL_succ (m0 : UInt64 → UInt8) (i : Nat) (hi : i < 0xA000) :
    mL m0 (i + 1) = fun y => if y = .ofNat (0x18000 + i) then Bytes.byte (0x1000 + i) else mL m0 i y := by
  funext y
  unfold mL ovl
  by_cases h : y = .ofNat (0x18000 + i)
  · subst h; rw [if_pos rfl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), if_pos (by omega), show 0x18000 + i - 0x18000 = i by omega]
  · rw [if_neg h]
    have : y.toNat ≠ 0x18000 + i := fun e => h (by apply UInt64.toNat_inj.mp; rw [e, UInt64.toNat_ofNat']; omega)
    by_cases g : 0x18000 ≤ y.toNat ∧ y.toNat < 0x18000 + i
    · rw [if_pos (by omega), if_pos g]
    · rw [if_neg (by omega), if_neg g]

theorem memAt_low_succ (c : Nat) (m0 : UInt64 → UInt8) (i : Nat) (hi : i < 0xA000) (x : UInt64) :
    memAt c (.low (i + 1)) m0 x = if x = .ofNat (0x18000 + i) then Bytes.byte (0x1000 + i) else memAt c (.low i) m0 x := by
  rw [memAt_of (by simp [posOf]), memAt_of (by simp [posOf])]
  simp only [stkAt, phaseMem]
  rw [mL_succ _ _ hi, stkOv_upd _ _ _ _ (by rw [UInt64.toNat_ofNat']; unfold stkTop; omega)]

/-- One byte of LOW-IMAGE copied. -/
theorem a1_low (hs : SF H s0) {i : Nat} (hi : i < 0xA000) (hI : Inv H s0 (.low i) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.low (i + 1)) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_003F]; exact dec_b_003F f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h6, h7, h1⟩ := hR
  have e6 : (s.reg 6 + UInt64.ofNat 0).toNat = blobAt + 0x1000 + i := by
    rw [h6, u64_ofNat_add, UInt64.toNat_ofNat']; unfold blobAt; omega
  have e7 : (s.reg 7 + UInt64.ofNat 0).toNat = 0x18000 + i := by rw [h7, u64_ofNat_add, UInt64.toNat_ofNat']; omega
  have hld : ∀ j < Str.movsb.size, s.priv (s.reg 6 + .ofNat j) = true := fun j hj => by
    have : j = 0 := by simp [Str.size] at hj; omega
    subst this; exact priv_blob hs hI (by rw [e6]; omega) (by rw [e6]; unfold blobAt; omega)
  have hst : ∀ j < Str.movsb.size, s.priv (s.reg 7 + .ofNat j) = true := fun j hj => by
    have : j = 0 := by simp [Str.size] at hj; omega
    subst this; exact priv_low hs hI (by simp [posOf]) (by rw [e7]; omega)
  rw [exec_rep _ (hI.df_false hs) (by rw [h1]; intro e; have := congrArg UInt64.toNat e; simp at this; omega)
    (fun _ => hld) hst] at he
  cases he
  have hv : ldVal s (s.reg 6) 1 = (Bytes.byte (0x1000 + i)).toNat := by
    unfold ldVal; simp only [List.range, List.range.loop, List.foldr, Nat.mul_zero, Nat.add_zero]
    have hx : s.reg 6 + UInt64.ofNat 0 = .ofNat (blobAt + (0x1000 + i)) := by
      apply UInt64.toNat_inj.mp; rw [e6, UInt64.toNat_ofNat']; unfold blobAt; omega
    rw [hx, hI.mem _ (ghcb_out (by rw [UInt64.toNat_ofNat']; unfold ghcb blobAt; omega)),
      memAt_q (by unfold Quiet; rw [UInt64.toNat_ofNat']; unfold blobAt stkTop; omega) hI.valid (by simp [posOf]),
      hs.blob _ (by omega)]
  refine inv_store hs hI (fun x hx => ?_) (by simp [posOf]) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, fun r hr => ?_⟩ (by simp [Pt.valid]; omega) ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl)
    (by simp [posOf])
  · simp only [repNext, repVal, Str.moves, Str.size, if_true, S.set_st]
    rw [after_loads (ldAcc_reads _ _), after_store1, memAt_low_succ _ _ _ hi, hv, UInt8.ofNat_toNat]
    have h7' : s.reg 7 = UInt64.ofNat (0x18000 + i) := h7
    rw [h7']
    split
    · rfl
    · exact hI.mem x hx
  · obtain ⟨acc, hacc, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp hacc with h | h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      have : j = 0 := by simp [Str.size] at hj; omega
      subst this
      refine ⟨fun h => by simp at h, fun _ => ?_⟩
      simp only [Secret0, CopyPage]; rw [e6]; unfold blobAt; omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      have := hst j (List.mem_range.mp hj); unfold S.priv at this; simp at this; exact this.1.2
  · simp only [repNext, S.set_rip, S.after_rip]; exact hI.rip
  · intro _; simp [repNext, depthOf]; exact hI.rsp (by simp)
  · intro _ _; simp [repNext]; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp [RegsAt, repNext, h6, h7, h1, Str.size, Str.moves]
    refine ⟨?_, ?_, ?_⟩ <;> apply UInt64.toNat_inj.mp <;>
      simp only [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_one, blobAt] <;> omega

/-- The copy done: RCX 0. -/
theorem a1_low_done (hs : SF H s0) (hI : Inv H s0 (.low 0xA000) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.main 0x41) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_003F]; exact dec_b_003F f)
  have he := known_exec hd (by intro q; simp) hk
  have hR := hI.regs
  simp only [RegsAt] at hR
  obtain ⟨h6, h7, h1⟩ := hR
  rw [exec_rep_done _ (hI.df_false hs) (by rw [h1]; rfl)] at he
  cases he
  refine inv_reg hI ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨[], by simp, by simp⟩
    rfl ?_ ?_ ?_ (by simp [RegsAt, mainRegs]) rfl rfl rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
  · show s.rip + _ = _; rw [hI.rip]; decide
  · intro _; exact hI.rsp (by simp)
  · intro _ _; exact hI.r15 (by simp [posOf]) (by simp [posOf])

theorem a1_0041 (hs : SF H s0) (hI : Inv H s0 (.main 0x41) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x47) s' := by
  rstep (fun f => by rw [code_0041]; exact dec_b_0041 f)
theorem a1_0047 (hs : SF H s0) (hI : Inv H s0 (.main 0x47) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x4D) s' := by
  rstep (fun f => by rw [code_0047]; exact dec_b_0047 f)

theorem a1_004D (hs : SF H s0) (hI : Inv H s0 (.main 0x4D) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.share .c 0 0x230) s' := by
  have hd := decode_main hs hI (by decide) hI.rip (by decide) (fun f => by rw [code_004D]; exact dec_b_004D f)
  have he := known_exec hd (by intro q; simp) hk
  have h4 : s.reg 4 = 0x1010000 := hI.rsp (by simp)
  have hrip : s.rip = .ofNat (blobAt + 0x4D) := hI.rip
  have ea : ∀ i < 8, (s.reg 4 - 8 + UInt64.ofNat i).toNat = 0x100FFF8 + i := fun i hi => by
    rw [h4]; simp; omega
  have hp : ∀ i < 8, s.priv (s.reg 4 - 8 + .ofNat i) = true := fun i hi =>
    priv_blob hs hI (by rw [ea i hi]; unfold blobAt; omega) (by rw [ea i hi]; unfold blobAt; omega)
  exec_simp at he
  rw [st_some (fun i hi => ⟨ok_priv (hp i hi), by rw [ea i hi]; unfold Keyproof.codePage; omega⟩)] at he
  simp at he
  subst he
  have hripn : s.rip.toNat = blobAt + 0x4D := by rw [hrip, UInt64.toNat_ofNat']; unfold blobAt; omega
  have ha : s.reg 4 - 8 = UInt64.ofNat (stkTop - 8) := by rw [h4]; rfl
  have hz : zr s0.st.mem 0 0 = s0.st.mem := by funext x; unfold zr ovl; rw [if_neg (by omega)]
  refine inv_store hs hI (fun x hx => ?_) (by simp [posOf, ShareC.at]) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, fun r hr => ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf, ShareC.at])
  · rw [after_store8, ha, memAt_of (by simp [posOf, ShareC.at]), stkOv_w1 (blobAt + TakeC.low.ret), hripn]
    split
    · rfl
    · rw [hI.mem x hx, memAt_of (by simp [posOf])]; rfl
  · simp at hr; obtain ⟨i, hi, rfl⟩ := hr
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    rw [ha]; simp only
    have : s.st.shared (UInt64.ofNat (stkTop - 8) + UInt64.ofNat i) = false := by
      have := hp i hi; rw [ha] at this; unfold S.priv at this; simp at this; exact this.1.2
    exact this
  · rfl
  · intro _; simp [depthOf, h4]; rfl
  · intro _ _; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp [RegsAt, ShareC.lo, ShareC.hi]
    have := hI.regs; simp [RegsAt, mainRegs, ShareC.lo, ShareC.hi] at this; first | exact this | simp [this]
  · first | rfl | (funext g; simp [rmpAt, vAt, takes, TakeC.rank])

theorem a1_005E (hs : SF H s0) (hI : Inv H s0 (.main 0x5E) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.share .a 0 0x230) s' := by
  have hd := decode_main hs hI (by decide) hI.rip (by decide) (fun f => by rw [code_005E]; exact dec_b_005E f)
  have he := known_exec hd (by intro q; simp) hk
  have h4 : s.reg 4 = 0x1010000 := hI.rsp (by simp)
  have hrip : s.rip = .ofNat (blobAt + 0x5E) := hI.rip
  have ea : ∀ i < 8, (s.reg 4 - 8 + UInt64.ofNat i).toNat = 0x100FFF8 + i := fun i hi => by
    rw [h4]; simp; omega
  have hp : ∀ i < 8, s.priv (s.reg 4 - 8 + .ofNat i) = true := fun i hi =>
    priv_blob hs hI (by rw [ea i hi]; unfold blobAt; omega) (by rw [ea i hi]; unfold blobAt; omega)
  exec_simp at he
  rw [st_some (fun i hi => ⟨ok_priv (hp i hi), by rw [ea i hi]; unfold Keyproof.codePage; omega⟩)] at he
  simp at he
  subst he
  have hripn : s.rip.toNat = blobAt + 0x5E := by rw [hrip, UInt64.toNat_ofNat']; unfold blobAt; omega
  have ha : s.reg 4 - 8 = UInt64.ofNat (stkTop - 8) := by rw [h4]; rfl
  have hz : zr s0.st.mem 0 0 = s0.st.mem := by funext x; unfold zr ovl; rw [if_neg (by omega)]
  refine inv_store hs hI (fun x hx => ?_) (by simp [posOf, ShareC.at]) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, fun r hr => ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf, ShareC.at])
  · rw [after_store8, ha, memAt_of (by simp [posOf, ShareC.at]), stkOv_w1 (blobAt + ShareC.c.ret), hripn]
    split
    · rfl
    · rw [hI.mem x hx, memAt_of (by simp [posOf])]; rfl
  · simp at hr; obtain ⟨i, hi, rfl⟩ := hr
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    rw [ha]; simp only
    have : s.st.shared (UInt64.ofNat (stkTop - 8) + UInt64.ofNat i) = false := by
      have := hp i hi; rw [ha] at this; unfold S.priv at this; simp at this; exact this.1.2
    exact this
  · rfl
  · intro _; simp [depthOf, h4]; rfl
  · intro _ _; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp [RegsAt, ShareC.lo, ShareC.hi, ramEnd]
    have := hI.regs; simp [RegsAt, mainRegs, ShareC.lo, ShareC.hi, ramEnd] at this; first | exact this | simp [this]
  · first | rfl | (funext g; simp [rmpAt, vAt, takes, TakeC.rank])

theorem a1_006A (hs : SF H s0) (hI : Inv H s0 (.main 0x6A) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.msr .ghcb 0 0x26F) s' := by
  have hd := decode_main hs hI (by decide) hI.rip (by decide) (fun f => by rw [code_006A]; exact dec_b_006A f)
  have he := known_exec hd (by intro q; simp) hk
  have h4 : s.reg 4 = 0x1010000 := hI.rsp (by simp)
  have hrip : s.rip = .ofNat (blobAt + 0x6A) := hI.rip
  have ea : ∀ i < 8, (s.reg 4 - 8 + UInt64.ofNat i).toNat = 0x100FFF8 + i := fun i hi => by
    rw [h4]; simp; omega
  have hp : ∀ i < 8, s.priv (s.reg 4 - 8 + .ofNat i) = true := fun i hi =>
    priv_blob hs hI (by rw [ea i hi]; unfold blobAt; omega) (by rw [ea i hi]; unfold blobAt; omega)
  exec_simp at he
  rw [st_some (fun i hi => ⟨ok_priv (hp i hi), by rw [ea i hi]; unfold Keyproof.codePage; omega⟩)] at he
  simp at he
  subst he
  have hripn : s.rip.toNat = blobAt + 0x6A := by rw [hrip, UInt64.toNat_ofNat']; unfold blobAt; omega
  have ha : s.reg 4 - 8 = UInt64.ofNat (stkTop - 8) := by rw [h4]; rfl
  have hz : zr s0.st.mem 0 0 = s0.st.mem := by funext x; unfold zr ovl; rw [if_neg (by omega)]
  refine inv_store hs hI (fun x hx => ?_) (by simp [posOf, ShareC.at]) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, fun r hr => ?_⟩ rfl ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf, ShareC.at])
  · rw [after_store8, ha, memAt_of (by simp [posOf, ShareC.at]), stkOv_w1 (blobAt + ShareC.a.ret), hripn]
    split
    · rfl
    · rw [hI.mem x hx, memAt_of (by simp [posOf])]; rfl
  · simp at hr; obtain ⟨i, hi, rfl⟩ := hr
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    rw [ha]; simp only
    have : s.st.shared (UInt64.ofNat (stkTop - 8) + UInt64.ofNat i) = false := by
      have := hp i hi; rw [ha] at this; unfold S.priv at this; simp at this; exact this.1.2
    exact this
  · rfl
  · intro _; simp [depthOf, h4]; rfl
  · intro _ _; exact hI.r15 (by simp [posOf]) (by simp [posOf])
  · simp [RegsAt, ghcb]
    have := hI.regs; simp [RegsAt, mainRegs, ghcb] at this; first | exact this | simp [this]
  · first | rfl | (funext g; simp [rmpAt, vAt, takes, TakeC.rank])


/-- MOV BL, 6: the code if the GHCB is refused. -/
theorem a1_006F (hs : SF H s0) (hI : Inv H s0 (.main 0x6F) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x71) s' := by
  rstep (fun f => by rw [code_006F]; exact dec_b_006F f)
  first | exact bl_set _ 6 | exact bl_set _ _ | trace_state
theorem a1_0071 (hs : SF H s0) (hI : Inv H s0 (.main 0x71) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x76) s' := by
  rstep (fun f => by rw [code_0071]; exact dec_b_0071 f)

/-- JNE TERMINATE (CODE): refused, or on. -/
theorem a1_0076 (hs : SF H s0) (hI : Inv H s0 (.main 0x76) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.refuse (.main 0x76) 6 0x283C) s' ∨ Inv H s0 (.main 0x7C) s' := by
  have hd := decode_main hs hI (by decide) hI.rip (by decide) (fun f => by rw [code_0076]; exact dec_b_0076 f)
  have he := known_exec hd (by intro q; simp) hk
  exec_simp at he
  subst he
  have hbl : bl s = 6 := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
  by_cases hc : Keyproof.cond s.fl 5 = true
  · left
    refine inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩ rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl
      rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
    · simp [hc, addrOf]; rfl
    · intro _; exact hI.rsp (by simp)
    · intro _ _; exact hI.r15 (by simp [posOf]) (by simp [posOf])
    · simp [RegsAt]; exact hbl
  · right
    refine inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩ rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl
      rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
    · simp [hc]; rw [hI.rip]; decide
    · intro _; exact hI.rsp (by simp)
    · intro _ _; exact hI.r15 (by simp [posOf]) (by simp [posOf])
    · simp [RegsAt, mainRegs]; exact hbl

theorem a1_007C (hs : SF H s0) (hI : Inv H s0 (.main 0x7C) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x7E) s' := by
  rstep (fun f => by rw [code_007C]; exact dec_b_007C f)

/-- JNE TERMINATE (CODE): refused, or on. -/
theorem a1_007E (hs : SF H s0) (hI : Inv H s0 (.main 0x7E) s) (hk : Known H (.run s) (.run s')) :
    Inv H s0 (.refuse (.main 0x7E) 6 0x283C) s' ∨ Inv H s0 (.main 0x84) s' := by
  have hd := decode_main hs hI (by decide) hI.rip (by decide) (fun f => by rw [code_007E]; exact dec_b_007E f)
  have he := known_exec hd (by intro q; simp) hk
  exec_simp at he
  subst he
  have hbl : bl s = 6 := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
  by_cases hc : Keyproof.cond s.fl 5 = true
  · left
    refine inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩ rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl
      rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
    · simp [hc, addrOf]; rfl
    · intro _; exact hI.rsp (by simp)
    · intro _ _; exact hI.r15 (by simp [posOf]) (by simp [posOf])
    · simp [RegsAt]; exact hbl
  · right
    refine inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩ rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl
      rfl rfl (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simp [posOf])
    · simp [hc]; rw [hI.rip]; decide
    · intro _; exact hI.rsp (by simp)
    · intro _ _; exact hI.r15 (by simp [posOf]) (by simp [posOf])
    · simp [RegsAt, mainRegs]

end Shim.Proof
