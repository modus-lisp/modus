import Shim.Proof.Store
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

end Shim.Proof
