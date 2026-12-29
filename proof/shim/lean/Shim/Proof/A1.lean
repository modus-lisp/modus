import Shim.Proof.Step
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
    ⟨_, rfl, fun r hr => ?_⟩ rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl (intr_goal hs (by show s.intr = false; exact hI.intr_false hs)) (df_goal hs (by show s.df = false; exact hI.df_false hs))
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

end Shim.Proof
