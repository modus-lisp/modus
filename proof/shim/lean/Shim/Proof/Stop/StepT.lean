import Shim.Proof.Stop.Call

/-! # STOP's steps: TERMINATE, its request, and the HLT loop after it -/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {H : Hw} {s0 s : S}

/-- A request to the host that `Stops` allows: the trace grows by it, nothing else but the MSR and RIP. -/
theorem base_req {s' : S} {e : Ev} (hb : Base H s0 s) (he : StopRequest e) (hc : SameCtl s s') (hm : s'.st.mem = s.st.mem)
    (ht : s'.st.trace = s.st.trace ++ [e]) (hl : s'.log = s.log) : Base H s0 s' := by
  refine ⟨armed_keep hb.armed hc fun x _ _ => by rw [hm], ?_, by rw [hl]; exact hb.log⟩
  obtain ⟨t, h1, h2⟩ := hb.trace
  refine ⟨t ++ [e], by rw [ht, h1, List.append_assoc], fun e' he' => ?_⟩
  rcases List.mem_append.mp he' with h | h
  · exact h2 e' h
  · rw [List.mem_singleton.mp h]; exact he

theorem or_b100 : ∀ c < 256, c * 65536 ||| 45312 = 0xB100 + c * 65536 := by decide +kernel
theorem or_b100u : ∀ c < 256, UInt64.ofNat c * 65536 ||| 45312 = UInt64.ofNat (45312 + c * 65536) := by decide +kernel
theorem and_ffff : ∀ c < 256, (45312 + c * 65536) &&& 4294967295 = 45312 + c * 65536 := by decide +kernel
theorem term_req : ∀ c < 256, (UInt64.ofNat (0xB100 + c * 65536)) = (0xB100 : UInt64) ||| (UInt64.ofNat c <<< 16) := by decide +kernel

theorem n_1983A : StepAt H s0 s 0x1983A := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_283A Shim.Proof.dec_l_283A
  refine ⟨_, by simp [exec]; rfl, ?_⟩
  exact good_of (pc := 0x1983C) (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk (by simp [S.set]) (by omega) fun _ _ => rfl) hl rfl (by decide) ha

theorem n_1983C : StepAt H s0 s 0x1983C := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_283C Shim.Proof.dec_l_283C
  refine ⟨_, by simp [exec]; rfl, ?_⟩
  obtain ⟨h1, h2⟩ := ha
  refine good_of (pc := 0x1983F) (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk (by simp [S.set]) (by omega) fun _ _ => rfl) hl rfl (by decide) ⟨h1, h2, ?_⟩
  simp only [S.set, if_pos, UInt64.toNat_and]
  have := Nat.and_le_right (n := (s.reg 3).toNat) (m := (255 : UInt64).toNat)
  simp at this ⊢; omega

theorem n_1983F : StepAt H s0 s 0x1983F := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_283F Shim.Proof.dec_l_283F
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3⟩ := ha
  have e : UInt64.ofNat ((s.reg 0).toNat % 4294967296 * 65536 % 4294967296) = .ofNat ((s.reg 0).toNat * 65536) := by
    rw [Nat.mod_eq_of_lt (show (s.reg 0).toNat < 4294967296 by omega), Nat.mod_eq_of_lt (by omega)]
  refine good_of (pc := 0x19842) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) ?_
  simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]
  refine ⟨h1, h2, (s.reg 0).toNat, h3, ?_⟩
  try simp only [if_pos]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem n_19842 : StepAt H s0 s 0x19842 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2842 Shim.Proof.dec_l_2842
  obtain ⟨h1, h2, c, hc, h3⟩ := ha
  have hv : (s.reg 0).toNat % 4294967296 = c * 65536 := by rw [h3, u64_toNat_ofNat_lt (by omega)]; omega
  refine ⟨_, by simp [exec, Keyproof.aluVal, Keyproof.mask, Keyproof.W.bits, hv]; rfl, ?_⟩
  refine good_of (pc := 0x19847) (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk (by simp [S.set]) (by omega) fun _ _ => rfl) hl rfl (by decide) ⟨h1, h2, c, hc, ?_⟩
  simp only [S.set, if_pos]
  first | rw [or_b100 c hc] | exact or_b100u c hc

theorem n_19847 : StepAt H s0 s 0x19847 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2847 Shim.Proof.dec_l_2847
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, c, hc, h3⟩ := ha
  exact good_of (pc := 0x19849) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ⟨h1, h2, ⟨c, hc, by simp [h3]⟩, by simp⟩)

theorem n_19849 : StepAt H s0 s 0x19849 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2849 Shim.Proof.dec_l_2849
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, ⟨c, hc, h3⟩, h4⟩ := ha
  exact good_of (pc := 0x1984E) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ⟨h1, h2, ⟨c, hc, by simp [h3]⟩, by simp [h4], by first | rfl | (simp; done) | (simp; rfl)⟩)

theorem n_1984E : StepAt H s0 s 0x1984E := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_284E Shim.Proof.dec_l_284E
  obtain ⟨h1, h2, ⟨c, hc, h3⟩, h4, h5⟩ := ha
  refine ⟨_, by simp [exec, h5]; rfl, ?_⟩
  refine good_of (pc := 0x19850) (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk rfl (by omega) fun _ _ => rfl) hl rfl (by decide) ⟨h1, h2, c, hc, ?_⟩
  simp only [h3, h4]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_and, u64_toNat_ofNat_lt (by omega)]
  simp
  first | exact and_ffff c hc | rw [Nat.mod_eq_of_lt (by omega)]

theorem n_19850 : StepAt H s0 s 0x19850 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2850 Shim.Proof.dec_l_2850
  obtain ⟨h1, h2, c, hc, h3⟩ := ha
  refine ⟨_, by simp [exec, Prim.vmgexitMsr]; rfl, ?_⟩
  refine good_of (pc := 0x19854) (base_req hb (e := .msr s.msr) (.inr ⟨.ofNat c, by
      rw [UInt64.lt_iff_toNat_lt, u64_toNat_ofNat_lt (by omega)]; simpa using hc, by rw [h3, term_req c hc]⟩)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk rfl (by omega) fun _ _ => rfl) hl rfl (by decide) h1

theorem n_19854 : StepAt H s0 s 0x19854 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2854 Shim.Proof.dec_l_2854
  refine ⟨_, by simp [exec]; rfl, ?_⟩
  exact good_of (pc := 0x19855) (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk rfl (by omega) fun _ _ => rfl) hl rfl (by decide) ha

theorem n_19855 : StepAt H s0 s 0x19855 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2855 Shim.Proof.dec_l_2855
  refine ⟨_, by simp [exec]; rfl, ?_⟩
  exact good_of (pc := 0x19856) (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk rfl (by omega) fun _ _ => rfl) hl rfl (by decide) ha

theorem n_19856 : StepAt H s0 s 0x19856 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2856 Shim.Proof.dec_l_2856
  refine ⟨_, by xsimp, ?_⟩
  exact good_of (pc := 0x19854) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) ha

end Shim.Stop
