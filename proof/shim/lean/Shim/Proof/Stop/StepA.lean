import Shim.Proof.Stop.Help

/-! # STOP's steps: its beginning, to the count's test -/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hw} {s0 s : S} {l : List Nat}

/-- What every step is given. -/
abbrev StepAt (H : Hw) (s0 s : S) (pc : Nat) : Prop :=
  ∀ l, Base H s0 s → s.rip = .ofNat pc → Stk s l → l.length ≤ 3 → AtM pc l s → Next H s0 s

theorem n_19700 : StepAt H s0 s 0x19700 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2700 Shim.Proof.dec_l_2700
  refine ⟨_, by simp [exec]; rfl, ?_⟩
  exact good_of (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk rfl (by omega) fun _ _ => rfl) hl rfl (by decide) ha

theorem n_19701 : StepAt H s0 s 0x19701 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2701 Shim.Proof.dec_l_2701
  refine ⟨_, by simp [exec]; rfl, ?_⟩
  exact good_of (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk rfl (by omega) fun _ _ => rfl) hl rfl (by decide) ⟨ha, rfl⟩

theorem n_19702 : StepAt H s0 s 0x19702 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2702 Shim.Proof.dec_l_2702
  refine ⟨_, by simp [exec]; rfl, ?_⟩
  exact good_of (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk (by simp [S.set]) (by omega) fun _ _ => rfl) hl rfl (by decide) ha

theorem n_19706 : StepAt H s0 s 0x19706 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2706 Shim.Proof.dec_l_2706
  have h0 := stk_ok hb.armed hk hl (k := 0) (by omega) 0 (by omega)
  simp only [show (UInt64.ofNat 0) = 0 from rfl, UInt64.sub_zero, Nat.zero_add] at h0
  refine ⟨_, x_load (A := s.reg 4) (by simp [S.kc, Keyproof.C.ea]) (fun i hi => (h0 i hi).1), ?_⟩
  exact good_of (base_k hb (safe_ld _ _ _ _) (by have := stk_nh hk hl (k := 0) (by omega) 0 (by omega) (n := 8) (by omega); simpa using this) _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide) ha

theorem n_1970A : StepAt H s0 s 0x1970A := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_270A Shim.Proof.dec_l_270A
  have h0 := stk_ok hb.armed hk hl (k := 0) (by omega) 8 (by omega)
  simp only [show (UInt64.ofNat 0) = 0 from rfl, UInt64.sub_zero] at h0
  refine ⟨_, x_load (A := s.reg 4 + 8) (by simp [S.kc, Keyproof.C.ea]) (fun i hi => by
    rw [UInt64.add_assoc, show (8 : UInt64) = .ofNat 8 from rfl, u64_ofNat_add]; exact (h0 i hi).1), ?_⟩
  exact good_of (base_k hb (safe_ld _ _ _ _) (by have := stk_nh hk hl (k := 0) (by omega) 8 (by omega) (n := 8) (by omega); simpa using this) _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide) ha

theorem n_1970F : StepAt H s0 s 0x1970F := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_270F Shim.Proof.dec_l_270F
  refine ⟨_, by simp [exec]; rfl, ?_⟩
  exact good_of (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk (by simp [S.set]) (by omega) fun _ _ => rfl) hl rfl (by decide) ha

theorem stoppingAt_eq : stoppingAt = 0x19A10 := rfl
theorem wipeEndAt_eq : wipeEndAt = 0x19A18 := rfl

theorem n_19713 : StepAt H s0 s 0x19713 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2713 Shim.Proof.dec_l_2713
  have hA := hb.armed
  have hok : ∀ i < 8, s.ok (.ofNat 0x19A10 + .ofNat i) = true ∧ NotCode (.ofNat 0x19A10 + .ofNat i) := fun i hi => by
    rw [u64_ofNat_add]; exact ⟨hA.ok_low (by rw [u64_toNat_ofNat_lt (by omega)]; omega),
      by unfold NotCode Keyproof.codePage; rw [u64_toNat_ofNat_lt (by omega)]; omega⟩
  obtain ⟨f, hx⟩ := x_incmem (H := H) (next := .ofNat (0x19713 + 7)) (s := s) (a := { base := none, index := none, disp := 758, rel := true })
    (A := .ofNat 0x19A10) (by simp [S.kc, Keyproof.C.ea] <;> rfl) hok
  refine ⟨_, hx, ?_⟩
  have hsafe := safe_priv hA (ldE_read (.ofNat 0x19A10) 8) (s := s) (a := 0x19A10) (n := 8) (v := (rdM s.see (.ofNat 0x19A10) 8 + 1) % 2 ^ 64)
    (by decide) (fun i hi => ⟨by unfold Prot CodeR Secret0; rw [stoppingAt_eq, wipeEndAt_eq]; omega, by unfold SharedRegion; omega⟩)
  have hm : (s.after (ldE (.ofNat 0x19A10) 8 ++ stE (.ofNat 0x19A10) 8 ((rdM s.see (.ofNat 0x19A10) 8 + 1) % 2 ^ 64))).st.mem =
      wrM s.st.mem (.ofNat 0x19A10) 8 _ := after_st s _ (ldE_read _ _) _ _ _ (by decide)
  exact good_of (base_k hb hsafe (safeL_app (safeL_at (a := 0x19A10) (n := 8) (by decide) (by decide)) (safeL_st _ _ _)) _ _ _ _) (stk_keep hk (by simp) (by omega) fun y hy => by
      show (s.after _).st.mem _ = _; rw [hm, wrM_out _ 0x19A10 8 _ _ (by decide) (by unfold StackR at hy; omega) (by unfold StackR at hy; omega)])
    hl rfl (by decide) ha

theorem n_1971A : StepAt H s0 s 0x1971A := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_271A Shim.Proof.dec_l_271A
  have hA := hb.armed
  refine ⟨_, x_load (A := .ofNat 0x19A10) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (fun i hi => by
    rw [u64_ofNat_add]; exact hA.ok_low (by rw [u64_toNat_ofNat_lt (by omega)]; omega)), ?_⟩
  refine good_of (base_k hb (safe_ld _ _ _ _) (safeL_at (a := 0x19A10) (n := 8) (by decide) (by decide)) _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    ⟨ha.1, ha.2, ?_⟩
  simp only [after_ld_mem, if_pos, rd_low hA (show 0x19A10 + 8 ≤ 0xA0000 by decide), stoppingAt_eq]
  rw [Nat.mod_eq_of_lt (word_lt _ _)]

theorem n_19721 : StepAt H s0 s 0x19721 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2721 Shim.Proof.dec_l_2721
  refine ⟨_, by xsimp, ?_⟩
  refine good_of (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    ⟨ha.1, ha.2.1, ?_⟩
  obtain ⟨-, -, h1⟩ := ha
  simp only [after_nil_mem]
  intro hc
  simp only [Keyproof.cond, Keyproof.szp, h1, u64_toNat_ofNat_lt (word_lt _ _)] at hc
  simp at hc
  have := word_lt s.st.mem stoppingAt
  omega

theorem n_19725 : StepAt H s0 s 0x19725 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2725 Shim.Proof.dec_l_2725
  refine ⟨_, by xsimp, ?_⟩
  by_cases hc : Keyproof.cond s.fl 7 = true
  · refine good_of (pc := 0x1983A) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
      (by simp [hc]) (by decide) ⟨hl, .inl ?_⟩
    simp only [after_nil_mem]; exact ha.2.2 hc
  · exact good_of (pc := 0x1972B) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
      (by simp [hc]) (by decide) ⟨ha.1, ha.2.1⟩

theorem n_1972B : StepAt H s0 s 0x1972B := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_272B Shim.Proof.dec_l_272B
  have hA := hb.armed
  have h0 := stk_ok hA hk hl (k := 8) (by omega) 0 (by omega)
  simp only [Nat.zero_add] at h0
  refine ⟨_, x_call h0, ?_⟩
  obtain ⟨b, hb4, hr4⟩ := stk_rsp hk
  rw [ha.1] at hr4
  simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero] at hr4
  have e4 : s.reg 4 - 8 = .ofNat (b - 8) := by
    rw [hr4]; apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
    · rfl
    · rw [UInt64.le_iff_toNat_le, u64_toNat_ofNat_lt (by omega)]; show 8 ≤ _; omega
  have hsafe := safe_priv hA (ldE_read 0 0) (s := s) (a := b - 8) (n := 8) (v := (UInt64.ofNat (0x1972B + 5)).toNat)
    (by omega) (fun i hi => ⟨by unfold Prot CodeR Secret0; rw [stoppingAt_eq, wipeEndAt_eq]; omega, by unfold SharedRegion; omega⟩)
  simp only [ldE, List.range_zero, List.map_nil, List.nil_append] at hsafe
  rw [← e4] at hsafe
  have hm := after_st s [] (fun _ h => nomatch h) (s.reg 4 - 8) 8 (UInt64.ofNat (0x1972B + 5)).toNat (by decide)
  rw [List.nil_append] at hm
  obtain ⟨rfl, hd⟩ := ha
  exact good_of (pc := 0x19950) (base_k hb hsafe (safeL_st _ _ _) _ _ _ _) (stk_call (l := []) hk (by decide) (UInt64.toNat_lt _) (by simp) hm)
    (by simp) (by rfl) (by decide) ⟨by decide, hd, fun i hi => absurd hi (by omega)⟩

end Shim.Stop
