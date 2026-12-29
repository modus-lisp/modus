import Shim.Proof.Stop.StepW

/-! # STOP's steps: the message page, WIPE-END's test, and the wipe -/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {H : Hw} {s0 s : S}

theorem RZ_of {g : Nat → UInt64} {rs l' : List Nat} {r : Nat} (v : UInt64) (hv : v = 0) (h : RZ g rs)
    (hsub : ∀ x ∈ l', x = r ∨ x ∈ rs) : RZ (fun q => if q = r then v else g q) l' := by
  intro q hq
  by_cases e : q = r
  · simp [e, hv]
  · simp only [e, if_false]; exact h q ((hsub q hq).resolve_left e)

theorem RZ_sub {g : Nat → UInt64} {rs l' : List Nat} {r : Nat} (v : UInt64) (h : RZ g rs) (hr : r ∉ l')
    (hsub : ∀ x ∈ l', x ∈ rs) : RZ (fun q => if q = r then v else g q) l' := by
  intro q hq
  have : q ≠ r := fun e => hr (e ▸ hq)
  simp only [this, if_false]; exact h q (hsub q hq)

theorem n_19798 : StepAt H s0 s 0x19798 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2798 Shim.Proof.dec_l_2798
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
  exact good_of (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ⟨h1, h2, h3, RZ_upd _ (by decide) h4, h5, h6, by simp⟩)

theorem n_1979D : StepAt H s0 s 0x1979D := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_279D Shim.Proof.dec_l_279D
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ha
  exact good_of (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]
        exact ⟨h1, h2, h3, RZ_upd _ (by decide) h4, h5, h6, 0, by decide, by simp, by simp [h7], fun i hi => absurd hi (by omega)⟩)

theorem n_197A2 : StepAt H s0 s 0x197A2 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_27A2 Shim.Proof.dec_l_27A2
  have hA := hb.armed
  obtain ⟨h1, h2, h3, h4, h5, h6, k, hkN, hc, hd, hz⟩ := ha
  have h0 : s.reg 0 = 0 := h4 0 (by decide)
  by_cases e : k = 0x200
  · refine ⟨_, rep_done (N := 0x200) (by decide) e h2 hc, ?_⟩
    subst e
    exact good_of (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
      (stk_keep hk rfl (by omega) fun _ _ => rfl) hl rfl (by decide) ⟨h1, h2, h3, h4, h5, h6, hz⟩
  · obtain ⟨hx, r1, r7, rm, ro⟩ := rep_elem (N := 0x200) (B := 0x22000) hA (by decide) (by omega) h2 h0 hc hd (fun i hi => by
      rw [u64_ofNat_add]; exact hA.ok_low (by rw [u64_toNat_ofNat_lt (by omega)]; omega)) (H := H) (next := .ofNat (0x197A2 + 3))
    refine ⟨_, hx, ?_⟩
    exact good_of (pc := 0x197A2) (base_rep (k := k) (N := 0x200) (B := 0x22000) hb h0 hd (by omega) (by decide)
        fun i hi => notProt_msg (by omega) (by omega))
      (rep_stk (B := 0x22000) (k := k) hk hl hd (by omega) (by omega)) hl hr (by decide)
      (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]
          exact ⟨h1, h2, h3, fun r hr' => by rw [ro r (by simp [regsA] at hr'; omega) (by simp [regsA] at hr'; omega)]; exact h4 r hr',
            by rw [rm]; exact kz_keep0 h5 _ _, by rw [rm]; exact pz_keep0 h6 _ _, k + 1, by omega, r1, r7,
            by rw [rm, show 8 * (k + 1) = 8 * k + 8 by omega]; exact pz_grow0 hz 8 (by omega)⟩)

theorem n_197A5 : StepAt H s0 s 0x197A5 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_27A5 Shim.Proof.dec_l_27A5
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ha
  exact good_of (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ⟨h1, h2, h3, RZ_of _ rfl h4 (by decide), h5, h6, h7⟩)

theorem n_197A7 : StepAt H s0 s 0x197A7 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_27A7 Shim.Proof.dec_l_27A7
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ha
  exact good_of (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ⟨h1, h2, h3, RZ_of _ rfl h4 (by decide), h5, h6, h7⟩)

theorem n_197A9 : StepAt H s0 s 0x197A9 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_27A9 Shim.Proof.dec_l_27A9
  have hA := hb.armed
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ha
  refine ⟨_, x_load (A := .ofNat 0x19A18) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (fun i hi => by
    rw [u64_ofNat_add]; exact hA.ok_low (by rw [u64_toNat_ofNat_lt (by omega)]; omega)), ?_⟩
  exact good_of (base_k hb (safe_ld _ _ _ _) (safeL_at (a := 0x19A18) (n := 8) (by decide) (by decide)) _ _ _ _)
    (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_ld_mem]
        exact ⟨h1, h2, h3, RZ_upd _ (by decide) h4, h5, h6, h7, by
          simp only [if_pos, rd_low hA (show 0x19A18 + 8 ≤ 0xA0000 by decide), wipeEndAt_eq, Nat.mod_eq_of_lt (word_lt _ _)]⟩)

theorem n_197B0 : StepAt H s0 s 0x197B0 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_27B0 Shim.Proof.dec_l_27B0
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ha
  exact good_of (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by simp [h8, u64_toNat_ofNat_lt (word_lt _ _)]⟩)

theorem n_197B3 : StepAt H s0 s 0x197B3 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_27B3 Shim.Proof.dec_l_27B3
  have hA := hb.armed
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ha
  by_cases hc : s.fl.zf = true
  · have hw0 : word s.st.mem wipeEndAt = 0 := by rw [h9] at hc; simpa using hc
    have horig : PZ s.st.mem 0x811000 0x1000 := by
      rcases wipeEnd_cases hA with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · rw [hw0] at h; exact absurd h (by decide)
    refine good_of (pc := 0x197C8) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
      (by simp [Keyproof.cond, hc]) (by decide) ?_
    simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]
    refine ⟨h1, ⟨h6, h7, horig, fun y _ hy => absurd hy (by rw [hw0]; omega), h3, ?_⟩, h5, h3⟩
    intro r hr'
    by_cases e : r = 1
    · subst e; rw [h8, hw0]; rfl
    · exact h4 r (by simp [sayRegs] at hr'; simp [regsA]; omega)
  · have hne : word s.st.mem wipeEndAt ≠ 0 := by rw [h9] at hc; simpa using hc
    have hwe : word s.st.mem wipeEndAt = ramEnd := by
      rcases wipeEnd_cases hA with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h hne
      · exact h
    refine good_of (pc := 0x197B9) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
      (by simp [Keyproof.cond, hc]) (by decide) ?_
    simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]
    exact ⟨h1, h2, h3, h4, h5, h6, h7, hwe, by rw [h8, hwe]⟩

theorem n_197B9 : StepAt H s0 s 0x197B9 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_27B9 Shim.Proof.dec_l_27B9
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ha
  exact good_of (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ⟨h1, h2, h3, RZ_upd _ (by decide) h4, h5, h6, h7, h8, by simp [h9], by first | rfl | (simp; done) | (simp; rfl)⟩)

theorem n_197BE : StepAt H s0 s 0x197BE := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_27BE Shim.Proof.dec_l_27BE
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ha
  exact good_of (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]
        exact ⟨h1, h2, h3, RZ_upd _ (by decide) h4, h5, h6, h7, h8, by simp [h9, h10]; rfl, by simp [h10]⟩)

theorem n_197C1 : StepAt H s0 s 0x197C1 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_27C1 Shim.Proof.dec_l_27C1
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ha
  exact good_of (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]
        exact ⟨h1, h2, h3, RZ_upd _ (by decide) h4, h5, h6, h7, h8, 0, by decide, by simp [h9]; rfl, by simp [h10], fun i hi => absurd hi (by omega)⟩)

/-- **The wipe**: `wipeN` elements of 8 zero bytes from 1 MB, by its invariant; at the end RAM from 1 MB to the end of RAM is zero. -/
theorem n_197C5 : StepAt H s0 s 0x197C5 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_27C5 Shim.Proof.dec_l_27C5
  have hA := hb.armed
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hwe, k, hkN, hc, hd, hz⟩ := ha
  have h0 : s.reg 0 = 0 := h4 0 (by decide)
  have hN : wipeN = 0x15DE0000 := rfl
  have hwe' : wipeEnd s = ramEnd := hwe
  by_cases e : k = wipeN
  · refine ⟨_, rep_done (N := wipeN) (by rw [hN]; decide) e h2 hc, ?_⟩
    subst e
    refine good_of (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
      (stk_keep hk rfl (by omega) fun _ _ => rfl) hl rfl (by decide) ?_
    simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]
    refine ⟨h1, ⟨h6, h7, fun i hi => ?_, fun y hy1 hy2 => ?_, h3, fun r hr' => ?_⟩, h5, h3⟩
    · have := hz (0x811000 - kernelAt + i) (by unfold kernelAt; rw [hN]; omega)
      rwa [show kernelAt + (0x811000 - kernelAt + i) = 0x811000 + i by unfold kernelAt; omega] at this
    · rw [hwe] at hy2
      have := hz (y - kernelAt) (by unfold kernelAt ramEnd at *; rw [hN]; omega)
      rwa [show kernelAt + (y - kernelAt) = y by omega] at this
    · by_cases e1 : r = 1
      · subst e1; rw [hc, Nat.sub_self]; rfl
      · exact h4 r (by simp [sayRegs] at hr'; simp [regsA]; omega)
  · have hk' : k < wipeN := by omega
    have hok : ∀ i < 8, s.ok (.ofNat (kernelAt + 8 * k) + .ofNat i) = true := fun i hi => by
      rw [u64_ofNat_add]
      rcases wipeEnd_cases hA with ⟨h, _⟩ | ⟨_, h⟩
      · rw [hwe] at h; exact absurd h (by decide)
      · exact h _ (by rw [u64_toNat_ofNat_lt (by unfold kernelAt; rw [hN] at hk'; omega)]; omega)
          (by rw [u64_toNat_ofNat_lt (by unfold kernelAt; rw [hN] at hk'; omega)]; unfold kernelAt ramEnd; rw [hN] at hk'; omega)
    obtain ⟨hx, r1, r7, rm, ro⟩ := rep_elem (N := wipeN) (B := kernelAt) hA (by unfold kernelAt; rw [hN]; decide) hk' h2 h0 hc hd hok
      (H := H) (next := .ofNat (0x197C5 + 3))
    refine ⟨_, hx, ?_⟩
    refine good_of (pc := 0x197C5) (base_rep (k := k) (N := wipeN) (B := kernelAt) hb h0 hd hk' (by unfold kernelAt; rw [hN]; decide)
        fun i hi => notProt_high (by rw [hwe']; decide) (by omega))
      (rep_stk (B := kernelAt) (k := k) hk hl hd (by unfold kernelAt; omega) (by unfold kernelAt; rw [hN] at hk'; omega)) hl hr (by decide) ?_
    simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]
    have hout : ∀ y, y < kernelAt → (repS s).st.mem (.ofNat y) = s.st.mem (.ofNat y) := fun y hy => by
      rw [rm, wrM_out _ _ _ _ _ (by unfold kernelAt; rw [hN] at hk'; omega) (by unfold kernelAt at hy; omega) (by omega)]
    refine ⟨h1, h2, h3, fun r hr' => by rw [ro r (by simp [regsA] at hr'; omega) (by simp [regsA] at hr'; omega)]; exact h4 r hr',
      fun i hi => by rw [hout _ (by unfold kernelAt; omega)]; exact h5 i hi,
      fun i hi => by rw [hout _ (by unfold kernelAt; omega)]; exact h6 i hi,
      fun i hi => by rw [hout _ (by unfold kernelAt; omega)]; exact h7 i hi,
      by rw [word_congr (m' := s.st.mem) fun i hi => hout _ (by unfold wipeEndAt low kernelAt; omega)]; exact hwe,
      k + 1, by omega, r1, r7, by rw [rm, show 8 * (k + 1) = 8 * k + 8 by omega]; exact pz_grow0 hz 8 (by unfold kernelAt; rw [hN] at hk'; omega)⟩

end Shim.Stop
