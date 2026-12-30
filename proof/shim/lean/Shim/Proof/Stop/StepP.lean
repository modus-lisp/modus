import Shim.Proof.Stop.StepT

/-! # STOP's steps: PUTC, IO-INFO and the GHCB exit (a character to COM1) -/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {H : Hw} {s0 s : S}

/-- A store of `n` bytes in the GHCB: `Base`, the stack, and the rest of memory kept. -/
theorem ghcb_post {l : List Nat} {a n v : Nat} (hb : Base H s0 s) (hk : Stk s l) (hl : l.length ≤ 3) (h2 : ghcb ≤ a)
    (h3 : a + n ≤ ghcb + 0x1000) (r : UInt64) :
    Base H s0 { s.after (stE (.ofNat a) n v) with rip := r } ∧ Stk { s.after (stE (.ofNat a) n v) with rip := r } l ∧
      ∀ y, ¬ StackR y → y < 2 ^ 64 → (y < a ∨ a + n ≤ y) → (s.after (stE (.ofNat a) n v)).st.mem (.ofNat y) = s.st.mem (.ofNat y) := by
  have hm := after_st s [] (fun _ h => nomatch h) (.ofNat a) n v (by unfold ghcb at h3; omega)
  rw [List.nil_append] at hm
  have hs := safe_ghcb (s := s) (e1 := []) (fun _ h => nomatch h) (a := a) (n := n) (v := v) h2 h3 (we := wipeEnd s)
  rw [List.nil_append] at hs
  refine ⟨base_k hb hs (safeL_st _ _ _) _ _ _ _, stk_keep hk rfl (by omega) (fun y hy => ?_), fun y _ hy2 hy => ?_⟩
  · show (s.after _).st.mem _ = _
    rw [hm, wrM_out _ _ _ _ _ (by unfold ghcb at h3; omega) (by unfold StackR at hy; omega) (by unfold StackR ghcb at *; omega)]
  · rw [hm, wrM_out _ _ _ _ _ (by unfold ghcb at h3; omega) hy2 hy]

theorem ek_ghcb {m m' : UInt64 → UInt8} {x : Nat → Keyproof.V} {a n : Nat} (h : EK m x) (ha : ghcb ≤ a)
    (hm : ∀ y, ¬ StackR y → y < 2 ^ 64 → (y < a ∨ a + n ≤ y) → m' (.ofNat y) = m (.ofNat y)) : EK m' x :=
  ⟨fun i hi => by rw [hm _ (by unfold StackR; omega) (by omega) (.inl (by unfold ghcb at ha; omega))]; exact h.1 i hi, h.2⟩

theorem ghcb_ok (hA : Armed H s) {a n : Nat} (h2 : ghcb ≤ a) (h3 : a + n ≤ ghcb + 0x1000) :
    ∀ i < n, s.ok (.ofNat a + .ofNat i) = true ∧ NotCode (.ofNat a + .ofNat i) := fun i hi => by
  rw [u64_ofNat_add]
  have : (UInt64.ofNat (a + i)).toNat = a + i := u64_toNat_ofNat_lt (by unfold ghcb at h3; omega)
  refine ⟨hA.ok_shared (by rw [this]; unfold SharedRegion; unfold ghcb at *; omega), ?_⟩
  unfold NotCode Keyproof.codePage; rw [this]; unfold ghcb at *; omega

/-- PUTC and IO-INFO's facts, kept by a step that keeps RSI, the keys and the XMM registers. -/
theorem putc_keep {l : List Nat} {s' : S} (h : PutcStk l ∧ EK s.st.mem s.xmm ∧ PutsOn l s.reg) (h6 : s'.reg 6 = s.reg 6)
    (hek : EK s'.st.mem s'.xmm) : PutcStk l ∧ EK s'.st.mem s'.xmm ∧ PutsOn l s'.reg :=
  ⟨h.1, hek, by unfold PutsOn; rw [h6]; exact h.2.2⟩

theorem n_199AF : StepAt H s0 s 0x199AF := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29AF Shim.Proof.dec_l_29AF
  refine ⟨_, by simp [exec]; rfl, ?_⟩
  exact good_of (pc := 0x199B2) (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl) (stk_keep hk (by simp [S.set]) (by omega) fun _ _ => rfl) hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]; exact putc_keep ha (by first | rfl | simp [S.set] | simp) (by first | exact ha.2.1 | (simp only [after_nil_mem]; exact ha.2.1) | (simp only [after_ld_mem]; exact ha.2.1)))

theorem n_199B2 : StepAt H s0 s 0x199B2 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29B2 Shim.Proof.dec_l_29B2
  refine ⟨_, by xsimp, ?_⟩
  exact good_of (pc := 0x199B7) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact putc_keep ha (by first | rfl | simp [S.set] | simp) (by first | exact ha.2.1 | (simp only [after_nil_mem]; exact ha.2.1) | (simp only [after_ld_mem]; exact ha.2.1)))

theorem n_199B7 : StepAt H s0 s 0x199B7 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29B7 Shim.Proof.dec_l_29B7
  refine ⟨_, by xsimp, ?_⟩
  exact good_of (pc := 0x1985B) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact putc_keep ha (by first | rfl | simp [S.set] | simp) (by first | exact ha.2.1 | (simp only [after_nil_mem]; exact ha.2.1) | (simp only [after_ld_mem]; exact ha.2.1)))

theorem n_1985B : StepAt H s0 s 0x1985B := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_285B Shim.Proof.dec_l_285B
  have hA := hb.armed
  refine ⟨_, x_store (w := Keyproof.W.q) (by decide) rfl (A := .ofNat 0xC1FF3F0) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (ghcb_ok hA (a := 0xC1FF3F0) (by decide) (by decide)), ?_⟩
  obtain ⟨hb', hk', hm⟩ := ghcb_post (a := 0xC1FF3F0) (n := 8) hb hk hl (by decide) (by decide) (.ofNat (0x1985B + 12))
  exact good_of (pc := 0x19867) hb' hk' hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]; exact putc_keep ha rfl (ek_ghcb ha.2.1 (by decide) hm))

theorem n_19867 : StepAt H s0 s 0x19867 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2867 Shim.Proof.dec_l_2867
  have hA := hb.armed
  refine ⟨_, x_store (w := Keyproof.W.q) (by decide) rfl (A := .ofNat 0xC1FF3F8) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (ghcb_ok hA (a := 0xC1FF3F8) (by decide) (by decide)), ?_⟩
  obtain ⟨hb', hk', hm⟩ := ghcb_post (a := 0xC1FF3F8) (n := 8) hb hk hl (by decide) (by decide) (.ofNat (0x19867 + 12))
  exact good_of (pc := 0x19873) hb' hk' hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]; exact putc_keep ha rfl (ek_ghcb ha.2.1 (by decide) hm))

theorem n_19873 : StepAt H s0 s 0x19873 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2873 Shim.Proof.dec_l_2873
  have hA := hb.armed
  refine ⟨_, x_store (w := Keyproof.W.q) (by decide) rfl (A := .ofNat 0xC1FF1F8) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (ghcb_ok hA (a := 0xC1FF1F8) (by decide) (by decide)), ?_⟩
  obtain ⟨hb', hk', hm⟩ := ghcb_post (a := 0xC1FF1F8) (n := 8) hb hk hl (by decide) (by decide) (.ofNat (0x19873 + 8))
  exact good_of (pc := 0x1987B) hb' hk' hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]; exact putc_keep ha rfl (ek_ghcb ha.2.1 (by decide) hm))

theorem n_1987B : StepAt H s0 s 0x1987B := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_287B Shim.Proof.dec_l_287B
  have hA := hb.armed
  refine ⟨_, x_store (w := Keyproof.W.q) (by decide) rfl (A := .ofNat 0xC1FF390) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (ghcb_ok hA (a := 0xC1FF390) (by decide) (by decide)), ?_⟩
  obtain ⟨hb', hk', hm⟩ := ghcb_post (a := 0xC1FF390) (n := 8) hb hk hl (by decide) (by decide) (.ofNat (0x1987B + 12))
  exact good_of (pc := 0x19887) hb' hk' hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]; exact putc_keep ha rfl (ek_ghcb ha.2.1 (by decide) hm))

theorem n_19887 : StepAt H s0 s 0x19887 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2887 Shim.Proof.dec_l_2887
  have hA := hb.armed
  refine ⟨_, x_store (w := Keyproof.W.q) (by decide) rfl (A := .ofNat 0xC1FF398) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (ghcb_ok hA (a := 0xC1FF398) (by decide) (by decide)), ?_⟩
  obtain ⟨hb', hk', hm⟩ := ghcb_post (a := 0xC1FF398) (n := 8) hb hk hl (by decide) (by decide) (.ofNat (0x19887 + 8))
  exact good_of (pc := 0x1988F) hb' hk' hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]; exact putc_keep ha rfl (ek_ghcb ha.2.1 (by decide) hm))

theorem n_1988F : StepAt H s0 s 0x1988F := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_288F Shim.Proof.dec_l_288F
  have hA := hb.armed
  refine ⟨_, x_store (w := Keyproof.W.q) (by decide) rfl (A := .ofNat 0xC1FF3A0) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (ghcb_ok hA (a := 0xC1FF3A0) (by decide) (by decide)), ?_⟩
  obtain ⟨hb', hk', hm⟩ := ghcb_post (a := 0xC1FF3A0) (n := 8) hb hk hl (by decide) (by decide) (.ofNat (0x1988F + 12))
  exact good_of (pc := 0x1989B) hb' hk' hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]; exact putc_keep ha rfl (ek_ghcb ha.2.1 (by decide) hm))

theorem n_1989B : StepAt H s0 s 0x1989B := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_289B Shim.Proof.dec_l_289B
  have hA := hb.armed
  refine ⟨_, x_storeImm (A := .ofNat 0xC1FF3F7) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (fun i hi => (ghcb_ok hA (a := 0xC1FF3F7) (n := 1) (by decide) (by decide) i hi).1), ?_⟩
  obtain ⟨hb', hk', hm⟩ := ghcb_post (a := 0xC1FF3F7) (n := 1) hb hk hl (by decide) (by decide) (.ofNat (0x1989B + 8))
  exact good_of (pc := 0x198A3) hb' hk' hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]; exact putc_keep ha rfl (ek_ghcb ha.2.1 (by decide) hm))

theorem n_198A3 : StepAt H s0 s 0x198A3 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_28A3 Shim.Proof.dec_l_28A3
  have hA := hb.armed
  refine ⟨_, x_storeImm (A := .ofNat 0xC1FF3FE) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (fun i hi => (ghcb_ok hA (a := 0xC1FF3FE) (n := 1) (by decide) (by decide) i hi).1), ?_⟩
  obtain ⟨hb', hk', hm⟩ := ghcb_post (a := 0xC1FF3FE) (n := 1) hb hk hl (by decide) (by decide) (.ofNat (0x198A3 + 8))
  exact good_of (pc := 0x198AB) hb' hk' hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]; exact putc_keep ha rfl (ek_ghcb ha.2.1 (by decide) hm))

theorem n_198AB : StepAt H s0 s 0x198AB := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_28AB Shim.Proof.dec_l_28AB
  have hA := hb.armed
  refine ⟨_, x_storeImm (A := .ofNat 0xC1FFFFA) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (fun i hi => (ghcb_ok hA (a := 0xC1FFFFA) (n := 2) (by decide) (by decide) i hi).1), ?_⟩
  obtain ⟨hb', hk', hm⟩ := ghcb_post (a := 0xC1FFFFA) (n := 2) hb hk hl (by decide) (by decide) (.ofNat (0x198AB + 10))
  exact good_of (pc := 0x198B5) hb' hk' hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]; exact putc_keep ha rfl (ek_ghcb ha.2.1 (by decide) hm))

theorem n_198B5 : StepAt H s0 s 0x198B5 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_28B5 Shim.Proof.dec_l_28B5
  have hA := hb.armed
  refine ⟨_, x_store (w := Keyproof.W.d) (by decide) rfl (A := .ofNat 0xC1FFFFC) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (ghcb_ok hA (a := 0xC1FFFFC) (by decide) (by decide)), ?_⟩
  obtain ⟨hb', hk', hm⟩ := ghcb_post (a := 0xC1FFFFC) (n := 4) hb hk hl (by decide) (by decide) (.ofNat (0x198B5 + 11))
  exact good_of (pc := 0x198C0) hb' hk' hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]; exact putc_keep ha rfl (ek_ghcb ha.2.1 (by decide) hm))

theorem n_198C0 : StepAt H s0 s 0x198C0 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_28C0 Shim.Proof.dec_l_28C0
  obtain ⟨hp, he, hpo⟩ := ha
  have hl2 : l.length ≤ 2 := by rcases hp with rfl | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;> simp
  obtain ⟨hx, hb', hk', hm⟩ := call_post hb hk hl2 (H := H) (0x198E0 : UInt64) (.ofNat (0x198C0 + 5))
  refine ⟨_, hx, good_of (pc := 0x198E0) hb' hk' (by simp; omega) rfl (by decide) ?_⟩
  simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]
  exact ⟨⟨l, rfl, hp, by unfold PutsOn at hpo ⊢; simpa using hpo⟩, ek_keep he hm⟩

theorem n_198E0 : StepAt H s0 s 0x198E0 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_28E0 Shim.Proof.dec_l_28E0
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨⟨l', h1, h2, h3⟩, h4⟩ := ha
  exact good_of (pc := 0x198E5) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ⟨⟨l', h1, h2, by unfold PutsOn at h3 ⊢; simpa using h3⟩, h4, by simp⟩)

theorem n_198E5 : StepAt H s0 s 0x198E5 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_28E5 Shim.Proof.dec_l_28E5
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨⟨l', h1, h2, h3⟩, h4, h5⟩ := ha
  exact good_of (pc := 0x198E7) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ⟨⟨l', h1, h2, by unfold PutsOn at h3 ⊢; simpa using h3⟩, h4, by simp [h5], by simp⟩)

theorem n_198E7 : StepAt H s0 s 0x198E7 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_28E7 Shim.Proof.dec_l_28E7
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨⟨l', h1, h2, h3⟩, h4, h5, h6⟩ := ha
  exact good_of (pc := 0x198EC) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ⟨⟨l', h1, h2, by unfold PutsOn at h3 ⊢; simpa using h3⟩, h4, by simp [h5], by simp [h6], by first | rfl | (simp; done) | (simp; rfl)⟩)

theorem n_198EC : StepAt H s0 s 0x198EC := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_28EC Shim.Proof.dec_l_28EC
  obtain ⟨hq, h4, h5, h6, h7⟩ := ha
  refine ⟨_, by simp [exec, h7]; rfl, ?_⟩
  refine good_of (pc := 0x198EE) (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk rfl (by omega) fun _ _ => rfl) hl rfl (by decide) ⟨hq, h4, by simp [h5, h6] <;> rfl⟩

theorem n_198EE : StepAt H s0 s 0x198EE := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_28EE Shim.Proof.dec_l_28EE
  obtain ⟨hq, h4, h5⟩ := ha
  refine ⟨_, by simp [exec, Prim.vmgexitMsr]; rfl, ?_⟩
  exact good_of (pc := 0x198F2) (base_req hb (e := .msr s.msr) (.inl (by rw [h5]; rfl)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk rfl (by omega) fun _ _ => rfl) hl rfl (by decide) ⟨hq, h4⟩

theorem n_198F2 : StepAt H s0 s 0x198F2 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_28F2 Shim.Proof.dec_l_28F2
  obtain ⟨⟨l', rfl, hp, hpo⟩, he⟩ := ha
  have hl2 : l'.length ≤ 2 := by rcases hp with rfl | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;> simp
  obtain ⟨hx, hb', hk', hm⟩ := ret_post hb hk hl2 (H := H) (next := .ofNat (0x198F2 + 1))
  refine ⟨_, hx, good_of (pc := 0x198C5) hb' hk' (by omega) rfl (by decide) ?_⟩
  simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]
  exact ⟨hp, by rw [hm]; exact he, by unfold PutsOn at hpo ⊢; simpa using hpo⟩

theorem n_198C5 : StepAt H s0 s 0x198C5 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_28C5 Shim.Proof.dec_l_28C5
  have hA := hb.armed
  refine ⟨_, x_load (A := .ofNat 0xC1FF398) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (fun i hi => (ghcb_ok hA (a := 0xC1FF398) (n := 8) (by decide) (by decide) i hi).1), ?_⟩
  exact good_of (pc := 0x198CD) (base_k hb (safe_ld _ _ _ _) (safeL_at (a := 0xC1FF398) (n := 8) (by decide) (by decide)) _ _ _ _)
    (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_ld_mem]; exact putc_keep ha (by first | rfl | simp [S.set] | simp) (by first | exact ha.2.1 | (simp only [after_nil_mem]; exact ha.2.1) | (simp only [after_ld_mem]; exact ha.2.1)))

theorem n_198CD : StepAt H s0 s 0x198CD := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_28CD Shim.Proof.dec_l_28CD
  refine ⟨_, by simp [exec]; rfl, ?_⟩
  exact good_of (pc := 0x198CF) (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk (by simp [S.set]) (by omega) fun _ _ => rfl) hl rfl (by decide) (putc_keep ha (by first | rfl | simp [S.set] | simp) ha.2.1)

theorem n_198CF : StepAt H s0 s 0x198CF := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_28CF Shim.Proof.dec_l_28CF
  refine ⟨_, by xsimp, ?_⟩
  exact good_of (pc := 0x198D1) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact putc_keep ha (by first | rfl | simp [S.set] | simp) (by first | exact ha.2.1 | (simp only [after_nil_mem]; exact ha.2.1) | (simp only [after_ld_mem]; exact ha.2.1)))

theorem n_198D1 : StepAt H s0 s 0x198D1 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_28D1 Shim.Proof.dec_l_28D1
  refine ⟨_, by xsimp, ?_⟩
  by_cases hc : Keyproof.cond s.fl 5 = true
  · exact good_of (pc := 0x1983C) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
      (by simp [hc]) (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ⟨hl, .inr ha.2.1⟩)
  · exact good_of (pc := 0x198D7) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
      (by simp [hc]) (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact putc_keep ha (by first | rfl | simp [S.set] | simp) (by first | exact ha.2.1 | (simp only [after_nil_mem]; exact ha.2.1) | (simp only [after_ld_mem]; exact ha.2.1)))

theorem n_198D7 : StepAt H s0 s 0x198D7 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_28D7 Shim.Proof.dec_l_28D7
  have hA := hb.armed
  refine ⟨_, x_load (A := .ofNat 0xC1FF1F8) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (fun i hi => (ghcb_ok hA (a := 0xC1FF1F8) (n := 8) (by decide) (by decide) i hi).1), ?_⟩
  exact good_of (pc := 0x198DF) (base_k hb (safe_ld _ _ _ _) (safeL_at (a := 0xC1FF1F8) (n := 8) (by decide) (by decide)) _ _ _ _)
    (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_ld_mem]; exact putc_keep ha (by first | rfl | simp [S.set] | simp) (by first | exact ha.2.1 | (simp only [after_nil_mem]; exact ha.2.1) | (simp only [after_ld_mem]; exact ha.2.1)))

theorem n_198DF : StepAt H s0 s 0x198DF := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_28DF Shim.Proof.dec_l_28DF
  obtain ⟨hp, he, hpo⟩ := ha
  rcases hp with rfl | ⟨r, hr', rfl⟩ | ⟨r, hr', rfl⟩
  · obtain ⟨hx, hb', hk', hm⟩ := ret_post (l := []) hb hk (by decide) (H := H) (next := .ofNat (0x198DF + 1))
    refine ⟨_, hx, good_of (pc := 0x197FA) hb' hk' (by decide) rfl (by decide) ?_⟩
    exact ⟨rfl, by rw [hm]; exact he⟩
  · obtain ⟨hx, hb', hk', hm⟩ := ret_post hb hk (by simp) (H := H) (next := .ofNat (0x198DF + 1))
    refine ⟨_, hx, good_of (pc := 0x199CC) hb' hk' (by simp) rfl (by decide) ?_⟩
    obtain ⟨h6, h7⟩ := hpo rfl
    exact ⟨⟨r, hr', rfl⟩, by rw [hm]; exact he, by simpa using h6, by simpa using h7⟩
  · obtain ⟨hx, hb', hk', hm⟩ := ret_post hb hk (by simp) (H := H) (next := .ofNat (0x198DF + 1))
    refine ⟨_, hx, good_of (pc := 0x19A05) hb' hk' (by simp) rfl (by decide) ?_⟩
    exact ⟨⟨r, hr', rfl⟩, by rw [hm]; exact he⟩

end Shim.Stop
