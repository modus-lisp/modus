import Shim.Proof.Stop.StepK

/-! # STOP's steps: the second test of the count, the copy and the message page zeroed, and the wipe of RAM from 1 MB

The three REP STOSQ are proved by their invariant (`AtM` at 0x19795, 0x197A2, 0x197C5): `k` elements done, `[base, base + 8k)` zero,
RCX and RDI where `k` puts them; one element takes `k` to `k + 1`, and at `k = N` the next instruction.  The wipe is `wipeN` =
0x15DE0000 elements: nothing here runs it. -/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {H : Hw} {s0 s : S}

theorem RZ_add {g : Nat → UInt64} {rs : List Nat} {r : Nat} (h : RZ g rs) :
    RZ (fun q => if q = r then 0 else g q) (r :: rs) := by
  intro q hq
  by_cases e : q = r
  · simp [e]
  · simp only [e, if_false]; exact h q ((List.mem_cons.mp hq).resolve_left e)

theorem wipeEnd_cases (h : Armed H s) : (word s.st.mem wipeEndAt = 0 ∧ PZ s.st.mem 0x811000 0x1000) ∨
    (word s.st.mem wipeEndAt = ramEnd ∧ ∀ x : UInt64, kernelAt ≤ x.toNat → x.toNat < ramEnd → s.ok x = true) := h.wipe

theorem n_19778 : StepAt H s0 s 0x19778 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2778 Shim.Proof.dec_l_2778
  have hA := hb.armed
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  refine ⟨_, x_load (A := .ofNat 0x19A10) (by simp [S.kc, Keyproof.C.ea] <;> rfl) (fun i hi => by
    rw [u64_ofNat_add]; exact hA.ok_low (by rw [u64_toNat_ofNat_lt (by omega)]; omega)), ?_⟩
  exact good_of (base_k hb (safe_ld _ _ _ _) (safeL_at (a := 0x19A10) (n := 8) (by decide) (by decide)) _ _ _ _)
    (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]; exact ⟨h1, h2, h3, RZ_upd _ (by decide) h4, by simp only [after_ld_mem]; exact h5⟩)

theorem n_1977F : StepAt H s0 s 0x1977F := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_277F Shim.Proof.dec_l_277F
  obtain ⟨f, hx⟩ := x_cmp (H := H) (next := .ofNat (0x1977F + 4)) (s := s) .q 1 1
  refine ⟨_, hx, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  exact good_of (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    ⟨h1, h2, h3, h4, by simp only [after_nil_mem]; exact h5⟩

theorem n_19783 : StepAt H s0 s 0x19783 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2783 Shim.Proof.dec_l_2783
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  by_cases hc : Keyproof.cond s.fl 5 = true
  · exact good_of (pc := 0x1983A) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
      (by simp [hc]) (by decide) ⟨hl, .inr ⟨by simp only [after_nil_mem]; exact h5, h3⟩⟩
  · exact good_of (pc := 0x19789) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
      (by simp [hc]) (by decide) ⟨h1, h2, h3, h4, by simp only [after_nil_mem]; exact h5⟩

theorem n_19789 : StepAt H s0 s 0x19789 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2789 Shim.Proof.dec_l_2789
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  exact good_of (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    ⟨h1, h2, h3, RZ_add h4, by simp only [after_nil_mem]; exact h5⟩

theorem n_1978B : StepAt H s0 s 0x1978B := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_278B Shim.Proof.dec_l_278B
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  exact good_of (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    ⟨h1, h2, h3, RZ_upd _ (by decide) h4, by simp only [after_nil_mem]; exact h5, by simp⟩

theorem n_19790 : StepAt H s0 s 0x19790 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2790 Shim.Proof.dec_l_2790
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
  exact good_of (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl rfl (by decide)
    ⟨h1, h2, h3, RZ_upd _ (by decide) h4, by simp only [after_nil_mem]; exact h5, 0, by decide, by simp, by simp [h6],
      fun i hi => absurd hi (by omega)⟩

/-- The two REP STOSQ over low pages, and the wipe: one element, from `k` done to `k + 1`. -/
theorem rep_elem {k N B : Nat} (hA : Armed H s) (hN : B + 8 * N < 2 ^ 32) (hk : k < N) (hd : s.df = false) (h0 : s.reg 0 = 0)
    (h1 : s.reg 1 = .ofNat (N - k)) (h7 : s.reg 7 = .ofNat (B + 8 * k))
    (hok : ∀ i < 8, s.ok (.ofNat (B + 8 * k) + .ofNat i) = true) {next : UInt64} :
    exec H next s (.rep .stosq) = some (repS s) ∧ (repS s).reg 1 = .ofNat (N - (k + 1)) ∧
      (repS s).reg 7 = .ofNat (B + 8 * (k + 1)) ∧ (repS s).st.mem = wrM s.st.mem (.ofNat (B + 8 * k)) 8 0 ∧
      (∀ r, r ≠ 1 → r ≠ 7 → (repS s).reg r = s.reg r) := by
  have hc := rep_cnt (k := k) (N := N) (by omega) hk h1
  refine ⟨x_rep hd hc.1 (by rw [h7]; exact hok), ?_, ?_, ?_, ?_⟩
  · rw [repS_reg]; simp [hc.2]
  · rw [repS_reg, if_neg (by decide), if_pos rfl, h7, rep_di (by omega)]
  · rw [repS_mem, h7, h0]; rfl
  · intro r a b; rw [repS_reg]; by_cases e : r = 6 <;> simp [e, a, b]

theorem rep_done {k N : Nat} (hN : N < 2 ^ 40) (hkN : k = N) (hd : s.df = false) (h1 : s.reg 1 = .ofNat (N - k)) {next : UInt64} :
    exec H next s (.rep .stosq) = some { s with rip := next } :=
  x_rep0 hd (by rw [h1, hkN, Nat.sub_self]; rfl)

theorem n_19795 : StepAt H s0 s 0x19795 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2795 Shim.Proof.dec_l_2795
  have hA := hb.armed
  obtain ⟨h1, h2, h3, h4, h5, k, hkN, hc, hd, hz⟩ := ha
  have h0 : s.reg 0 = 0 := h4 0 (by decide)
  by_cases e : k = 0x200
  · refine ⟨_, rep_done (N := 0x200) (by decide) e h2 hc, ?_⟩
    subst e
    exact good_of (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
      (stk_keep hk rfl (by omega) fun _ _ => rfl) hl rfl (by decide) ⟨h1, h2, h3, h4, h5, hz⟩
  · obtain ⟨hx, r1, r7, rm, ro⟩ := rep_elem (N := 0x200) (B := 0x1C000) hA (by decide) (by omega) h2 h0 hc hd (fun i hi => by
      rw [u64_ofNat_add]; exact hA.ok_low (by rw [u64_toNat_ofNat_lt (by omega)]; omega)) (H := H) (next := .ofNat (0x19795 + 3))
    refine ⟨_, hx, ?_⟩
    exact good_of (pc := 0x19795) (base_rep (k := k) (N := 0x200) (B := 0x1C000) hb h0 hd (by omega) (by decide) fun i hi => notProt_low (by omega) (by omega))
      (rep_stk (B := 0x1C000) (k := k) hk hl hd (by omega) (by omega)) hl hr (by decide)
      ⟨h1, h2, h3, fun r hr' => by rw [ro r (by simp [regsA] at hr'; omega) (by simp [regsA] at hr'; omega)]; exact h4 r hr',
        by rw [rm]; exact kz_keep0 h5 _ _, k + 1, by omega, r1, r7, by rw [rm, show 8 * (k + 1) = 8 * k + 8 by omega]; exact pz_grow0 hz 8 (by omega)⟩

end Shim.Stop
