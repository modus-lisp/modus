import Shim.Proof.Stop.StepP

/-! # STOP's steps: PUTS (its string, to the terminator) and HEX (the digits of RAX) -/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {H : Hw} {s0 s : S}

/-- STOP's strings end in a terminator: a byte that is not one is followed by one of theirs. -/
theorem str_next {x : UInt64} (h : InStr x) (hz : codeAt x.toNat ≠ 0) : InStr (x + 1) := by
  have h84 : codeAt 0x19A84 = 0 := by decide +kernel
  unfold InStr at *
  have hx : x.toNat ≠ 0x19A84 := fun e => hz (by rw [e]; exact h84)
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; omega

theorem str_mem (hA : Armed H s) {x : UInt64} (h : InStr x) : s.st.mem x = codeAt x.toNat := by
  have := hA.mem_code (x := x.toNat) (.inr (.inl ⟨by unfold InStr wipeEndAt low at *; omega, by unfold InStr at h; omega⟩))
    (by unfold InStr at h; omega)
  rwa [UInt64.ofNat_toNat] at this

theorem str_low {x : UInt64} (h : InStr x) : x.toNat < 0xA0000 := by unfold InStr at h; omega

/-- MOVZX's byte: the listing's. -/
theorem rd1 (hA : Armed H s) {x : UInt64} (h : InStr x) : rdM s.see x 1 = (codeAt x.toNat).toNat := by
  simp only [rdM, List.range, List.range.loop, List.foldr, Nat.mul_zero, Nat.add_zero, show (UInt64.ofNat 0) = 0 from rfl,
    UInt64.add_zero]
  rw [hA.see_low (str_low h), str_mem hA h]

theorem n_199BC : StepAt H s0 s 0x199BC := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29BC Shim.Proof.dec_l_29BC
  have hA := hb.armed
  obtain ⟨h1, h2, h3⟩ := ha
  refine ⟨_, x_movzx (A := s.reg 6) (by simp [S.kc, Keyproof.C.ea]) (hA.ok_low (str_low h3)), ?_⟩
  refine good_of (pc := 0x199BF) (base_after hb (safe_ld _ _ _ _) (safeL_ld fun i hi => by
      rw [show i = 0 by omega, show (UInt64.ofNat 0) = 0 from rfl, UInt64.add_zero]; unfold InStr at h3; unfold Hidden Secret0 CopyPage; omega)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk (by simp [S.set]) (by omega) fun _ _ => by simp [S.set]) hl rfl (by decide) ?_
  simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]
  refine ⟨h1, by simp only [S.set, after_ld_mem]; exact h2, by simpa [S.set] using h3, ?_⟩
  simp only [S.set, if_pos, after_reg, if_neg (show (6 : Nat) ≠ 0 by decide)]
  rw [rd1 hA h3]

theorem n_199BF : StepAt H s0 s 0x199BF := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29BF Shim.Proof.dec_l_29BF
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ha
  refine good_of (pc := 0x199C1) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) ?_
  simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]
  refine ⟨h1, h2, h3, ?_⟩
  have := (codeAt (s.reg 6).toNat).toNat_lt
  simp only [h4, u64_toNat_ofNat_lt (show (codeAt (s.reg 6).toNat).toNat < 2 ^ 64 by omega), Nat.and_self]
  rw [Nat.mod_eq_of_lt (by omega)]
  have key : ∀ b : UInt8, (b.toNat = 0) ↔ b = 0 := fun b => ⟨fun h => UInt8.toNat_inj.mp h, fun h => by rw [h]; rfl⟩
  simp only [key]

theorem n_199C1 : StepAt H s0 s 0x199C1 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29C1 Shim.Proof.dec_l_29C1
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ha
  by_cases hc : s.fl.zf = true
  · exact good_of (pc := 0x199D4) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
      (by simp [Keyproof.cond, hc]) (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ⟨h1, h2⟩)
  · exact good_of (pc := 0x199C7) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
      (by simp [Keyproof.cond, hc]) (by decide)
      (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]
          exact ⟨h1, h2, h3, by rw [h4] at hc; simpa using hc⟩)

theorem n_199C7 : StepAt H s0 s 0x199C7 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29C7 Shim.Proof.dec_l_29C7
  obtain ⟨⟨r, hr', rfl⟩, h2, h3, h4⟩ := ha
  obtain ⟨hx, hb', hk', hm⟩ := call_post hb hk (by simp) (H := H) (0x199AF : UInt64) (.ofNat (0x199C7 + 5))
  refine ⟨_, hx, good_of (pc := 0x199AF) hb' hk' (by simp) rfl (by decide) ?_⟩
  simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]
  exact ⟨.inr (.inl ⟨r, hr', rfl⟩), ek_keep h2 hm, fun _ => ⟨by simpa using h3, by simpa using h4⟩⟩

theorem n_199CC : StepAt H s0 s 0x199CC := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29CC Shim.Proof.dec_l_29CC
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ha
  refine good_of (pc := 0x199CF) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) ?_
  simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]
  refine ⟨h1, h2, ?_⟩
  have := str_next h3 h4
  try simp only [if_pos]
  have e : UInt64.ofNat (((s.reg 6).toNat + 1) % 18446744073709551616) = s.reg 6 + 1 := by
    apply UInt64.toNat_inj.mp; rw [u64_toNat_ofNat_lt (Nat.mod_lt _ (by decide)), UInt64.toNat_add]; rfl
  rw [e]; exact this

theorem n_199CF : StepAt H s0 s 0x199CF := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29CF Shim.Proof.dec_l_29CF
  refine ⟨_, by xsimp, ?_⟩
  exact good_of (pc := 0x199BC) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ha)

theorem n_199D4 : StepAt H s0 s 0x199D4 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29D4 Shim.Proof.dec_l_29D4
  obtain ⟨⟨r, hr', rfl⟩, h2⟩ := ha
  obtain ⟨hx, hb', hk', hm⟩ := ret_post (l := []) hb hk (by decide) (H := H) (next := .ofNat (0x199D4 + 1))
  have he : EK (retS s r).st.mem (retS s r).xmm := by rw [hm]; exact h2
  simp only [putsRets, List.mem_cons, List.mem_nil_iff, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hx, good_of (pc := 0x197D4) hb' hk' (by decide) rfl (by decide) ⟨rfl, he⟩⟩
  · exact ⟨_, hx, good_of (pc := 0x197E8) hb' hk' (by decide) rfl (by decide) ⟨rfl, he⟩⟩
  · exact ⟨_, hx, good_of (pc := 0x1980E) hb' hk' (by decide) rfl (by decide) ⟨rfl, he⟩⟩
  · exact ⟨_, hx, good_of (pc := 0x19822) hb' hk' (by decide) rfl (by decide) ⟨rfl, he⟩⟩
  · exact ⟨_, hx, good_of (pc := 0x1983A) hb' hk' (by decide) rfl (by decide) ⟨by decide, .inr he⟩⟩

/-! ## HEX -/

theorem n_199D5 : StepAt H s0 s 0x199D5 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29D5 Shim.Proof.dec_l_29D5
  refine ⟨_, by simp [exec]; rfl, ?_⟩
  exact good_of (pc := 0x199D9) (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk (by simp [S.set]) (by omega) fun _ _ => rfl) hl rfl (by decide) ha

theorem n_199D9 : StepAt H s0 s 0x199D9 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29D9 Shim.Proof.dec_l_29D9
  refine ⟨_, by xsimp, ?_⟩
  exact good_of (pc := 0x199DE) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ha)

theorem n_199DE : StepAt H s0 s 0x199DE := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29DE Shim.Proof.dec_l_29DE
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨rfl, h2⟩ := ha
  exact good_of (pc := 0x199E8) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ⟨⟨0x197DC, by decide, rfl⟩, h2⟩)

/-- HEX's steps that move registers other than RSP: `(∃ r ∈ hexRets, l = [r]) ∧ EK` kept. -/
syntax "hexq " ident ident num : tactic
set_option hygiene false in
macro_rules
  | `(tactic| hexq $c $d $n) => `(tactic| (
      intro l hb hr hk hl ha
      enter $c $d
      refine ⟨_, by xsimp, ?_⟩
      exact good_of (pc := $n) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
        rfl (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ha)))

theorem n_199E3 : StepAt H s0 s 0x199E3 := by hexq Shim.Proof.code_29E3 Shim.Proof.dec_l_29E3 0x199E8
theorem n_199E8 : StepAt H s0 s 0x199E8 := by hexq Shim.Proof.code_29E8 Shim.Proof.dec_l_29E8 0x199EB
theorem n_199EF : StepAt H s0 s 0x199EF := by hexq Shim.Proof.code_29EF Shim.Proof.dec_l_29EF 0x199F2

theorem n_199EB : StepAt H s0 s 0x199EB := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29EB Shim.Proof.dec_l_29EB
  refine ⟨_, by simp [exec]; rfl, ?_⟩
  exact good_of (pc := 0x199EF) (base_quiet hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk (by simp [S.set]) (by omega) fun _ _ => rfl) hl rfl (by decide) ha

theorem n_199F2 : StepAt H s0 s 0x199F2 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29F2 Shim.Proof.dec_l_29F2
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2⟩ := ha
  refine good_of (pc := 0x199F5) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) ?_
  simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]
  refine ⟨h1, h2, ?_⟩
  try simp only [if_pos]
  have := Nat.and_le_right (n := (s.reg 0).toNat % 4294967296) (m := 15)
  rw [u64_toNat_ofNat_lt (by omega)]; omega

theorem n_199F5 : StepAt H s0 s 0x199F5 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29F5 Shim.Proof.dec_l_29F5
  refine ⟨_, by xsimp, ?_⟩
  obtain ⟨h1, h2, h3⟩ := ha
  exact good_of (pc := 0x199FC) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]
                        exact ⟨h1, h2, by simpa using h3, by first | rfl | (simp; done) | (simp; rfl)⟩)

theorem n_199FC : StepAt H s0 s 0x199FC := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_29FC Shim.Proof.dec_l_29FC
  have hA := hb.armed
  obtain ⟨h1, h2, h3, h4⟩ := ha
  have hA' : s.reg 2 + s.reg 0 = .ofNat (0x19A20 + (s.reg 0).toNat) := by
    rw [h4, ← u64_ofNat_add, UInt64.ofNat_toNat]; rfl
  have hlt : (UInt64.ofNat (0x19A20 + (s.reg 0).toNat)).toNat < 0x19A30 := by rw [u64_toNat_ofNat_lt (by omega)]; omega
  refine ⟨_, x_movzx (A := .ofNat (0x19A20 + (s.reg 0).toNat)) (by simp [S.kc, Keyproof.C.ea, hA']) (hA.ok_low (by omega)), ?_⟩
  refine good_of (pc := 0x19A00) (base_after hb (safe_ld _ _ _ _) (safeL_at (by omega) (by omega))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl)
    (stk_keep hk (by simp [S.set]) (by omega) fun _ _ => by simp [S.set]) hl rfl (by decide) ?_
  simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]
  exact ⟨h1, by simp only [S.set, after_ld_mem]; exact h2⟩

theorem n_19A00 : StepAt H s0 s 0x19A00 := by
  intro l hb hr hk hl ha
  enter Shim.Proof.code_2A00 Shim.Proof.dec_l_2A00
  obtain ⟨⟨r, hr', rfl⟩, h2⟩ := ha
  obtain ⟨hx, hb', hk', hm⟩ := call_post hb hk (by simp) (H := H) (0x199AF : UInt64) (.ofNat (0x19A00 + 5))
  refine ⟨_, hx, good_of (pc := 0x199AF) hb' hk' (by simp) rfl (by decide) ?_⟩
  simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte]
  exact ⟨.inr (.inr ⟨r, hr', rfl⟩), ek_keep h2 hm, fun h => by simp at h⟩

theorem n_19A05 : StepAt H s0 s 0x19A05 := by
  intro l hb hr hk hl ha
  enterT code_19A05 dec_19A05
  obtain ⟨v, f, hx⟩ := x_dec (H := H) (next := .ofNat (0x19A05 + 2)) (s := s) 7
  refine ⟨_, hx, ?_⟩
  exact good_of (pc := 0x19A07) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
    rfl (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ha)

theorem n_19A07 : StepAt H s0 s 0x19A07 := by
  intro l hb hr hk hl ha
  enterT code_19A07 dec_19A07
  refine ⟨_, by xsimp, ?_⟩
  by_cases hc : Keyproof.cond s.fl 5 = true
  · exact good_of (pc := 0x199EB) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
      (by simp [hc]) (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ha)
  · exact good_of (pc := 0x19A0D) (base_k hb (safe_nil _ _) safeL_nil _ _ _ _) (stk_keep hk (by simp) (by omega) fun _ _ => by simp) hl
      (by simp [hc]) (by decide) (by simp only [AtM, AtM1, AtM2, AtM3, AtM4, AtM5, AtM6, AtM7, AtM8, Nat.reduceLT, reduceIte, after_nil_mem]; exact ha)

theorem n_19A0D : StepAt H s0 s 0x19A0D := by
  intro l hb hr hk hl ha
  enterT code_19A0D dec_19A0D
  obtain ⟨⟨r, hr', rfl⟩, h2⟩ := ha
  obtain ⟨hx, hb', hk', hm⟩ := ret_post (l := []) hb hk (by decide) (H := H) (next := .ofNat (0x19A0D + 1))
  have he : EK (retS s r).st.mem (retS s r).xmm := by rw [hm]; exact h2
  simp only [hexRets, List.mem_cons, List.mem_nil_iff, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hx, good_of (pc := 0x197DC) hb' hk' (by decide) rfl (by decide) ⟨rfl, he⟩⟩
  · exact ⟨_, hx, good_of (pc := 0x197F0) hb' hk' (by decide) rfl (by decide) ⟨rfl, he⟩⟩
  · exact ⟨_, hx, good_of (pc := 0x19802) hb' hk' (by decide) rfl (by decide) ⟨rfl, he⟩⟩
  · exact ⟨_, hx, good_of (pc := 0x19816) hb' hk' (by decide) rfl (by decide) ⟨rfl, he⟩⟩
  · exact ⟨_, hx, good_of (pc := 0x1982E) hb' hk' (by decide) rfl (by decide) ⟨rfl, he⟩⟩

end Shim.Stop
