import Keyproof.Proof.Crypt

/-! # GCM-TAG: the hash of the AAD, the payload and the lengths, and the tag -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false
set_option maxRecDepth 100000

/-- The stack below a PUSH. -/
theorem stack_down {s s' : C} {d : Nat} (hst : StackOK s d) (hd : 8 ≤ d) (h4 : s'.reg 4 = s.reg 4 - 8) : StackOK s' (d - 8) := by
  obtain ⟨h1, h2, h3⟩ := hst
  have e : (s.reg 4 - 8).toNat = (s.reg 4).toNat - 8 := toNat_sub8 _ (by omega)
  unfold StackOK
  rw [h4, e]
  refine ⟨by omega, by omega, fun k hk => ?_⟩
  have := h3 k (by omega)
  rw [show (s.reg 4).toNat - 8 - (d - 8) + k = (s.reg 4).toNat - d + k by omega]
  exact this

/-- The loop's head, after `j` blocks of the AAD and the payload. -/
structure TInv (c : C) (n j : Nat) (s : C) : Prop where
  rip : s.rip = 0x21372
  reg : ∀ q, q ≠ 1 → q ≠ 6 → s.reg q = c.reg q
  rcx : s.reg 1 = UInt64.ofNat (n + 3 - j)
  rsi : s.reg 6 = 0x22030 + UInt64.ofNat (16 * j)
  ok : s.ok = c.ok
  mem : ∀ a, ¬ Below c 24 a → s.mem a = c.mem a
  code : CodeOK s
  lt : j < n + 3

/-- After the loop. -/
structure TAfter (c : C) (s : C) : Prop where
  rip : s.rip = 0x21397
  reg : ∀ q, q ≠ 1 → q ≠ 6 → s.reg q = c.reg q
  ok : s.ok = c.ok
  mem : ∀ a, ¬ Below c 24 a → s.mem a = c.mem a
  code : CodeOK s

theorem tag_body (H : Hw) {P : C → Prop} (c : C) (d n : Nat) (hd : 24 ≤ d) (hn : n ≤ 250) (hcall : Call c d)
    (j : Nat) (s : C) (hi : TInv c n j s)
    (kmore : j + 1 < n + 3 → ∀ s', TInv c n (j + 1) s' → ∃ c'', Reach H s' c'' ∧ P c'')
    (kdone : j + 1 = n + 3 → ∀ s', TAfter c s' → ∃ c'', Reach H s' c'' ∧ P c'') : ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := hi.code
  have hok : RamOK s := by intro a ha; rw [hi.ok]; exact hcall.ram a ha
  have hr := hi.rip
  have hst : StackOK s d := stack_of_reg (hi.reg 4 (by decide) (by decide)) hcall.stack
  have hj := hi.lt
  have hrsi : (s.reg 6).toNat = 0x22030 + 16 * j := by rw [hi.rsi]; simp [UInt64.toNat_add]; omega
  have ha : (s.reg 1).toNat % mask W.d = n + 3 - j := by rw [hi.rcx]; simp [mask, W.bits]; omega
  refine reach_movdqu (at_372 hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) hok (fun i hi' => by
    simp only [C.ea]; simp [InRam, hrsi]; omega) (by simp [zr]) ?_
  try dsimp only
  xstep at_376
  xstep at_37C
  refine reach_dot (at_381 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hc hok hst (by omega) (by simp [zr])
    (fun xd hd0 hd4 hc => ?_)
  try dsimp only
  xstep at_386
  have hb : 24 ≤ (s.reg 4).toNat := by have := hst.1; omega
  have hb2 : (s.reg 4).toNat + 8 < 2 ^ 32 := hst.2.1
  have e8 := toNat_sub8 (s.reg 4) (by omega)
  have h4 := hi.reg 4 (by decide) (by decide)
  have h4' : (s.reg 4).toNat = (c.reg 4).toNat := by rw [h4]
  refine reach_named _ (fun S hS => ?_)
  have hrS : S.rip = 0x2138B := by rw [hS]
  have hcS : CodeOK S := by rw [hS]; exact hc
  have hokS : RamOK S := by rw [hS]; exact hok
  have hregS : S.reg = s.reg := by rw [hS]
  have hmemS : ∀ a, ¬ Below c 24 a → S.mem a = c.mem a := by
    intro a hb1
    rw [hS]
    unfold Below at hb1
    simp only
    rw [wr_out _ _ _ _ _ (by omega) (by rw [e8]; omega)]
    exact hi.mem a (by unfold Below; omega)
  have hokS' : S.ok = s.ok := by rw [hS]
  clear hS hc hok hr
  have hc := hcS
  have hok := hokS
  have hr := hrS
  gstep at_38B
  gstep at_38F
  refine reach_jcc (at_391 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) (by simp [zr]) (by simp [zr]) ?_
  try dsimp only
  rw [cond_jnz]
  dsimp only
  rw [szp_zf, hregS, ha, dec_val (n + 3 - j) (by omega) (by omega)]
  by_cases hmore : j + 1 < n + 3
  · rw [if_pos (show (!decide (n + 3 - j - 1 = 0)) = true by simp; omega)]
    refine kmore hmore _ ⟨rfl, fun q h1 h6 => ?_, ?_, ?_, by simp [hokS', hi.ok], fun a hb1 => ?_, hc, hmore⟩
    · simp [h1, h6, hregS, hi.reg q h1 h6]
    · dsimp only
      rw [Option.getD_some, Nat.mod_eq_of_lt (show n + 3 - j - 1 < mask W.d by simp only [mask, W.bits]; omega),
        show n + 3 - j - 1 = n + 3 - (j + 1) by omega, if_pos rfl]
    · apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add, hregS, hrsi, mask, W.bits]
      omega
    · exact hmemS a hb1
  · rw [if_neg (show ¬ (!decide (n + 3 - j - 1 = 0)) = true by simp; omega)]
    refine kdone (by omega) _ ⟨rfl, fun q h1 h6 => ?_, by simp [hokS', hi.ok], fun a hb1 => ?_, hc⟩
    · simp [h1, h6, hregS, hi.reg q h1 h6]
    · exact hmemS a hb1

theorem u64_pp (a : UInt64) : a - 8 - 8 + 8 + 8 = a := by
  rw [UInt64.sub_add_cancel, UInt64.sub_add_cancel]

/-- GCM-TAG after its loop: the lengths block, its product, and the tag. -/
theorem tag_tail (H : Hw) {P : C → Prop} (c : C) (d : Nat) (hd : 24 ≤ d) (hcall : Call c d) (s : C) (hi : TAfter c s)
    (k : ∀ c', Ret c c' 24 (fun q => q = 0 ∨ q = 1 ∨ q = 6) (fun _ => False) → CodeOK c' → ∃ c'', Reach H c' c'' ∧ P c'') :
    ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := hi.code
  have hok : RamOK s := by intro a ha; rw [hi.ok]; exact hcall.ram a ha
  have hr := hi.rip
  have h4 := hi.reg 4 (by decide) (by decide)
  have hst : StackOK s d := stack_of_reg h4 hcall.stack
  have hb : 24 ≤ (s.reg 4).toNat := by have := hst.1; omega
  have hb2 : (s.reg 4).toNat + 8 < 2 ^ 32 := hst.2.1
  have e8 := toNat_sub8 (s.reg 4) (by omega)
  have e16 := toNat_sub8 (s.reg 4 - 8) (by omega)
  have hdl := hst.1
  gstep at_397
  refine reach_push (at_39C hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok hst (by omega) (by simp [zr]) hc (fun hc => ?_)
  try dsimp only
  have hst1 : StackOK _ (d - 8) := stack_down hst (by omega) (s' := ({ s with reg := fun q => if q = 4 then s.reg 4 - 8 else s.reg q } : C)) (by simp)
  gstep at_39D
  gstep at_39F
  refine reach_push (at_3A2 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (stack_of_reg (by simp) hst1) (by omega)
    (by simp [zr]) hc (fun hc => ?_)
  try dsimp only
  have hst2 : StackOK ({ s with reg := fun q => if q = 4 then s.reg 4 - 8 - 8 else s.reg q } : C) (d - 8 - 8) :=
    stack_down hst1 (by omega) (by simp)
  refine reach_movdqu (at_3A3 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (fun i hi' => by
    simp only [C.ea]; simp [UInt64.toNat_add, e16, e8]
    have := (hst.2.2 (d - 16 + i) (by omega)).1
    rw [show (s.reg 4).toNat - d + (d - 16 + i) = (s.reg 4).toNat - 8 - 8 + i by omega] at this
    rw [Nat.mod_eq_of_lt (by omega)]; exact this) (by simp [zr]) ?_
  try dsimp only
  refine reach_pop (at_3A8 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (stack_of_reg (by simp) hst2) (by simp [zr]) ?_
  try dsimp only
  refine reach_pop (at_3A9 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok
    (stack_of_reg (by simp [UInt64.sub_add_cancel]) hst1) (by simp [zr]) ?_
  try dsimp only
  refine reach_named _ (fun S hS => ?_)
  have hrS : S.rip = 0x213AA := by rw [hS]
  have hcS : CodeOK S := by rw [hS]; exact hc
  have hokS : RamOK S := by rw [hS]; exact hok
  have h4S : S.reg 4 = s.reg 4 := by rw [hS]; simp [u64_pp]
  have hregS : ∀ q, q ≠ 0 → q ≠ 1 → q ≠ 6 → S.reg q = c.reg q := by
    intro q h0 h1 h6; rw [hS]; simp [h0]
    by_cases h4 : q = 4
    · subst h4; simp [u64_pp, hi.reg 4 (by decide) (by decide)]
    · simp [h4, hi.reg q h1 h6]
  have hmemS : ∀ a, ¬ Below c 24 a → S.mem a = c.mem a := by
    intro a hb1
    rw [hS]
    unfold Below at hb1
    rw [← hi.reg 4 (by decide) (by decide)] at hb1
    simp only [Nat.reduceEqDiff, ite_true, ite_false]
    rw [wr_out _ _ _ _ _ (by rw [e16]; omega) (by rw [e16, e8]; omega), wr_out _ _ _ _ _ (by rw [e8]; omega) (by rw [e8]; omega)]
    exact hi.mem a (by unfold Below; rw [← hi.reg 4 (by decide) (by decide)]; omega)
  have hokS' : S.ok = s.ok := by rw [hS]
  clear hS hc hok hr hst1 hst2
  have hc := hcS
  have hok := hokS
  have hr := hrS
  have hstS : StackOK S d := stack_of_reg h4S hst
  xstep at_3AA
  refine reach_dot (at_3AF hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hc hok hstS (by omega) (by simp [zr])
    (fun xd hd0 hd4 hc => ?_)
  try dsimp only
  xstep at_3B4
  xstep at_3BA
  xstep at_3BF
  xstep at_3C4
  refine reach_aes (at_3CA hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hc hok hstS (by omega) (by simp [zr])
    (fun xa ha0 ha5 hc => ?_)
  try dsimp only
  xstep at_3CF
  have eS8 := toNat_sub8 (S.reg 4) (by rw [h4S]; omega)
  have eS16 := toNat_sub8 (S.reg 4 - 8) (by rw [eS8, h4S]; omega)
  have hS4 : (S.reg 4).toNat = (c.reg 4).toNat := by rw [h4S, hi.reg 4 (by decide) (by decide)]
  refine reach_named _ (fun T hT => ?_)
  have hrT : T.rip = 0x213D4 := by rw [hT]
  have hcT : CodeOK T := by rw [hT]; exact hc
  have hokT : RamOK T := by rw [hT]; exact hok
  have hregT : T.reg = S.reg := by rw [hT]
  have hokT' : T.ok = S.ok := by rw [hT]
  have hmemT : ∀ a, ¬ Below c 24 a → T.mem a = c.mem a := by
    intro a hb1; rw [hT]; unfold Below at hb1; dsimp only
    have hsc : (s.reg 4).toNat = (c.reg 4).toNat := by rw [h4]
    have := e8
    have := hS4
    rw [wr_out _ _ _ _ _ (by rw [eS16]; omega) (by rw [eS16, eS8]; omega), wr_out _ _ _ _ _ (by rw [eS8]; omega) (by rw [eS8]; omega),
      wr_out _ _ _ _ _ (by rw [eS8]; omega) (by rw [eS8]; omega)]
    exact hmemS a (by unfold Below; omega)
  clear hT hc hok hr
  have hc := hcT
  have hok := hokT
  have hr := hrT
  have h4T : T.reg 4 = c.reg 4 := by rw [hregT, h4S, hi.reg 4 (by decide) (by decide)]
  have hstT : StackOK T d := stack_of_reg h4T hcall.stack
  have hrd : rd T.mem (T.reg 4) 8 = rd c.mem (c.reg 4) 8 := by
    rw [h4T]; exact rd_ret (W := fun _ => False) hcall.stack (fun a h => h.elim) (fun a hb _ => hmemT a hb)
  refine reach_ret (at_3D4 hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) hok hstT
    (by rw [hrd]; exact hcall.ret) ?_
  refine k _ ⟨by simp [hrd], by simp [h4T], fun q h4' hR => ?_, by simp [hokT', hokS', hi.ok], fun a hb _ => hmemT a hb⟩ hc
  simp only [not_or] at hR
  obtain ⟨h0, h1, h6⟩ := hR
  simp [h4', hregT, hregS q h0 h1 h6]

theorem tag_loop (H : Hw) {P : C → Prop} (c : C) (d n : Nat) (hd : 24 ≤ d) (hn : n ≤ 250) (hcall : Call c d)
    (k : ∀ c', Ret c c' 24 (fun q => q = 0 ∨ q = 1 ∨ q = 6) (fun _ => False) → CodeOK c' → ∃ c'', Reach H c' c'' ∧ P c'') :
    ∀ m j s, n + 3 - j = m + 1 → TInv c n j s → ∃ c'', Reach H s c'' ∧ P c'' := by
  intro m
  induction m with
  | zero =>
    intro j s hm hi
    exact tag_body H c d n hd hn hcall j s hi (fun h => by omega) (fun _ s' h' => tag_tail H c d hd hcall s' h' k)
  | succ m ih =>
    intro j s hm hi
    exact tag_body H c d n hd hn hcall j s hi (fun _ s' h' => ih (j + 1) s' (by omega) h') (fun h => by omega)

/-- **GCM-TAG.** -/
theorem tag_spec (H : Hw) {P : C → Prop} (c : C) (d n : Nat) (hd : 24 ≤ d) (hn : n ≤ 250) (hr : c.rip = 0x21364)
    (hcall : Call c d) (h12 : c.reg 12 = 0x22000) (h3 : c.reg 3 = UInt64.ofNat n)
    (k : ∀ c', Ret c c' 24 (fun q => q = 0 ∨ q = 1 ∨ q = 6) (fun _ => False) → CodeOK c' → ∃ c'', Reach H c' c'' ∧ P c'') :
    ∃ c'', Reach H c c'' ∧ P c'' := by
  have hc := hcall.code
  have hok := hcall.ram
  xstep at_364
  gstep at_369
  gstep at_36E
  refine tag_loop H c d n hd hn hcall k (n + 2) 0 _ (by omega) ⟨rfl, fun q h1 h6 => ?_, ?_, ?_, rfl, fun a _ => rfl, hc, by omega⟩
  · simp [h1, h6]
  · apply UInt64.toNat_inj.mp
    simp [C.ea, h3, UInt64.toNat_add]
  · apply UInt64.toNat_inj.mp
    simp [C.ea, h12, UInt64.toNat_add]

end Keyproof.Proof
