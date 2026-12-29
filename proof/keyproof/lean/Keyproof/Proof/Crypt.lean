import Keyproof.Proof.Br

/-! # GCM-CRYPT: the payload's blocks, in place -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false
set_option maxRecDepth 100000

/-- The payload's first `n` blocks. -/
def Payload (n : Nat) (a : UInt64) : Prop := 0x22060 ≤ a.toNat ∧ a.toNat < 0x22060 + 16 * n

/-- What a routine that writes `W` and the `b` bytes below RSP leaves: the return taken, the registers but `R` kept. -/
structure Ret (c c' : C) (b : Nat) (R : Nat → Prop) (W : UInt64 → Prop) : Prop where
  rip : c'.rip = UInt64.ofNat (rd c.mem (c.reg 4) 8)
  rsp : c'.reg 4 = c.reg 4 + 8
  reg : ∀ q, q ≠ 4 → ¬ R q → c'.reg q = c.reg q
  ok : c'.ok = c.ok
  mem : ∀ a, ¬ Below c b a → ¬ W a → c'.mem a = c.mem a

theorem stack_of_reg {c s : C} {d : Nat} (h : s.reg 4 = c.reg 4) (hs : StackOK c d) : StackOK s d := by
  unfold StackOK; rw [h]; exact hs

theorem payload_sec {n : Nat} (hn : n ≤ 250) {a : UInt64} (h : Payload n a) : Sec a.toNat := by
  unfold Payload at h; unfold Sec msgPage; omega

/-- The return address is not below RSP, nor in a range `W` of `Sec` bytes. -/
theorem rd_ret {c s : C} {d b : Nat} {W : UInt64 → Prop} (hs : StackOK c d) (hW : ∀ a, W a → Sec a.toNat)
    (hm : ∀ a, ¬ Below c b a → ¬ W a → s.mem a = c.mem a) : rd s.mem (c.reg 4) 8 = rd c.mem (c.reg 4) 8 := by
  simp only [rd]
  apply foldr_congr_mem
  intro i hi x
  have hi' := List.mem_range.mp hi
  have hb := stack_bytes0 hs i hi'
  simp only at hb
  rw [hm _ (fun h => by unfold Below at h; omega) (fun h => hb.2.2.1 (hW _ h))]

/-- The loop's head, after `j` blocks. -/
structure CInv (c : C) (n j : Nat) (s : C) : Prop where
  rip : s.rip = 0x2132F
  reg : ∀ q, q ≠ 1 → q ≠ 6 → s.reg q = c.reg q
  rcx : s.reg 1 = UInt64.ofNat (n - j)
  rsi : s.reg 6 = 0x22060 + UInt64.ofNat (16 * j)
  ok : s.ok = c.ok
  mem : ∀ a, ¬ Below c 16 a → ¬ Payload n a → s.mem a = c.mem a
  code : CodeOK s
  le : j ≤ n

theorem crypt_done (H : Hw) {P : C → Prop} (c : C) (d n : Nat) (hd : 16 ≤ d) (hn : n ≤ 250) (hcall : Call c d)
    (k : ∀ c', Ret c c' 16 (fun q => q = 1 ∨ q = 6) (Payload n) → CodeOK c' → ∃ c'', Reach H c' c'' ∧ P c'')
    (j : Nat) (s : C) (hm : n - j = 0) (hi : CInv c n j s) : ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := hi.code
  have hok : RamOK s := by intro a ha; rw [hi.ok]; exact hcall.ram a ha
  have hr := hi.rip
  gstep at_32F
  refine reach_jcc (at_331 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) (by simp [zr]) (by simp [zr]) ?_
  have ha : (s.reg 1).toNat % mask W.d = 0 := by rw [hi.rcx]; simp [mask, W.bits]; omega
  simp only [ha, Nat.and_self, Keyproof.cond, szp, decide_true, Nat.reduceDiv, Nat.reduceMod, ite_true]
  have hst : StackOK s d := stack_of_reg (hi.reg 4 (by decide) (by decide)) hcall.stack
  have hrd : rd s.mem (s.reg 4) 8 = rd c.mem (c.reg 4) 8 := by
    rw [hi.reg 4 (by decide) (by decide)]; exact rd_ret hcall.stack (fun a h => payload_sec hn h) hi.mem
  refine reach_ret (at_363 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok hst (by simpa [hrd] using hcall.ret) ?_
  refine k _ ⟨by simp [hrd], by simp [hi.reg 4 (by decide) (by decide)], fun q h4 hq => ?_, by simp [hi.ok], fun a h1 h2 => by simpa using hi.mem a h1 h2⟩
    (fun i hh => hi.code i hh)
  simp only [h4, if_false]
  exact hi.reg q (fun h => hq (Or.inl h)) (fun h => hq (Or.inr h))

theorem crypt_body (H : Hw) {P : C → Prop} (c : C) (d n : Nat) (hd : 16 ≤ d) (hn : n ≤ 250) (hcall : Call c d)
    (j : Nat) (s : C) (hj0 : j < n) (hi : CInv c n j s)
    (kk : ∀ s', CInv c n (j + 1) s' → ∃ c'', Reach H s' c'' ∧ P c'') : ∃ c'', Reach H s c'' ∧ P c'' := by
  have hm : n - j = (n - j - 1) + 1 := by omega
  have hc := hi.code
  have hok : RamOK s := by intro a ha; rw [hi.ok]; exact hcall.ram a ha
  have hr := hi.rip
  have hst : StackOK s d := stack_of_reg (hi.reg 4 (by decide) (by decide)) hcall.stack
  have ha : (s.reg 1).toNat % mask W.d = n - j := by rw [hi.rcx]; simp [mask, W.bits]; omega
  have hj : j < n := by omega
  gstep at_32F
  refine reach_jcc (at_331 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) (by simp [zr]) (by simp [zr]) ?_
  try dsimp only
  have hne : ¬ (n - j = 0) := by omega
  simp only [ha, Nat.and_self, Keyproof.cond, szp, hne, decide_false, Nat.reduceDiv, Nat.reduceMod, ite_false, Bool.false_eq_true]
  xstep at_337
  xstep at_33C
  xstep at_341
  refine reach_aes (at_347 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hc hok hst hd (by simp [zr])
    (fun xa ha0 ha5 hc => ?_)
  try dsimp only
  have hrsi : (s.reg 6).toNat = 0x22060 + 16 * j := by rw [hi.rsi]; simp [UInt64.toNat_add]; omega
  refine reach_movdqu (at_34C hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (fun i hi' => by
    simp only [C.ea]; simp [InRam, hrsi]; omega) (by simp [zr]) ?_
  try dsimp only
  xstep at_350
  refine reach_store (at_354 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (by simp [stores]) (fun i hi' => by
    simp only [C.ea]; simp [InRam, Sec, NotCode, KeyByte, codePage, keysLo, msgPage, UInt64.toNat_add, hrsi]; omega) (by simp [zr]) (fun hc => ?_) hc
  have hb : 16 ≤ (s.reg 4).toNat := by have := hst.1; omega
  have hb2 : (s.reg 4).toNat + 8 < 2 ^ 32 := hst.2.1
  have e8 := toNat_sub8 (s.reg 4) (by omega)
  have e16 := toNat_sub8 (s.reg 4 - 8) (by omega)
  have h4 := hi.reg 4 (by decide) (by decide)
  have h4' : (s.reg 4).toNat = (c.reg 4).toNat := by rw [h4]
  refine reach_named _ (fun S hS => ?_)
  have hrS : S.rip = 0x21358 := by rw [hS]
  have hcS : CodeOK S := by rw [hS]; exact hc
  have hokS : RamOK S := by rw [hS]; exact hok
  have hregS : S.reg = s.reg := by rw [hS]
  have hmemS : ∀ a, ¬ Below c 16 a → ¬ Payload n a → S.mem a = c.mem a := by
    intro a hb1 hb2'
    rw [hS]
    simp only [C.ea, Bool.false_eq_true, ite_false, UInt64.add_zero, UInt64.zero_add]
    unfold Below at hb1; unfold Payload at hb2'
    rw [wr_out _ _ _ _ _ (by simp; omega) (by simp [UInt64.toNat_add, hrsi]; omega),
      wr_out _ _ _ _ _ (by omega) (by rw [e16, e8]; omega), wr_out _ _ _ _ _ (by omega) (by rw [e8]; omega)]
    exact hi.mem a (by unfold Below; omega) (by unfold Payload; omega)
  have hokS' : S.ok = s.ok := by rw [hS]
  clear hS hc hok hr
  have hc := hcS
  have hok := hokS
  have hr := hrS
  gstep at_358
  gstep at_35C
  refine reach_jmp (at_35E hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) (by simp [zr]) ?_
  refine kk _ ⟨rfl, fun q h1 h6 => ?_, ?_, ?_, by simp [hokS', hi.ok], fun a hb1 hb2' => ?_, hc, by omega⟩
  · simp [h1, h6, hregS, hi.reg q h1 h6]
  · simp [mask, W.bits, hregS]
    rw [hi.rcx, UInt64.toNat_ofNat']
    apply congrArg UInt64.ofNat; omega
  · apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, hregS, hrsi, mask, W.bits]
    omega
  · exact hmemS a hb1 hb2'

theorem crypt_loop (H : Hw) {P : C → Prop} (c : C) (d n : Nat) (hd : 16 ≤ d) (hn : n ≤ 250) (hcall : Call c d)
    (k : ∀ c', Ret c c' 16 (fun q => q = 1 ∨ q = 6) (Payload n) → CodeOK c' → ∃ c'', Reach H c' c'' ∧ P c'') :
    ∀ m j s, n - j = m → CInv c n j s → ∃ c'', Reach H s c'' ∧ P c'' := by
  intro m
  induction m with
  | zero => exact fun j s hm hi => crypt_done H c d n hd hn hcall k j s hm hi
  | succ m ih =>
    intro j s hm hi
    exact crypt_body H c d n hd hn hcall j s (by omega) hi (fun s' hi' => ih (j + 1) s' (by omega) hi')

end Keyproof.Proof
