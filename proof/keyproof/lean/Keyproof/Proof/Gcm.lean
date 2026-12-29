import Keyproof.Proof.Tag

/-! # GCM: the body, sealing or opening the message page -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false
set_option maxRecDepth 100000

/-- **GCM-CRYPT**, from its entry. -/
theorem crypt_spec (H : Hw) {P : C → Prop} (c : C) (d n : Nat) (hd : 16 ≤ d) (hn : n ≤ 250) (hr : c.rip = 0x21323)
    (hcall : Call c d) (h12 : c.reg 12 = 0x22000) (h3 : c.reg 3 = UInt64.ofNat n)
    (k : ∀ c', Ret c c' 16 (fun q => q = 1 ∨ q = 6) (Payload n) → CodeOK c' → ∃ c'', Reach H c' c'' ∧ P c'') :
    ∃ c'', Reach H c c'' ∧ P c'' := by
  have hc := hcall.code
  have hok := hcall.ram
  xstep at_323
  gstep at_328
  gstep at_32D
  refine crypt_loop H c d n hd hn hcall k n 0 _ (by omega) ⟨rfl, fun q h1 h6 => by simp [h1, h6], ?_, ?_, rfl, fun a _ _ => rfl, hc, by omega⟩
  · apply UInt64.toNat_inj.mp
    simp [h3, mask, W.bits]
    omega
  · apply UInt64.toNat_inj.mp
    simp [C.ea, h12, UInt64.toNat_add]

/-- A `Ret` of a callee, in its caller's terms. -/
theorem ret_of_call {s c' : C} {t next : UInt64} {d b : Nat} {R : Nat → Prop} {W : UInt64 → Prop} (hst : StackOK s d) (hd : 8 ≤ d)
    (h : Ret (afterCall s t next) c' b R W) :
    c'.rip = next ∧ c'.reg 4 = s.reg 4 ∧ (∀ q, q ≠ 4 → ¬ R q → c'.reg q = s.reg q) ∧ c'.ok = s.ok ∧
      ∀ a, ¬ Below s (b + 8) a → ¬ W a → c'.mem a = s.mem a := by
  have hb := hst.1
  have hb2 := hst.2.1
  have e8 := toNat_sub8 (s.reg 4) (by omega)
  refine ⟨?_, ?_, fun q h4 hR => ?_, h.ok, fun a hb1 hw => ?_⟩
  · rw [h.rip]; simp [afterCall]
  · rw [h.rsp]; simp [afterCall, sub_add_8]
  · rw [h.reg q h4 hR]; simp [afterCall, h4]
  · rw [h.mem a (by unfold Below at hb1 ⊢; simp only [afterCall, ↓reduceIte]; rw [e8]; omega) hw]
    simp only [afterCall]
    unfold Below at hb1
    rw [wr_out _ _ _ _ _ (by rw [e8]; omega) (by rw [e8]; omega)]

/-- A byte of the message page. -/
def MsgByte (a : UInt64) : Prop := msgPage ≤ a.toNat ∧ a.toNat < msgPage + 0x1000

theorem rd_congr {m m' : UInt64 → UInt8} {a : UInt64} {n : Nat} (h : ∀ i < n, m (a + .ofNat i) = m' (a + .ofNat i)) :
    rd m a n = rd m' a n := by
  simp only [rd]
  apply foldr_congr_mem
  intro i hi b
  rw [h i (List.mem_range.mp hi)]

theorem stack3 {c : C} {d : Nat} (hst : StackOK c d) (hd : 24 ≤ d) :
    (∀ s : C, s.reg 4 = c.reg 4 - 8 → StackOK s (d - 8)) ∧ (∀ s : C, s.reg 4 = c.reg 4 - 8 - 8 → StackOK s (d - 8 - 8)) ∧
    (∀ s : C, s.reg 4 = c.reg 4 - 8 - 8 - 8 → StackOK s (d - 8 - 8 - 8)) := by
  have h1 : ∀ s : C, s.reg 4 = c.reg 4 - 8 → StackOK s (d - 8) := fun s h => stack_down hst (by omega) h
  have h2 : ∀ s : C, s.reg 4 = c.reg 4 - 8 - 8 → StackOK s (d - 8 - 8) := fun s h =>
    stack_down (h1 ({ c with reg := fun q => if q = 4 then c.reg 4 - 8 else c.reg q }) (by simp)) (by omega) (by simpa using h)
  refine ⟨h1, h2, fun s h => ?_⟩
  exact stack_down (h2 ({ c with reg := fun q => if q = 4 then c.reg 4 - 8 - 8 else c.reg q }) (by simp)) (by omega) (by simpa using h)

/-- What GCM pushed: RBX, R12, R13, below the return address. -/
structure Pushed (c : C) (m0 : UInt64 → UInt8) : Prop where
  rbx : rd m0 (c.reg 4 - 8) 8 = (c.reg 3).toNat
  r12 : rd m0 (c.reg 4 - 8 - 8) 8 = (c.reg 12).toNat
  r13 : rd m0 (c.reg 4 - 8 - 8 - 8) 8 = (c.reg 13).toNat
  ret : rd m0 (c.reg 4) 8 = rd c.mem (c.reg 4) 8

/-- GCM's body, between its pushes and its pops. -/
structure GInv (c : C) (m0 : UInt64 → UInt8) (s : C) : Prop where
  rsp : s.reg 4 = c.reg 4 - 8 - 8 - 8
  reg : ∀ q, q ≠ 0 → q ≠ 1 → q ≠ 3 → q ≠ 4 → q ≠ 6 → q ≠ 12 → q ≠ 13 → s.reg q = c.reg q
  ok : s.ok = c.ok
  mem : ∀ a, ¬ Below c 56 a → ¬ MsgByte a → s.mem a = c.mem a
  slots : ∀ a : UInt64, (c.reg 4).toNat - 24 ≤ a.toNat → a.toNat < (c.reg 4).toNat + 8 → s.mem a = m0 a
  code : CodeOK s

/-- What GCM leaves. -/
structure GPost (c c' : C) : Prop where
  rip : c'.rip = UInt64.ofNat (rd c.mem (c.reg 4) 8)
  rsp : c'.reg 4 = c.reg 4 + 8
  reg : ∀ q, q ≠ 0 → q ≠ 1 → q ≠ 4 → q ≠ 6 → c'.reg q = c.reg q
  rax : c'.reg 0 = 0 ∨ c'.reg 0 = 1
  xmm : ∀ q < 16, c'.xmm q = 0
  ok : c'.ok = c.ok
  mem : ∀ a, ¬ Below c 56 a → ¬ MsgByte a → c'.mem a = c.mem a
  code : CodeOK c'

theorem slot_rd {c s : C} {m0 : UInt64 → UInt8} (hi : GInv c m0 s) (hst : StackOK c 56) (a : UInt64)
    (h1 : (c.reg 4).toNat - 24 ≤ a.toNat) (h2 : a.toNat + 8 ≤ (c.reg 4).toNat + 8) : rd s.mem a 8 = rd m0 a 8 := by
  have hb2 := hst.2.1
  apply rd_congr
  intro i hi'
  have e : (a + UInt64.ofNat i).toNat = a.toNat + i := toNat_add_small _ _ (by omega)
  exact hi.slots _ (by rw [e]; omega) (by rw [e]; omega)

set_option maxHeartbeats 2000000 in
/-- GCM's end: GCM-WIPE, the pops, the return. -/
theorem gcm_tail (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (hcall : Call c 56) (hp : Pushed c m0) (s : C)
    (hi : GInv c m0 s) (hr : s.rip = 0x2127E) (hax : s.reg 0 = 0 ∨ s.reg 0 = 1)
    (k : ∀ c', GPost c c' → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := hi.code
  have hok : RamOK s := by intro a ha; rw [hi.ok]; exact hcall.ram a ha
  have hst0 := hcall.stack
  obtain ⟨hS1, hS2, hS3⟩ := stack3 hst0 (by omega)
  have hb := hst0.1
  have hb2 := hst0.2.1
  have e8 := toNat_sub8 (c.reg 4) (by omega)
  have e16 := toNat_sub8 (c.reg 4 - 8) (by omega)
  have e24 := toNat_sub8 (c.reg 4 - 8 - 8) (by omega)
  have hst := hS3 s hi.rsp
  have hs4 : (s.reg 4).toNat = (c.reg 4 - 8 - 8).toNat - 8 := by rw [hi.rsp, e24]
  have e32 := toNat_sub8 (s.reg 4) (by omega)
  refine reach_wipe (at_27E hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) hc hok hst (by omega) (by simp [zr])
    (fun x hx hc => ?_)
  refine reach_named _ (fun T hT => ?_)
  have hrT : T.rip = 0x21283 := by rw [hT]
  have hcT : CodeOK T := by rw [hT]; exact hc
  have hokT : RamOK T := by rw [hT]; exact hok
  have hregT : T.reg = s.reg := by rw [hT]
  have hokT' : T.ok = s.ok := by rw [hT]
  have hxT : ∀ q < 16, T.xmm q = 0 := by rw [hT]; exact hx
  have hmemT : ∀ a : UInt64, ¬ ((s.reg 4).toNat - 8 ≤ a.toNat ∧ a.toNat < (s.reg 4).toNat) → T.mem a = s.mem a := by
    intro a ha; rw [hT]; dsimp only; rw [wr_out _ _ _ _ _ (by rw [e32]; omega) (by rw [e32]; omega)]
  clear hT hc hok hr
  have hc := hcT
  have hok := hokT
  have hr := hrT
  have hsl : ∀ a : UInt64, (c.reg 4).toNat - 24 ≤ a.toNat → a.toNat + 8 ≤ (c.reg 4).toNat + 8 → rd T.mem a 8 = rd m0 a 8 := by
    intro a h1 h2
    rw [← slot_rd hi hst0 a h1 h2]
    apply rd_congr
    intro i hi'
    have e : (a + UInt64.ofNat i).toNat = a.toNat + i := toNat_add_small _ _ (by omega)
    exact hmemT _ (by rw [e, hi.rsp, e24, e16, e8]; omega)
  have h4T : T.reg 4 = c.reg 4 - 8 - 8 - 8 := by rw [hregT, hi.rsp]
  refine reach_pop (at_283 hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) hok (hS3 T h4T) (by simp [zr]) ?_
  refine reach_pop (at_285 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (hS2 _ (by simp [h4T, sub_add_8])) (by simp [zr]) ?_
  refine reach_pop (at_287 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (hS1 _ (by simp [h4T, sub_add_8])) (by simp [zr]) ?_
  refine reach_ret (at_288 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (stack_of_reg (by simp [h4T, sub_add_8]) hst0)
    (by simp only [h4T, ↓reduceIte, Nat.reduceEqDiff, ite_false, sub_add_8]; rw [hsl _ (by omega) (by omega), hp.ret]; exact hcall.ret) ?_
  have hret : rd T.mem (c.reg 4) 8 = rd c.mem (c.reg 4) 8 := by rw [hsl _ (by omega) (by omega), hp.ret]
  have h13 : rd T.mem (c.reg 4 - 8 - 8 - 8) 8 = (c.reg 13).toNat := by rw [hsl _ (by rw [e24, e16, e8]; omega) (by rw [e24, e16, e8]; omega), hp.r13]
  have h12 : rd T.mem (c.reg 4 - 8 - 8) 8 = (c.reg 12).toNat := by rw [hsl _ (by rw [e16, e8]; omega) (by rw [e16, e8]; omega), hp.r12]
  have h3 : rd T.mem (c.reg 4 - 8) 8 = (c.reg 3).toNat := by rw [hsl _ (by rw [e8]; omega) (by rw [e8]; omega), hp.rbx]
  refine k _ ⟨?_, ?_, fun q h0 h1 h4 h6 => ?_, ?_, fun q hq => hxT q hq, by simp [hokT', hi.ok], fun a hb1 hm => ?_, hc⟩
  · simp [h4T, sub_add_8, hret]
  · simp [h4T, sub_add_8]
  · by_cases q3 : q = 3
    · subst q3; simp [h4T, sub_add_8, h3]
    by_cases q12 : q = 12
    · subst q12; simp [h4T, sub_add_8, h12]
    by_cases q13 : q = 13
    · subst q13; simp [h4T, h13]
    simp [q3, q12, q13, h4, hregT, hi.reg q h0 h1 q3 h4 h6 q12 q13]
  · simp [hregT]; exact hax
  · simp only
    rw [hmemT a (by rw [hi.rsp, e24, e16, e8]; unfold Below at hb1; omega)]
    exact hi.mem a hb1 hm

end Keyproof.Proof
