import Keyproof.Proof.Gcm
import Keyproof.Proof.Ptest

/-! # GCM: sealing and opening -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false
set_option maxRecDepth 100000

/-- A callee that returned (`Ret`), from a state of GCM's body: the body's invariant still holds. -/
theorem ginv_call {c s c' : C} {m0 : UInt64 → UInt8} {t next : UInt64} {b : Nat} {R : Nat → Prop} {W : UInt64 → Prop}
    (hcall : Call c 56) (hi : GInv c m0 s) (hb : b ≤ 24) (hR : ∀ q, R q → q = 0 ∨ q = 1 ∨ q = 6)
    (hW : ∀ a, W a → Sec a.toNat ∧ MsgByte a) (h : Ret (afterCall s t next) c' b R W) (hc' : CodeOK c') :
    c'.rip = next ∧ GInv c m0 c' ∧ (∀ q, q ≠ 4 → ¬ R q → c'.reg q = s.reg q) := by
  have hst0 := hcall.stack
  obtain ⟨hS1, hS2, hS3⟩ := stack3 hst0 (by omega)
  have hst := hS3 s hi.rsp
  have hb0 := hst0.1
  have hb2 := hst0.2.1
  have e8 := toNat_sub8 (c.reg 4) (by omega)
  have e16 := toNat_sub8 (c.reg 4 - 8) (by omega)
  have e24 := toNat_sub8 (c.reg 4 - 8 - 8) (by omega)
  have hs4 : (s.reg 4).toNat = (c.reg 4).toNat - 24 := by rw [hi.rsp, e24, e16, e8]; omega
  obtain ⟨hrip, h4, hreg, hok, hmem⟩ := ret_of_call hst (by omega) h
  refine ⟨hrip, ⟨by rw [h4, hi.rsp], fun q h0 h1 h3 h4' h6 h12 h13 => ?_, by rw [hok, hi.ok], fun a hb1 hm => ?_,
    fun a h1 h2 => ?_, hc'⟩, hreg⟩
  · rw [hreg q h4' (fun hq => by rcases hR q hq with rfl | rfl | rfl <;> contradiction)]
    exact hi.reg q h0 h1 h3 h4' h6 h12 h13
  · rw [hmem a (by unfold Below at hb1 ⊢; omega) (fun hw => hm (hW a hw).2)]
    exact hi.mem a hb1 hm
  · have hns : ¬ Sec a.toNat := by
      have := (hst0.2.2 (a.toNat - ((c.reg 4).toNat - 56)) (by omega)).2.1
      rwa [show (c.reg 4).toNat - 56 + (a.toNat - ((c.reg 4).toNat - 56)) = a.toNat by omega] at this
    rw [hmem a (by unfold Below; omega) (fun hw => hns (hW a hw).1)]
    exact hi.slots a h1 h2

/-- GCM's body, with the message page at R12 and the payload's block count in RBX. -/
structure GB (c : C) (m0 : UInt64 → UInt8) (n : Nat) (s : C) : Prop where
  inv : GInv c m0 s
  r12 : s.reg 12 = 0x22000
  rbx : s.reg 3 = UInt64.ofNat n
  le : n ≤ 250

theorem gb_call {c s c' : C} {m0 : UInt64 → UInt8} {n : Nat} {t next : UInt64} {b : Nat} {R : Nat → Prop} {W : UInt64 → Prop}
    (hcall : Call c 56) (hi : GB c m0 n s) (hb : b ≤ 24) (hR : ∀ q, R q → q = 0 ∨ q = 1 ∨ q = 6)
    (hW : ∀ a, W a → Sec a.toNat ∧ MsgByte a) (h : Ret (afterCall s t next) c' b R W) (hc' : CodeOK c') :
    c'.rip = next ∧ GB c m0 n c' := by
  obtain ⟨hrip, hi', hreg⟩ := ginv_call hcall hi.inv hb hR hW h hc'
  refine ⟨hrip, hi', ?_, ?_, hi.le⟩
  · rw [hreg 12 (by decide) (fun hq => by rcases hR 12 hq with h | h | h <;> simp at h), hi.r12]
  · rw [hreg 3 (by decide) (fun hq => by rcases hR 3 hq with h | h | h <;> simp at h), hi.rbx]

theorem payload_msg {n : Nat} (hn : n ≤ 250) (a : UInt64) (h : Payload n a) : Sec a.toNat ∧ MsgByte a := by
  unfold Payload at h; unfold Sec MsgByte msgPage; omega

/-- The body's stack, at a call. -/
theorem gb_stack {c s : C} {m0 : UInt64 → UInt8} (hcall : Call c 56) (hi : GInv c m0 s) : StackOK s 32 :=
  (stack3 hcall.stack (by omega)).2.2 s hi.rsp

theorem gcm_ok (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (hcall : Call c 56) (hp : Pushed c m0) (s : C)
    (hi : GInv c m0 s) (hr : s.rip = 0x21272)
    (k : ∀ c', GPost c c' → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := hi.code
  have hok : RamOK s := by intro a ha; rw [hi.ok]; exact hcall.ram a ha
  gstep at_272
  refine reach_jmp (at_277 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) (by simp [zr]) ?_
  refine gcm_tail H c m0 hcall hp _ ⟨by simp [hi.rsp], fun q h0 h1 h3 h4 h6 h12 h13 => by simp [h0, hi.reg q h0 h1 h3 h4 h6 h12 h13],
    hi.ok, hi.mem, hi.slots, hc⟩ rfl (Or.inr (by simp [mask, W.bits])) k

theorem gcm_fail (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (hcall : Call c 56) (hp : Pushed c m0) (s : C)
    (hi : GInv c m0 s) (hr : s.rip = 0x2127C)
    (k : ∀ c', GPost c c' → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := hi.code
  have hok : RamOK s := by intro a ha; rw [hi.ok]; exact hcall.ram a ha
  gstep at_27C
  refine gcm_tail H c m0 hcall hp _ ⟨by simp [hi.rsp], fun q h0 h1 h3 h4 h6 h12 h13 => by simp [h0, hi.reg q h0 h1 h3 h4 h6 h12 h13],
    hi.ok, hi.mem, hi.slots, hc⟩ rfl (Or.inl (by simp)) k

theorem gb_crypt (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (n : Nat) (hcall : Call c 56) (s : C) (hi : GB c m0 n s)
    {next : UInt64} (hs : step1 H s = exec H next s (.call 0x21323) ∧ GDec s (.call 0x21323) 5) (hnext : next = s.rip + .ofNat 5)
    (hin : Inside s) (hz : next ∉ zr)
    (k : ∀ c', c'.rip = next → GB c m0 n c' → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := hi.inv.code
  have hok : RamOK s := by intro a ha; rw [hi.inv.ok]; exact hcall.ram a ha
  have hst := gb_stack hcall hi.inv
  refine reach_call hs hnext hin hok hst (by omega) (by simp [zr]) ?_
  refine crypt_spec H _ (32 - 8) n (by omega) hi.le rfl (call_call _ next hc hok hst (by omega) hz)
    (by simp [afterCall, hi.r12]) (by simp [afterCall, hi.rbx]) (fun c' hR hc' => ?_)
  obtain ⟨hrip, hb⟩ := gb_call hcall hi (by omega) (fun q h => by omega) (fun a h => payload_msg hi.le a h) hR hc'
  exact k c' hrip hb

theorem gb_tag (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (n : Nat) (hcall : Call c 56) (s : C) (hi : GB c m0 n s)
    {next : UInt64} (hs : step1 H s = exec H next s (.call 0x21364) ∧ GDec s (.call 0x21364) 5) (hnext : next = s.rip + .ofNat 5)
    (hin : Inside s) (hz : next ∉ zr)
    (k : ∀ c', c'.rip = next → GB c m0 n c' → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := hi.inv.code
  have hok : RamOK s := by intro a ha; rw [hi.inv.ok]; exact hcall.ram a ha
  have hst := gb_stack hcall hi.inv
  refine reach_call hs hnext hin hok hst (by omega) (by simp [zr]) ?_
  refine tag_spec H _ (32 - 8) n (by omega) hi.le rfl (call_call _ next hc hok hst (by omega) hz)
    (by simp [afterCall, hi.r12]) (by simp [afterCall, hi.rbx]) (fun c' hR hc' => ?_)
  obtain ⟨hrip, hb⟩ := gb_call hcall hi (by omega) (fun q h => h) (fun a h => h.elim) hR hc'
  exact k c' hrip hb

/-- Sealing: GCM-CRYPT, GCM-TAG, the tag stored. -/
theorem gcm_seal (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (n : Nat) (hcall : Call c 56) (hp : Pushed c m0)
    (s : C) (hi : GB c m0 n s) (hr : s.rip = 0x2123E)
    (k : ∀ c', GPost c c' → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := hi.inv.code
  have hok : RamOK s := by intro a ha; rw [hi.inv.ok]; exact hcall.ram a ha
  refine gb_crypt H c m0 n hcall s hi (at_23E hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) (by simp [zr])
    (fun s1 hr1 hi1 => ?_)
  have hc1 := hi1.inv.code
  have hok1 : RamOK s1 := by intro a ha; rw [hi1.inv.ok]; exact hcall.ram a ha
  refine gb_tag H c m0 n hcall s1 hi1 (at_243 hc1 hr1 hok1) (by rw [hr1]; rfl) (by simp [Inside, blockLo, blockHi, hr1]) (by simp [zr])
    (fun s2 hr2 hi2 => ?_)
  have hc := hi2.inv.code
  have hok : RamOK s2 := by intro a ha; rw [hi2.inv.ok]; exact hcall.ram a ha
  have hea : ∀ i < 16, (C.ea s2 0x2124E ⟨some 12, none, 0, false⟩ + UInt64.ofNat i).toNat = 0x22000 + i := by
    intro i hi'; simp [C.ea, hi2.r12, UInt64.toNat_add]; omega
  have hea0 : (C.ea s2 0x2124E ⟨some 12, none, 0, false⟩).toNat = 0x22000 := by simp [C.ea, hi2.r12]
  refine reach_store (at_248 hc hr2 hok) (by rw [hr2]; rfl) (by simp [Inside, blockLo, blockHi, hr2]) hok (by simp [stores, hr2])
    (fun i hi' => by unfold InRam Sec NotCode codePage msgPage KeyByte keysLo; simp only [hea i hi']; omega) (by simp [zr]) (fun hc' => ?_) hc
  refine reach_jmp (at_24E hc' rfl hok) rfl (by simp [Inside, blockLo, blockHi]) (by simp [zr]) ?_
  have hst0 := hcall.stack
  refine gcm_ok H c m0 hcall hp _ ⟨hi2.inv.rsp, hi2.inv.reg, hi2.inv.ok, fun a hb hm => ?_, fun a h1 h2 => ?_, hc'⟩ rfl k
  · simp only
    rw [wr_out _ _ _ _ _ (by rw [hea0]; omega) (by rw [hea0]; unfold MsgByte msgPage at hm; omega)]
    exact hi2.inv.mem a hb hm
  · have hns : ¬ Sec a.toNat := by
      have := (hst0.2.2 (a.toNat - ((c.reg 4).toNat - 56)) (by have := hst0.1; omega)).2.1
      rwa [show (c.reg 4).toNat - 56 + (a.toNat - ((c.reg 4).toNat - 56)) = a.toNat by have := hst0.1; omega] at this
    simp only
    rw [wr_out _ _ _ _ _ (by rw [hea0]; omega) (by rw [hea0]; unfold Sec msgPage at hns; omega)]
    exact hi2.inv.slots a h1 h2

/-- Opening: GCM-TAG, the tag compared, then GCM-CRYPT if it was right. -/
theorem gcm_open (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (n : Nat) (hcall : Call c 56) (hp : Pushed c m0)
    (s : C) (hi : GB c m0 n s) (hr : s.rip = 0x21253)
    (k : ∀ c', GPost c c' → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := hi.inv.code
  have hok : RamOK s := by intro a ha; rw [hi.inv.ok]; exact hcall.ram a ha
  refine gb_tag H c m0 n hcall s hi (at_253 hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) (by simp [zr])
    (fun s1 hr1 hi1 => ?_)
  have hc := hi1.inv.code
  have hok : RamOK s1 := by intro a ha; rw [hi1.inv.ok]; exact hcall.ram a ha
  have hr := hr1
  refine reach_movdqu (at_258 hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) hok
    (fun i hi' => by simp [C.ea, hi1.r12, UInt64.toNat_add, InRam]; omega) (by simp [zr]) ?_
  xstep at_25E
  pstep at_262 0x262
  refine reach_jcc (at_267 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) (by simp [zr]) (by simp [zr]) ?_
  split
  · exact gcm_fail H c m0 hcall hp _ ⟨hi1.inv.rsp, hi1.inv.reg, hi1.inv.ok, hi1.inv.mem, hi1.inv.slots, hc⟩ rfl k
  · refine gb_crypt H c m0 n hcall _ ⟨⟨hi1.inv.rsp, hi1.inv.reg, hi1.inv.ok, hi1.inv.mem, hi1.inv.slots, hc⟩, hi1.r12, hi1.rbx, hi1.le⟩
      (at_26D hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) (by simp [zr]) (fun s2 hr2 hi2 => ?_)
    exact gcm_ok H c m0 hcall hp s2 hi2.inv hr2 k

end Keyproof.Proof
