import Keyproof.Proof.Erase3

/-! # LISP-ERASE: the loop's end, its exit, its entry, and the whole -/

namespace Keyproof.Proof
open Keyproof Keyproof.Spec

set_option autoImplicit false
set_option maxRecDepth 100000

/-- What one key's work does, from the store of its record's first word to the end of the second count. -/
def ProcSpec (H : Hw) (c : C) (m0 : UInt64 → UInt8) : Prop :=
  ∀ (P : C → Prop) (k : Nat) (s : C), s.rip = 0x21051 → ESt c m0 k s → EMem H c k s.mem → keyOf c.mem k ≠ (0, 0) →
    (∀ s', s'.rip = 0x21092 → ESt c m0 k s' → EMem H c (k + 1) s'.mem → ∃ c'', Reach H s' c'' ∧ P c'') →
    ∃ c'', Reach H s c'' ∧ P c''

/-- After the loop. -/
structure EOut (c : C) (m0 : UInt64 → UInt8) (s : C) : Prop where
  rsp : s.reg 4 = c.reg 4 - 8 - 8
  reg : ∀ q, KeepE q → s.reg q = c.reg q
  ok : s.ok = c.ok
  slots : ∀ a : UInt64, (c.reg 4).toNat - 16 ≤ a.toNat → a.toNat < (c.reg 4).toNat + 8 → s.mem a = m0 a
  frame : ∀ a : UInt64, ∀ _ : ¬ Scratch c a.toNat, s.mem a = c.mem a
  code : CodeOK s

theorem cond_jb (f : Flags) : cond f 2 = f.cf := rfl
theorem szp_cf (w : W) (r : Nat) (a b u : Bool) : (szp w r a b u).cf = a := rfl

/-- The loop's end: the next key and record, and the branch back. -/
theorem erase_tail (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (k : Nat) (hcall : Call c 64) (s : C)
    (hr : s.rip = 0x21092) (he : ESt c m0 k s)
    (kmore : k + 1 < 4 → ∀ s', s'.rip = 0x2102E → ESt c m0 (k + 1) s' → s'.mem = s.mem → ∃ c'', Reach H s' c'' ∧ P c'')
    (kdone : k + 1 = 4 → ∀ s', s'.rip = 0x210A7 → EOut c m0 s' → s'.mem = s.mem → ∃ c'', Reach H s' c'' ∧ P c'') :
    ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := he.code
  have hok : RamOK s := by intro a ha; rw [he.ok]; exact hcall.ram a ha
  have hk := he.lt
  gstep at_092
  gstep at_096
  gstep at_09A
  refine reach_jcc (at_0A1 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) (by simp [zr]) (by simp [zr]) ?_
  rw [cond_jb]
  try dsimp only
  rw [szp_cf]
  have h12 : (s.reg 12).toNat = 0x1C020 + 32 * k := by rw [he.r12]; simp; omega
  have h3 : (s.reg 3).toNat = 0x22000 + 32 * k := by rw [he.rbx]; simp; omega
  by_cases hmore : k + 1 < 4
  · rw [if_pos (by simp [h12, mask, W.bits]; omega)]
    refine kmore hmore _ rfl ⟨?_, ?_, by simp [he.rsp], fun q hq => ?_, by simp [he.ok], fun a h1 h2 => he.slots a h1 h2,
      fun a ha => he.frame a ha, hc, hmore⟩ rfl
    · apply UInt64.toNat_inj.mp; simp [h12, mask, W.bits]; omega
    · apply UInt64.toNat_inj.mp; simp [h3, mask, W.bits]; omega
    · obtain ⟨h0, h1, h2, h3', h4, h6, h7, h8, h9, h10, h12'⟩ := hq
      simp [h3', h12', he.reg q ⟨h0, h1, h2, h3', h4, h6, h7, h8, h9, h10, h12'⟩]
  · rw [if_neg (by simp [h12, mask, W.bits]; omega)]
    exact kdone (by omega) _ rfl ⟨by simp [he.rsp], fun q hq => by
      obtain ⟨h0, h1, h2, h3', h4, h6, h7, h8, h9, h10, h12'⟩ := hq
      simp [h3', h12', he.reg q ⟨h0, h1, h2, h3', h4, h6, h7, h8, h9, h10, h12'⟩], by simp [he.ok],
      fun a h1 h2 => he.slots a h1 h2, fun a ha => he.frame a ha, hc⟩ rfl

/-- What LISP-ERASE pushed. -/
structure PushedE (c : C) (m0 : UInt64 → UInt8) : Prop where
  rbx : rd m0 (c.reg 4 - 8) 8 = (c.reg 3).toNat
  r12 : rd m0 (c.reg 4 - 8 - 8) 8 = (c.reg 12).toNat
  ret : rd m0 (c.reg 4) 8 = rd c.mem (c.reg 4) 8

/-- What LISP-ERASE leaves, but for its records and keys. -/
structure EPost (c c' : C) : Prop where
  rip : c'.rip = UInt64.ofNat (rd c.mem (c.reg 4) 8)
  rsp : c'.reg 4 = c.reg 4 + 8
  reg : ∀ q, q ≠ 0 → q ≠ 1 → q ≠ 2 → q ≠ 4 → q ≠ 6 → q ≠ 7 → q ≠ 8 → q ≠ 9 → q ≠ 10 → c'.reg q = c.reg q
  rax : c'.reg 0 = 0
  xmm : ∀ q < 16, c'.xmm q = 0
  ok : c'.ok = c.ok
  frame : ∀ a : UInt64, ¬ Scratch c a.toNat → c'.mem a = c.mem a

theorem stack2 {c : C} {d : Nat} (hst : StackOK c d) (hd : 16 ≤ d) :
    (∀ s : C, s.reg 4 = c.reg 4 - 8 → StackOK s (d - 8)) ∧ (∀ s : C, s.reg 4 = c.reg 4 - 8 - 8 → StackOK s (d - 8 - 8)) := by
  have h1 : ∀ s : C, s.reg 4 = c.reg 4 - 8 → StackOK s (d - 8) := fun s h => stack_down hst (by omega) h
  refine ⟨h1, fun s h => ?_⟩
  exact stack_down (h1 ({ c with reg := fun q => if q = 4 then c.reg 4 - 8 else c.reg q }) (by simp)) (by omega) (by simpa using h)

set_option maxHeartbeats 2000000 in
/-- LISP-ERASE's end: GCM-WIPE, RAX zero, the pops, the return. -/
theorem erase_end (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (hcall : Call c 64) (hp : PushedE c m0)
    (s : C) (hr : s.rip = 0x210A7) (hi : EOut c m0 s)
    (k : ∀ c', EPost c c' → (∀ a : UInt64, ¬ ((c.reg 4).toNat - 64 ≤ a.toNat ∧ a.toNat < (c.reg 4).toNat) → c'.mem a = s.mem a) →
      ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := hi.code
  have hok : RamOK s := by intro a ha; rw [hi.ok]; exact hcall.ram a ha
  have hst0 := hcall.stack
  obtain ⟨hS1, hS2⟩ := stack2 hst0 (by omega)
  have hb := hst0.1
  have hb2 := hst0.2.1
  have e8 := toNat_sub8 (c.reg 4) (by omega)
  have e16 := toNat_sub8 (c.reg 4 - 8) (by omega)
  have hst := hS2 s hi.rsp
  have hs4 : (s.reg 4).toNat = (c.reg 4 - 8).toNat - 8 := by rw [hi.rsp, e16]
  have e24 := toNat_sub8 (s.reg 4) (by omega)
  refine reach_wipe (at_0A7 hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) hc hok hst (by omega) (by simp [zr])
    (fun x hx hc => ?_)
  refine reach_named _ (fun T hT => ?_)
  have hrT : T.rip = 0x210AC := by rw [hT]
  have hcT : CodeOK T := by rw [hT]; exact hc
  have hokT : RamOK T := by rw [hT]; exact hok
  have hregT : T.reg = s.reg := by rw [hT]
  have hokT' : T.ok = s.ok := by rw [hT]
  have hxT : ∀ q < 16, T.xmm q = 0 := by rw [hT]; exact hx
  have hmemT : ∀ a : UInt64, ¬ ((s.reg 4).toNat - 8 ≤ a.toNat ∧ a.toNat < (s.reg 4).toNat) → T.mem a = s.mem a := by
    intro a ha; rw [hT]; dsimp only; rw [wr_out _ _ _ _ _ (by rw [e24]; omega) (by rw [e24]; omega)]
  clear hT hc hok hr
  have hc := hcT
  have hok := hokT
  have hr := hrT
  have hsl : ∀ a : UInt64, (c.reg 4).toNat - 16 ≤ a.toNat → a.toNat + 8 ≤ (c.reg 4).toNat + 8 → rd T.mem a 8 = rd m0 a 8 := by
    intro a h1 h2
    apply rd_congr
    intro i hi'
    have e : (a + UInt64.ofNat i).toNat = a.toNat + i := toNat_add_small _ _ (by omega)
    rw [hmemT _ (by rw [e, hs4, e8]; omega)]
    exact hi.slots _ (by rw [e]; omega) (by rw [e]; omega)
  have h4T : T.reg 4 = c.reg 4 - 8 - 8 := by rw [hregT, hi.rsp]
  gstep at_0AC
  refine reach_pop (at_0AE hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (hS2 _ (by simp [h4T])) (by simp [zr]) ?_
  refine reach_pop (at_0B0 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (hS1 _ (by simp [h4T, sub_add_8])) (by simp [zr]) ?_
  refine reach_ret (at_0B1 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (stack_of_reg (by simp [h4T, sub_add_8]) hst0)
    (by simp only [h4T, ↓reduceIte, Nat.reduceEqDiff, ite_false, sub_add_8]; rw [hsl _ (by omega) (by omega), hp.ret]; exact hcall.ret) ?_
  have hret : rd T.mem (c.reg 4) 8 = rd c.mem (c.reg 4) 8 := by rw [hsl _ (by omega) (by omega), hp.ret]
  have h12 : rd T.mem (c.reg 4 - 8 - 8) 8 = (c.reg 12).toNat := by rw [hsl _ (by rw [e16, e8]; omega) (by rw [e16, e8]; omega), hp.r12]
  have h3 : rd T.mem (c.reg 4 - 8) 8 = (c.reg 3).toNat := by rw [hsl _ (by rw [e8]; omega) (by rw [e8]; omega), hp.rbx]
  refine k _ ⟨?_, ?_, fun q h0 h1 h2 h4 h6 h7 h8 h9 h10 => ?_, ?_, fun q hq => hxT q hq, by simp [hokT', hi.ok], fun a hs => ?_⟩
    (fun a ha => ?_)
  · simp [h4T, sub_add_8, hret]
  · simp [h4T, sub_add_8]
  · by_cases q3 : q = 3
    · subst q3; simp [h4T, sub_add_8, h3]
    by_cases q12 : q = 12
    · subst q12; simp [h4T, h12]
    simp [q3, q12, h0, h4, hregT, hi.reg q ⟨h0, h1, h2, q3, h4, h6, h7, h8, h9, h10, q12⟩]
  · simp [mask, W.bits]
  · simp only
    rw [hmemT a (fun h => hs (Or.inl (by unfold StackByte; rw [hs4, e8] at h; omega)))]
    exact hi.frame a hs
  · simp only
    rw [hmemT a (fun h => ha (by rw [hs4, e8] at h; omega))]

/-- The stack LISP-ERASE uses is clear of the keys and of the message page. -/
def StackClear (c : C) : Prop :=
  ∀ a : UInt64, (c.reg 4).toNat - 64 ≤ a.toNat → a.toNat < (c.reg 4).toNat + 8 →
    ¬ KeyByte a.toNat ∧ ¬ (msgPage ≤ a.toNat ∧ a.toNat < msgPage + 0x1000)

theorem emem_stack {H : Hw} {c : C} {k : Nat} {M M' : UInt64 → UInt8} (hk : k ≤ 4) (hcl : StackClear c) (hm : EMem H c k M)
    (h : ∀ a : UInt64, ¬ ((c.reg 4).toNat - 64 ≤ a.toNat ∧ a.toNat < (c.reg 4).toNat) → M' a = M a) : EMem H c k M' := by
  have hsame : ∀ a : UInt64, (KeyByte a.toNat ∨ (msgPage ≤ a.toNat ∧ a.toNat < msgPage + 0x1000)) → M' a = M a := by
    intro a ha
    apply h
    intro hs
    have := hcl a hs.1 (by omega)
    rcases ha with ha | ha
    · exact this.1 ha
    · exact this.2 ha
  constructor
  · intro a ha
    rw [hsame a (by simp only [KeyByte, keysLo, msgPage] at ha ⊢; omega)]
    exact hm.later a ha
  · intro a h1 h2
    rw [hsame a (by simp only [KeyByte, keysLo] at h1 h2 ⊢; omega)]
    exact hm.zero a h1 h2
  · intro j hj
    have hr := hm.recs j hj
    have hb : ∀ i < 32, M' (.ofNat (msgPage + 32 * j + i)) = M (.ofNat (msgPage + 32 * j + i)) := by
      intro i hi
      apply hsame
      right
      have : (UInt64.ofNat (msgPage + 32 * j + i)).toNat = msgPage + 32 * j + i := by simp [msgPage]; omega
      rw [this]; simp only [msgPage]; omega
    have hw : ∀ i < 7, word32 M' j i = word32 M j i := by
      intro i hi
      unfold word32 recAt
      apply num_congr
      intro t ht
      rw [show msgPage + 32 * j + 4 * i + t = msgPage + 32 * j + (4 * i + t) by omega]
      exact hb _ (by omega)
    obtain ⟨hz, hn⟩ := hr
    refine ⟨fun h0 i hi => by rw [hb i hi]; exact hz h0 i hi, fun h0 => ?_⟩
    obtain ⟨w0, mB, mA, hBA, rest⟩ := hn h0
    rw [hw 0 (by omega)]
    refine ⟨w0, mB, mA, hBA, ?_⟩
    rw [hw 1 (by omega), hw 2 (by omega), hw 3 (by omega), hw 4 (by omega), hw 5 (by omega), hw 6 (by omega)]
    exact rest

theorem erase_loop (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (hcall : Call c 64) (hproc : ProcSpec H c m0)
    (kfin : ∀ s', s'.rip = 0x210A7 → EOut c m0 s' → EMem H c 4 s'.mem → ∃ c'', Reach H s' c'' ∧ P c'') :
    ∀ m k s, 4 - k = m + 1 → s.rip = 0x2102E → ESt c m0 k s → EMem H c k s.mem → ∃ c'', Reach H s c'' ∧ P c'' := by
  intro m
  induction m with
  | zero =>
    intro k s hm hr he hmem
    refine erase_head H c m0 k hcall s hr he hmem (fun s' hr' he' hm' hkey => ?_) (fun s' hr' he' hmem' => ?_)
    · refine hproc P k s' hr' he' (by rw [hm']; exact hmem) hkey (fun s'' hr'' he'' hmem'' => ?_)
      exact erase_tail H c m0 k hcall s'' hr'' he'' (fun h => by omega)
        (fun _ s3 hr3 he3 hm3 => kfin s3 hr3 he3 (by rw [hm3]; rw [show 4 = k + 1 by omega]; exact hmem''))
    · exact erase_tail H c m0 k hcall s' hr' he' (fun h => by omega)
        (fun _ s3 hr3 he3 hm3 => kfin s3 hr3 he3 (by rw [hm3]; rw [show 4 = k + 1 by omega]; exact hmem'))
  | succ m ih =>
    intro k s hm hr he hmem
    refine erase_head H c m0 k hcall s hr he hmem (fun s' hr' he' hm' hkey => ?_) (fun s' hr' he' hmem' => ?_)
    · refine hproc P k s' hr' he' (by rw [hm']; exact hmem) hkey (fun s'' hr'' he'' hmem'' => ?_)
      exact erase_tail H c m0 k hcall s'' hr'' he''
        (fun hlt s3 hr3 he3 hm3 => ih (k + 1) s3 (by omega) hr3 he3 (by rw [hm3]; exact hmem'')) (fun h => by omega)
    · exact erase_tail H c m0 k hcall s' hr' he'
        (fun hlt s3 hr3 he3 hm3 => ih (k + 1) s3 (by omega) hr3 he3 (by rw [hm3]; exact hmem')) (fun h => by omega)

/-- **LISP-ERASE**, given what one key's work does. -/
theorem erase_spec' (H : Hw) {P : C → Prop} (c : C) (hcall : Call c 64) (hr : c.rip = 0x21020) (hcl : StackClear c)
    (hproc : ∀ m0, PushedE c m0 → ProcSpec H c m0)
    (k : ∀ c', EPost c c' → EMem H c 4 c'.mem → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c'', Reach H c c'' ∧ P c'' := by
  have hc := hcall.code
  have hok := hcall.ram
  have hst0 := hcall.stack
  obtain ⟨hS1, hS2⟩ := stack2 hst0 (by omega)
  have hb := hst0.1
  have hb2 := hst0.2.1
  have e8 := toNat_sub8 (c.reg 4) (by omega)
  have e16 := toNat_sub8 (c.reg 4 - 8) (by omega)
  refine reach_push (at_020 hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) hok hst0 (by omega) (by simp [zr]) hc
    (fun hc => ?_)
  refine reach_push (at_021 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (hS1 _ (by simp)) (by omega) (by simp [zr]) hc
    (fun hc => ?_)
  gstep at_023
  gstep at_029
  refine reach_named _ (fun S hS => ?_)
  have hrS : S.rip = 0x2102E := by rw [hS]
  have hcS : CodeOK S := by rw [hS]; exact hc
  have hS4 : S.reg 4 = c.reg 4 - 8 - 8 := by rw [hS]; simp
  have hS12 : S.reg 12 = UInt64.ofNat (0x1C020 + 32 * 0) := by rw [hS]; simp [mask, W.bits]
  have hS3 : S.reg 3 = UInt64.ofNat (0x22000 + 32 * 0) := by rw [hS]; simp [mask, W.bits]
  have hSr : ∀ q, q ≠ 3 → q ≠ 4 → q ≠ 12 → S.reg q = c.reg q := by intro q h3 h4 h12; rw [hS]; simp [h3, h4, h12]
  have hSo : S.ok = c.ok := by rw [hS]
  have hSm : ∀ a : UInt64, ¬ ((c.reg 4).toNat - 16 ≤ a.toNat ∧ a.toNat < (c.reg 4).toNat) → S.mem a = c.mem a := by
    intro a ha
    rw [hS]
    simp only [↓reduceIte, Nat.reduceEqDiff, ite_false]
    rw [wr_out _ _ _ _ _ (by rw [e16]; omega) (by rw [e16, e8]; omega), wr_out _ _ _ _ _ (by rw [e8]; omega) (by rw [e8]; omega)]
  have hp : PushedE c S.mem := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hS] <;> simp only [↓reduceIte, Nat.reduceEqDiff, ite_false]
    · rw [rd_wr_disj _ _ _ _ (by rw [e16, e8]; omega) (by rw [e8]; omega), rd_wr8 _ _ _ (UInt64.toNat_lt _)]
    · rw [rd_wr8 _ _ _ (UInt64.toNat_lt _)]
    · rw [rd_wr_disj _ _ _ _ (by rw [e16, e8]; omega) (by omega), rd_wr_disj _ _ _ _ (by rw [e8]; omega) (by omega)]
  clear hS hc hok hr
  refine erase_loop H c S.mem hcall (hproc S.mem hp) (fun s' hr' he' hm' => ?_) 3 0 S (by omega) hrS
    ⟨hS12, hS3, hS4, fun q hq => hSr q hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.2.2.2.2.2, hSo, fun a _ _ => rfl,
      fun a ha => hSm a (fun h => ha (Or.inl (by unfold StackByte; omega))), hcS, by omega⟩ ?_
  · refine erase_end H c S.mem hcall hp s' hr' he' (fun c' hpost hmem => k c' hpost ?_)
    exact emem_stack (by omega) hcl hm' hmem
  · refine ⟨fun a ha => hSm a (fun h => ?_), fun a h1 h2 => by omega, fun j hj => by omega⟩
    have := hcl a (by omega) (by omega)
    rcases ha with ha | ha
    · exact this.1 (by unfold KeyByte; simp only [Nat.mul_zero, Nat.add_zero] at ha; omega)
    · exact this.2 (by simp only [Nat.mul_zero, Nat.add_zero] at ha; unfold msgPage at ha ⊢; omega)

end Keyproof.Proof
