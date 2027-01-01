import Keyproof.Proof.Erase5

/-! # LISP-ERASE: one key's work -/

namespace Keyproof.Proof
open Keyproof Keyproof.Spec

set_option autoImplicit false
set_option maxRecDepth 100000

/-- The stack below LISP-ERASE's pushes, which its calls use. -/
def InStk (c : C) (a : UInt64) : Prop := (c.reg 4).toNat - 64 ≤ a.toNat ∧ a.toNat < (c.reg 4).toNat - 16
/-- Key `k`'s record, the seven words. -/
def RecK (k : Nat) (a : UInt64) : Prop := msgPage + 32 * k ≤ a.toNat ∧ a.toNat < msgPage + 32 * k + 28
/-- Key `k`. -/
def KeyK (k : Nat) (a : UInt64) : Prop := keysLo + 32 * k ≤ a.toNat ∧ a.toNat < keysLo + 32 * k + 32

/-- A call from iteration `k` of the loop: the callee's frame is in `InStk`. -/
theorem ecall_frame {c s : C} {m0 : UInt64 → UInt8} {k : Nat} (hcall : Call c 64) (he : ESt c m0 k s) (a : UInt64)
    (h : Below s 24 a) : InStk c a := by
  have hb := hcall.stack.1
  have e8 := toNat_sub8 (c.reg 4) (by omega)
  have e16 := toNat_sub8 (c.reg 4 - 8) (by omega)
  unfold Below at h; unfold InStk
  rw [he.rsp, e16, e8] at h
  omega

theorem ecall_stack {c s : C} {m0 : UInt64 → UInt8} {k : Nat} (hcall : Call c 64) (he : ESt c m0 k s) : StackOK s 48 :=
  (stack2 hcall.stack (by omega)).2 s he.rsp

/-- GCM-KEY called from LISP-ERASE, of key `k`. -/
theorem ecall_key (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (k : Nat) (hcall : Call c 64) (hcl : StackClear c) (s : C)
    (he : ESt c m0 k s) (h2 : s.reg 2 = s.reg 12) {next : UInt64}
    (hs : step1 H s = exec H next s (.call 0x212D2) ∧ GDec s (.call 0x212D2) 5) (hnext : next = s.rip + .ofNat 5) (hin : Inside s)
    (hz : next ∉ zr)
    (kk : ∀ c', c'.rip = next → c'.reg = s.reg → c'.ok = s.ok → (∀ a, ¬ InStk c a → c'.mem a = s.mem a) → CodeOK c' →
      c'.xmm 8 = BitVec.ofNat 128 (rd s.mem (s.reg 12) 16) → c'.xmm 9 = BitVec.ofNat 128 (rd s.mem (s.reg 12 + 16) 16) →
      c'.xmm 7 = aesF H.ops 0 (c'.xmm 8) (c'.xmm 9) → c'.xmm 6 = pshufb (c'.xmm 7) revMask →
      c'.xmm 10 = dotR H.ops (c'.xmm 6) Spec.x129 Spec.poly → ∃ c'', Reach H c' c'' ∧ P c'') :
    ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := he.code
  have hok : RamOK s := by intro a ha; rw [he.ok]; exact hcall.ram a ha
  have hst := ecall_stack hcall he
  have hk := he.lt
  have hb2 := hst.2.1
  have hb := hst.1
  have hc4 := hcall.stack.1
  have e8 := toNat_sub8 (s.reg 4) (by omega)
  have ec8 := toNat_sub8 (c.reg 4) (by omega)
  have ec16 := toNat_sub8 (c.reg 4 - 8) (by omega)
  have hs4 : (s.reg 4).toNat = (c.reg 4).toNat - 16 := by rw [he.rsp, ec16, ec8]; omega
  have hr12 : (s.reg 12).toNat = keysLo + 32 * k := by rw [he.r12]; simp [keysLo]; omega
  refine reach_call hs hnext hin hok hst (by omega) (by simp [zr]) ?_
  refine key_spec H _ (48 - 8) rfl (call_call _ _ hc hok hst (by omega) hz) (by omega)
    (fun i hi' => by simp [afterCall, h2, UInt64.toNat_add, hr12, InRam, keysLo]; omega) (fun c' hK => ?_)
  have hR := key_ret hK
  obtain ⟨hrip, h4, hreg, hok', hmem⟩ := ret_of_call hst (by omega) hR
  have hrd : ∀ o, o = 0 ∨ o = 16 → rd (wr s.mem (s.reg 4 - 8) 8 next.toNat) (s.reg 12 + UInt64.ofNat o) 16 =
      rd s.mem (s.reg 12 + UInt64.ofNat o) 16 := by
    intro o ho
    apply rd_congr
    intro i hi'
    have e : (s.reg 12 + UInt64.ofNat o + UInt64.ofNat i).toNat = keysLo + 32 * k + o + i := by
      simp [UInt64.toNat_add, hr12, keysLo]; omega
    refine wr_out _ _ _ _ _ (by rw [e8]; omega) (fun h => ?_)
    rw [e, e8] at h
    exact (hcl (s.reg 12 + UInt64.ofNat o + UInt64.ofNat i) (by rw [e]; omega) (by rw [e]; omega)).1
      (by rw [e]; unfold KeyByte keysLo; unfold keysLo at hr12; omega)
  have hc' : CodeOK c' := by
    intro i hi'
    have ex : (0x21000 + UInt64.ofNat i).toNat = 0x21000 + i := by simp [UInt64.toNat_add]; omega
    rw [hmem _ (fun hb' => by
      unfold Below at hb'; rw [ex] at hb'
      exact code_not_stack hst (0x21000 + i) (by omega) (by omega) (by omega)) id]
    exact hc i hi'
  obtain ⟨m, x, rfl, hm, h8, h9, -, -, -, h7, h6, h10, -, -⟩ := hK
  rw [ret_after] at hc' ⊢
  refine kk _ rfl rfl rfl (fun a ha => ?_) hc' ?_ ?_ h7 h6 h10
  · simp only
    rw [hm a (fun hb' => ha (by unfold Below at hb'; simp only [afterCall, ↓reduceIte] at hb'; unfold InStk; rw [e8] at hb'; omega))]
    simp only [afterCall]
    exact wr_out _ _ _ _ _ (by rw [e8]; omega) (fun h => ha (by unfold InStk; rw [e8] at h; omega))
  · simp only
    rw [h8]; simp only [afterCall, h2, Nat.reduceEqDiff, ite_false]
    have := hrd 0 (Or.inl rfl)
    simp only [UInt64.add_zero, show UInt64.ofNat 0 = 0 from rfl] at this
    rw [this]
  · simp only
    rw [h9]; simp only [afterCall, h2, Nat.reduceEqDiff, ite_false]
    have := hrd 16 (Or.inr rfl)
    rw [show UInt64.ofNat 16 = 16 from rfl] at this
    rw [this]

/-- COUNT called from LISP-ERASE. -/
theorem ecall_count (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (k : Nat) (hcall : Call c 64) (s : C)
    (he : ESt c m0 k s) {next : UInt64}
    (hs : step1 H s = exec H next s (.call 0x210B2) ∧ GDec s (.call 0x210B2) 5) (hnext : next = s.rip + .ofNat 5) (hin : Inside s)
    (hz : next ∉ zr)
    (kk : ∀ c', c'.rip = next → (∀ q, Other q → q ≠ 4 → c'.reg q = s.reg q) → c'.reg 4 = s.reg 4 → c'.ok = s.ok →
      c'.mem = wr s.mem (s.reg 4 - 8) 8 next.toNat → (∀ q, q ≠ 0 → q ≠ 1 → c'.xmm q = s.xmm q) → CodeOK c' →
      c'.reg 8 = UInt64.ofNat (count (wr s.mem (s.reg 4 - 8) 8 next.toNat) (s.xmm 8)) →
      c'.reg 9 = UInt64.ofNat (count (wr s.mem (s.reg 4 - 8) 8 next.toNat) (s.xmm 9)) →
      c'.reg 10 = UInt64.ofNat ((count (wr s.mem (s.reg 4 - 8) 8 next.toNat) (s.xmm 7) +
        count (wr s.mem (s.reg 4 - 8) 8 next.toNat) (s.xmm 6) + count (wr s.mem (s.reg 4 - 8) 8 next.toNat) (s.xmm 10)) % 2 ^ 32) →
      ∃ c'', Reach H c' c'' ∧ P c'') :
    ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := he.code
  have hok : RamOK s := by intro a ha; rw [he.ok]; exact hcall.ram a ha
  have hst := ecall_stack hcall he
  refine reach_call hs hnext hin hok hst (by omega) (by simp [zr]) ?_
  refine count_spec H _ (48 - 8) rfl (call_call _ _ hc hok hst (by omega) hz) (fun c' hp => ?_)
  refine kk c' ?_ (fun q hq h4 => ?_) ?_ (by rw [hp.ok]; rfl) (by rw [hp.mem]; rfl) (fun q h0 h1 => by rw [hp.xmm q h0 h1]; rfl) hp.code
    (by rw [hp.r8]; rfl) (by rw [hp.r9]; rfl) (by rw [hp.r10]; rfl)
  · rw [hp.rip]; simp [afterCall]
  · rw [hp.reg q hq h4]; simp [afterCall, h4]
  · rw [hp.rsp]; simp [afterCall, sub_add_8]

/-- A state of iteration `k` whose memory differs from `s`'s only in the stack below the pushes, key `k`'s record, and key `k`. -/
theorem est_upd {c s s' : C} {m0 : UInt64 → UInt8} {k : Nat} (hcl : StackClear c) (hcall : Call c 64) (he : ESt c m0 k s)
    (h12 : s'.reg 12 = s.reg 12) (h3 : s'.reg 3 = s.reg 3) (h4 : s'.reg 4 = s.reg 4) (hr : ∀ q, KeepE q → s'.reg q = s.reg q)
    (hok : s'.ok = s.ok) (hm : ∀ a, ¬ InStk c a → ¬ RecK k a → ¬ KeyK k a → s'.mem a = s.mem a) (hc : CodeOK s') :
    ESt c m0 k s' := by
  have hk := he.lt
  have hb := hcall.stack.1
  refine ⟨by rw [h12, he.r12], by rw [h3, he.rbx], by rw [h4, he.rsp], fun q hq => by rw [hr q hq, he.reg q hq], by rw [hok, he.ok],
    fun a h1 h2 => ?_, fun a ha => ?_, hc, hk⟩
  · have := hcl a (by omega) h2
    rw [hm a (by unfold InStk; omega) (fun h => this.2 (by unfold RecK at h; unfold msgPage at h ⊢; omega))
      (fun h => this.1 (by unfold KeyK at h; unfold KeyByte keysLo at *; omega)), he.slots a h1 h2]
  · unfold Scratch at ha
    rw [hm a (fun h => ha (Or.inl (by unfold StackByte; unfold InStk at h; omega)))
      (fun h => ha (Or.inr (Or.inl (by unfold RecK at h; unfold msgPage at h ⊢; omega))))
      (fun h => ha (Or.inr (Or.inr (by unfold KeyK at h; unfold KeyByte keysLo at *; omega)))), he.frame a ha]

/-- The address of word `i` of key `k`'s record, from RBX. -/
theorem rec_ea {s : C} {k : Nat} (hk : k < 4) (h3 : s.reg 3 = UInt64.ofNat (0x22000 + 32 * k)) (next : UInt64) (i : Nat) (hi : i < 7) :
    (C.ea s next ⟨some 3, none, UInt64.ofNat (4 * i), false⟩).toNat = recAt k i := by
  simp [C.ea, h3, UInt64.toNat_add, recAt, msgPage]; omega

/-- One key's work, to GCM-KEY's return: the record's first word, and the key's forms in XMM8, 9, 7, 6, 10. -/
theorem proc_a (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (k : Nat) (hcall : Call c 64) (hcl : StackClear c)
    (s0 : C) (hr : s0.rip = 0x21051) (he : ESt c m0 k s0) (hm : EMem H c k s0.mem)
    (kk : ∀ c1, c1.rip = 0x2105F → ESt c m0 k c1 → (∀ a, ¬ InStk c a → ¬ RecK k a → c1.mem a = s0.mem a) →
      word32 c1.mem k 0 = 1 → c1.xmm 8 = (keyOf c.mem k).1 → c1.xmm 9 = (keyOf c.mem k).2 →
      c1.xmm 7 = (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).h → c1.xmm 6 = (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hrev →
      c1.xmm 10 = (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hx → ∃ c'', Reach H c1 c'' ∧ P c'') :
    ∃ c'', Reach H s0 c'' ∧ P c'' := by
  have hc := he.code
  have hok : RamOK s0 := by intro a ha; rw [he.ok]; exact hcall.ram a ha
  have hk := he.lt
  have h3 : (s0.reg 3).toNat = msgPage + 32 * k := by rw [he.rbx]; simp [msgPage]; omega
  have hea : (C.ea s0 0x21057 ⟨some 3, none, 0, false⟩).toNat = msgPage + 32 * k := by simp [C.ea, h3]
  refine reach_st32 (at_051 hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) hok (fun b => by simp)
    (fun i hi' => by
      have e : (C.ea s0 0x21057 ⟨some 3, none, 0, false⟩ + UInt64.ofNat i).toNat = msgPage + 32 * k + i := by
        rw [toNat_add_small _ _ (by rw [hea]; unfold msgPage; omega), hea]
      unfold InRam NotCode codePage; simp only [e]; unfold msgPage; omega) (by simp [zr]) hc _ rfl (fun hc => ?_)
  refine reach_named _ (fun S hS => ?_)
  have hrS : S.rip = 0x21057 := by rw [hS]
  have hcS : CodeOK S := by rw [hS]; exact hc
  have hokS : RamOK S := by rw [hS]; exact hok
  have hSr : S.reg = s0.reg := by rw [hS]
  have hSo : S.ok = s0.ok := by rw [hS]
  have hSm : S.mem = wr s0.mem (C.ea s0 0x21057 ⟨some 3, none, 0, false⟩) 4 (UInt64.toNat 1 % mask W.d) := by rw [hS]
  clear hS hc hok hr
  have hw0 : num S.mem (recAt k 0) 4 = 1 := by
    rw [hSm, show recAt k 0 = (C.ea s0 0x21057 ⟨some 3, none, 0, false⟩).toNat by rw [hea]; simp [recAt]]
    rw [num_wr4 _ _ _ (by rw [hea]; unfold msgPage; omega)]
    simp [mask, W.bits]
  have hSout : ∀ a, ¬ RecK k a → S.mem a = s0.mem a := by
    intro a ha
    rw [hSm]
    exact wr_out _ _ _ _ _ (by rw [hea]; unfold msgPage; omega) (by rw [hea]; unfold RecK at ha; omega)
  have heS : ESt c m0 k S := est_upd hcl hcall he (by rw [hSr]) (by rw [hSr]) (by rw [hSr]) (fun q _ => by rw [hSr]) hSo
    (fun a _ h2 _ => hSout a h2) hcS
  have hc := hcS
  have hok := hokS
  have hr := hrS
  gstep at_057
  refine reach_named _ (fun T hT => ?_)
  have hrT : T.rip = 0x2105A := by rw [hT]
  have hcT : CodeOK T := by rw [hT]; exact hc
  have hT2 : T.reg 2 = T.reg 12 := by rw [hT]; simp only [↓reduceIte, Nat.reduceEqDiff, ite_false, u64_mask_q]
  have hTr : ∀ q, q ≠ 2 → T.reg q = S.reg q := by intro q h2; rw [hT]; simp [h2]
  have hTm : T.mem = S.mem := by rw [hT]
  have hTo : T.ok = S.ok := by rw [hT]
  have heT : ESt c m0 k T := est_upd hcl hcall heS (hTr 12 (by decide)) (hTr 3 (by decide)) (hTr 4 (by decide))
    (fun q hq => hTr q hq.2.2.1) hTo (fun a _ _ _ => by rw [hTm]) hcT
  clear hT
  refine ecall_key H c m0 k hcall hcl T heT hT2 (at_05A hcT hrT (by intro a ha; rw [hTo, hSo, he.ok]; exact hcall.ram a ha))
    (by rw [hrT]; rfl) (by simp [Inside, blockLo, blockHi, hrT]) (by simp [zr])
    (fun c1 hr1 hreg1 hok1 hmem1 hc1 h8 h9 h7 h6 h10 => ?_)
  have hout : ∀ a, ¬ InStk c a → ¬ RecK k a → c1.mem a = s0.mem a := by
    intro a h1 h2; rw [hmem1 a h1, hTm, hSout a h2]
  have hk12 : (s0.reg 12).toNat = keysLo + 32 * k := by rw [he.r12]; simp [keysLo]; omega
  have hrdk : ∀ o, o = 0 ∨ o = 16 → rd T.mem (T.reg 12 + UInt64.ofNat o) 16 = rd s0.mem (s0.reg 12 + UInt64.ofNat o) 16 := by
    intro o ho
    rw [hTr 12 (by decide), hSr, hTm]
    apply rd_congr
    intro i hi'
    apply hSout
    have e : (s0.reg 12 + UInt64.ofNat o + UInt64.ofNat i).toNat = keysLo + 32 * k + o + i := by
      simp [UInt64.toNat_add, hk12, keysLo]; omega
    unfold RecK; rw [e]; unfold keysLo msgPage; omega
  have hx8 : c1.xmm 8 = (keyOf c.mem k).1 := by
    rw [h8]
    have := hrdk 0 (Or.inl rfl)
    simp only [UInt64.add_zero, show UInt64.ofNat 0 = 0 from rfl] at this
    rw [this]
    have := rd_key he hm 0 (Or.inl rfl)
    simp only [UInt64.add_zero, show UInt64.ofNat 0 = 0 from rfl, Nat.add_zero] at this
    rw [this]; rfl
  have hx9 : c1.xmm 9 = (keyOf c.mem k).2 := by
    rw [h9]
    have := hrdk 16 (Or.inr rfl)
    rw [show UInt64.ofNat 16 = 16 from rfl] at this
    rw [this]
    have := rd_key he hm 16 (Or.inr rfl)
    rw [show UInt64.ofNat 16 = 16 from rfl] at this
    rw [this]; rfl
  have hx7 : c1.xmm 7 = (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).h := by
    rw [h7, hx8, hx9, aesF_eq]; rfl
  have hx6 : c1.xmm 6 = (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hrev := by
    rw [h6, hx7, pshufb_rev]; rfl
  have hx10 : c1.xmm 10 = (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hx := by
    rw [h10, hx6, dotR_eq]; rfl
  refine kk c1 hr1 (est_upd hcl hcall heT (by rw [hreg1]) (by rw [hreg1]) (by rw [hreg1]) (fun q _ => by rw [hreg1]) hok1
    (fun a h1 _ _ => hmem1 a h1) hc1) hout ?_ hx8 hx9 hx7 hx6 hx10
  unfold word32
  rw [← hw0]
  apply num_congr
  intro i hi'
  rw [hmem1 _ ?_, hTm]
  intro hs
  have e : (UInt64.ofNat (recAt k 0 + i)).toNat = recAt k 0 + i := by simp [recAt, msgPage]; omega
  unfold InStk at hs
  rw [e] at hs
  have hb := hcall.stack.1
  exact (hcl _ (by rw [e]; omega) (by rw [e]; omega)).2 (by rw [e]; unfold recAt msgPage; omega)

/-- A store of a 32-bit register into key `k`'s record, word `i`. -/
theorem reach_rec {H : Hw} {P : C → Prop} {c s : C} {m0 : UInt64 → UInt8} {k : Nat} (hcall : Call c 64) (hcl : StackClear c)
    (he : ESt c m0 k s) {next : UInt64} {len r : Nat} {dsp : UInt64} (i : Nat) (hi : i < 7) (hd : dsp.toNat = 4 * i)
    (hs : step1 H s = exec H next s (.mov .d (.mem ⟨some 3, none, dsp, false⟩) (.reg r)) ∧
      GDec s (.mov .d (.mem ⟨some 3, none, dsp, false⟩) (.reg r)) len)
    (hnext : next = s.rip + .ofNat len) (hin : Inside s) (hz : next ∉ zr)
    (kk : ∀ s', s'.rip = next → ESt c m0 k s' → s'.xmm = s.xmm → s'.reg = s.reg →
      (∀ a : UInt64, ¬ (recAt k i ≤ a.toNat ∧ a.toNat < recAt k i + 4) → s'.mem a = s.mem a) →
      num s'.mem (recAt k i) 4 = (s.reg r).toNat % 2 ^ 32 → ∃ c'', Reach H s' c'' ∧ P c'') :
    ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := he.code
  have hok : RamOK s := by intro a ha; rw [he.ok]; exact hcall.ram a ha
  have hk := he.lt
  have h3 : (s.reg 3).toNat = msgPage + 32 * k := by rw [he.rbx]; simp [msgPage]; omega
  have hea : (C.ea s next ⟨some 3, none, dsp, false⟩).toNat = recAt k i := by
    simp [C.ea, h3, UInt64.toNat_add, hd, recAt, msgPage]; unfold msgPage at h3; omega
  refine reach_st32 hs hnext hin hok (fun b => by simp)
    (fun j hj => by
      have e : (C.ea s next ⟨some 3, none, dsp, false⟩ + UInt64.ofNat j).toNat = recAt k i + j := by
        rw [toNat_add_small _ _ (by rw [hea]; unfold recAt msgPage; omega), hea]
      unfold InRam NotCode codePage; simp only [e]; unfold recAt msgPage; omega) hz hc _ rfl (fun hc' => ?_)
  refine reach_named _ (fun S hS => ?_)
  have hrS : S.rip = next := by rw [hS]
  have hcS : CodeOK S := by rw [hS]; exact hc'
  have hSr : S.reg = s.reg := by rw [hS]
  have hSo : S.ok = s.ok := by rw [hS]
  have hSm : S.mem = wr s.mem (C.ea s next ⟨some 3, none, dsp, false⟩) 4 ((s.reg r).toNat % mask W.d) := by rw [hS]
  have hout : ∀ a : UInt64, ¬ (recAt k i ≤ a.toNat ∧ a.toNat < recAt k i + 4) → S.mem a = s.mem a := by
    intro a ha; rw [hSm]; exact wr_out _ _ _ _ _ (by rw [hea]; unfold recAt msgPage; omega) (by rw [hea]; exact ha)
  refine kk S hrS (est_upd hcl hcall he (by rw [hSr]) (by rw [hSr]) (by rw [hSr]) (fun q _ => by rw [hSr]) hSo
    (fun a _ h2 _ => hout a (fun h => h2 (by unfold RecK; unfold recAt at h; omega))) hcS) (by rw [hS]) hSr hout ?_
  rw [hSm, ← hea, num_wr4 _ _ _ (by rw [hea]; unfold recAt msgPage; omega)]
  simp [mask, W.bits]

theorem count_lt (m : UInt64 → UInt8) (v : V) : count m v < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem instk_ret {c s : C} {m0 : UInt64 → UInt8} {k : Nat} (hcall : Call c 64) (he : ESt c m0 k s) (a : UInt64)
    (h : (s.reg 4 - 8).toNat ≤ a.toNat ∧ a.toNat < (s.reg 4 - 8).toNat + 8) : InStk c a := by
  have hb := hcall.stack.1
  have e8 := toNat_sub8 (c.reg 4) (by omega)
  have e16 := toNat_sub8 (c.reg 4 - 8) (by omega)
  have e24 := toNat_sub8 (c.reg 4 - 8 - 8) (by omega)
  rw [he.rsp, e24, e16, e8] at h
  unfold InStk; omega

theorem wr_ret_out {c s : C} {m0 : UInt64 → UInt8} {k : Nat} (hcall : Call c 64) (he : ESt c m0 k s) (v : Nat) (a : UInt64)
    (ha : ¬ InStk c a) : wr s.mem (s.reg 4 - 8) 8 v a = s.mem a := by
  have hb := hcall.stack.1
  have hb2 := hcall.stack.2.1
  have e8 := toNat_sub8 (c.reg 4) (by omega)
  have e16 := toNat_sub8 (c.reg 4 - 8) (by omega)
  have e24 := toNat_sub8 (c.reg 4 - 8 - 8) (by omega)
  have hs : (s.reg 4 - 8).toNat = (c.reg 4).toNat - 24 := by rw [he.rsp, e24, e16, e8]; omega
  exact wr_out _ _ _ _ _ (by rw [hs]; omega) (fun h => ha (instk_ret hcall he a h))

/-- One key's work, from GCM-KEY's return to the second count: the first count and its three words. -/
theorem proc_b (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (k : Nat) (hcall : Call c 64) (hcl : StackClear c)
    (s0 c1 : C) (hr : c1.rip = 0x2105F) (he : ESt c m0 k c1) (hout : ∀ a, ¬ InStk c a → ¬ RecK k a → c1.mem a = s0.mem a)
    (hw0 : word32 c1.mem k 0 = 1)
    (kk : ∀ s, s.rip = 0x21070 → ESt c m0 k s → (∀ a, ¬ InStk c a → ¬ RecK k a → s.mem a = s0.mem a) →
      (∀ q, q ≠ 0 → q ≠ 1 → s.xmm q = c1.xmm q) →
      word32 s.mem k 0 = 1 → ∀ mB : UInt64 → UInt8, (∀ a, ¬ InStk c a → mB a = c1.mem a) →
      word32 s.mem k 1 = count mB (c1.xmm 8) → word32 s.mem k 2 = count mB (c1.xmm 9) →
      word32 s.mem k 3 = (count mB (c1.xmm 7) + count mB (c1.xmm 6) + count mB (c1.xmm 10)) % 2 ^ 32 →
      ∃ c'', Reach H s c'' ∧ P c'') :
    ∃ c'', Reach H c1 c'' ∧ P c'' := by
  have hc := he.code
  have hok : RamOK c1 := by intro a ha; rw [he.ok]; exact hcall.ram a ha
  refine ecall_count H c m0 k hcall c1 he (at_05F hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) (by simp [zr])
    (fun c2 hr2 hreg2 h42 hok2 hm2 hx2 hc2 h8 h9 h10 => ?_)
  have he2 : ESt c m0 k c2 := est_upd hcl hcall he (hreg2 12 (by unfold Other; omega) (by decide))
    (hreg2 3 (by unfold Other; omega) (by decide)) h42
    (fun q hq => hreg2 q (by obtain ⟨h0, h1, h2, -, -, h6, h7, h8, h9, h10, -⟩ := hq; exact ⟨h0, h1, h2, h6, h7, h8, h9, h10⟩) hq.2.2.2.2.1)
    hok2 (fun a h1 _ _ => by rw [hm2]; exact wr_ret_out hcall he _ a h1) hc2
  have hc := hc2
  refine reach_rec hcall hcl he2 1 (by omega) rfl (at_064 hc hr2 (by intro a ha; rw [hok2, he.ok]; exact hcall.ram a ha))
    (by rw [hr2]; rfl) (by simp [Inside, blockLo, blockHi, hr2]) (by simp [zr]) (fun s3 hr3 he3 hx3 hg3 hm3 hw3 => ?_)
  refine reach_rec hcall hcl he3 2 (by omega) rfl (at_068 he3.code hr3 (by intro a ha; rw [he3.ok]; exact hcall.ram a ha))
    (by rw [hr3]; rfl) (by simp [Inside, blockLo, blockHi, hr3]) (by simp [zr]) (fun s4 hr4 he4 hx4 hg4 hm4 hw4 => ?_)
  refine reach_rec hcall hcl he4 3 (by omega) rfl (at_06C he4.code hr4 (by intro a ha; rw [he4.ok]; exact hcall.ram a ha))
    (by rw [hr4]; rfl) (by simp [Inside, blockLo, blockHi, hr4]) (by simp [zr]) (fun s5 hr5 he5 hx5 hg5 hm5 hw5 => ?_)
  have hk := he.lt
  have hd : ∀ i j : Nat, i < 7 → j < 7 → i ≠ j → ∀ m m' : UInt64 → UInt8,
      (∀ a : UInt64, ¬ (recAt k i ≤ a.toNat ∧ a.toNat < recAt k i + 4) → m' a = m a) → num m' (recAt k j) 4 = num m (recAt k j) 4 := by
    intro i j hi hj hij m m' h
    apply num_congr
    intro t ht
    apply h
    have : (UInt64.ofNat (recAt k j + t)).toNat = recAt k j + t := by simp [recAt, msgPage]; omega
    rw [this]; unfold recAt; omega
  have hns : ∀ j < 7, ∀ t < 4, ¬ InStk c (UInt64.ofNat (recAt k j + t)) := by
    intro j hj t ht hs
    have e : (UInt64.ofNat (recAt k j + t)).toNat = recAt k j + t := by simp [recAt, msgPage]; omega
    unfold InStk at hs
    rw [e] at hs
    have hb := hcall.stack.1
    exact (hcl _ (by rw [e]; omega) (by rw [e]; omega)).2 (by rw [e]; unfold recAt msgPage; omega)
  have hc1w : ∀ j < 7, num c2.mem (recAt k j) 4 = num c1.mem (recAt k j) 4 := by
    intro j hj
    apply num_congr
    intro t ht
    rw [hm2]; exact wr_ret_out hcall he _ _ (hns j hj t ht)
  refine kk s5 hr5 he5 (fun a h1 h2 => ?_) (fun q h0 h1 => by rw [hx5, hx4, hx3, hx2 q h0 h1]) ?_ c2.mem
    (fun a ha => by rw [hm2]; exact wr_ret_out hcall he _ a ha) ?_ ?_ ?_
  · have hr : ∀ j, j = 1 ∨ j = 2 ∨ j = 3 → ¬ (recAt k j ≤ a.toNat ∧ a.toNat < recAt k j + 4) :=
      fun j hj h => h2 (by unfold RecK; unfold recAt at h; omega)
    rw [hm5 a (hr 3 (by omega)), hm4 a (hr 2 (by omega)), hm3 a (hr 1 (by omega)), hm2, wr_ret_out hcall he _ a h1, hout a h1 h2]
  · unfold word32
    rw [hd 3 0 (by omega) (by omega) (by omega) _ _ hm5, hd 2 0 (by omega) (by omega) (by omega) _ _ hm4,
      hd 1 0 (by omega) (by omega) (by omega) _ _ hm3, hc1w 0 (by omega)]
    exact hw0
  · unfold word32
    rw [hd 3 1 (by omega) (by omega) (by omega) _ _ hm5, hd 2 1 (by omega) (by omega) (by omega) _ _ hm4, hw3, h8, hm2]
    simp [Nat.mod_eq_of_lt (count_lt _ _)]
  · unfold word32
    rw [hd 3 2 (by omega) (by omega) (by omega) _ _ hm5, hw4, hg3, h9, hm2]
    simp [Nat.mod_eq_of_lt (count_lt _ _)]
  · unfold word32
    rw [hw5, hg4, hg3, h10, hm2]
    simp

theorem recm_congr {H : Hw} {c : C} {j : Nat} {M M' : UInt64 → UInt8}
    (hb : ∀ i < 32, M' (.ofNat (msgPage + 32 * j + i)) = M (.ofNat (msgPage + 32 * j + i))) (hr : RecM H c M j) : RecM H c M' j := by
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

theorem not_instk {c : C} (hcall : Call c 64) (hcl : StackClear c) (a : UInt64)
    (h : KeyByte a.toNat ∨ (msgPage ≤ a.toNat ∧ a.toNat < msgPage + 0x1000)) : ¬ InStk c a := by
  intro hs
  unfold InStk at hs
  have hb := hcall.stack.1
  have := hcl a (by omega) (by omega)
  rcases h with h | h
  · exact this.1 h
  · exact this.2 h

/-- Memory after key `k`'s work, from memory before it. -/
theorem emem_next {H : Hw} {c : C} {k : Nat} {M0 M : UInt64 → UInt8} (hk : k < 4) (hcall : Call c 64) (hcl : StackClear c)
    (hm : EMem H c k M0) (hout : ∀ a, ¬ InStk c a → ¬ RecK k a → ¬ KeyK k a → M a = M0 a) (hz : ∀ a, KeyK k a → M a = 0)
    (hrec : RecM H c M k) : EMem H c (k + 1) M := by
  constructor
  · intro a ha
    rw [hout a (not_instk hcall hcl a (by simp only [KeyByte, keysLo, msgPage] at ha ⊢; omega))
      (by unfold RecK; simp only [keysLo, msgPage] at ha ⊢; omega) (by unfold KeyK; simp only [keysLo, msgPage] at ha ⊢; omega)]
    exact hm.later a (by simp only [keysLo, msgPage] at ha ⊢; omega)
  · intro a h1 h2
    by_cases hlt : a.toNat < keysLo + 32 * k
    · rw [hout a (not_instk hcall hcl a (by simp only [KeyByte, keysLo] at h1 hlt ⊢; omega))
        (by unfold RecK; simp only [keysLo, msgPage] at h1 hlt ⊢; omega) (by unfold KeyK; omega)]
      exact hm.zero a h1 hlt
    · exact hz a (by unfold KeyK; omega)
  · intro j hj
    by_cases hj' : j < k
    · refine recm_congr (fun i hi => ?_) (hm.recs j hj')
      have e : (UInt64.ofNat (msgPage + 32 * j + i)).toNat = msgPage + 32 * j + i := by simp [msgPage]; omega
      exact hout _ (not_instk hcall hcl _ (Or.inr (by rw [e]; simp only [msgPage]; omega)))
        (by unfold RecK; rw [e]; omega) (by unfold KeyK; rw [e]; simp only [keysLo, msgPage]; omega)
    · have : j = k := by omega
      subst this
      exact hrec

theorem wr_in0 (m : UInt64 → UInt8) (a x : UInt64) (n : Nat) (h1 : a.toNat ≤ x.toNat) (h2 : x.toNat < a.toNat + n) :
    wr m a n 0 x = 0 := by
  have : (x - a).toNat = x.toNat - a.toNat := UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact h1)
  simp [wr, this, show x.toNat - a.toNat < n by omega]

set_option maxHeartbeats 1000000 in
/-- One key's work, from the first count's words to the end: the key zeroed, the second count and its words. -/
theorem proc_c (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (k : Nat) (hcall : Call c 64) (hcl : StackClear c)
    (s0 : C) (he0 : ESt c m0 k s0) (hm : EMem H c k s0.mem) (hkey : keyOf c.mem k ≠ (0, 0))
    (mB : UInt64 → UInt8) (hmB : ∀ a, ¬ InStk c a → ¬ RecK k a → mB a = s0.mem a)
    (s5 : C) (hr : s5.rip = 0x21070) (he : ESt c m0 k s5) (hout : ∀ a, ¬ InStk c a → ¬ RecK k a → s5.mem a = s0.mem a)
    (hx8 : s5.xmm 8 = (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).lo)
    (hx9 : s5.xmm 9 = (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hi)
    (hx7 : s5.xmm 7 = (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).h)
    (hx6 : s5.xmm 6 = (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hrev)
    (hx10 : s5.xmm 10 = (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hx)
    (hw0 : word32 s5.mem k 0 = 1) (hw1 : word32 s5.mem k 1 = count mB (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).lo)
    (hw2 : word32 s5.mem k 2 = count mB (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hi)
    (hw3 : word32 s5.mem k 3 = (count mB (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).h +
        count mB (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hrev + count mB (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hx) % 2 ^ 32)
    (kfin : ∀ s', s'.rip = 0x21092 → ESt c m0 k s' → EMem H c (k + 1) s'.mem → ∃ c'', Reach H s' c'' ∧ P c'') :
    ∃ c'', Reach H s5 c'' ∧ P c'' := by
  have hk := he.lt
  have hc := he.code
  have hok : RamOK s5 := by intro a ha; rw [he.ok]; exact hcall.ram a ha
  refine reach_pxor0 (at_070 hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) ?_
  refine reach_named _ (fun Z0 hZ0 => ?_)
  have hrZ0 : Z0.rip = 0x21074 := by rw [hZ0]
  have hcZ0 : CodeOK Z0 := by rw [hZ0]; exact hc
  have hokZ0 : RamOK Z0 := by rw [hZ0]; exact hok
  have heZ0 : ESt c m0 k Z0 := est_of he (by rw [hZ0]) (by rw [hZ0]) (by rw [hZ0]) hcZ0
  have hxZ0 : ∀ q, q ≠ 0 → Z0.xmm q = s5.xmm q := by intro q h; rw [hZ0]; simp [h]
  have hx0 : Z0.xmm 0 = 0 := by rw [hZ0]; simp
  have hmZ0 : Z0.mem = s5.mem := by rw [hZ0]
  clear hZ0
  have h12 : (Z0.reg 12).toNat = keysLo + 32 * k := by rw [heZ0.r12]; simp [keysLo]; omega
  have hea1 : (C.ea Z0 0x2107A ⟨some 12, none, 0, false⟩).toNat = keysLo + 32 * k := by simp [C.ea, h12]
  refine reach_zstore (at_074 hcZ0 hrZ0 hokZ0) (by rw [hrZ0]; rfl) (by simp [Inside, blockLo, blockHi, hrZ0]) hokZ0 (by simp [zr, hrZ0])
    (fun i hi' => by
      have e : (C.ea Z0 0x2107A ⟨some 12, none, 0, false⟩ + UInt64.ofNat i).toNat = keysLo + 32 * k + i := by
        rw [toNat_add_small _ _ (by rw [hea1]; unfold keysLo; omega), hea1]
      unfold InRam NotCode codePage; simp only [e]; unfold keysLo; omega) (fun hc => ?_) hcZ0
  refine reach_named _ (fun Z1 hZ1 => ?_)
  have hrZ1 : Z1.rip = 0x2107A := by rw [hZ1]
  have hcZ1 : CodeOK Z1 := by rw [hZ1]; exact hc
  have hokZ1 : RamOK Z1 := by rw [hZ1]; exact hokZ0
  have hxZ1 : Z1.xmm = Z0.xmm := by rw [hZ1]
  have hoZ1 : Z1.ok = Z0.ok := by rw [hZ1]
  have hgZ1 : Z1.reg = Z0.reg := by rw [hZ1]
  have hmZ1 : Z1.mem = wr Z0.mem (C.ea Z0 0x2107A ⟨some 12, none, 0, false⟩) 16 0 := by rw [hZ1, hx0]; rfl
  clear hZ1
  have hea2 : (C.ea Z1 0x21081 ⟨some 12, none, 16, false⟩).toNat = keysLo + 32 * k + 16 := by
    simp [C.ea, hgZ1, h12, UInt64.toNat_add]; unfold keysLo at h12 ⊢; omega
  refine reach_zstore (at_07A hcZ1 hrZ1 hokZ1) (by rw [hrZ1]; rfl) (by simp [Inside, blockLo, blockHi, hrZ1]) hokZ1 (by simp [zr, hrZ1])
    (fun i hi' => by
      have e : (C.ea Z1 0x21081 ⟨some 12, none, 16, false⟩ + UInt64.ofNat i).toNat = keysLo + 32 * k + 16 + i := by
        rw [toNat_add_small _ _ (by rw [hea2]; unfold keysLo; omega), hea2]
      unfold InRam NotCode codePage; simp only [e]; unfold keysLo; omega) (fun hc => ?_) hcZ1
  refine reach_named _ (fun Z2 hZ2 => ?_)
  have hrZ2 : Z2.rip = 0x21081 := by rw [hZ2]
  have hcZ2 : CodeOK Z2 := by rw [hZ2]; exact hc
  have hxZ2 : Z2.xmm = Z0.xmm := by rw [hZ2, hxZ1]
  have hgZ2 : Z2.reg = Z0.reg := by rw [hZ2, hgZ1]
  have hoZ2 : Z2.ok = Z0.ok := by rw [hZ2]; exact hoZ1
  have hmZ2 : Z2.mem = wr Z1.mem (C.ea Z1 0x21081 ⟨some 12, none, 16, false⟩) 16 0 := by rw [hZ2, hxZ1, hx0]; rfl
  clear hZ2
  -- Z2's memory: key k zero, the rest as s5's
  have hZk : ∀ a, KeyK k a → Z2.mem a = 0 := by
    intro a ha
    unfold KeyK at ha
    rw [hmZ2]
    by_cases h16 : a.toNat < keysLo + 32 * k + 16
    · rw [wr_out _ _ _ _ _ (by rw [hea2]; unfold keysLo; omega) (by rw [hea2]; omega), hmZ1]
      exact wr_in0 _ _ _ _ (by rw [hea1]; omega) (by rw [hea1]; omega)
    · exact wr_in0 _ _ _ _ (by rw [hea2]; omega) (by rw [hea2]; omega)
  have hZo : ∀ a, ¬ KeyK k a → Z2.mem a = s5.mem a := by
    intro a ha
    unfold KeyK at ha
    rw [hmZ2, wr_out _ _ _ _ _ (by rw [hea2]; unfold keysLo; omega) (by rw [hea2]; omega), hmZ1,
      wr_out _ _ _ _ _ (by rw [hea1]; unfold keysLo; omega) (by rw [hea1]; omega), hmZ0]
  have heZ2 : ESt c m0 k Z2 := est_upd hcl hcall heZ0 (by rw [hgZ2]) (by rw [hgZ2]) (by rw [hgZ2]) (fun q _ => by rw [hgZ2]) hoZ2
    (fun a _ _ h3 => by rw [hZo a h3, hmZ0]) hcZ2
  refine ecall_count H c m0 k hcall Z2 heZ2 (at_081 hcZ2 hrZ2 (by intro a ha; rw [heZ2.ok]; exact hcall.ram a ha))
    (by rw [hrZ2]; rfl) (by simp [Inside, blockLo, blockHi, hrZ2]) (by simp [zr])
    (fun c6 hr6 hreg6 h46 hok6 hm6 hx6' hc6 h8 h9 h10 => ?_)
  have he6 : ESt c m0 k c6 := est_upd hcl hcall heZ2 (hreg6 12 (by unfold Other; omega) (by decide))
    (hreg6 3 (by unfold Other; omega) (by decide)) h46
    (fun q hq => hreg6 q (by obtain ⟨h0, h1, h2, -, -, h6, h7, h8, h9, h10, -⟩ := hq; exact ⟨h0, h1, h2, h6, h7, h8, h9, h10⟩) hq.2.2.2.2.1)
    hok6 (fun a h1 _ _ => by rw [hm6]; exact wr_ret_out hcall heZ2 _ a h1) hc6
  refine reach_rec hcall hcl he6 4 (by omega) rfl (at_086 hc6 hr6 (by intro a ha; rw [he6.ok]; exact hcall.ram a ha))
    (by rw [hr6]; rfl) (by simp [Inside, blockLo, blockHi, hr6]) (by simp [zr]) (fun s7 hr7 he7 hx7' hg7 hm7 hw7 => ?_)
  refine reach_rec hcall hcl he7 5 (by omega) rfl (at_08A he7.code hr7 (by intro a ha; rw [he7.ok]; exact hcall.ram a ha))
    (by rw [hr7]; rfl) (by simp [Inside, blockLo, blockHi, hr7]) (by simp [zr]) (fun s8 hr8 he8 hx8' hg8 hm8 hw8 => ?_)
  refine reach_rec hcall hcl he8 6 (by omega) rfl (at_08E he8.code hr8 (by intro a ha; rw [he8.ok]; exact hcall.ram a ha))
    (by rw [hr8]; rfl) (by simp [Inside, blockLo, blockHi, hr8]) (by simp [zr]) (fun s9 hr9 he9 hx9' hg9 hm9 hw9 => ?_)
  -- the words, through the stores after them
  have hd : ∀ i j : Nat, i < 7 → j < 7 → i ≠ j → ∀ m m' : UInt64 → UInt8,
      (∀ a : UInt64, ¬ (recAt k i ≤ a.toNat ∧ a.toNat < recAt k i + 4) → m' a = m a) → num m' (recAt k j) 4 = num m (recAt k j) 4 := by
    intro i j hi hj hij m m' h
    apply num_congr
    intro t ht
    apply h
    have : (UInt64.ofNat (recAt k j + t)).toNat = recAt k j + t := by simp [recAt, msgPage]; omega
    rw [this]; unfold recAt; omega
  have hrecb : ∀ j < 7, ∀ t < 4, ¬ InStk c (UInt64.ofNat (recAt k j + t)) ∧ ¬ KeyK k (UInt64.ofNat (recAt k j + t)) := by
    intro j hj t ht
    have e : (UInt64.ofNat (recAt k j + t)).toNat = recAt k j + t := by simp [recAt, msgPage]; omega
    exact ⟨not_instk hcall hcl _ (Or.inr (by rw [e]; unfold recAt msgPage; omega)),
      by unfold KeyK; rw [e]; unfold recAt msgPage keysLo; omega⟩
  have hc6w : ∀ j < 7, num c6.mem (recAt k j) 4 = num s5.mem (recAt k j) 4 := by
    intro j hj
    apply num_congr
    intro t ht
    rw [hm6, wr_ret_out hcall heZ2 _ _ (hrecb j hj t ht).1, hZo _ (hrecb j hj t ht).2]
  have hlow : ∀ j < 4, word32 s9.mem k j = word32 s5.mem k j := by
    intro j hj
    unfold word32
    rw [hd 6 j (by omega) (by omega) (by omega) _ _ hm9, hd 5 j (by omega) (by omega) (by omega) _ _ hm8,
      hd 4 j (by omega) (by omega) (by omega) _ _ hm7, hc6w j (by omega)]
  -- the second count's memory
  have hmA : ∀ a, ¬ InStk c a → c6.mem a = Z2.mem a := fun a ha => by rw [hm6]; exact wr_ret_out hcall heZ2 _ a ha
  have hnsk : ∀ a : UInt64, KeyK k a → ¬ InStk c a ∧ ¬ RecK k a := by
    intro a ha
    unfold KeyK at ha
    exact ⟨not_instk hcall hcl a (Or.inl (by unfold KeyByte; unfold keysLo at ha ⊢; omega)),
      by unfold RecK; unfold keysLo msgPage at *; omega⟩
  have hsc : ∀ a : UInt64, ¬ Scratch c a.toNat → ¬ InStk c a ∧ ¬ RecK k a ∧ ¬ KeyK k a := by
    intro a ha
    unfold Scratch at ha
    refine ⟨fun h => ha (Or.inl (by unfold StackByte; unfold InStk at h; omega)),
      fun h => ha (Or.inr (Or.inl (by unfold RecK at h; unfold msgPage at h ⊢; omega))),
      fun h => ha (Or.inr (Or.inr (by unfold KeyK at h; unfold KeyByte keysLo at *; omega)))⟩
  have hkB : keyOf mB k = keyOf c.mem k := by
    have hkb : ∀ o, o = 0 ∨ o = 16 → window mB (keysLo + 32 * k + o) = window c.mem (keysLo + 32 * k + o) := by
      intro o ho
      apply window_congr
      intro i hi
      have e : (UInt64.ofNat (keysLo + 32 * k + o + i)).toNat = keysLo + 32 * k + o + i := by simp [keysLo]; omega
      have hK : KeyK k (UInt64.ofNat (keysLo + 32 * k + o + i)) := by unfold KeyK; rw [e]; omega
      rw [hmB _ (hnsk _ hK).1 (hnsk _ hK).2, hm.later _ (Or.inl (by rw [e]; unfold keysLo; omega))]
    have h0 := hkb 0 (Or.inl rfl)
    have h1 := hkb 16 (Or.inr rfl)
    simp only [Nat.add_zero] at h0
    simp only [keyOf, h0, h1]
  have hkA : keyOf c6.mem k = (0, 0) := by
    have hka : ∀ o, o = 0 ∨ o = 16 → window c6.mem (keysLo + 32 * k + o) = 0 := by
      intro o ho
      apply window_of_zero
      intro i hi
      have e : (UInt64.ofNat (keysLo + 32 * k + o + i)).toNat = keysLo + 32 * k + o + i := by simp [keysLo]; omega
      have hK : KeyK k (UInt64.ofNat (keysLo + 32 * k + o + i)) := by unfold KeyK; rw [e]; omega
      rw [hmA _ (hnsk _ hK).1, hZk _ hK]
    have h0 := hka 0 (Or.inl rfl)
    have h1 := hka 16 (Or.inr rfl)
    simp only [Nat.add_zero] at h0
    simp only [keyOf, h0, h1]
  have hx : ∀ q, q ≠ 0 → Z2.xmm q = s5.xmm q := fun q h => by rw [hxZ2, hxZ0 q h]
  refine kfin s9 hr9 he9 (emem_next hk hcall hcl hm (fun a h1 h2 h3 => ?_) (fun a ha => ?_) ⟨fun h0 => absurd h0 hkey, fun _ => ?_⟩)
  · have hr : ∀ j, j = 4 ∨ j = 5 ∨ j = 6 → ¬ (recAt k j ≤ a.toNat ∧ a.toNat < recAt k j + 4) :=
      fun j hj h => h2 (by unfold RecK; unfold recAt at h; omega)
    rw [hm9 a (hr 6 (by omega)), hm8 a (hr 5 (by omega)), hm7 a (hr 4 (by omega)), hmA a h1, hZo a h3, hout a h1 h2]
  · have hr : ∀ j, j = 4 ∨ j = 5 ∨ j = 6 → ¬ (recAt k j ≤ a.toNat ∧ a.toNat < recAt k j + 4) :=
      fun j hj h => (hnsk a ha).2 (by unfold RecK; unfold recAt at h; omega)
    rw [hm9 a (hr 6 (by omega)), hm8 a (hr 5 (by omega)), hm7 a (hr 4 (by omega)), hmA a (hnsk a ha).1, hZk a ha]
  · refine ⟨by rw [hlow 0 (by omega)]; exact hw0, mB, c6.mem, fun a ha => ?_, hkB, hkA, by rw [hlow 1 (by omega)]; exact hw1,
      by rw [hlow 2 (by omega)]; exact hw2, by rw [hlow 3 (by omega)]; exact hw3, ?_, ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hsc a ha
      exact ⟨by rw [hmB a h1 h2, he0.frame a ha], by rw [hmA a h1, hZo a h3, hout a h1 h2, he0.frame a ha]⟩
    · unfold word32
      rw [hd 6 4 (by omega) (by omega) (by omega) _ _ hm9, hd 5 4 (by omega) (by omega) (by omega) _ _ hm8, hw7, h8,
        hx 8 (by decide), hx8, hm6]
      simp [Nat.mod_eq_of_lt (count_lt _ _)]
    · unfold word32
      rw [hd 6 5 (by omega) (by omega) (by omega) _ _ hm9, hw8, hg7, h9, hx 9 (by decide), hx9, hm6]
      simp [Nat.mod_eq_of_lt (count_lt _ _)]
    · unfold word32
      rw [hw9, hg8, hg7, h10, hx 7 (by decide), hx 6 (by decide), hx 10 (by decide), hx7, hx6, hx10, hm6]
      simp

/-- One key's work. -/
theorem erase_proc (H : Hw) (c : C) (m0 : UInt64 → UInt8) (hcall : Call c 64) (hcl : StackClear c) : ProcSpec H c m0 := by
  intro P k s0 hr he hm hkey kfin
  refine proc_a H c m0 k hcall hcl s0 hr he hm (fun c1 hr1 he1 hout1 hw1 hx8 hx9 hx7 hx6 hx10 => ?_)
  refine proc_b H c m0 k hcall hcl s0 c1 hr1 he1 hout1 hw1 (fun s5 hr5 he5 hout5 hx5 hw50 mB hmB hw51 hw52 hw53 => ?_)
  exact proc_c H c m0 k hcall hcl s0 he hm hkey mB (fun a h1 h2 => by rw [hmB a h1, hout1 a h1 h2]) s5 hr5 he5 hout5
    (by rw [hx5 8 (by decide) (by decide), hx8]; rfl) (by rw [hx5 9 (by decide) (by decide), hx9]; rfl)
    (by rw [hx5 7 (by decide) (by decide), hx7]) (by rw [hx5 6 (by decide) (by decide), hx6])
    (by rw [hx5 10 (by decide) (by decide), hx10]) hw50
    (by rw [hw51, hx8]; rfl) (by rw [hw52, hx9]; rfl) (by rw [hw53, hx7, hx6, hx10]) kfin

/-- **LISP-ERASE.** -/
theorem erase_spec (H : Hw) {P : C → Prop} (c : C) (hcall : Call c 64) (hr : c.rip = 0x21020) (hcl : StackClear c)
    (k : ∀ c', EPost c c' → EMem H c 4 c'.mem → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c'', Reach H c c'' ∧ P c'' :=
  erase_spec' H c hcall hr hcl (fun m0 _ => erase_proc H c m0 hcall hcl) k

end Keyproof.Proof
