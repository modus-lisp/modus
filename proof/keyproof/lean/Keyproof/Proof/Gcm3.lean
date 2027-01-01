import Keyproof.Proof.Gcm2

/-! # GCM: from its entry -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false
set_option maxRecDepth 100000

/-- A MOVQ load. -/
theorem reach_movq {H : Hw} {P : C → Prop} {c : C} {next : UInt64} {d len : Nat} {a : Addr}
    (hs : step1 H c = exec H next c (.movqLd d a) ∧ GDec c (.movqLd d a) len) (hnext : next = c.rip + .ofNat len)
    (hin : Inside c) (hok : RamOK c) (hram : ∀ i < 8, InRam (c.ea next a + .ofNat i).toNat) (hz : next ∉ zr)
    (k : ∃ c'', Reach H ({ c with rip := next, xmm := fun q => if q = d then BitVec.ofNat 128 (rd c.mem (c.ea next a) 8) else c.xmm q } : C) c'' ∧ P c'') :
    ∃ c'', Reach H c c'' ∧ P c'' := by
  have hld : ({ c with rip := next } : C).ld (c.ea next a) 8 = some (rd c.mem (c.ea next a) 8, ldE (c.ea next a) 8) :=
    ld_ok (fun i hi => hok _ (hram i hi))
  have hx : exec H next c (.movqLd d a) = some ({ c with rip := next, xmm := fun q => if q = d then BitVec.ofNat 128 (rd c.mem (c.ea next a) 8) else c.xmm q }, ldE (c.ea next a) 8) := by
    simp only [exec]
    rw [show C.ea { c with rip := next } next a = c.ea next a from rfl, hld]; rfl
  refine reach_step hs hnext hin trivial (fun c' e hx' => ?_) (by rw [hx]; rfl)
  rw [hx] at hx'
  simp only [Option.some.injEq, Prod.mk.injEq] at hx'
  obtain ⟨rfl, rfl⟩ := hx'
  exact ⟨fun h => absurd h hz, k⟩

/-- GCM-KEY's post as a `Ret`. -/
theorem key_ret {H : Hw} {a c' : C} (h : KeyPost H a c') : Ret a c' 16 (fun _ => False) (fun _ => False) := by
  obtain ⟨m, x, rfl, hm, -⟩ := h
  exact ⟨rfl, by simp [retM], fun q h4 _ => by simp [retM, h4], rfl, fun a' hb _ => hm a' hb⟩

/-- GCM's three pushes. -/
theorem gcm_push (H : Hw) {P : C → Prop} (c : C) (hcall : Call c 56) (hr : c.rip = 0x211F0)
    (k : ∀ s, s.rip = 0x211F5 → s.reg 4 = c.reg 4 - 8 - 8 - 8 → (∀ q, q ≠ 4 → s.reg q = c.reg q) → s.ok = c.ok →
      Pushed c s.mem → (∀ a : UInt64, ¬ ((c.reg 4).toNat - 24 ≤ a.toNat ∧ a.toNat < (c.reg 4).toNat) → s.mem a = c.mem a) →
      CodeOK s → ∃ c'', Reach H s c'' ∧ P c'') : ∃ c'', Reach H c c'' ∧ P c'' := by
  have hc := hcall.code
  have hok := hcall.ram
  have hst0 := hcall.stack
  obtain ⟨hS1, hS2, hS3⟩ := stack3 hst0 (by omega)
  have hb := hst0.1
  have hb2 := hst0.2.1
  have e8 := toNat_sub8 (c.reg 4) (by omega)
  have e16 := toNat_sub8 (c.reg 4 - 8) (by omega)
  have e24 := toNat_sub8 (c.reg 4 - 8 - 8) (by omega)
  refine reach_push (at_1F0 hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) hok hst0 (by omega) (by simp [zr]) hc
    (fun hc => ?_)
  refine reach_push (at_1F1 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (hS1 _ (by simp)) (by omega) (by simp [zr]) hc
    (fun hc => ?_)
  refine reach_push (at_1F3 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (hS2 _ (by simp)) (by omega) (by simp [zr]) hc
    (fun hc => ?_)
  refine k _ rfl (by simp) (fun q h4 => by simp [h4]) rfl ⟨?_, ?_, ?_, ?_⟩ (fun a ha => ?_) hc
  · simp only [↓reduceIte, Nat.reduceEqDiff, ite_false]
    rw [rd_wr_disj _ _ _ _ (by rw [e24, e16, e8]; omega) (by rw [e8]; omega),
      rd_wr_disj _ _ _ _ (by rw [e16, e8]; omega) (by rw [e8]; omega), rd_wr8 _ _ _ (UInt64.toNat_lt _)]
  · simp only [↓reduceIte, Nat.reduceEqDiff, ite_false]
    rw [rd_wr_disj _ _ _ _ (by rw [e24, e16]; omega) (by rw [e16, e8]; omega), rd_wr8 _ _ _ (UInt64.toNat_lt _)]
  · simp only [↓reduceIte, Nat.reduceEqDiff, ite_false]
    rw [rd_wr8 _ _ _ (UInt64.toNat_lt _)]
  · simp only [↓reduceIte, Nat.reduceEqDiff, ite_false]
    rw [rd_wr_disj _ _ _ _ (by rw [e24, e16, e8]; omega) (by omega), rd_wr_disj _ _ _ _ (by rw [e16, e8]; omega) (by omega),
      rd_wr_disj _ _ _ _ (by rw [e8]; omega) (by omega)]
  · simp only [↓reduceIte, Nat.reduceEqDiff, ite_false]
    rw [wr_out _ _ _ _ _ (by rw [e24]; omega) (by rw [e24, e16, e8]; omega), wr_out _ _ _ _ _ (by rw [e16]; omega) (by rw [e16, e8]; omega),
      wr_out _ _ _ _ _ (by rw [e8]; omega) (by rw [e8]; omega)]

theorem cmp_ja (a b : Nat) (o f : Bool) (ha : a < mask W.d) (hb : b < mask W.d) :
    cond (szp W.d ((a + mask W.d - b) % mask W.d) (decide (a < b)) o f) 7 = decide (b < a) := by
  unfold cond szp
  simp only [Nat.reduceDiv, Nat.reduceMod]
  rcases Nat.lt_trichotomy a b with h | h | h
  · simp [h, Nat.lt_asymm h]
  · subst h; simp
  · have e : (a + mask W.d - b) % mask W.d = a - b := by
      rw [show a + mask W.d - b = (a - b) + mask W.d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    have h1 : ¬ a < b := by omega
    have h2 : a - b ≠ 0 := by omega
    simp [h1, h2, h]

theorem u64_mask_q (x : UInt64) : UInt64.ofNat (x.toNat % mask W.q % mask W.q) = x := by
  simp [mask, W.bits, Nat.mod_eq_of_lt x.toNat_lt]

/-- GCM's body, from its pushes' memory. -/
theorem ginv_mk {c S s : C} (hm : ∀ a : UInt64, ¬ ((c.reg 4).toNat - 24 ≤ a.toNat ∧ a.toNat < (c.reg 4).toNat) → S.mem a = c.mem a)
    (h4 : s.reg 4 = c.reg 4 - 8 - 8 - 8) (hr : ∀ q, q ≠ 0 → q ≠ 1 → q ≠ 3 → q ≠ 4 → q ≠ 6 → q ≠ 12 → q ≠ 13 → s.reg q = c.reg q)
    (hok : s.ok = c.ok) (hmem : s.mem = S.mem) (hc : CodeOK s) : GInv c S.mem s :=
  ⟨h4, hr, hok, fun a hb _ => by rw [hmem]; exact hm a (by unfold Below at hb; omega), fun a _ _ => by rw [hmem], hc⟩

/-- GCM after its checks: GCM-KEY, the counter block, and the branch to seal or open. -/
theorem gcm_key (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (n : Nat) (hcall : Call c 56) (hp : Pushed c m0)
    (h2 : c.reg 2 = 0x1C020) (s : C) (hi : GB c m0 n s) (hr : s.rip = 0x2121E)
    (k : ∀ c', GPost c c' → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := hi.inv.code
  have hok : RamOK s := by intro a ha; rw [hi.inv.ok]; exact hcall.ram a ha
  have hst := gb_stack hcall hi.inv
  have hs2 : s.reg 2 = 0x1C020 := by rw [hi.inv.reg 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h2]
  refine reach_call (at_21E hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) hok hst (by omega) (by simp [zr]) ?_
  refine key_spec H _ (32 - 8) rfl (call_call _ _ hc hok hst (by omega) (by simp [zr])) (by omega)
    (fun i hi' => by simp [afterCall, hs2, UInt64.toNat_add, InRam]; omega) (fun c' hK => ?_)
  have hR := key_ret hK
  have hc' : CodeOK c' := by
    obtain ⟨-, -, -, -, hmem⟩ := ret_of_call hst (by omega) hR
    intro i hi'
    have ex : (0x21000 + UInt64.ofNat i).toNat = 0x21000 + i := by simp [UInt64.toNat_add]; omega
    rw [hmem _ (fun hb => by
      unfold Below at hb; rw [ex] at hb
      exact code_not_stack hst (0x21000 + i) (by omega) (by omega) (by omega)) id]
    exact hc i hi'
  obtain ⟨hr1, hi1⟩ := gb_call hcall hi (by omega) (fun q h => h.elim) (fun a h => h.elim) hR hc'
  have hc := hc'
  have hok : RamOK c' := by intro a ha; rw [hi1.inv.ok]; exact hcall.ram a ha
  refine reach_movq (at_223 hc hr1 hok) (by rw [hr1]; rfl) (by simp [Inside, blockLo, blockHi, hr1]) hok
    (fun i hi' => by simp [C.ea, hi1.r12, UInt64.toNat_add, InRam]; omega) (by simp [zr]) ?_
  xstep at_22A
  xstep at_230
  gstep at_235
  refine reach_jcc (at_238 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) (by simp [zr]) (by simp [zr]) ?_
  split
  · exact gcm_open H c m0 n hcall hp _ ⟨⟨hi1.inv.rsp, hi1.inv.reg, hi1.inv.ok, hi1.inv.mem, hi1.inv.slots, hc⟩, hi1.r12, hi1.rbx, hi1.le⟩ rfl k
  · exact gcm_seal H c m0 n hcall hp _ ⟨⟨hi1.inv.rsp, hi1.inv.reg, hi1.inv.ok, hi1.inv.mem, hi1.inv.slots, hc⟩, hi1.r12, hi1.rbx, hi1.le⟩ rfl k

theorem gcm_mid (H : Hw) {P : C → Prop} (c : C) (hcall : Call c 56) (h6 : c.reg 6 = 0x22000) (h2 : c.reg 2 = 0x1C020)
    (S : C) (hr : S.rip = 0x211F5) (h4 : S.reg 4 = c.reg 4 - 8 - 8 - 8) (hreg : ∀ q, q ≠ 4 → S.reg q = c.reg q) (hokS : S.ok = c.ok)
    (hp : Pushed c S.mem) (hm : ∀ a : UInt64, ¬ ((c.reg 4).toNat - 24 ≤ a.toNat ∧ a.toNat < (c.reg 4).toNat) → S.mem a = c.mem a)
    (hc : CodeOK S) (k : ∀ c', GPost c c' → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c'', Reach H S c'' ∧ P c'' := by
  have hok : RamOK S := by intro a ha; rw [hokS]; exact hcall.ram a ha
  gstep at_1F5
  gstep at_1F8
  refine reach_load (at_1FB hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (by decide)
    (fun i hi' => by
      simp only [W.bits] at hi'
      simp [C.ea, hreg 6 (by decide), h6, UInt64.toNat_add, InRam, Sec, KeyByte, keysLo, msgPage, mask, W.bits]; omega) (by simp [zr]) ?_
  refine reach_named _ (fun T hT => ?_)
  have hrT : T.rip = 0x21200 := by rw [hT]
  have hcT : CodeOK T := by rw [hT]; exact hc
  have hokT : RamOK T := by rw [hT]; exact hok
  have hT3 : (T.reg 3).toNat = rd S.mem 0x22034 4 % 2 ^ 32 := by
    rw [hT]; simp [C.ea, hreg 6 (by decide), h6, mask, W.bits]; omega
  have hTr : ∀ q, q ≠ 3 → q ≠ 12 → q ≠ 13 → T.reg q = S.reg q := by
    intro q h3 h12 h13; rw [hT]; simp [h3, h12, h13]
  have hT12 : T.reg 12 = 0x22000 := by rw [hT]; simp only [↓reduceIte, Nat.reduceEqDiff, ite_false, u64_mask_q, hreg 6 (by decide), h6]
  have hT13 : T.reg 13 = c.reg 7 := by rw [hT]; simp only [↓reduceIte, Nat.reduceEqDiff, ite_false, u64_mask_q, hreg 7 (by decide)]
  have hTm : T.mem = S.mem := by rw [hT]
  have hTo : T.ok = S.ok := by rw [hT]
  clear hT hc hok hr
  have hc := hcT
  have hok := hokT
  have hr := hrT
  gstep at_200
  refine reach_named _ (fun U hU => ?_)
  have hrU : U.rip = 0x21203 := by rw [hU]
  have hcU : CodeOK U := by rw [hU]; exact hc
  have hokU : RamOK U := by rw [hU]; exact hok
  have hU3 : (U.reg 3).toNat % mask W.d = rd S.mem 0x22034 4 % 2 ^ 32 / 2 ^ 16 := by
    rw [hU]; simp only [↓reduceIte, UInt64.toNat_ofNat', hT3, mask, W.bits]; omega
  have hUr : ∀ q, q ≠ 3 → U.reg q = T.reg q := by intro q h3; rw [hU]; simp [h3]
  have hUm : U.mem = S.mem := by rw [hU, hTm]
  have hUo : U.ok = S.ok := by rw [hU, hTo]
  clear hU hc hok hr
  have hc := hcU
  have hok := hokU
  have hr := hrU
  have hginv : ∀ s' : C, s'.reg = U.reg → s'.ok = U.ok → s'.mem = U.mem → CodeOK s' → GInv c S.mem s' := by
    intro s' h1 h2 h3 h4'
    refine ginv_mk hm ?_ (fun q h0 h1' h3' h4'' h6 h12 h13 => ?_) (by rw [h2, hUo, hokS]) (by rw [h3, hUm]) h4'
    · rw [h1, hUr 4 (by decide), hTr 4 (by decide) (by decide) (by decide), h4]
    · rw [h1, hUr q h3', hTr q h3' h12 h13, hreg q h4'']
  gstep at_203
  refine reach_jcc (at_209 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) (by simp [zr]) (by simp [zr]) ?_
  try dsimp only
  rw [cmp_ja ((U.reg 3).toNat % mask W.d) (UInt64.toNat 4000 % mask W.d) _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), hU3]
  by_cases hbig : UInt64.toNat 4000 % mask W.d < rd S.mem 0x22034 4 % 2 ^ 32 / 2 ^ 16
  · rw [if_pos (by simpa using hbig)]
    exact gcm_fail H c S.mem hcall hp _ (hginv _ rfl rfl rfl hc) rfl k
  rw [if_neg (by simpa using hbig)]
  generalize hB : rd S.mem 0x22034 4 % 2 ^ 32 / 2 ^ 16 = B at hU3 hbig
  have hB4 : B ≤ 4000 := by simp [mask, W.bits] at hbig; omega
  gstep at_20F
  refine reach_jcc (at_215 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) (by simp [zr]) (by simp [zr]) ?_
  try dsimp only
  rw [cond_jnz]
  try dsimp only
  rw [szp_zf, hU3]
  by_cases hlow : B &&& 15 % mask W.d = 0
  · rw [if_neg (by simp [hlow])]
    gstep at_21B
    refine gcm_key H c S.mem (B / 16) hcall hp h2 _ ⟨ginv_mk hm (by simp [hUr 4 (by decide), hTr 4 (by decide) (by decide) (by decide), h4])
      (fun q h0 h1 h3 h4' h6 h12 h13 => by simp [h3, hUr q h3, hTr q h3 h12 h13, hreg q h4']) (by simp [hUo, hokS]) (by simp [hUm]) hc,
      by simp [hUr 12 (by decide), hT12], ?_, by omega⟩ rfl k
    apply UInt64.toNat_inj.mp
    simp only [↓reduceIte, UInt64.toNat_ofNat']
    rw [hU3]
    simp [mask, W.bits]
    omega
  · rw [if_pos (by simp [hlow])]
    exact gcm_fail H c S.mem hcall hp _ (hginv _ rfl rfl rfl hc) rfl k

/-- **GCM**, from its entry. -/
theorem gcm_spec (H : Hw) {P : C → Prop} (c : C) (hcall : Call c 56) (hr : c.rip = 0x211F0) (h6 : c.reg 6 = 0x22000)
    (h2 : c.reg 2 = 0x1C020) (k : ∀ c', GPost c c' → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c'', Reach H c c'' ∧ P c'' :=
  gcm_push H c hcall hr (fun S hr4 h4 hreg hokS hp hm hc => gcm_mid H c hcall h6 h2 S hr4 h4 hreg hokS hp hm hc k)

/-- What LISP-GCM leaves. -/
structure LPost (c c' : C) : Prop where
  rip : c'.rip = UInt64.ofNat (rd c.mem (c.reg 4) 8)
  rsp : c'.reg 4 = c.reg 4 + 8
  reg : ∀ q, q ≠ 0 → q ≠ 1 → q ≠ 2 → q ≠ 4 → q ≠ 6 → q ≠ 7 → c'.reg q = c.reg q
  rax : c'.reg 0 = 0 ∨ c'.reg 0 = 2
  xmm : ∀ q < 16, c'.xmm q = 0
  ok : c'.ok = c.ok
  mem : ∀ a, ¬ Below c 64 a → ¬ MsgByte a → c'.mem a = c.mem a

/-- **LISP-GCM.** -/
theorem lisp_gcm_spec (H : Hw) {P : C → Prop} (c : C) (hcall : Call c 64) (hr : c.rip = 0x21000)
    (hstk : ∀ a : UInt64, (c.reg 4).toNat - 64 ≤ a.toNat → a.toNat < (c.reg 4).toNat + 8 → ¬ MsgByte a)
    (k : ∀ c', LPost c c' → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c'', Reach H c c'' ∧ P c'' := by
  have hc := hcall.code
  have hok := hcall.ram
  have hst := hcall.stack
  have hb := hst.1
  have hb2 := hst.2.1
  have e8 := toNat_sub8 (c.reg 4) (by omega)
  gstep at_000
  gstep at_003
  gstep at_006
  gstep at_00B
  refine reach_named _ (fun S hS => ?_)
  have hrS : S.rip = 0x21010 := by rw [hS]
  have hcS : CodeOK S := by rw [hS]; exact hc
  have hokS : RamOK S := by rw [hS]; exact hok
  have hS4 : S.reg 4 = c.reg 4 := by rw [hS]; simp
  have hS6 : S.reg 6 = 0x22000 := by rw [hS]; simp [mask, W.bits]
  have hS2 : S.reg 2 = 0x1C020 := by rw [hS]; simp [mask, W.bits]
  have hSr : ∀ q, q ≠ 2 → q ≠ 6 → q ≠ 7 → S.reg q = c.reg q := by intro q h2 h6 h7; rw [hS]; simp [h2, h6, h7]
  have hSm : S.mem = c.mem := by rw [hS]
  have hSo : S.ok = c.ok := by rw [hS]
  clear hS hc hok hr
  have hc := hcS
  have hok := hokS
  have hstS : StackOK S 64 := stack_of_reg hS4 hst
  refine reach_call (at_010 hc hrS hok) (by rw [hrS]; rfl) (by simp [Inside, blockLo, blockHi, hrS]) hok hstS (by omega) (by simp [zr]) ?_
  refine gcm_spec H _ (call_call _ _ hc hok hstS (by omega) (by simp [zr])) rfl (by simp [afterCall, hS6])
    (by simp [afterCall, hS2]) (fun c' hg => ?_)
  have hr' : c'.rip = 0x21015 := by
    rw [hg.rip]; simp only [afterCall, ↓reduceIte, hrS]; rw [rd_wr8 _ _ _ (by decide)]; rfl
  have h4' : c'.reg 4 = c.reg 4 := by rw [hg.rsp]; simp [afterCall, sub_add_8, hS4]
  have hm' : ∀ a, ¬ Below c 64 a → ¬ MsgByte a → c'.mem a = c.mem a := by
    intro a hb1 hm
    rw [hg.mem a (by unfold Below at hb1 ⊢; simp only [afterCall, ↓reduceIte, hS4]; rw [e8]; omega) hm]
    simp only [afterCall, hS4, hSm]
    unfold Below at hb1
    rw [wr_out _ _ _ _ _ (by rw [e8]; omega) (by rw [e8]; omega)]
  have hc := hg.code
  have hok' : c'.ok = c.ok := by rw [hg.ok]; simp only [afterCall]; rw [hSo]
  have hok : RamOK c' := by intro a ha; rw [hok']; exact hcall.ram a ha
  have hr := hr'
  have hst' : StackOK c' 64 := stack_of_reg h4' hst
  have hret : rd c'.mem (c'.reg 4) 8 = rd c.mem (c.reg 4) 8 := by
    rw [h4']
    apply rd_congr
    intro i hi'
    have e : (c.reg 4 + UInt64.ofNat i).toNat = (c.reg 4).toNat + i := toNat_add_small _ _ (by omega)
    exact hm' _ (by unfold Below; rw [e]; omega) (hstk _ (by rw [e]; omega) (by rw [e]; omega))
  gstep at_015
  refine reach_ret (at_018 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok hst'
    (by simp only [↓reduceIte, Nat.reduceEqDiff, ite_false]; rw [hret]; exact hcall.ret) ?_
  refine k _ ⟨?_, ?_, fun q h0 h1 h2 h4 h6 h7 => ?_, ?_, hg.xmm, by simp [hok'], fun a hb1 hm => hm' a hb1 hm⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, ite_false]; rw [hret]
  · simp [h4']
  · simp [h0, h4, hg.reg q h0 h1 h4 h6, afterCall, hSr q h2 h6 h7]
  · rcases hg.rax with h | h <;> simp [h, mask, W.bits]

end Keyproof.Proof
