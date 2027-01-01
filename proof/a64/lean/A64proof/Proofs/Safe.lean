import A64proof.Proofs.Block
import A64proof.Proofs.Sys

/-!
# The barrier, the instruction-cache flush, and the "safe" traps with nothing armed; and `emitX_ok`
-/
namespace A64proof
open Mvmproof

variable [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A} {code : List UInt32} {base i : Nat}

theorem dsb_ok : ImplX .dsb := by
  refine ImplX.of ?_
  refine (seg_w (w := 0xD5033F9F) (i := .dmb) (by decide)).mono fun m m' h c K B hp => ?_
  rw [ex_dmb] at h; subst h
  exact hp.rep.same (fun _ _ => rfl) rfl rfl (flagsOk_keep rfl rfl rfl hp.rep.flags) rfl rfl

/-! ## The flush -/

/-- One of its loops: x14 goes up by 16 until it is x10 or more. -/
theorem flushLoop {w : UInt32} {r : List UInt32} (hd : decode w.toNat = some .dmb)
    (hc : (w :: 0x910041CE :: 0xEB0A01DF :: 0x54FFFFA3 :: r) <+: code.drop i) (hb : base + 4 * (i + 4) < 2 ^ 64) :
    ∀ (n : Nat) (m : A), m.pc.toNat = base + 4 * i → (m.reg 10).toNat + 16 < 2 ^ 64 →
      (if (m.reg 14).toNat < (m.reg 10).toNat then (m.reg 10).toNat - (m.reg 14).toNat else 2 ^ 64) < n →
      Reach code base (i + 4) m (fun m' => Fx [14] m m' ∧ m'.mem = m.mem) := by
  have hT : Seg [w, 0x910041CE, 0xEB0A01DF] (fun m m' => Fx [14] m m' ∧ m'.mem = m.mem ∧ m'.reg 14 = m.reg 14 + 16 ∧ m'.fl = subF (m.reg 14 + 16) (m.reg 10)) := by
    refine (seg_cons hd <| seg_cons (i := .addsub false false 14 14 (.imm 16)) (by decide) <|
      seg_w (i := .addsub true true 31 14 (.reg 10)) (by decide)).mono fun m m' h => ?_
    rw [ex_dmb, ex_addI (by decide) (by decide), ex_cmpR] at h; subst h
    refine ⟨⟨fun r hr => ?_, rfl⟩, rfl, ?_, ?_⟩
    · simp only [List.mem_singleton] at hr
      simp [A.put, A.next, A.setNZCV, upd, hr]
    · simp [A.put, A.next, A.setNZCV, upd]
    · simp [A.put, A.next, A.setNZCV, A.fl, A.rz, upd]
  intro n
  induction n with
  | zero => intro m _ _ h; omega
  | succ n ih =>
    intro m hp h10 hn
    refine (hT.reach hp (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append [_, _, _] _).trans hc)).trans fun m1 hp1 ⟨a1, a2, a3, a4⟩ => ?_
    have e1 := prefix_right (t := [w, 0x910041CE, 0xEB0A01DF]) hc
    simp only [List.length_cons, List.length_nil] at hp1 e1
    have hcc : m1.cond 3 = decide ((m.reg 14 + 16).toNat < (m.reg 10).toNat) := by
      rw [cond_3 a4, ← decide_not]; exact decide_eq_decide.mpr (by omega)
    have r10 : m1.reg 10 = m.reg 10 := a1.1 10 (by decide)
    have h16 : (m.reg 14 + 16).toNat = ((m.reg 14).toNat + 16) % 2 ^ 64 := by rw [toNat_add]; rfl
    have h14 := (m.reg 14).toNat_lt
    by_cases hlt : (m.reg 14 + 16).toNat < (m.reg 10).toNat
    · refine (reach_bcond (j := i) (cc := 3) (off := -3) (by decide) hp1 e1 (by rw [hcc, decide_eq_true hlt, if_pos rfl]; omega) (by omega)).trans fun m2 hp2 e2 => ?_
      have s2 := same_pc e2
      have r14 : m2.reg 14 = m.reg 14 + 16 := by rw [s2.1, a3]
      have r10' : m2.reg 10 = m.reg 10 := by rw [s2.1, r10]
      refine (ih m2 hp2 (by rw [r10']; exact h10) (by
        rw [r14, r10', if_pos hlt]
        split at hn <;> omega)).mono fun m3 ⟨f1, f2⟩ => ⟨⟨fun r hr => ?_, ?_⟩, ?_⟩
      · rw [f1.1 r hr, s2.1, a1.1 r hr]
      · rw [f1.2, s2.2.1, a1.2]
      · rw [f2, s2.2.2, a2]
    · refine (reach_bcond (j := i + 4) (cc := 3) (off := -3) (by decide) hp1 e1 (by rw [hcc, decide_eq_false hlt, if_neg (by decide)]; omega) (by omega)).mono fun m2 e2 => ?_
      have s2 := same_pc e2
      exact ⟨⟨fun r hr => by rw [s2.1, a1.1 r hr], by rw [s2.2.1, a1.2]⟩, by rw [s2.2.2, a2]⟩

/-- `mov x14, x9`, before each. -/
theorem seg_cur : Seg [0xAA0903EE] (fun m m' => Fx [14] m m' ∧ m'.mem = m.mem) :=
  (seg_w (i := .logic .orr 14 31 (.reg 9)) (by decide)).mono fun m m' h => by
    rw [ex_mvR (by decide)] at h; subst h
    exact ⟨⟨fun r hr => by simp only [List.mem_singleton] at hr; simp [A.put, upd, hr], rfl⟩, rfl⟩

theorem iflush_ok : ImplX .iflush := by
  intro code base i c K B m hp h1 h2 h3
  change base + 4 * (i + 16) < 2 ^ 64 at h2
  change iflushT <+: code.drop i at h3
  have at' : ∀ k, iflushT.drop k <+: code.drop (i + k) := fun k => prefix_drop (List.prefix_refl _) h3
  have r0 : m.reg 0 = B.s.reg 0 := hp.rep.regs 0 (by decide) (hp.uses 0 (by decide))
  have r1 : m.reg 1 = B.s.reg 1 := hp.rep.regs 1 (by decide) (hp.uses 1 (by decide))
  have hpre : (sarW (B.s.reg 0) 1 + sarW (B.s.reg 1) 1).toNat + 16 < 2 ^ 64 := hp.pre
  have hs : Seg [0x9341FC09, 0x9341FC2A, 0x8B0A012A] (fun m m' => Fx [9, 10] m m' ∧ m'.mem = m.mem ∧ m'.reg 10 = sarW (m.reg 0) 1 + sarW (m.reg 1) 1) := by
    refine (seg_cons (i := .asr 9 0 1) (by decide) <| seg_cons (i := .asr 10 1 1) (by decide) <|
      seg_w (i := .addsub false false 10 9 (.reg 10)) (by decide)).mono fun m m' h => ?_
    rw [ex_asr (by decide), ex_asr (by decide), ex_addR (by decide)] at h; subst h
    refine ⟨⟨fun r hr => ?_, rfl⟩, rfl, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [A.put, upd, hr.1, hr.2]
    · simp [A.put, upd, A.rz]
  have L : ∀ (j : Nat) (w : UInt32) (r : List UInt32) (m1 : A), decode w.toNat = some .dmb →
      (0xAA0903EE :: w :: 0x910041CE :: 0xEB0A01DF :: 0x54FFFFA3 :: r) <+: code.drop j → base + 4 * (j + 5) < 2 ^ 64 → m1.pc.toNat = base + 4 * j →
      (m1.reg 10).toNat + 16 < 2 ^ 64 → Reach code base (j + 5) m1 (fun m' => Fx [14] m1 m' ∧ m'.mem = m1.mem) := by
    intro j w r m1 hd hc hb hp1 h10
    refine (seg_cur.reach hp1 (by simp only [List.length_singleton]; omega) ((List.prefix_append [_] _).trans hc)).trans fun m2 hp2 ⟨a1, a2⟩ => ?_
    refine (flushLoop (i := j + 1) hd (prefix_right (t := [_]) hc) (by omega) (2 ^ 65) m2 hp2 (by rw [a1.1 10 (by decide)]; exact h10) (by
      have := (m2.reg 10).toNat_lt; split <;> omega)).mono fun m3 ⟨b1, b2⟩ => ⟨a1.trans b1 (fun _ h => h) (fun _ h => h), b2.trans a2⟩
  refine (hs.reach h1 (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append [_, _, _] _).trans (at' 0))).trans fun m1 hp1 ⟨a1, a2, a3⟩ => ?_
  rw [r0, r1] at a3
  refine (L (i + 3) 0xD50B7B2E (iflushT.drop 8) m1 (by decide) (at' 3) (by omega) hp1 (by rw [a3]; exact hpre)).trans fun m2 hp2 ⟨b1, b2⟩ => ?_
  refine ((seg_w (w := 0xD5033B9F) (i := .dmb) (by decide)).reach (i := i + 8) hp2 (by simp only [List.length_singleton]; omega) ((List.prefix_append [_] _).trans (at' 8))).trans fun m3 hp3 e3 => ?_
  rw [ex_dmb] at e3
  have r3 : m3.reg = m2.reg ∧ m3.sp = m2.sp ∧ m3.mem = m2.mem := by subst e3; exact ⟨rfl, rfl, rfl⟩
  refine (L (i + 9) 0xD50B752E (iflushT.drop 14) m3 (by decide) (at' 9) (by omega) hp3 (by rw [r3.1, b1.1 10 (by decide), a3]; exact hpre)).trans fun m4 hp4 ⟨d1, d2⟩ => ?_
  refine ((seg_cons (w := 0xD5033B9F) (i := .dmb) (by decide) (seg_w (w := 0xD5033FDF) (i := .dmb) (by decide))).reach (i := i + 14) hp4 (by simp only [List.length_cons, List.length_nil]; omega) (at' 14)).mono fun m5 e5 => ?_
  rw [ex_dmb, ex_dmb] at e5
  have r5 : m5.reg = m4.reg ∧ m5.sp = m4.sp ∧ m5.mem = m4.mem := by subst e5; exact ⟨rfl, rfl, rfl⟩
  refine hp.rep.same (fun r hr => ?_) ?_ ?_ (flagsOk_none _ rfl rfl) rfl rfl
  · unfold Live at hr
    rw [r5.1, d1.1 r (by simp only [List.mem_singleton]; omega), r3.1, b1.1 r (by simp only [List.mem_singleton]; omega), a1.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
  · rw [r5.2.1, d1.2, r3.2.1, b1.2, a1.2]
  · rw [r5.2.2, d2, r3.2.2, b2, a2]

/-! ## `%GC-SAFE-ENTER`, `%GC-SAFE-LEAVE` -/

/-- The first five words but the branch: x9 the table's address. -/
theorem seg_stwA : Seg [0xD281B510, 0xF2A20010, 0xF9400209, 0xF100013F] (fun m m' => Fx [9, 16] m m' ∧ m'.mem = m.mem ∧
    m'.reg 9 = read64 m.mem stwA ∧ m'.fl = subF (read64 m.mem stwA) 0) := by
  refine (seg_cons (i := .movz 16 0xDA8 0) (by decide) <| seg_cons (i := .movk 16 0x1000 1) (by decide) <|
    seg_cons (i := .ldr 9 16 0) (by decide) <| seg_w (i := .addsub true true 31 9 (.imm 0)) (by decide)).mono fun m m' h => ?_
  rw [ex_movz (by decide), ex_movk (by decide), ex_ldr (by decide) (by decide), ex_cmpI (by decide)] at h
  have e : UInt64.ofNat ((UInt64.ofNat 0xDA8).toNat - (UInt64.ofNat 0xDA8).toNat / 2 ^ (16 * 1) % 65536 * 2 ^ (16 * 1) + 0x1000 * 2 ^ (16 * 1)) + UInt64.ofNat 0 = stwA := by decide +kernel
  subst h
  refine ⟨⟨fun r hr => ?_, rfl⟩, rfl, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [A.put, A.next, A.setNZCV, upd, hr.1, hr.2]
  · rw [← e]; simp [A.put, A.next, A.setNZCV, upd]
  · rw [← e]; simp [A.put, A.next, A.setNZCV, A.fl, upd]

/-- And the next three: is it armed? -/
theorem seg_armA : Seg [0x91404D29, 0xF9402930, 0xF100021F] (fun m m' => Fx [9, 16] m m' ∧ m'.mem = m.mem ∧
    m'.fl = subF (read64 m.mem (m.reg 9 + 0x13050)) 0) := by
  refine (seg_cons (i := .addsub false false 9 9 (.imm 0x13000)) (by decide) <| seg_cons (i := .ldr 16 9 0x50) (by decide) <|
    seg_w (i := .addsub true true 31 16 (.imm 0)) (by decide)).mono fun m m' h => ?_
  rw [ex_addI (by decide) (by decide), ex_ldr (by decide) (by decide), ex_cmpI (by decide)] at h
  have e : m.reg 9 + 0x13000 + UInt64.ofNat 0x50 = m.reg 9 + 0x13050 := by rw [UInt64.add_assoc]; rfl
  subst h
  refine ⟨⟨fun r hr => ?_, rfl⟩, rfl, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [A.put, A.next, A.setNZCV, upd, hr.1, hr.2]
  · rw [← e]; simp [A.put, A.next, A.setNZCV, A.fl, upd]

/-- Any template that begins like these two, branches to its last word, and has the `mov x0, x26` there. -/
theorem safe_ok {o : Bool} {T : List UInt32} {b1 b2 : UInt32} {o1 o2 n : Nat} (hT : emitX (.safe o) = T) (hl : T.length = n + 1) (hn : 9 ≤ n)
    (d1 : decode b1.toNat = some (.bcond 0 (o1 : Int))) (d2 : decode b2.toNat = some (.bcond 0 (o2 : Int))) (e1 : 4 + o1 = n) (e2 : 8 + o2 = n)
    (h0 : T.take 9 = [0xD281B510, 0xF2A20010, 0xF9400209, 0xF100013F, b1, 0x91404D29, 0xF9402930, 0xF100021F, b2]) (hz : T.drop n = [0xAA1A03E0]) :
    ImplX (.safe o) := by
  intro code base i c K B m hp h1 h2 h3
  rw [hT] at h2 h3 ⊢
  rw [hl] at h2 ⊢
  have at' : ∀ k, T.drop k <+: code.drop (i + k) := fun k => prefix_drop (List.prefix_refl _) h3
  have hf : [0xD281B510, 0xF2A20010, 0xF9400209, 0xF100013F] ++ ([b1] ++ ([0x91404D29, 0xF9402930, 0xF100021F] ++ [b2])) <+: code.drop i := by
    have := (List.take_prefix 9 T).trans h3; rw [h0] at this; exact this
  have f1 := prefix_right hf
  have f2 := prefix_right f1
  have f3 := prefix_right f2
  simp only [List.length_cons, List.length_nil] at f1 f2 f3
  -- the last word
  have fin : ∀ m1 : A, m1.pc.toNat = base + 4 * (i + n) → (∀ r, r ∉ [9, 16] → m1.reg r = m.reg r) → m1.sp = m.sp → m1.mem = m.mem →
      Reach code base (i + (n + 1)) m1 (ARep c (kX (.safe o) K) { B with s := stepX c.fs B.s (.safe o) }) := by
    intro m1 hp1 b1 b2 b3
    have := at' n; rw [hz] at this
    refine ((seg_w (w := 0xAA1A03E0) (i := .logic .orr 0 31 (.reg 26)) (by decide)).reach hp1 (by simp only [List.length_singleton]; omega) this).mono fun m2 e => ?_
    rw [ex_mvR (by decide)] at e; subst e
    have r26 : m1.reg 26 = B.s.reg 19 := (b1 26 (by decide)).trans (hp.rep.regs 19 (by decide) (hp.uses 19 (.head _)))
    refine hp.rep.wrh (d := 16) (w := B.s.reg 19) (by decide) ⟨fun r hr hd => ?_, b2, fun p hp => ?_, nofun⟩ (flagsOk_none _ rfl rfl) rfl rfl
    · have h0 : r ≠ 0 := fun h => hd (by subst h; rfl)
      have := b1 r (by unfold free at hr; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      simp [A.put, upd, h0, this]
    · cases hp; exact ⟨by simp [A.put, upd, A.rz, r26], b3⟩
  have hq : read64 m.mem stwA = stwB B.s := by
    rw [← readZ_8]; exact hp.rep.readO (a := stwA) (w := 8) hp.base
  refine (seg_stwA.reach h1 (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans hf)).trans fun m1 hp1 ⟨a1, a2, a3, a4⟩ => ?_
  rw [hq] at a3 a4
  by_cases h0 : stwB B.s = 0
  · refine (reach_bcond (j := i + n) d1 hp1 f1 (by rw [cond_0 a4, h0]; simp; omega) (by omega)).trans fun m2 hp2 e => ?_
    have s2 := same_pc e
    exact fin m2 hp2 (fun r hr => by rw [s2.1, a1.1 r hr]) (by rw [s2.2.1, a1.2]) (by rw [s2.2.2, a2])
  · refine (reach_bcond (j := i + 5) d1 hp1 f1 (by rw [cond_0 a4]; simp [h0]; omega) (by omega)).trans fun m2 hp2 e => ?_
    have s2 := same_pc e
    refine (seg_armA.reach hp2 (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans f2)).trans fun m3 hp3 ⟨b1, b2, b3⟩ => ?_
    have ha : read64 m2.mem (m2.reg 9 + 0x13050) = 0 := by
      rw [s2.1, s2.2.2, a3, a2]
      have hs := hp.span
      simp only [XOp.span, if_neg h0] at hs
      show read64 m.mem (armA B.s) = 0
      rw [← readZ_8, hp.rep.readO (a := armA B.s) (w := 8) hs]
      exact (hp.pre).resolve_left h0
    rw [ha] at b3
    refine (reach_bcond (j := i + n) d2 hp3 f3 (by rw [cond_0 b3]; simp; omega) (by omega)).trans fun m4 hp4 e => ?_
    have s4 := same_pc e
    exact fin m4 hp4 (fun r hr => by rw [s4.1, b1.1 r hr, s2.1, a1.1 r hr]) (by rw [s4.2.1, b1.2, s2.2.1, a1.2]) (by rw [s4.2.2, b2, s2.2.2, a2])

theorem safeIn_ok : ImplX (.safe false) :=
  safe_ok (T := safeInT) (b1 := 0x54000A00) (b2 := 0x54000980) (o1 := 80) (o2 := 76) (n := 84) rfl (by decide +kernel) (by decide) (by decide) (by decide) rfl rfl (by decide +kernel) (by decide +kernel)
theorem safeOut_ok : ImplX (.safe true) :=
  safe_ok (T := safeOutT) (b1 := 0x540018A0) (b2 := 0x54001820) (o1 := 197) (o2 := 193) (n := 201) rfl (by decide +kernel) (by decide) (by decide) (by decide) rfl rfl (by decide +kernel) (by decide +kernel)

/-- **Every template of the family.** -/
theorem emitX_ok {o : XOp} (ho : o.ok) : ImplX o := by
  cases o with
  | skip b => exact skip_ok b
  | tls o =>
    cases o with
    | setNargs n => exact setNargs_ok ho
    | setMv n => exact setMv_ok ho
    | getNargs d => exact getNargs_ok ho
    | load d a w => exact tlsLoad_ok ho.1 ho.2.1 ho.2.2
    | store a v w => exact tlsStore_ok ho.1 ho.2.1 ho.2.2
    | fence => exact fence_ok
    | cpuRef d off => exact cpuRef_ok ho.1 ho.2.1 ho.2.2
    | cpuSet off v => exact cpuSet_ok ho.1 ho.2.1 ho.2.2
    | xchg d a v => exact xchg_ok ho.1 ho.2.1 ho.2.2
  | lic d w four => exact lic_ok ho.1 ho.2
  | constV d r i => exact constV_ok ho.1 ho.2
  | logi k d a w => exact logi_ok ho.1 ho.2
  | poll off q => exact poll_ok ho
  | shv k d a r => exact shv_ok ho.1 ho.2.1 ho.2.2
  | chk sub d a b off => exact chk_ok ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
  | u8ref d a i => exact u8ref_ok ho.1 ho.2.1 ho.2.2
  | u8set a i v => exact u8set_ok ho.1 ho.2.1 ho.2.2
  | arith k d a b => exact arith_ok ho.1 ho.2.1 ho.2.2
  | mulc d a b off => exact mulc_ok ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
  | addi d a k => exact addi_ok ho.1 ho.2
  | sapAddr d p => exact sapAddr_ok ho.1 ho.2
  | f32ref d a i => exact f32ref_ok ho.1 ho.2.1 ho.2.2
  | f32set a i v => exact f32set_ok ho.1 ho.2.1 ho.2.2
  | dsb => exact dsb_ok
  | iflush => exact iflush_ok
  | safe o => cases o with
    | false => exact safeIn_ok
    | true => exact safeOut_ok

end A64proof
