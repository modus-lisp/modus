import A64proof.Slow
import A64proof.Proofs.Safe
import A64proof.Proofs.Block
import A64proof.Proofs.Page
import A64proof.Proofs.Signal

/-!
# The slow ways, up to the call and from it on

`chk_far`, `mulc_far`: an overflow takes the branch.  `gen_in`: the tail's words up to its call; `gen_out`: the ones after it, and the store.
`poll_far`, `clamp_ok`: a stop asked for.
-/

namespace A64proof
open Mvmproof

/-- The product does not fit: its high word is not its low word's sign. -/
theorem mul_over {x y : UInt64} (h : mulOv x y = true) : wOfInt (ival x * ival y / 2 ^ 64) ≠ sarW (x * y) 63 := by
  intro e
  have hp : ival x * ival y < -2 ^ 63 ∨ 2 ^ 63 ≤ ival x * ival y := of_decide_eq_true h
  have b : ∀ w : UInt64, (ival w).natAbs ≤ 2 ^ 63 := fun w => by rw [ival_eq]; have := w.toNat_lt; split <;> omega
  have hb : (ival x * ival y).natAbs ≤ 2 ^ 63 * 2 ^ 63 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (b x) (b y)
  have e := congrArg ival e
  rw [ival_sar63, mul_ival] at e
  have h1 := wOfInt_toNat (ival x * ival y)
  generalize ival x * ival y = p at *
  rw [ival_wOfInt (by omega), ival_eq] at e
  have h2 := (wOfInt p).toNat_lt
  split at e <;> omega

variable [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A} {code : List UInt32} {base : Nat}

/-! ## The branch is taken -/

/-- An overflow: to where the branch goes, only scratch registers and the flags changed. -/
theorem gen_far {o : XOp} {g : Gen} {d a b i s : Nat} (hg : o.gen = some (g, d, a, b)) (ho : o.ok) (hA : ARep c K B m) (ka : K a = false) (kb : K b = false)
    (hov : ¬ o.pre B.s) (hp : m.pc.toNat = base + 4 * i) (hI : emitX o <+: code.drop i) (hb : base + 4 * (i + o.site + 1) < 2 ^ 64)
    (hs : ((i + o.site : Nat) : Int) + o.far = s) (hsb : base + 4 * s < 2 ^ 64) :
    Reach code base s m (ARep c K { B with s := B.s.clobber }) := by
  cases o with
  | chk sub d a b off =>
    cases hg
    obtain ⟨hd, ha, hb', ho⟩ := ho
    obtain ⟨p1, _, _⟩ := ens_ne a (Or.inl rfl)
    obtain ⟨q1, _, _⟩ := ens_ne b (Or.inr rfl)
    have hs' : Seg (((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++ [(if sub then eSubsReg else eAddsReg) 16 (ensureSrc a 16).2 (ensureSrc b 17).2])
        (fun m m' => ∃ m1, Two a b (ensureSrc a 16).2 (ensureSrc b 17).2 m m1 ∧ (∀ r, r ≠ 16 → m'.reg r = m1.reg r) ∧ m'.mem = m1.mem ∧ m'.sp = m1.sp ∧
          m'.v = (if sub then subOv (m1.reg (ensureSrc a 16).2) (m1.reg (ensureSrc b 17).2) else addOv (m1.reg (ensureSrc a 16).2) (m1.reg (ensureSrc b 17).2))) := by
      refine (seg_two ha hb' (Or.inl ⟨rfl, rfl⟩)).seq ?_ |>.mono fun m m' h => h
      cases sub with
      | true =>
        refine (seg_w (dec_subsReg (d := 16) (n := (ensureSrc a 16).2) (m := (ensureSrc b 17).2) (by decide) (by omega) (by omega))).mono fun m m' e => ?_
        rw [ex_subsR (by decide), rz_of p1, rz_of q1] at e; subst e
        refine ⟨fun r hr => by simp [A.put, A.setNZCV, upd, hr], rfl, rfl, ?_⟩
        simp only [A.setNZCV, subF, awc_sub, if_true]; exact sub_ov _ _
      | false =>
        refine (seg_w (dec_addsReg (d := 16) (n := (ensureSrc a 16).2) (m := (ensureSrc b 17).2) (by decide) (by omega) (by omega))).mono fun m m' e => ?_
        rw [ex_addsR (by decide), rz_of p1, rz_of q1] at e; subst e
        refine ⟨fun r hr => by simp [A.put, A.setNZCV, upd, hr], rfl, rfl, ?_⟩
        simp only [A.setNZCV, addF, awc_add]; exact add_ov _ _
    have em : emitX (.chk sub d a b off) = (((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++
        [(if sub then eSubsReg else eAddsReg) 16 (ensureSrc a 16).2 (ensureSrc b 17).2]) ++ (eBcondOff 6 off :: storeDst 16 d) := rfl
    have es : XOp.site (.chk sub d a b off) = (((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++
        [(if sub then eSubsReg else eAddsReg) 16 (ensureSrc a 16).2 (ensureSrc b 17).2]).length := by simp only [XOp.site, List.length_append, List.length_singleton]
    rw [em] at hI
    rw [es] at hb hs
    refine (hs'.reach hp (by omega) ((List.prefix_append _ _).trans hI)).trans fun m2 hp2 ⟨m1, ht, b1, b2, b3, b5⟩ => ?_
    obtain ⟨ra, rb⟩ := two_regs ht hA ha hb' ka kb
    obtain ⟨_, _, a3, a4, a5, _⟩ := ht
    rw [ra, rb] at b5
    have hv : m2.v = true := b5.trans (by simpa [XOp.pre] using hov)
    refine (reach_bcond (j := s) (cc := 6) (off := off) (dec_bcondOff (by decide) ho.1 ho.2) hp2 (prefix_right hI)
      (by rw [show m2.cond 6 = true by simp [A.cond, hv], if_pos rfl]; exact hs) hsb).mono fun m3 e => ?_
    refine hA.same (fun r hr => ?_) (by rw [e]; exact b3.trans a5) (by rw [e]; exact b2.trans a4) (flagsOk_none _ rfl rfl) rfl rfl
    obtain ⟨_, _, _, h2, h3⟩ := lf hr
    rw [e]; exact (b1 r h2).trans (a3 r h2 h3)
  | mulc d a b off =>
    cases hg
    obtain ⟨hd, ha, hb', ho⟩ := ho
    obtain ⟨p1, _, _⟩ := ens_ne a (Or.inl rfl)
    obtain ⟨q1, q2, _⟩ := ens_ne b (Or.inr rfl)
    have hs' : Seg (((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++
        [eAsr 9 (ensureSrc a 16).2 1, eMovReg 10 (ensureSrc b 17).2, eMul 16 9 10, eSmulh 11 9 10, eSubsAsr 31 11 16 63])
        (fun m m' => ∃ m1, Two a b (ensureSrc a 16).2 (ensureSrc b 17).2 m m1 ∧ (∀ r, Live r → m'.reg r = m1.reg r) ∧ m'.mem = m1.mem ∧ m'.sp = m1.sp ∧
          m'.fl = subF (wOfInt (ival (sarW (m1.reg (ensureSrc a 16).2) 1) * ival (m1.reg (ensureSrc b 17).2) / 2 ^ 64))
            (sarW (mulW (m1.reg (ensureSrc a 16).2) (m1.reg (ensureSrc b 17).2)) 63)) := by
      refine (seg_two ha hb' (Or.inl ⟨rfl, rfl⟩)).seq
        (seg_cons (dec_asr (d := 9) (n := (ensureSrc a 16).2) (k := 1) (by decide) (by omega) (by decide)) <|
         seg_cons (dec_orrReg (d := 10) (n := 31) (m := (ensureSrc b 17).2) (by decide) (by decide) (by omega)) <|
         seg_cons (dec_mul (d := 16) (n := 9) (m := 10) (by decide) (by decide) (by decide)) <|
         seg_cons (dec_smulh (d := 11) (n := 9) (m := 10) (by decide) (by decide) (by decide)) <|
         seg_w (dec_subsAsr (d := 31) (n := 11) (m := 16) (k := 63) (by decide) (by decide) (by decide) (by decide))) |>.mono ?_
      rintro m m' ⟨m1, h2, e⟩
      refine ⟨m1, h2, ?_⟩
      rw [ex_asr (by decide), ex_mov (by decide) q1, ex_mul (by decide) (by decide) (by decide), ex_smulh (by decide) (by decide) (by decide),
        ex_cmpAsr (by decide) (by decide), rz_of p1] at e
      subst e
      refine ⟨fun r hr => ?_, rfl, rfl, ?_⟩
      · obtain ⟨h1, h2, h3, h4, _⟩ := lf hr
        simp [A.put, A.next, A.setNZCV, upd, h1, h2, h3, h4]
      · simp only [A.put, A.next, A.setNZCV, A.fl, upd, Nat.reduceEqDiff, if_false, if_true, if_neg q2]; rfl
    have em : emitX (.mulc d a b off) = (((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++
        [eAsr 9 (ensureSrc a 16).2 1, eMovReg 10 (ensureSrc b 17).2, eMul 16 9 10, eSmulh 11 9 10, eSubsAsr 31 11 16 63]) ++
        (eBcondOff 1 off :: storeDst 16 d) := rfl
    have es : XOp.site (.mulc d a b off) = (((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++
        [eAsr 9 (ensureSrc a 16).2 1, eMovReg 10 (ensureSrc b 17).2, eMul 16 9 10, eSmulh 11 9 10, eSubsAsr 31 11 16 63]).length := by
      simp only [XOp.site, List.length_append, List.length_cons, List.length_nil]
    rw [em] at hI
    rw [es] at hb hs
    refine (hs'.reach hp (by omega) ((List.prefix_append _ _).trans hI)).trans fun m2 hp2 ⟨m1, ht, b1, b2, b3, b5⟩ => ?_
    obtain ⟨ra, rb⟩ := two_regs ht hA ha hb' ka kb
    obtain ⟨_, _, a3, a4, a5, _⟩ := ht
    rw [ra, rb] at b5
    have hc : m2.cond 1 = true := by
      have h0 := cond_0 b5
      have hne : _ ≠ sarW (mulW (B.s.reg a) (B.s.reg b)) 63 := mul_over (x := sarW (B.s.reg a) 1) (y := B.s.reg b) (by simpa [XOp.pre] using hov)
      have : m2.cond 1 = !m2.cond 0 := by simp [A.cond]
      rw [this, h0, beq_eq_false_iff_ne.mpr hne]; rfl
    refine (reach_bcond (j := s) (cc := 1) (off := off) (dec_bcondOff (by decide) ho.1 ho.2) hp2 (prefix_right hI)
      (by rw [hc, if_pos rfl]; exact hs) hsb).mono fun m3 e => ?_
    refine hA.same (fun r hr => ?_) (by rw [e]; exact b3.trans a5) (by rw [e]; exact b2.trans a4) (flagsOk_none _ rfl rfl) rfl rfl
    obtain ⟨_, _, _, h2, h3⟩ := lf hr
    rw [e]; exact (b1 r hr).trans (a3 r h2 h3)
  | _ => cases hg

/-! ## To the call -/

/-- Registers alone. -/
theorem ARep.setRegs (h : ARep c K B m) {K' : Nat → Bool} {s' : S} (hv : VRep K' s' m') (hf : FlagsOk s' m')
    (hr : ∀ r, r = 18 ∨ 27 ≤ r ∧ r ≤ 29 → m'.reg r = m.reg r) (hsp : m'.sp = m.sp) (hm : m'.mem = m.mem) (e : s'.mem = B.s.mem) : ARep c K' { B with s := s' } m' :=
  h.finish hv hf hr hsp (fun x hx => by rw [hm, e]; exact h.heap x hx) (fun x _ _ _ => by rw [hm]) (fun x _ => by rw [hm])

/-- Words pushed. -/
theorem ARep.below (h : ARep c K B m) {l : List (Option UInt64)} (hr : ∀ r, Live r → m'.reg r = m.reg r) (hf : m'.fl = m.fl)
    (hs : m'.sp.toNat + 16 * l.length = m.sp.toNat) (hl : c.lo ≤ m'.sp.toNat)
    (hm : ∀ x : Nat, x < m'.sp.toNat ∨ m.sp.toNat ≤ x → m'.mem x = m.mem x)
    (hn : ∀ j w, l[j]? = some (some w) → ∀ a : UInt64, a.toNat = m'.sp.toNat + 16 * j → read64 m'.mem a = w) :
    ARep c K { B with stack := l ++ B.stack } m' := by
  have r29 := hr 29 (by unfold Live; omega)
  have f1 := h.fp; have f2 := h.top; have f3 := h.geo; have f4 := h.env.hi; have f5 := Loc.lo
  have far : ∀ b : UInt64, b.toNat + 8 ≤ 2 ^ 64 → m.sp.toNat ≤ b.toNat → read64 m'.mem b = read64 m.mem b := fun b b1 b2 =>
    rd_congr b1 fun x x1 _ => hm x (.inr (by omega))
  have out : ∀ x : UInt64, x.toNat < c.lo ∨ c.hi ≤ x.toNat → m'.mem x.toNat = m.mem x.toNat := fun x hx => hm _ (by omega)
  refine ⟨h.env, fun v hv hk => ?_, flagsOk_keep rfl rfl hf h.flags, by rw [hr 18 (by unfold Live; omega)]; exact h.r18,
    by rw [hr 28 (by unfold Live; omega)]; exact h.r28, by rw [r29]; exact f1, by rw [r29, List.length_append]; omega, hl, f2,
    fun x hx => (out x hx.1).trans (h.heap x hx), fun x hx => (out x (h.env.apart x (h.env.cfg x hx))).trans (h.cfg x hx),
    fun j w hj a e => ?_, fun i w hi hw a e => ?_, fun p hp a e => ?_, fun x x1 x2 => ?_, h.args,
    fun w hw => by rw [hr 27 (by unfold Live; omega)]; exact h.cenv w hw,
    fun x hx => (out x (h.env.apart x (h.env.fixT (.inr hx)))).trans (h.win x hx), fun v w v1 v2 hw a e => ?_⟩
  · rw [← h.regs v hv hk]
    unfold vget
    cases hp : phys v with
    | some p => exact hr p (phys_live hp)
    | none =>
      have := vslot_nat h.big (phys_none hv hp)
      have := phys_none hv hp
      simp only
      rw [vslot_eq r29, far _ (by omega) (by omega)]
  · by_cases hj1 : j < l.length
    · rw [List.getElem?_append_left hj1] at hj; exact hn j w hj a e
    · rw [List.getElem?_append_right (by omega)] at hj
      have := (List.getElem?_eq_some_iff.mp hj).1
      rw [far a (by omega) (by omega)]; exact h.stk _ w hj a (by omega)
  · rw [r29] at e
    have : 8 * i + 80 < Loc.L := by unfold nslots at hi; omega
    rw [far a (by omega) (by omega)]; exact h.slots i w hi hw a e
  · rw [r29] at e
    have := saves_le p hp
    rw [far a (by omega) (by omega)]; exact h.save p hp a e
  · have x1 : c.e.sp.toNat ≤ x := x1
    rw [hm x (.inr (by omega))]; exact h.up x x1 x2
  · rw [r29] at e
    rw [far a (by omega) (by omega)]; exact h.park v w v1 v2 hw a e

/-- The two pushed pairs. -/
theorem seg_genPush : Seg genPushT (fun m m' => 32 ≤ m.sp.toNat → m'.reg = m.reg ∧ m'.fl = m.fl ∧ m'.sp = m.sp - 32 ∧
    (∀ x : Nat, x + 32 < m.sp.toNat ∨ m.sp.toNat ≤ x → m'.mem x = m.mem x) ∧ read64 m'.mem (m.sp - 32) = m.reg 0 ∧ read64 m'.mem (m.sp - 32 + 8) = m.reg 1 ∧
    read64 m'.mem (m.sp - 32 + 16) = m.reg 2 ∧ read64 m'.mem (m.sp - 32 + 24) = m.reg 3) := by
  refine (seg_cons (i := .stpPre 0 1 31 (-32)) (by decide) (seg_w (i := .stp 2 3 31 16) (by decide))).mono fun m m' h hs => ?_
  have e : m.sp + UInt64.ofInt (-32) = m.sp - 32 := by rw [show UInt64.ofInt (-32) = -32 by decide, UInt64.sub_eq_add_neg]
  have h : m' = { m with pc := m.pc + 4 + 4, sp := m.sp - 32, mem := write64 (write64 (write64 (write64 m.mem (m.sp - 32) (m.reg 0)) (m.sp - 32 + 8) (m.reg 1)) (m.sp - 32 + 16) (m.reg 2)) (m.sp - 32 + 16 + 8) (m.reg 3) } := by
    rw [h, ← e]; rfl
  have n0 := sp32 hs
  have hl := m.sp.toNat_lt
  have a8 : (m.sp - 32 + 8).toNat = m.sp.toNat - 24 := by rw [toNat_add, n0]; simp only [UInt64.reduceToNat]; omega
  have a16 : (m.sp - 32 + 16).toNat = m.sp.toNat - 16 := by rw [toNat_add, n0]; simp only [UInt64.reduceToNat]; omega
  have a24 : (m.sp - 32 + 16 + 8).toNat = m.sp.toNat - 8 := by rw [toNat_add, a16]; simp only [UInt64.reduceToNat]; omega
  have e24 : m.sp - 32 + 24 = m.sp - 32 + 16 + 8 := by rw [UInt64.add_assoc]; rfl
  subst h
  refine ⟨rfl, rfl, rfl, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · show write64 _ _ _ x = _
    rw [wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega)]
  · show read64 (write64 _ _ _) _ = _
    rw [rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · show read64 (write64 _ _ _) _ = _
    rw [rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · show read64 (write64 _ _ _) _ = _
    rw [rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · rw [e24]; exact read64_write64 _ _ _

theorem seg_toT {sc v : Nat} (hv : okReg v) (hs : sc < 31) : Seg (toT sc v) (fun m m' => m'.reg sc = vget m v ∧ (∀ r, r ≠ sc → m'.reg r = m.reg r) ∧
    m'.mem = m.mem ∧ m'.sp = m.sp ∧ m'.fl = m.fl) := by
  unfold toT
  cases hp : phys v with
  | some p =>
    refine (seg_w (dec_orrReg (d := sc) (n := 31) (m := p) (by omega) (by decide) (by have := (phys_ok hp).1; omega))).mono fun m m' h => ?_
    subst h; rw [ex_mov hs (by have := (phys_ok hp).1; omega)]
    exact ⟨by simp [A.put, upd, vget, hp], fun r hr => by simp [A.put, upd, hr], rfl, rfl, rfl⟩
  | none =>
    have hoff : slotOff v < 32768 ∧ slotOff v % 8 = 0 := Loc.off (phys_none hv hp)
    refine (seg_w (dec_ldr (by omega) (by decide) hoff.1 hoff.2)).mono fun m m' h => ?_
    subst h; rw [ex_ldr hs (by decide)]
    exact ⟨by simp [A.put, upd, vget, hp, vslot], fun r hr => by simp [A.put, upd, hr], rfl, rfl, rfl⟩

omit [Loc] in
theorem toT_len [Loc] (sc v : Nat) : (toT sc v).length = 1 := by unfold toT; cases phys v <;> rfl

theorem seg_genArg : Seg genArgT (fun m m' => (∀ r, r ≠ 0 → r ≠ 1 → r ≠ 16 → r ≠ 17 → m'.reg r = m.reg r) ∧ m'.reg 0 = m.reg 9 ∧ m'.reg 1 = m.reg 10 ∧
    m'.sp = m.sp ∧ m'.fl = m.fl ∧ m'.mem = writeN m.mem (m.reg 18 + UInt64.ofNat 0x150 + m.tp) 2 4) := by
  refine (seg_cons (dec_orrReg (d := 0) (n := 31) (m := 9) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_orrReg (d := 1) (n := 31) (m := 10) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_addImm (d := 17) (n := 18) (i := 0x150) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_mrsTp (t := 16) (by decide)) <|
    seg_cons (dec_addReg (d := 17) (n := 17) (m := 16) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_movz (d := 16) (i := 2) (hw := 0) (by decide) (by decide) (by decide)) <|
    seg_sturS (sz := 2) (t := 16) (n := 17) (by decide) (by decide) (by decide)).mono fun m m' h => ?_
  rw [ex_mov (by decide) (by decide), ex_mov (by decide) (by decide), ex_addI (by decide) (by decide), ex_mrsTp (by decide), ex_addR (by decide), ex_movz (by decide)] at h
  subst h
  refine ⟨fun r h0 h1 h2 h3 => by simp [A.put, A.st, upd, h0, h1, h2, h3], by simp [A.put, A.st, upd], by simp [A.put, A.st, upd], rfl, rfl, ?_⟩
  simp only [A.put, A.st, upd, A.rz, if_true, Nat.reduceEqDiff, if_false]; rfl

theorem seg_genAdr {w : Nat} (hw : w < 2 ^ 32) : Seg (genAdrT w) (fun m m' => (∀ r, r ≠ 16 → m'.reg r = m.reg r) ∧ m'.reg 16 = UInt64.ofNat w - 3 ∧
    m'.sp = m.sp ∧ m'.fl = m.fl ∧ m'.mem = m.mem) := by
  refine (seg_cons (dec_movz (d := 16) (i := w % 65536) (hw := 0) (by decide) (by omega) (by decide)) <|
    seg_cons (dec_movk (d := 16) (i := w / 65536) (hw := 1) (by decide) (by omega) (by decide)) <|
    seg_w (dec_subImm (d := 16) (n := 16) (i := 3) (by decide) (by decide) (by decide))).mono fun m m' h => ?_
  rw [ex_movz (by decide), ex_movk (by decide), ex_subI (by decide) (by decide)] at h
  subst h
  refine ⟨fun r h => by simp [A.put, upd, h], ?_, rfl, rfl, rfl⟩
  simp only [A.put, upd, if_true]
  congr 1; congr 1
  rw [UInt64.toNat_ofNat', show 16 * 0 = 0 from rfl, show 16 * 1 = 16 from rfl]; omega

/-- Either way to load the address. -/
theorem seg_adr {T : List UInt32} {e : Nat} (h : GenAdr T e) : Seg T (fun m m' => (∀ r, r ≠ 16 → m'.reg r = m.reg r) ∧ m'.reg 16 = UInt64.ofNat e ∧
    m'.sp = m.sp ∧ m'.fl = m.fl ∧ m'.mem = m.mem) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · refine (seg_genAdr h).mono fun m m' ⟨h1, h2, h3⟩ => ⟨h1, h2.trans ?_, h3⟩
    refine UInt64.toNat_inj.mp ?_
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat']; show 3 ≤ _; omega), UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    show _ - 3 = _; omega
  · refine (seg_loadImm (rd := 16) (by decide) h).mono fun m m' ⟨h1, h2, h3, h4⟩ => ⟨fun r hr => ?_, ?_, h3, h4, h2⟩
    · rw [h1]; simp [upd, hr]
    · rw [h1]; simp [upd]

/-- The pieces of the tail. -/
theorem gen_parts {a b s : Nat} {T : List UInt32} {k : Int} (h : genT a b T k <+: code.drop s) :
    genPushT <+: code.drop s ∧ (toT 9 a ++ toT 10 b) <+: code.drop (s + 2) ∧ genArgT <+: code.drop (s + 4) ∧ T <+: code.drop (s + 11) ∧
    (eBlr 16 :: ([eMovReg 16 0] ++ genPopT ++ [eB26 k])) <+: code.drop (s + T.length + 11) ∧ ([eMovReg 16 0] ++ genPopT) <+: code.drop (s + T.length + 12) ∧
    [eB26 k] <+: code.drop (s + T.length + 12 + 3) := by
  have h1 := pre_at (k := s + 2) 2 h rfl rfl
  have h2 := pre_at (k := s + 4) 2 h1 (by rw [List.length_append, toT_len, toT_len]) rfl
  have h3 := pre_at (k := s + 11) 7 h2 rfl rfl
  have h4 := pre_at (k := s + T.length + 11) T.length h3 rfl (by omega)
  have h5 := pre_at (k := s + T.length + 12) 1 h4 rfl rfl
  have h6 := pre_at (k := s + T.length + 12 + 3) 3 h5 rfl rfl
  exact ⟨(List.prefix_append _ _).trans h, (List.prefix_append _ _).trans h1, (List.prefix_append _ _).trans h2, (List.prefix_append _ _).trans h3, h4,
    (List.prefix_append _ _).trans h5, h6⟩

/-- From the tail's first word to its `blr`. -/
theorem gen_in {a b e s : Nat} {T : List UInt32} {k : Int} (ha : okReg a) (hb : okReg b) (ka : K a = false) (kb : K b = false) (hA : ARep c K B m) (ht : m.tp = c.fs)
    (hz : c.lo + 32 ≤ m.sp.toNat) (hO : ∀ i : Nat, i < 4 → c.O (c.fs + nargsA + i.toUInt64)) (hw : GenAdr T e)
    (hI : genT a b T k <+: code.drop s) (hl : base + 4 * (s + T.length + 16) < 2 ^ 64) (hp : m.pc.toNat = base + 4 * s) :
    Reach code base (s + T.length + 11) m (fun m' => ARep c (kGen K) (genB c.fs B a b (some (m.reg 0) :: some (m.reg 2) :: B.stack)) m' ∧ m'.reg 16 = UInt64.ofNat e ∧
      read64 m'.mem (m'.sp + 8) = m.reg 1 ∧ read64 m'.mem (m'.sp + 24) = m.reg 3) := by
  obtain ⟨i1, i2, i3, i4, _⟩ := gen_parts hI
  have hsp := m.sp.toNat_lt
  refine (reach_at (k := s + 2) 2 seg_genPush.tp rfl rfl hp (by omega) i1).trans fun m1 hp1 ⟨h, t1⟩ => ?_
  obtain ⟨r1, fl1, s1, mm1, x0, x1, x2, x3⟩ := h (by omega)
  have n0 := sp32 (m := m) (by omega)
  have A1 : ARep c K { B with stack := [some (m.reg 0), some (m.reg 2)] ++ B.stack } m1 := by
    refine hA.below (fun r _ => by rw [r1]) fl1 (by rw [s1, n0]; show _ + 16 * 2 = _; omega) (by rw [s1, n0]; omega)
      (fun x hx => mm1 x (by rw [s1, n0] at hx; omega)) (fun j w' hj a' e => ?_)
    rw [s1, n0] at e
    match j, hj with
    | 0, hj => cases hj; rw [show a' = m.sp - 32 from u64_eq (by omega)]; exact x0
    | 1, hj => cases hj; rw [show a' = m.sp - 32 + 16 from u64_eq (by rw [toNat_add, n0]; simp only [UInt64.reduceToNat]; omega)]; exact x2
    | j + 2, hj => cases hj
  refine (reach_at (k := s + 4) 2 ((seg_toT ha (sc := 9) (by decide)).seq (seg_toT hb (sc := 10) (by decide))).tp
    (by rw [List.length_append, toT_len, toT_len]) rfl hp1 (by omega) i2).trans fun m3 hp3 ⟨⟨m2, ⟨a1, a2, a3, a4, a5⟩, b1, b2, b3, b4, b5⟩, t3⟩ => ?_
  have v2 : vget m2 b = vget m1 b := (show LiveS m1 m2 from ⟨fun r hr => a2 r (lf hr).1, a3, a4⟩).vget b
  have r9 : m3.reg 9 = B.s.reg a := by rw [b2 9 (by decide), a1]; exact A1.regs a ha ka
  have r10 : m3.reg 10 = B.s.reg b := by rw [b1, v2]; exact A1.regs b hb kb
  have A3 : ARep c K { B with stack := [some (m.reg 0), some (m.reg 2)] ++ B.stack } m3 :=
    A1.same (s' := B.s) (fun r hr => (b2 r (lf hr).2.1).trans (a2 r (lf hr).1)) (b4.trans a4) (b3.trans a3) (flagsOk_keep rfl rfl (b5.trans a5) A1.flags) rfl rfl
  refine (reach_at (k := s + T.length + 11) (7 + T.length) (seg_genArg.seq (seg_adr hw)) (by rw [List.length_append]; rfl) (by omega) hp3 (by omega) ?_).mono fun m5 ⟨m4, ⟨c1, c2, c3, c4, c5, c6⟩, d1, d2, d3, d4, d5⟩ => ?_
  · obtain ⟨x, hx⟩ := i3; obtain ⟨y, hy⟩ := i4
    refine ⟨y, ?_⟩
    have e : code.drop (s + 11) = x := by rw [show s + 11 = s + 4 + genArgT.length from rfl, ← List.drop_drop, ← hx, List.drop_left]
    rw [List.append_assoc, hy, e, hx]
  let sA : S := ⟨fun v => if v = 0 then B.s.reg a else if v = 1 then B.s.reg b else B.s.reg v, none, none, B.s.mem⟩
  let mA : A := { m3 with reg := upd (upd m3.reg 0 (m3.reg 9)) 1 (m3.reg 10) }
  have A4 : ARep c (kGen K) { B with s := sA, stack := [some (m.reg 0), some (m.reg 2)] ++ B.stack } mA := by
    refine A3.setRegs (m' := mA) (s' := sA) (fun v hv hk => ?_) (flagsOk_none _ rfl rfl) (fun r hr => ?_) rfl rfl rfl
    · show vget mA v = if v = 0 then B.s.reg a else if v = 1 then B.s.reg b else B.s.reg v
      by_cases h0 : v = 0
      · subst h0; exact r9
      by_cases h1 : v = 1
      · subst h1; exact r10
      rw [if_neg h0, if_neg h1]
      unfold kGen at hk
      rw [if_neg (by omega)] at hk
      split at hk
      · cases hk
      rename_i h16
      rw [← A3.regs v hv hk]
      unfold vget
      cases hp : phys v with
      | some p =>
        have : p ≠ 0 ∧ p ≠ 1 := by have := phys_cases hp; omega
        show upd (upd m3.reg 0 _) 1 _ p = _; simp [upd, this.1, this.2]
      | none => rfl
    · have : r ≠ 0 ∧ r ≠ 1 := by omega
      show upd (upd m3.reg 0 _) 1 _ r = _; simp [upd, this.1, this.2]
  have e18 : m3.reg 18 + UInt64.ofNat 0x150 + m3.tp = c.fs + nargsA := by
    rw [A3.r18, win_nargs, t3, t1, ht, UInt64.add_comm]
  have A5 : ARep c (kGen K) (genB c.fs B a b (some (m.reg 0) :: some (m.reg 2) :: B.stack)) m5 := by
    refine A4.store (s' := ⟨sA.reg, none, none, writeN B.s.mem (c.fs + nargsA) 2 4⟩) (a := c.fs + nargsA) (v := 2) (w := 4) hO (fun r hr => ?_) (d3.trans c4) ?_ (flagsOk_none _ rfl rfl) rfl rfl
    · obtain ⟨_, _, _, h2, h3⟩ := lf hr
      rw [d1 r h2]
      show _ = upd (upd m3.reg 0 _) 1 _ r
      by_cases h1 : r = 1
      · subst h1; rw [c3]; rfl
      by_cases h0 : r = 0
      · subst h0; rw [c2]; rfl
      rw [c1 r h0 h1 h2 h3]; simp [upd, h0, h1]
    · rw [d5, c6, e18]
  have sp5 : m5.sp = m.sp - 32 := by rw [d3, c4, b4, a4, s1]
  have e4 : ∀ o : UInt64, o.toNat + 8 ≤ 32 → read64 m5.mem (m5.sp + o) = read64 m1.mem (m.sp - 32 + o) := fun o ho => by
    have hhi : m.sp.toNat ≤ c.hi := by have := hA.fp; have := hA.top; have := hA.geo; omega
    have hhh := hA.env.hi
    have n1 : (m.sp - 32 + o).toNat = m.sp.toNat - 32 + o.toNat := by rw [toNat_add, n0]; omega
    rw [sp5, d5, c6, e18]
    refine rd_congr (by omega) fun x x1 x2 => ?_
    have ex : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
    have hx : ¬ c.O (UInt64.ofNat x) := A1.stackNotO (by rw [s1, n0, ex]; omega) (by rw [ex]; omega)
    have := writeN_out m3.mem (v := 2) (x := UInt64.ofNat x) (outside (a := c.fs + nargsA) (w := 4) fun i hi e => hx (e ▸ hO i hi))
    rw [ex] at this; rw [this, b3, a3]
  exact ⟨A5, d2, (e4 8 (by decide)).trans x1, (e4 24 (by decide)).trans x3⟩

/-! ## From it on -/

theorem seg_genPop : Seg ([eMovReg 16 0] ++ genPopT) (fun m m' => (∀ r, 4 ≤ r → r ≠ 16 → m'.reg r = m.reg r) ∧ m'.reg 16 = m.reg 0 ∧
    m'.reg 0 = read64 m.mem m.sp ∧ m'.reg 1 = read64 m.mem (m.sp + 8) ∧ m'.reg 2 = read64 m.mem (m.sp + 16) ∧ m'.reg 3 = read64 m.mem (m.sp + 24) ∧
    m'.sp = m.sp + 16 + 16 ∧ m'.mem = m.mem) := by
  refine (seg_cons (dec_orrReg (d := 16) (n := 31) (m := 0) (by decide) (by decide) (by decide)) <|
    seg_cons (i := .ldp 2 3 31 16) (by decide) (seg_w (i := .ldpPost 0 1 31 32) (by decide))).mono fun m m' h => ?_
  rw [ex_mov (by decide) (by decide)] at h
  subst h
  have e24 : m.sp + 24 = m.sp + 16 + 8 := by rw [UInt64.add_assoc]; rfl
  have e32 : m.sp + 16 + 16 = m.sp + 32 := by rw [UInt64.add_assoc]; rfl
  rw [e24, e32]
  refine ⟨fun r h1 h2 => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 3 := by omega
  simp [exec, A.wz, A.ws, A.put, upd, h2, this.1, this.2.1, this.2.2.1, this.2.2.2]

/-- From the callee's return to the instruction's end. -/
theorem gen_out {d a b q t : Nat} {k : Int} {fs : UInt64} {K1 : Nat → Bool} {s1 : S} {w : List Ev} {x0 x1 x2 x3 : UInt64} (hd : okReg d)
    (hA : ARep c (fun v => if 4 ≤ v ∧ v ≤ 15 then kGen K v else if 16 ≤ v then K1 v else true)
      { genB fs B a b (some x0 :: some x2 :: B.stack) with
        s := ⟨fun v => if 4 ≤ v ∧ v ≤ 15 then (genB fs B a b []).s.reg v else s1.reg v, none, none, s1.mem⟩, w := w, fp := fun _ => none } m)
    (h1 : read64 m.mem (m.sp + 8) = x1) (h3 : read64 m.mem (m.sp + 24) = x3)
    (k0 : K 0 = false → x0 = B.s.reg 0) (k16 : K 16 = false → x0 = B.s.reg 16) (k1 : K 1 = false → x1 = B.s.reg 1) (k2 : K 2 = false → x2 = B.s.reg 2)
    (k3 : K 3 = false → x3 = B.s.reg 3) (hk1 : K1 16 = false)
    (hI : ([eMovReg 16 0] ++ genPopT) <+: code.drop q) (hJ : [eB26 k] <+: code.drop (q + 3)) (hl : base + 4 * (q + 4) < 2 ^ 64) (hp : m.pc.toNat = base + 4 * q)
    (hk : -2 ^ 25 ≤ k ∧ k < 2 ^ 25) (ht : ((q + 3 : Nat) : Int) + k = t) (hS : storeDst 16 d <+: code.drop t) (hb : base + 4 * (t + (storeDst 16 d).length) < 2 ^ 64) :
    Reach code base (t + (storeDst 16 d).length) m (ARep c (kGot K K1 d) (gotA B d s1 w)) := by
  have hq' := m.sp.toNat_lt
  have n16 : (m.sp + 16).toNat = m.sp.toNat + 16 := by
    have := hA.geo; have := (m.reg 29).toNat_lt; have := hA.big
    have e : (some x0 :: some x2 :: B.stack).length = B.stack.length + 2 := rfl
    have g : m.sp.toNat + 16 * (some x0 :: some x2 :: B.stack).length = (m.reg 29).toNat := hA.geo
    exact off_nat (o := 16) (by omega)
  have w0 : read64 m.mem m.sp = x0 := hA.stk 0 x0 rfl _ (by omega)
  have w2 : read64 m.mem (m.sp + 16) = x2 := hA.stk 1 x2 rfl _ (by omega)
  refine (reach_at (k := q + 3) 3 seg_genPop rfl rfl hp (by omega) hI).trans fun m1 hp1 ⟨a1, a16, a0, b1, b2, b3, a4, a5⟩ => ?_
  rw [w0] at a0; rw [h1] at b1; rw [w2] at b2; rw [h3] at b3
  let s2 : S := ⟨fun v => if v ≤ 16 then B.s.reg v else s1.reg v, none, none, s1.mem⟩
  have r16 : m.reg 0 = s1.reg 16 := hA.regs 16 (by decide) hk1
  have A1 : ARep c (fun v => if v ≤ 16 then K v else K1 v) { B with s := s2, w := w, fp := fun _ => none } m1 := by
    have D := (hA.drop (st := some x2 :: B.stack) rfl (pc := m.pc)).drop (st := B.stack) rfl (pc := m.pc)
    refine D.setRegs (s' := s2) (fun v hv hk => ?_) (flagsOk_none _ rfl rfl) (fun r hr => a1 r (by omega) (by omega)) a4 a5 rfl
    show vget m1 v = if v ≤ 16 then B.s.reg v else s1.reg v
    by_cases h4 : 4 ≤ v ∧ v ≤ 15
    · have hk : K v = false := by rw [if_pos (by omega)] at hk; exact hk
      have := hA.regs v hv (by simp only [if_pos h4]; unfold kGen; rw [if_neg (by omega), if_neg (by omega)]; exact hk)
      rw [if_pos (by omega)]
      have e : (genB fs B a b []).s.reg v = B.s.reg v := by unfold genB; simp only; rw [if_neg (by omega), if_neg (by omega)]
      simp only [if_pos h4, e] at this
      rw [← this]
      unfold vget
      cases hp : phys v with
      | some p => exact a1 p (by have := phys_cases hp; omega) (phys_ok hp).2.1
      | none => simp only; rw [a5, vslot_eq (a1 29 (by decide) (by decide))]
    · by_cases h17 : 17 ≤ v
      · rw [if_neg (by omega)] at hk ⊢
        have := hA.regs v hv (by simp only [if_neg h4]; rw [if_pos (by omega)]; exact hk)
        simp only [if_neg h4] at this
        rw [← this]
        unfold vget
        cases hp : phys v with
        | some p => exact a1 p (by have := phys_cases hp; omega) (phys_ok hp).2.1
        | none => have := phys_none hv hp; omega
      · rw [if_pos (by omega)] at hk ⊢
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 16 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact a0.trans (k0 hk)
        · exact b1.trans (k1 hk)
        · exact b2.trans (k2 hk)
        · exact b3.trans (k3 hk)
        · exact a0.trans (k16 hk)
  refine (reach_1 (j := t) (dec_b26 hk.1 hk.2) hp1 hJ (pc_off hp1 ht (by omega))).trans fun m2 hp2 e => ?_
  refine ((seg_storeDst (p := 16) (d := d) (by decide) (by decide) hd).reach hp2 hb hS).mono fun m3 ⟨W, _⟩ => ?_
  have e16 : m2.reg 16 = s1.reg 16 := by rw [e]; exact a16.trans r16
  rw [e16] at W
  have A2 : ARep c (fun v => if v ≤ 16 then K v else K1 v) { B with s := s2, w := w, fp := fun _ => none } m2 := by rw [e]; exact A1.pc _
  exact A2.wrh (s' := (gotA B d s1 w).s) hd (W.toH hd) (flagsOk_none _ rfl rfl) rfl rfl

/-! ## A stop asked for -/

/-- To the tail. -/
theorem poll_far {off : Int} {q : Bool} {i s : Nat} (ho : r19' off) (hA : ARep c K B m) (hO : ∀ i : Nat, i < 4 → c.O (stopFlag + i.toUInt64)) (hst : readZ B.s.mem stopFlag 4 ≠ 0)
    (h1 : m.pc.toNat = base + 4 * i) (h3 : emitX (.poll off q) <+: code.drop i) (hb : base + 4 * (i + 3 + 1) < 2 ^ 64)
    (hs : ((i + 3 : Nat) : Int) + off = s) (hsb : base + 4 * s < 2 ^ 64) :
    Reach code base s m (ARep c K { B with s := B.s.clobber }) := by
  have hs' : Seg [eAddImm 16 18 0xFC8, eLdur 2 16 16 0, eSubsImm 31 16 0] (fun m m' => (∀ r, r ≠ 16 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧
      m'.sp = m.sp ∧ m'.fl = subF (readZ m.mem (m.reg 18 + UInt64.ofNat 0xFC8) 4) 0) :=
    (seg_cons (dec_addImm (d := 16) (n := 18) (i := 0xFC8) (by decide) (by decide) (by decide)) <|
      (seg_ldurS (sz := 2) (t := 16) (n := 16) (by decide) (by decide) (by decide)).seq
      (seg_w (dec_subsImm (d := 31) (n := 16) (i := 0) (by decide) (by decide) (by decide)))).mono fun m m' h => by
        obtain ⟨m1, e1, e⟩ := h
        rw [ex_addI (by decide) (by decide)] at e1
        rw [ex_cmpI (by decide)] at e
        subst e1; subst e
        refine ⟨fun r hr => by simp [A.put, A.next, A.setNZCV, upd, hr], rfl, rfl, ?_⟩
        simp only [A.put, A.next, A.setNZCV, A.fl, upd, if_true]; rfl
  refine (hs'.reach h1 (by show base + 4 * (i + 3) < 2 ^ 64; omega) ((List.prefix_append [_, _, _] [_]).trans h3)).trans fun m1 hp1 ⟨a1, a2, a3, a4⟩ => ?_
  have hz : readZ m.mem (m.reg 18 + UInt64.ofNat 0xFC8) 4 = readZ B.s.mem stopFlag 4 := by rw [hA.r18, win_stop]; exact hA.readO hO
  rw [hz] at a4
  have hc : m1.cond 1 = true := by
    have h0 := cond_0 a4
    have : m1.cond 1 = !m1.cond 0 := by simp [A.cond]
    rw [this, h0, beq_eq_false_iff_ne.mpr hst]; rfl
  refine (reach_bcond (j := s) (cc := 1) (off := off) (dec_bcondOff (by decide) ho.1 ho.2) hp1
    (prefix_right (t := [eAddImm 16 18 0xFC8, eLdur 2 16 16 0, eSubsImm 31 16 0]) h3) (by rw [hc, if_pos rfl]; exact hs) hsb).mono fun m2 e => ?_
  rw [e]
  exact hA.same (fun r hr => a1 r (lf hr).2.2.2.1) a3 a2 (flagsOk_none _ rfl rfl) rfl rfl

theorem seg_mm {d lo hi : Nat} (hd : d < 31) (h1 : lo < 65536) (h2 : hi < 65536) : Seg [eMovz d lo 0, eMovk d hi 1] (fun m m' => (∀ r, r ≠ d → m'.reg r = m.reg r) ∧
    m'.reg d = UInt64.ofNat (lo + 65536 * hi) ∧ m'.sp = m.sp ∧ m'.mem = m.mem) := by
  refine (seg_cons (dec_movz (d := d) (i := lo) (hw := 0) (by omega) h1 (by decide)) <| seg_w (dec_movk (d := d) (i := hi) (hw := 1) (by omega) h2 (by decide))).mono fun m m' h => ?_
  rw [ex_movz hd, ex_movk hd] at h
  subst h
  refine ⟨fun r h => by simp [A.put, upd, h], ?_, rfl, rfl⟩
  simp only [A.put, upd, if_true]
  congr 1
  rw [UInt64.toNat_ofNat', show 16 * 0 = 0 from rfl, show 16 * 1 = 16 from rfl]; omega

/-- A compare with 0. -/
theorem seg_cmp0 {r : Nat} (hr : r < 31) : Seg [eSubsImm 31 r 0] (fun m m' => m'.reg = m.reg ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.cond 0 = (m.reg r == 0) ∧ m'.cond 1 = !(m.reg r == 0)) := by
  refine (seg_w (dec_subsImm (d := 31) (n := r) (i := 0) (by decide) (by omega) (by decide))).mono fun m m' e => ?_
  rw [ex_cmpI hr] at e; subst e
  have h0 : (m.next.setNZCV (subF (m.reg r) (UInt64.ofNat 0))).cond 0 = (m.reg r == 0) := cond_0 (y := 0) rfl
  exact ⟨rfl, rfl, rfl, h0, by rw [← h0]; simp [A.cond]⟩

theorem seg_ldr {t n off : Nat} (ht : t < 31) (hn : n < 31) (h1 : off < 32768) (h8 : off % 8 = 0) : Seg [eLdr t n off] (fun m m' => m' = m.put t (readZ m.mem (m.reg n + UInt64.ofNat off) 8)) :=
  (seg_w (dec_ldr (by omega) (by omega) h1 h8)).mono fun m m' h => by rw [ex_ldr ht hn] at h; rw [h, readZ_8]

/-- To the active region's block. -/
theorem rgn_ok {s : Nat} (hA : ARep c K B m) (ht : m.tp = c.fs) (hO : ∀ p ∈ clampRds c.fs B.s.mem, ∀ i : Nat, i < p.2 → c.O (p.1 + i.toUInt64))
    (hI : rgnT <+: code.drop s) (hb : base + 4 * (s + 23) < 2 ^ 64) (hp : m.pc.toNat = base + 4 * s) :
    Reach code base (s + 23) m (fun m' => Fx [15, 16] m m' ∧ m'.mem = m.mem ∧ m'.reg 15 = rgnA c.fs B.s.mem) := by
  have e0 : ∀ x : UInt64, x + UInt64.ofNat 0 = x := fun x => UInt64.add_zero x
  have r1 := hA.readO (a := modeA) (w := 4) (hO _ List.mem_cons_self)
  have r2 := hA.readO (a := cellA c.fs B.s.mem) (w := 8) (hO _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have F : ∀ {X : List Nat} {a b : A}, (∀ r, r ≠ 15 → r ≠ 16 → b.reg r = a.reg r) → b.sp = a.sp → Fx [15, 16] a b := fun h hs =>
    ⟨fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact h r hr.1 hr.2, hs⟩
  -- the end, from the cell's address
  have last : ∀ m1 : A, m1.pc.toNat = base + 4 * (s + 18) → Fx [15, 16] m m1 → m1.mem = m.mem → m1.reg 16 = cellA c.fs B.s.mem →
      Reach code base (s + 23) m1 (fun m' => Fx [15, 16] m m' ∧ m'.mem = m.mem ∧ m'.reg 15 = rgnA c.fs B.s.mem) := fun m1 hp1 f1 g1 a1 => by
    have q : ([eLdr 15 16 0] ++ ([eSubsImm 31 15 0] ++ (eBcondTo 1 3 :: [eMovz 15 0x40 0, eMovk 15 0x1000 1]))) <+: code.drop (s + 18) :=
      pre_at (t := rgnT.take 18) 18 hI rfl rfl
    refine (reach_at (k := s + 19) 1 (seg_ldr (t := 15) (n := 16) (off := 0) (by decide) (by decide) (by decide) (by decide)) rfl rfl hp1 (by omega) ((List.prefix_append _ _).trans q)).trans fun m2 hp2 e2 => ?_
    have q1 := pre_at (k := s + 19) 1 q rfl rfl
    refine (reach_at (k := s + 20) 1 (seg_cmp0 (r := 15) (by decide)) rfl rfl hp2 (by omega) ((List.prefix_append _ _).trans q1)).trans fun m3 hp3 ⟨b1, b2, b3, b4, b5⟩ => ?_
    have q2 := pre_at (k := s + 20) 1 q1 rfl rfl
    have e15 : m3.reg 15 = readZ B.s.mem (cellA c.fs B.s.mem) 8 := by rw [b1, e2, g1, a1, e0, ← r2]; rfl
    have f3 : Fx [15, 16] m1 m3 := F (X := []) (fun r h1 h2 => by rw [b1, e2]; simp [A.put, upd, h1]) (by rw [b2, e2]; rfl)
    have g3 : m3.mem = m.mem := by rw [b3, e2]; exact g1
    have f3 : Fx [15, 16] m m3 := f1.trans f3 (fun _ h => h) (fun _ h => h)
    rw [show m2.reg 15 = m3.reg 15 by rw [b1], e15] at b5
    by_cases hz : readZ B.s.mem (cellA c.fs B.s.mem) 8 = 0
    · refine (reach_bcond (j := s + 21) (cc := 1) (off := 3) (dec_bcondTo (k := 3) (by decide) (by decide)) hp3 q2 (by rw [b5, hz]; rfl) (by omega)).trans fun m4 hp4 e4 => ?_
      have s4 := same_pc e4
      refine (reach_at (k := s + 23) 2 (seg_mm (d := 15) (lo := 0x40) (hi := 0x1000) (by decide) (by decide) (by decide)) rfl rfl hp4 (by omega) (pre_at (t := [eBcondTo 1 3]) 1 q2 rfl rfl)).mono fun m5 ⟨c1, c2, c3, c4⟩ => ?_
      refine ⟨f3.trans (F (X := []) (fun r h1 h2 => by rw [c1 r h1, e4]) (by rw [c3, e4])) (fun _ h => h) (fun _ h => h), by rw [c4, e4]; exact g3, ?_⟩
      rw [c2]; unfold rgnA; simp only [hz, if_true]; rfl
    · refine (reach_bcond (j := s + 23) (cc := 1) (off := 3) (dec_bcondTo (k := 3) (by decide) (by decide)) hp3 q2 (by rw [b5, beq_eq_false_iff_ne.mpr hz]; simp <;> omega) (by omega)).mono fun m4 e4 => ?_
      refine ⟨f3.trans (F (X := []) (fun r h1 h2 => by rw [e4]) (by rw [e4])) (fun _ h => h) (fun _ h => h), by rw [e4]; exact g3, ?_⟩
      rw [e4]; show m3.reg 15 = _; rw [e15]; unfold rgnA; simp only [if_neg hz]
  -- the mode
  have p0 : ([eMovz 16 0xFF8 0, eMovk 16 0x1000 1] ++ ([eLdur 2 15 16 0] ++ ([eSubsImm 31 15 0] ++ (eBcondTo 0 12 :: rgnT.drop 5)))) <+: code.drop s := hI
  have p1 := pre_at (k := s + 2) 2 p0 rfl rfl
  have p2 := pre_at (k := s + 3) 1 p1 rfl rfl
  have p3 := pre_at (k := s + 4) 1 p2 rfl rfl
  refine (reach_at (k := s + 2) 2 (seg_mm (d := 16) (lo := 0xFF8) (hi := 0x1000) (by decide) (by decide) (by decide)).tp rfl rfl hp (by omega) ((List.prefix_append _ _).trans p0)).trans fun m1 hp1 ⟨⟨a1, a2, a3, a4⟩, a5⟩ => ?_
  refine (reach_at (k := s + 3) 1 (seg_ldurS (sz := 2) (t := 15) (n := 16) (by decide) (by decide) (by decide)) rfl rfl hp1 (by omega) ((List.prefix_append _ _).trans p1)).trans fun m2 hp2 e2 => ?_
  refine (reach_at (k := s + 4) 1 (seg_cmp0 (r := 15) (by decide)).tp rfl rfl hp2 (by omega) ((List.prefix_append _ _).trans p2)).trans fun m3 hp3 ⟨⟨b1, b2, b3, b4, b5⟩, b6⟩ => ?_
  have e15 : m2.reg 15 = readZ B.s.mem modeA 4 := by
    rw [e2, ← r1]; simp only [A.put, upd, if_true]; rw [a4, a2]; congr 1
  have f3 : Fx [15, 16] m m3 := F (X := []) (fun r h1 h2 => by rw [b1, e2]; simp only [A.put, upd, if_neg h1]; exact a1 r h2) (by rw [b2, e2]; exact a3)
  have g3 : m3.mem = m.mem := by rw [b3, e2]; exact a4
  have t3 : m3.tp = c.fs := by rw [b6, e2]; exact a5.trans ht
  rw [e15] at b4
  by_cases hz : readZ B.s.mem modeA 4 = 0
  · refine (reach_bcond (j := s + 16) (cc := 0) (off := 12) (dec_bcondTo (k := 12) (by decide) (by decide)) hp3 p3 (by rw [b4, hz]; simp <;> omega) (by omega)).trans fun m4 hp4 e4 => ?_
    refine (reach_at (k := s + 18) 2 (seg_mm (d := 16) (lo := 0xF08) (hi := 0x1000) (by decide) (by decide) (by decide)) rfl rfl hp4 (by omega)
      ((List.prefix_append _ _).trans (pre_at (t := rgnT.take 16) (e := [eMovz 16 0xF08 0, eMovk 16 0x1000 1] ++ rgnT.drop 18) 16 hI rfl rfl))).trans fun m5 hp5 ⟨c1, c2, c3, c4⟩ => ?_
    refine last m5 hp5 (f3.trans (F (X := []) (fun r h1 h2 => by rw [c1 r h2, e4]) (by rw [c3, e4])) (fun _ h => h) (fun _ h => h)) (by rw [c4, e4]; exact g3) ?_
    rw [c2]; unfold cellA; rw [if_pos hz]; rfl
  · refine (reach_bcond (j := s + 5) (cc := 0) (off := 12) (dec_bcondTo (k := 12) (by decide) (by decide)) hp3 p3 (by rw [b4, beq_eq_false_iff_ne.mpr hz]; simp <;> omega) (by omega)).trans fun m4 hp4 e4 => ?_
    have o3 := hO (c.fs + cpuA, 8) (by unfold clampRds; rw [if_neg hz]; simp)
    have o4 := hO (readZ B.s.mem (c.fs + cpuA) 8 + 16, 8) (by unfold clampRds; rw [if_neg hz]; simp)
    have r3 := hA.readO (a := c.fs + cpuA) (w := 8) o3
    have r4 := hA.readO (a := readZ B.s.mem (c.fs + cpuA) 8 + 16) (w := 8) o4
    have g4 : m4.mem = m.mem := by rw [e4]; exact g3
    have t4 : m4.tp = c.fs := by rw [e4]; exact t3
    have s1 : Seg [eMrsTp 16, eAddReg 15 15 16] (fun m m' => (∀ r, r ≠ 15 → r ≠ 16 → m'.reg r = m.reg r) ∧ m'.reg 15 = m.reg 15 + m.tp ∧ m'.sp = m.sp ∧ m'.mem = m.mem) :=
      (seg_cons (dec_mrsTp (t := 16) (by decide)) <| seg_w (dec_addReg (d := 15) (n := 15) (m := 16) (by decide) (by decide) (by decide))).mono fun m m' h => by
        rw [ex_mrsTp (by decide), ex_addR (by decide)] at h; subst h
        exact ⟨fun r h1 h2 => by simp [A.put, upd, h1, h2], by simp [A.put, upd, A.rz], rfl, rfl⟩
    have s2 : Seg [eLsl 15 15 2] (fun m m' => m' = m.put 15 (m.reg 15 <<< (2 : UInt64))) :=
      (seg_w (dec_lsl (d := 15) (n := 15) (k := 2) (by decide) (by decide) (by decide) (by decide))).mono fun m m' h => by rw [ex_lsl (by decide)] at h; exact h
    have s3 : Seg [eAddReg 16 16 15] (fun m m' => m' = m.put 16 (m.reg 16 + m.reg 15)) :=
      (seg_w (dec_addReg (d := 16) (n := 16) (m := 15) (by decide) (by decide) (by decide))).mono fun m m' h => by rw [ex_addR (by decide)] at h; exact h
    have S := (seg_mm (d := 15) (lo := 0xFFE8) (hi := 0x1000) (by decide) (by decide) (by decide)).tp.seq <| s1.seq <|
      (seg_ldr (t := 15) (n := 15) (off := 0) (by decide) (by decide) (by decide) (by decide)).seq <|
      (seg_ldr (t := 15) (n := 15) (off := 16) (by decide) (by decide) (by decide) (by decide)).seq <| s2.seq <|
      (seg_mm (d := 16) (lo := 0xF08) (hi := 0x1000) (by decide) (by decide) (by decide)).seq s3
    refine (reach_at (k := s + 15) 10 S rfl rfl hp4 (by omega)
      ((List.prefix_append _ _).trans (pre_at (t := rgnT.take 5) (e := (rgnT.drop 5).take 10 ++ rgnT.drop 15) 5 hI rfl rfl))).trans fun m9 hp9 h => ?_
    obtain ⟨n1, ⟨⟨c1, c2, c3, c4⟩, c5⟩, n2, ⟨d1, d2, d3, d4⟩, n3, k3, n4, k4, n5, k5, n6, ⟨x1, x2, x3, x4⟩, k6⟩ := h
    have v2 : n2.reg 15 = c.fs + cpuA := by
      rw [d2, c2, c5, t4, UInt64.add_comm]; congr 1
    have v3 : n3.reg 15 = readZ B.s.mem (c.fs + cpuA) 8 := by
      rw [k3, ← r3]; simp only [A.put, upd, if_true]; rw [v2, d4, c4, g4, e0]
    have w3 : n3.mem = m.mem := by rw [k3]; exact d4.trans (c4.trans g4)
    have v4 : n4.reg 15 = readZ B.s.mem (readZ B.s.mem (c.fs + cpuA) 8 + 16) 8 := by
      rw [k4, ← r4]; simp only [A.put, upd, if_true]; rw [v3, w3]; rfl
    have v5 : n5.reg 15 = readZ B.s.mem (readZ B.s.mem (c.fs + cpuA) 8 + 16) 8 <<< (2 : UInt64) := by
      rw [k5]; simp only [A.put, upd, if_true]; rw [v4]
    have f9 : Fx [15, 16] m4 m9 := by
      refine F (X := []) (fun r h1 h2 => ?_) ?_
      · rw [k6]; simp only [A.put, upd, if_neg h2]
        rw [x1 r h2, k5]; simp only [A.put, upd, if_neg h1]
        rw [k4]; simp only [A.put, upd, if_neg h1]
        rw [k3]; simp only [A.put, upd, if_neg h1]
        rw [d1 r h1 h2, c1 r h1]
      · rw [k6]; show n6.sp = _; rw [x3, k5]; show n4.sp = _; rw [k4]; show n3.sp = _; rw [k3]; show n2.sp = _; rw [d3, c3]
    have g9 : m9.mem = m.mem := by
      rw [k6]; show n6.mem = _; rw [x4, k5]; show n4.mem = _; rw [k4]; exact w3
    have v9 : m9.reg 16 = cellA c.fs B.s.mem := by
      rw [k6]; simp only [A.put, upd, if_true]
      rw [x2, x1 15 (by decide), v5]; unfold cellA; rw [if_neg hz]; rfl
    refine (reach_b (k := 3) (by decide) rfl hp9 (by omega) (pre_at (t := rgnT.take 15) (e := eBTo 3 :: rgnT.drop 16) 15 hI rfl rfl)).trans fun m10 hp10 e10 => ?_
    refine last m10 hp10 ((f3.trans (F (X := []) (b := m4) (fun r _ _ => by rw [e4]) (by rw [e4])) (fun _ h => h) (fun _ h => h)).trans
      (f9.trans (F (X := []) (b := m10) (fun r _ _ => by rw [e10]) (by rw [e10])) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (by rw [e10]; exact g9) (by rw [e10]; exact v9)

/-- The clamp, and back behind the branch. -/
theorem clamp_last {s : Nat} {Z code : List UInt32}
    (hI : ([eSubsImm 31 25 0, eBcondTo 0 27] ++ (rgnT ++ ([eLsl 16 25 1, eStr 16 15 0x38, eMovz 25 0 0] ++ Z))) <+: code.drop s) : Z <+: code.drop (s + 28) :=
  pre_at (k := s + 28) 3 (pre_at (k := s + 25) 23 (pre_at (k := s + 2) 2 hI rfl rfl) rfl rfl) rfl rfl

theorem clamp_in {s : Nat} {Z : List UInt32} (hA : ARep c K B m) (k18 : K 18 = false) (ht : m.tp = c.fs)
    (hO : B.s.reg 18 ≠ 0 → (∀ p ∈ clampRds c.fs B.s.mem, ∀ i : Nat, i < p.2 → c.O (p.1 + i.toUInt64)) ∧ ∀ i : Nat, i < 8 → c.O (limA c.fs B.s.mem + i.toUInt64))
    (hI : ([eSubsImm 31 25 0, eBcondTo 0 27] ++ (rgnT ++ ([eLsl 16 25 1, eStr 16 15 0x38, eMovz 25 0 0] ++ Z))) <+: code.drop s) (hb : base + 4 * (s + 29) < 2 ^ 64)
    (hp : m.pc.toNat = base + 4 * s) :
    Reach code base (s + 28) m (ARep c K { B with s := clampS c.fs B.s }) := by
  have r25 : m.reg 25 = B.s.reg 18 := hA.regs 18 (by decide) k18
  have p0 : ([eSubsImm 31 25 0] ++ (eBcondTo 0 27 :: (rgnT ++ ([eLsl 16 25 1, eStr 16 15 0x38, eMovz 25 0 0] ++ Z)))) <+: code.drop s := hI
  have p1 := pre_at (k := s + 1) 1 p0 rfl rfl
  have p2 : (rgnT ++ ([eLsl 16 25 1, eStr 16 15 0x38, eMovz 25 0 0] ++ Z)) <+: code.drop (s + 2) := pre_at (t := [eBcondTo 0 27]) 1 p1 rfl rfl
  have p3 := pre_at (k := s + 25) 23 p2 rfl rfl
  refine (reach_at (k := s + 1) 1 (seg_cmp0 (r := 25) (by decide)).tp rfl rfl hp (by omega) ((List.prefix_append _ _).trans p0)).trans fun m1 hp1 ⟨⟨a1, a2, a3, a4, _⟩, a5⟩ => ?_
  rw [r25] at a4
  have back : ∀ {B' : Act} {m' : A}, m'.pc.toNat = base + 4 * (s + 28) → ARep c K B' m' → Reach code base (s + 28) m' (ARep c K B') := fun h1 h2 => .here h1 h2
  by_cases hz : B.s.reg 18 = 0
  · refine (reach_bcond (j := s + 28) (cc := 0) (off := 27) (dec_bcondTo (k := 27) (by decide) (by decide)) hp1 p1 (by rw [a4, hz]; simp <;> omega) (by omega)).trans fun m2 hp2 e2 => ?_
    refine back hp2 ?_
    have : clampS c.fs B.s = B.s.clobber := by unfold clampS; rw [if_pos hz]
    rw [this]
    exact hA.same (fun r _ => by rw [e2]; show m1.reg r = _; rw [a1]) (by rw [e2]; exact a2) (by rw [e2]; exact a3) (flagsOk_none _ rfl rfl) rfl rfl
  · obtain ⟨o1, o2⟩ := hO hz
    refine (reach_bcond (j := s + 2) (cc := 0) (off := 27) (dec_bcondTo (k := 27) (by decide) (by decide)) hp1 p1 (by rw [a4, beq_eq_false_iff_ne.mpr hz]; simp <;> omega) (by omega)).trans fun m2 hp2 e2 => ?_
    have A2 : ARep c K { B with s := B.s.clobber } m2 :=
      hA.same (fun r _ => by rw [e2]; show m1.reg r = _; rw [a1]) (by rw [e2]; exact a2) (by rw [e2]; exact a3) (flagsOk_none _ rfl rfl) rfl rfl
    refine (rgn_ok A2 (by rw [e2]; exact a5.trans ht) o1 ((List.prefix_append _ _).trans p2) (by omega) hp2).trans fun m3 hp3 ⟨b1, b2, b3⟩ => ?_
    have S : Seg [eLsl 16 25 1, eStr 16 15 0x38, eMovz 25 0 0] (fun m m' => (∀ r, r ≠ 16 → r ≠ 25 → m'.reg r = m.reg r) ∧ m'.reg 25 = 0 ∧ m'.sp = m.sp ∧
        m'.mem = writeN m.mem (m.reg 15 + 0x38) (m.reg 25 <<< (1 : UInt64)) 8) :=
      (seg_cons (dec_lsl (d := 16) (n := 25) (k := 1) (by decide) (by decide) (by decide) (by decide)) <|
        seg_cons (dec_str (t := 16) (n := 15) (off := 0x38) (by decide) (by decide) (by decide) (by decide)) <|
        seg_w (dec_movz (d := 25) (i := 0) (hw := 0) (by decide) (by decide) (by decide))).mono fun m m' h => by
          rw [ex_lsl (by decide), ex_str' (by decide) (by decide), ex_movz (by decide)] at h; subst h
          exact ⟨fun r h1 h2 => by simp [A.put, A.st, upd, h1, h2], by simp [A.put, A.st, upd], rfl, by rw [writeN_8]; simp only [A.put, A.st, upd, A.rz]; rfl⟩
    refine (reach_at (k := s + 28) 3 S rfl rfl hp3 (by omega) ((List.prefix_append _ _).trans p3)).trans fun m4 hp4 ⟨c1, c2, c3, c4⟩ => back hp4 ?_
    have q25 : m3.reg 25 = B.s.reg 18 := by rw [b1.1 25 (by decide), e2]; show m1.reg 25 = _; rw [a1, r25]
    rw [b3, q25] at c4
    -- the store, then VL
    let mS : A := { m4 with reg := upd m4.reg 25 (B.s.reg 18) }
    have live : ∀ r, Live r → r ≠ 25 → m4.reg r = m2.reg r := fun r hr h25 => by
      obtain ⟨_, _, _, h16, h17⟩ := lf hr
      by_cases h15 : r = 15
      · subst h15; exact absurd hr (by unfold Live; decide)
      · rw [c1 r h16 h25, b1.1 r (by simp [h15, h16])]
    have A3 : ARep c K { B with s := ⟨B.s.reg, none, none, writeN B.s.mem (limA c.fs B.s.mem) (B.s.reg 18 <<< (1 : UInt64)) 8⟩ } mS := by
      refine A2.store (m' := mS) (s' := ⟨B.s.reg, none, none, writeN B.s.mem (limA c.fs B.s.mem) (B.s.reg 18 <<< (1 : UInt64)) 8⟩) (a := limA c.fs B.s.mem) (v := B.s.reg 18 <<< (1 : UInt64)) (w := 8) o2 (fun r hr => ?_) (c3.trans b1.2) ?_ (flagsOk_none _ rfl rfl) rfl rfl
      · show upd m4.reg 25 _ r = _
        by_cases h25 : r = 25
        · subst h25; simp only [upd, if_true]; rw [← q25]; exact b1.1 25 (by decide)
        · simp only [upd, if_neg h25]; exact live r hr h25
      · show m4.mem = _; rw [c4, b2]; rfl
    have A4 := A3.wrh (m' := m4) (d := 18) (w := 0) (s' := ⟨upd B.s.reg 18 0, none, none, writeN B.s.mem (limA c.fs B.s.mem) (B.s.reg 18 <<< (1 : UInt64)) 8⟩) (by decide)
      ⟨fun r _ hd => by
        have h25 : r ≠ 25 := fun h => hd (by subst h; rfl)
        show _ = upd m4.reg 25 _ r; simp [upd, h25], rfl, fun p hp => (by cases hp; exact ⟨c2, rfl⟩), nofun⟩ (flagsOk_none _ rfl rfl) rfl rfl
    have : clampS c.fs B.s = ⟨upd B.s.reg 18 0, none, none, writeN B.s.mem (limA c.fs B.s.mem) (B.s.reg 18 <<< (1 : UInt64)) 8⟩ := by unfold clampS; rw [if_neg hz]
    rw [this]
    refine A4.mono fun v hv hk => ?_
    by_cases h18 : v = 18
    · subst h18; rfl
    · exact kill_keep hk h18 (by show v ≠ 99; unfold okReg at hv; omega)

theorem clamp_ok {s t : Nat} {k : Int} (hA : ARep c K B m) (k18 : K 18 = false) (ht : m.tp = c.fs)
    (hO : B.s.reg 18 ≠ 0 → (∀ p ∈ clampRds c.fs B.s.mem, ∀ i : Nat, i < p.2 → c.O (p.1 + i.toUInt64)) ∧ ∀ i : Nat, i < 8 → c.O (limA c.fs B.s.mem + i.toUInt64))
    (hI : clampT k <+: code.drop s) (hb : base + 4 * (s + 29) < 2 ^ 64) (hp : m.pc.toNat = base + 4 * s)
    (hk : -2 ^ 25 ≤ k ∧ k < 2 ^ 25) (hj : ((s + 28 : Nat) : Int) + k = t) (hbt : base + 4 * t < 2 ^ 64) :
    Reach code base t m (ARep c K { B with s := clampS c.fs B.s }) :=
  (clamp_in hA k18 ht hO hI hb hp).trans fun m1 h1 A1 =>
    (reach_1 (j := t) (dec_b26 hk.1 hk.2) h1 (clamp_last hI) (pc_off h1 hj hbt)).mono fun m2 e => by rw [e]; exact A1.pc _

end A64proof
