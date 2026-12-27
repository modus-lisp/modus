import A64proof.Proofs.LaneWords
import A64proof.Proofs.Box
import A64proof.Proofs.Ext

/-!
# Singles and lanes, proved

`emitLane_impl`: the words of a `LaneOp` do what `stepLane` says.
-/
namespace A64proof
open Mvmproof

variable [Loc]
variable {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A}

def LaneI (o : LaneOp) (m m' : A) : Prop := ∀ (c : Ctx) (K : Nat → Bool) (B B' : Act), ARep c K B m → FpOk B.fp m.q → (∀ v ∈ o.uses, K v = false) →
  (∀ p ∈ o.spans B.s, ∀ i : Nat, i < p.2 → c.O (p.1 + i.toUInt64)) → stepLane B o = some B' → ARep c K B' m' ∧ FpOk B'.fp m'.q

theorem seg_ensure11 {v : Nat} (hv : okReg v) : Seg (ensureSrc v 11).1 (fun m m' => m'.reg (ensureSrc v 11).2 = vget m v ∧
    (∀ r, r ≠ 11 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp) := by
  unfold ensureSrc
  cases hp : phys v with
  | some p => simp only; exact seg_nil.mono fun m m' h => by subst h; simp [vget, hp]
  | none =>
    simp only
    have hoff : slotOff v < 32768 ∧ slotOff v % 8 = 0 := Loc.off (phys_none hv hp)
    refine (seg_w (dec_ldr (by omega) (by decide) hoff.1 hoff.2)).mono fun m m' h => ?_
    subst h; rw [ex_ldr (by omega) (by decide)]
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp [A.put, upd, vget, hp, vslot]
    · intro r hr; simp [A.put, upd, hr]

/-- A lane's address, 7 under it, in x9 or x10. -/
def AddrR (t a i k : Nat) (m m' : A) : Prop :=
  m'.reg t = vget m a + (vget m i <<< k.toUInt64) ∧ (∀ r, r ≠ t → r ≠ 16 → r ≠ 17 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp

theorem seg_addr {t a i k : Nat} (ht : t < 31) (ha : okReg a) (hi : okReg i) (h0 : 0 < k) (hk : k < 64) :
    Seg (((ensureSrc a 16).1 ++ (ensureSrc i 17).1) ++ [eAddLsl t (ensureSrc a 16).2 (ensureSrc i 17).2 k]) (AddrR t a i k) := by
  obtain ⟨p1, _, _⟩ := ens_ne a (Or.inl rfl)
  obtain ⟨q1, _, _⟩ := ens_ne i (Or.inr rfl)
  refine ((seg_two ha hi (Or.inl ⟨rfl, rfl⟩)).seq (seg_w (dec_addLsl (by omega) (by omega) (by omega) h0 hk))).mono ?_
  rintro m m' ⟨m1, ⟨a1, a2, a3, a4, a5, _⟩, e⟩
  rw [ex_addlsl ht p1 q1, a1, a2] at e; subst e
  exact ⟨by simp [A.put, upd], fun r h h1 h2 => by simp [A.put, upd, h, a3 r h1 h2], a4, a5⟩

theorem laneStore {t a i s k w : Nat} {big : Bool} (hf : IsF (eSturF big (vf s) t) (.stur big (vf s) t 7)) (hw : w = if big then 8 else 4)
    (ht : t = 10) (ha : okReg a) (hi : okReg i) (h0 : 0 < k) (hk : k < 64) :
    SegF ((((ensureSrc a 16).1 ++ (ensureSrc i 17).1) ++ [eAddLsl t (ensureSrc a 16).2 (ensureSrc i 17).2 k]) ++ [eSturF big (vf s) t]) (fun m m' =>
      (∀ r, Live r → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = writeN m.mem (vget m a + (vget m i <<< k.toUInt64) + 7) (m.q (vf s)).lo w ∧ m'.q = m.q) := by
  subst ht
  refine ((seg_addr (by decide) ha hi h0 hk).toF.seq (segF_w hf)).mono fun m m' ⟨m1, ⟨⟨a1, a2, a3, a4⟩, aq⟩, e⟩ => ?_
  subst e
  refine ⟨fun r hr => ?_, a4, ?_, aq⟩
  · have := lf hr; exact a2 r this.2.1 this.2.2.2.1 this.2.2.2.2
  · show writeN m1.mem (m1.rs 10 + UInt64.ofInt 7) (m1.q (vf s)).lo _ = _
    rw [aq, a3, hw]; show writeN m.mem (m1.reg 10 + 7) _ _ = _; rw [a1]

theorem ARep.lane (h : ARep c K B m) {a v : UInt64} {w : Nat} (hO : ∀ i : Nat, i < w → c.O (a + i.toUInt64))
    (hr : ∀ r, Live r → m'.reg r = m.reg r) (hsp : m'.sp = m.sp) (hm : m'.mem = writeN m.mem a v w) :
    ARep c K { B with s := { B.s.clobber with mem := writeN B.s.mem a v w } } m' :=
  h.store hO hr hsp hm (flagsOk_none _ rfl rfl) rfl rfl

/-- **The words of each do what `stepLane` says.** -/
theorem emitLane_impl {o : LaneOp} (ho : o.ok) : SegF (emitLane o) (LaneI o) := by
  cases o with
  | unboxS d v =>
    refine ((seg_box ho.2).toF.seq ((segF_w f_movDX0).seq (segF_w (f_cvtSD d ho.1)))).mono
      fun m m' ⟨m1, ⟨⟨a1, a2, a3, a4⟩, aq⟩, m2, e, e'⟩ c K B B' hA hq hu hO hst => ?_
    subst e e'; cases hst
    refine hA.wrf hq ho.1 ⟨fun r hr => a2 r (live_free hr).1 (live_free hr).2.1 (live_free hr).2.2.1, a4, a3, ?_,
      fun r hr h0 => (setV_ne hr).trans ((setV_ne h0).trans (by rw [aq]))⟩
    show ((A.setV _ (vf d) _).q (vf d)).lo = _
    rw [setV_at]; show dToS ((m1.setV 0 _).q 0).lo = _
    rw [setV_at]; show dToS (m1.reg 9) = _
    rw [a1, box_bits hA ho.2 (hu v (by simp [LaneOp.uses])) (hO (B.s.reg v + 7, 32) (.head _))]
  | loadD d a i =>
    refine ((seg_addr (t := 9) (k := 2) (by decide) ho.2.1 ho.2.2 (by decide) (by decide)).toF.seq (segF_w (f_ldurD d ho.1))).mono
      fun m m' ⟨m1, ⟨⟨a1, a2, a3, a4⟩, aq⟩, e⟩ c K B B' hA hq hu hO hst => ?_
    subst e; cases hst
    refine hA.wrf hq ho.1 ⟨fun r hr => a2 r (live_free hr).1 (live_free hr).2.2.1 (live_free hr).2.2.2, a4, a3, ?_,
      fun r hr h0 => (setV_ne hr).trans (by rw [aq])⟩
    show ((A.setV _ (vf d) _).q (vf d)).lo = _
    rw [setV_at]; show readZ m1.mem (m1.reg 9 + 7) 8 = _
    rw [a1, a3, hA.regs a ho.2.1 (hu a (by simp [LaneOp.uses])), hA.regs i ho.2.2 (hu i (by simp [LaneOp.uses]))]
    exact hA.readO (a := f64a B.s a i) (w := 8) (hO (f64a B.s a i, 8) (.head _))
  | storeD a i s =>
    refine (laneStore (k := 2) (w := 8) (f_sturD s ho.1) rfl rfl ho.2.1 ho.2.2 (by decide) (by decide)).mono
      fun m m' ⟨a1, a2, a3, a4⟩ c K B B' hA hq hu hO hst => ?_
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hst
    rw [hA.regs a ho.2.1 (hu a (by simp [LaneOp.uses])), hA.regs i ho.2.2 (hu i (by simp [LaneOp.uses])), hq s x ho.1 hx] at a3
    exact ⟨hA.lane (hO (f64a B.s a i, 8) (.head _)) a1 a2 a3, by rw [a4]; exact hq⟩
  | storeS a i s =>
    refine (laneStore (k := 1) (w := 4) (f_sturS s ho.1) rfl rfl ho.2.1 ho.2.2 (by decide) (by decide)).mono
      fun m m' ⟨a1, a2, a3, a4⟩ c K B B' hA hq hu hO hst => ?_
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hst
    rw [hA.regs a ho.2.1 (hu a (by simp [LaneOp.uses])), hA.regs i ho.2.2 (hu i (by simp [LaneOp.uses])), hq s x ho.1 hx] at a3
    exact ⟨hA.lane (hO (f32a B.s a i, 4) (.head _)) a1 a2 a3, by rw [a4]; exact hq⟩
  | f32store a i v =>
    obtain ⟨hv, ha, hi⟩ := ho
    obtain ⟨p1, p2, p3⟩ := ens_ne a (Or.inl rfl)
    obtain ⟨q1, q2, q3⟩ := ens_ne i (Or.inr rfl)
    have oa := ens_out a (Or.inl rfl); have oi := ens_out i (Or.inr rfl)
    have r1 : (ensureSrc v 11).2 < 31 ∧ (ensureSrc v 11).2 ≠ 9 ∧ (ensureSrc v 11).2 ≠ 10 := by
      rcases ensure_reg v 11 with e | e
      · rw [e]; decide
      · have := phys_live e; unfold Live at this; omega
    refine (((seg_two ha hi (Or.inl ⟨rfl, rfl⟩)).seq ((seg_ensure11 hv).seq (seg_bits r1.1 r1.2.1 r1.2.2))).toF.seq
      (((segF_w f_movDX0).seq ((segF_w f_cvtSD0).seq (segF_w f_movWS11))).seq
      (seg_cons (dec_addLsl (d := 10) (n := (ensureSrc a 16).2) (m := (ensureSrc i 17).2) (k := 1) (by decide) (by omega) (by omega) (by decide) (by decide)) <|
        seg_w (dec_stur (sz := 2) (t := 11) (n := 10) (o := 7) (by decide) (by decide) (by decide) (by decide))).toF)).mono ?_
    rintro m m' ⟨m3, ⟨⟨m1, h2, m2, ⟨b1, b2, b3, b4⟩, c1, c2, c3, c4⟩, cq⟩, m6, ⟨m4, e4, m5, e5, e6⟩, e, _⟩ c K B B' hA hq hu hO hst
    cases hst
    obtain ⟨ra, ri⟩ := two_regs h2 hA ha hi (hu a (by simp [LaneOp.uses])) (hu i (by simp [LaneOp.uses]))
    obtain ⟨_, _, a3, a4, a5, _⟩ := h2
    -- what the float words leave
    have r6 : ∀ r, r ≠ 11 → m6.reg r = m3.reg r := fun r h => by
      rw [e6]; show upd m5.reg 11 _ r = _; simp only [upd, if_neg h]; rw [e5, e4]; rfl
    have r11 : m6.reg 11 = dToS (m3.reg 9) &&& 0xFFFFFFFF := by
      rw [e6]; show upd m5.reg 11 _ 11 = _; simp only [upd, if_true]
      rw [e5]; show ((m4.setV 0 _).q 0).lo &&& _ = _
      rw [setV_at]; show dToS (m4.q 0).lo &&& _ = _
      rw [e4]; show dToS ((m3.setV 0 _).q 0).lo &&& _ = _
      rw [setV_at]; rfl
    have mem6 : m6.mem = m3.mem := by rw [e6, e5, e4]; rfl
    have sp6 : m6.sp = m3.sp := by rw [e6, e5, e4]; rfl
    have q6 : ∀ f, m6.q (vf f) = m.q (vf f) := fun f => by
      rw [e6]; show m5.q (vf f) = _; rw [e5]; refine (setV_ne (vf0 f)).trans ?_
      rw [e4]; refine (setV_ne (vf0 f)).trans ?_; rw [cq]
    have keep : ∀ r, ¬ (9 ≤ r ∧ r ≤ 11) → m6.reg r = m1.reg r := fun r h => by
      rw [r6 r (by omega), c2 r (by omega) (by omega), b2 r (by omega)]
    have x9 : m3.reg 9 = fbits B.s.mem (B.s.reg v) := by
      have hv' : vget m1 v = vget m v := vget_congr a4 (a3 29 (by decide) (by decide)) fun p hp' => a3 p (phys_ok hp').2.1 (phys_ok hp').2.2.1
      rw [c1, b1, b3, a4, hv']
      exact box_bits hA hv (hu v (by simp [LaneOp.uses])) (hO (B.s.reg v + 7, 32) (.tail _ (.head _)))
    rw [ex_addlsl (by decide) p1 q1, ex_stur (by decide) (by decide), keep _ (by omega), keep _ (by omega), ra, ri] at e
    subst e
    refine ⟨hA.lane (hO (f32a B.s a i, 4) (.head _)) (fun r hr => ?_) ?_ ?_, fun f x hf hx => ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := lf hr
      show upd m6.reg 10 _ r = _; simp only [upd, if_neg h2]
      rw [keep r (by omega)]; exact a3 r h4 h5
    · show m6.sp = _; rw [sp6, c4, b4, a5]
    · show writeN m6.mem (upd m6.reg 10 (B.s.reg a + (B.s.reg i <<< (1 : Nat).toUInt64)) 10 + UInt64.ofInt 7) (upd m6.reg 10 (B.s.reg a + (B.s.reg i <<< (1 : Nat).toUInt64)) 11) 4 = _
      simp only [upd, if_true, if_neg (show ¬ (11 : Nat) = 10 by decide)]
      rw [r11, x9, dToS_low, mem6, c3, b3, a4]; rfl
    · show (m6.q (vf f)).lo = x
      rw [q6]; exact hq f x hf hx

theorem stepLane_same {B B' : Act} {o : LaneOp} (h : stepLane B o = some B') :
    (B'.hd = B.hd ∧ B'.hd0 = B.hd0 ∧ B'.w = B.w) ∧ B'.s.reg = B.s.reg ∧ B'.slot = B.slot := by
  cases o <;> simp only [stepLane] at h
  case storeD => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  case storeS => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  all_goals cases h; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

theorem CInv.lane {C : Cache} {B B' : Act} {K : Nat → Bool} {o : LaneOp} (h : CInv C B K) (hs : stepLane B o = some B') : CInv C B' K := by
  obtain ⟨_, k1, k2⟩ := stepLane_same hs
  intro e he x hx
  rw [k2] at hx
  obtain ⟨h1, h2⟩ := h e he x hx
  exact ⟨h1, by rw [k1]; exact h2⟩

end A64proof
