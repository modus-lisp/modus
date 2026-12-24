import A64proof.Proofs.BoxWords
import A64proof.Proofs.Fp
import A64proof.Proofs.Lift
import Mvmproof.Proofs.FpBox

/-!
# New boxes, proved

`box_ok`: the words of a `BOp`, the site's branch linked, do what `stepB` says.
-/
namespace A64proof
open Mvmproof

/-! ## The object -/

variable [Loc]

theorem write64_out (g : Nat → UInt8) (a w x : UInt64) (h : 8 ≤ (x - a).toNat) : write64 g a w x.toNat = g x.toNat := by
  rw [← writeN_8]; unfold writeN; rw [if_neg]
  rintro ⟨h1, -⟩; rw [UInt64.ofNat_toNat] at h1; omega

theorem bput_out {o : BOp} {g : Nat → UInt8} {a w x : UInt64} (h : o.size ≤ (x - a).toNat) : o.put g a w x.toNat = g x.toNat := by
  have h8 : 16 ≤ (x - a).toNat → 8 ≤ (x - (a + 8)).toNat := fun h => by
    simp only [toNat_sub, toNat_add] at *
    rw [show (8 : UInt64).toNat = 8 from rfl]
    have := x.toNat_lt; have := a.toNat_lt; omega
  cases o with
  | sap d v =>
    have h : 16 ≤ (x - a).toNat := h
    exact (write64_out _ _ _ _ (h8 h)).trans (write64_out _ _ _ _ (by omega))
  | _ => exact boxMem_other _ _ _ h

theorem bput_congr {o : BOp} {g g' : Nat → UInt8} {a w x : UInt64} (h : g x.toNat = g' x.toNat) :
    o.put g a w x.toNat = o.put g' a w x.toNat := by
  cases o with
  | sap d v => exact write64_agree _ _ (write64_agree _ _ h)
  | _ => exact boxMem_congr _ _ h

variable {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A}

/-- An object made at VA, `M` being the machine's memory with it and the marks, `N` the program's. -/
theorem ARep.alloc (h : ARep c K B m) {d sz : Nat} {M N : Nat → UInt8} (hd : okReg d) (hd17 : d ≠ 17) (h17 : K 17 = false)
    (hR : AllocR d 9 (UInt64.ofNat sz) M m m') (hN : ∀ x : UInt64, c.O x → M x.toNat = N x.toNat)
    (hM : ∀ x : UInt64, ¬ c.O x → ¬ c.C x → M x.toNat = m.mem x.toNat) :
    ARep c (kill K d) { B with s := { B.s.alloc d (B.s.reg 17 + 9) sz with mem := N } } m' := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hR
  have e17 : m.reg 24 = B.s.reg 17 := h.regs 17 (by decide) h17
  rw [e17] at a3 a4 a5
  have hdr := dreg_ok d
  have nk : ∀ r, r = 18 ∨ 27 ≤ r ∧ r ≤ 29 → m'.reg r = m.reg r := fun r hr =>
    a1 r (by omega) (by omega) fun e => hdr.2.2 (e ▸ by unfold keep; omega)
  have e29 := nk 29 (by decide)
  have hmm : ∀ x, Out m x → m'.mem x.toNat = M x.toNat := fun x hx => by
    cases hq : phys d with
    | some p => rw [(a4 p hq).2]
    | none =>
      rw [a5 hq]
      rcases phys_none hd hq with e | e <;> rw [e]
      · exact write64_other _ _ _ x hx.1
      · exact write64_other _ _ _ x hx.2
  have hslot : ∀ x, ¬ Out m x → M x.toNat = m.mem x.toNat := fun x hx =>
    hM x (fun ho => hx (h.outO ho.1)) fun hc => hx (h.gcOk.2.1 x hc).1
  refine h.finish (fun v hv' hkv => ?_) (flagsOk_none _ rfl rfl) nk a2 (fun x hx => (hmm x (h.outO hx.1)).trans (hN x hx))
    (fun x h1 h2 hx => (hmm x hx).trans (hM x (h.stackNotO h1 h2) fun hc => ?_))
    (fun x hx => (hmm x (h.cfgOut hx)).trans (hM x (h.cfgNotO hx) fun hc => (h.env.bitsT x hc).2 hx))
  · show _ = upd (upd B.s.reg d _) 17 _ v
    by_cases h1 : v = 17
    · subst h1; show m'.reg 24 = _; rw [a3]; simp [upd]
    by_cases h2 : v = d
    · subst h2
      simp only [upd, if_neg h1, if_true]
      unfold vget
      cases hq : phys v with
      | some p => exact (a4 p hq).1
      | none => simp only; rw [vslot_eq e29, a5 hq]; exact read64_write64 _ _ _
    · simp only [upd, if_neg h1, if_neg h2]
      unfold kill at hkv; rw [if_neg h2] at hkv
      by_cases h3 : v = other d
      · rw [if_pos h3] at hkv; cases hkv
      rw [if_neg h3] at hkv
      rw [← h.regs v hv' hkv]
      unfold vget
      cases hph : phys v with
      | some p =>
        have q := phys_ok hph; have q2 := q.2.2.2; unfold keep at q2
        refine a1 p (by omega) ?_ ?_
        · intro e; subst e
          rcases phys_inj (show phys 17 = some 24 from rfl) hph with e | e
          · exact h1 e.symm
          · have : other 17 = 99 := rfl
            unfold okReg at hv'; omega
        · intro e
          unfold dreg at e
          cases hq : phys d with
          | none => rw [hq] at e; exact q.2.1 e
          | some p' =>
            rw [hq] at e; simp only [Option.getD_some] at e; subst e
            rcases phys_inj hq hph with e | e
            · exact h2 e.symm
            · exact h3 e
      | none =>
        simp only
        rw [vslot_eq e29]
        have h14 := phys_none hv' hph
        have rM : read64 M (vslot m v) = read64 m.mem (vslot m v) := read64_agree fun j hj => hslot _ fun h => by
          have e : (vslot m v + j.toUInt64 - vslot m v).toNat = j := by
            rw [add_sub_left']; show (UInt64.ofNat j).toNat = j; rw [UInt64.toNat_ofNat']; omega
          rcases h14 with rfl | rfl
          · have := h.1; omega
          · have := h.2; omega
        cases hq : phys d with
        | some p => rw [(a4 p hq).2, rM]
        | none =>
          rw [a5 hq, read64_write64_dj _ _ ?_, rM]
          have hd14 := phys_none hd hq
          rcases h14 with rfl | rfl <;> rcases hd14 with e | e <;> rw [e]
          · exact absurd e.symm h2
          · exact (slot_dj m).symm
          · exact slot_dj m
          · exact absurd e.symm h2
  · have := h.env.apart x (h.env.bitsT x hc).1; have := h.low; omega

/-! ## The words after the mark -/

/-- One chunk's store. -/
theorem seg_chunk {k o : Nat} {w : UInt64} (hk : k < 64) (hk0 : 0 < k) (ho : o ≤ 255) (p : UInt64)
    (hw : ∀ x : UInt64, x <<< k.toUInt64 >>> 48 <<< 1 = part x p) (hw' : UInt64.ofNat o = w) :
    Seg [eLsl 10 9 k, eLsr 10 10 48, eLsl 10 10 1, eStur 3 10 24 o] (fun m m' => (∀ r, r ≠ 10 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
      m'.mem = write64 m.mem (m.reg 24 + w) (part (m.reg 9) p)) := by
  refine (seg_cons (dec_lsl (by decide) (by decide) hk0 hk) <| seg_cons (dec_lsr (by decide) (by decide) (by decide)) <|
    seg_cons (dec_lsl (by decide) (by decide) (by decide) (by decide)) <|
    seg_w (dec_stur (by decide) (by decide) (by decide) (by omega))).mono fun m m' h => ?_
  rw [ex_lsl (by decide), ex_lsr (by decide), ex_lsl (by decide), ex_stur (by decide) (by decide), sext_lt ho, hw'] at h; subst h
  refine ⟨fun r h => by simp [A.put, upd, h], rfl, ?_⟩
  simp only [A.put, A.rz, upd, if_true, if_neg (show ¬ (9 : Nat) = 31 by decide), if_neg (show ¬ (10 : Nat) = 31 by decide), if_neg (show ¬ (24 : Nat) = 10 by decide)]
  rw [← hw]; rfl

theorem seg_boxT : Seg boxT (fun m m' => (∀ r, r ≠ 10 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = boxMem m.mem (m.reg 24) (m.reg 9)) := by
  have h0 : Seg [eMovz 10 0x460 0, eStur 3 10 24 0] (fun m m' => (∀ r, r ≠ 10 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
      m'.mem = write64 m.mem (m.reg 24) 0x460) := by
    refine (seg_cons (dec_movz (by decide) (by decide) (by decide)) <| seg_w (dec_stur (by decide) (by decide) (by decide) (by decide))).mono fun m m' h => ?_
    rw [ex_movz (by decide), ex_stur (by decide) (by decide), sext_lt (by decide)] at h; subst h
    refine ⟨fun r h => by simp [A.put, upd, h], rfl, ?_⟩
    simp only [A.put, upd, if_true, if_neg (show ¬ (24 : Nat) = 10 by decide)]
    rw [show m.reg 24 + UInt64.ofNat 0 = m.reg 24 from UInt64.add_zero _]; rfl
  have h1 : Seg [eLsr 10 9 48, eLsl 10 10 1, eStur 3 10 24 16] (fun m m' => (∀ r, r ≠ 10 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
      m'.mem = write64 m.mem (m.reg 24 + 16) (part (m.reg 9) 48)) := by
    refine (seg_cons (dec_lsr (by decide) (by decide) (by decide)) <| seg_cons (dec_lsl (by decide) (by decide) (by decide) (by decide)) <|
      seg_w (dec_stur (by decide) (by decide) (by decide) (by decide))).mono fun m m' h => ?_
    rw [ex_lsr (by decide), ex_lsl (by decide), ex_stur (by decide) (by decide), sext_lt (by decide)] at h; subst h
    refine ⟨fun r h => by simp [A.put, upd, h], rfl, ?_⟩
    simp only [A.put, A.rz, upd, if_true, if_neg (show ¬ (9 : Nat) = 31 by decide), if_neg (show ¬ (10 : Nat) = 31 by decide), if_neg (show ¬ (24 : Nat) = 10 by decide)]
    rw [← pt0]; rfl
  refine (h0.seq (h1.seq ((seg_chunk (k := 16) (o := 24) (w := 24) (by decide) (by decide) (by decide) 32 (fun x => pt1 x) rfl).seq
    ((seg_chunk (k := 32) (o := 32) (w := 32) (by decide) (by decide) (by decide) 16 (fun x => pt2 x) rfl).seq
    (seg_chunk (k := 48) (o := 40) (w := 40) (by decide) (by decide) (by decide) 0 (fun x => pt3 x) rfl))))).mono ?_
  rintro m m5 ⟨m1, ⟨a1, a2, a3⟩, m2, ⟨b1, b2, b3⟩, m3, ⟨c1, c2, c3⟩, m4, ⟨d1, d2, d3⟩, e1, e2, e3⟩
  refine ⟨fun r h => by rw [e1 r h, d1 r h, c1 r h, b1 r h, a1 r h], by rw [e2, d2, c2, b2, a2], ?_⟩
  have n9 : (9 : Nat) ≠ 10 := by decide
  have n24 : (24 : Nat) ≠ 10 := by decide
  rw [e3, d3, c3, b3, a3, d1 9 n9, d1 24 n24, c1 9 n9, c1 24 n24, b1 9 n9, b1 24 n24, a1 9 n9, a1 24 n24]; rfl

/-- What the words after the mark do, `w` being the word that goes in. -/
def PostR (o : BOp) (w : A → UInt64) (m m' : A) : Prop :=
  AllocR o.dst 9 (UInt64.ofNat o.size) (o.put m.mem (m.reg 24) (w m)) m m' ∧ m'.q = m.q

theorem seg_boxD {n d : Nat} (hw : IsF (eMovXD 9 n) (.movXD 9 n)) (hd : okReg d) (hd17 : d ≠ 17) : SegF (boxD n d) (fun m m' =>
    AllocR d 9 48 (boxMem m.mem (m.reg 24) (m.q n).lo) m m' ∧ m'.q = m.q) := by
  refine ((segF_w hw).seq (seg_boxT.seq (seg_allocEnd (tag := 9) hd hd17 (by decide) (seg_moveI (n := 48) (by decide)) (fun _ _ => rfl))).toF).mono ?_
  rintro m m' ⟨m1, e1, ⟨m2, ⟨a1, a2, a3⟩, h⟩, hq⟩
  have r9 : m1.reg 9 = (m.q n).lo := by rw [e1]; simp [execF, A.wz, upd]
  have r1 : ∀ r, r ≠ 9 → m1.reg r = m.reg r := fun r h => by rw [e1]; simp [execF, A.wz, upd, h]
  refine ⟨?_, by rw [hq, e1]; rfl⟩
  rw [a3, r9, r1 24 (by decide), show m1.mem = m.mem by rw [e1]; rfl] at h
  exact h.after (fun r hr => by rw [a1 r (by omega), r1 r (by omega)]) (by rw [a2, e1]; rfl)

/-- Where the word is at the mark. -/
def srcB (m : A) : BOp → UInt64
  | .box _ f => (m.q (vf f)).lo
  | .ar .. | .itof .. => (m.q 0).lo
  | .sap _ v => m.reg (ensureSrc v 17).2

theorem seg_postB {o : BOp} (ho : o.ok) : SegF (postB o) (PostR o (srcB · o)) := by
  cases o with
  | box d f => exact seg_boxD (f_movXD f ho.2) ho.1.1 ho.1.2
  | ar _ d _ _ | itof d _ => exact seg_boxD f_movXD0 ho.1.1 ho.1.2
  | sap d v =>
    have pr := ens_lt v (Or.inr rfl); have or' := ens_out v (Or.inr rfl)
    have p16 : (ensureSrc v 17).2 ≠ 16 := by
      rcases ensure_reg v 17 with e | e
      · omega
      · exact (phys_ok e).2.1
    refine ((seg_loadImm (rd := 16) (v := 0x116) (by decide) (by decide)).seq
      (Seg.seq (seg_cons (dec_stur (by decide) (by decide) (by decide) (by decide)) (seg_w (dec_stur (by decide) (by omega) (by decide) (by decide))))
        (seg_allocEnd (tag := 9) ho.1.1 ho.1.2 (by decide) (seg_moveI (n := 16) (by decide)) (fun _ _ => rfl)))).toF.mono ?_
    rintro m m' ⟨⟨m1, ⟨a1, a2, a3, a4⟩, m2, e, h⟩, hq⟩
    rw [ex_stur (t := 16) (by decide) (by decide), ex_stur pr (by decide), sext_lt (by decide), sext_lt (by decide)] at e
    refine ⟨?_, hq⟩
    have r1 : ∀ r, r ≠ 16 → m1.reg r = m.reg r := fun r h => by rw [a1]; simp [upd, h]
    have hm : m2.mem = write64 (write64 m.mem (m.reg 24) 0x116) (m.reg 24 + 8) (m.reg (ensureSrc v 17).2) := by
      rw [e]; show writeN (writeN m1.mem (m1.reg 24 + _) (m1.reg 16) 8) (m1.reg 24 + _) (m1.reg _) 8 = _
      rw [r1 24 (by decide), r1 _ p16, show m.reg 24 + UInt64.ofNat 0 = m.reg 24 from UInt64.add_zero _, a2, a1]; rfl
    rw [hm] at h
    exact h.after (fun r hr => by rw [e]; exact r1 r (by omega)) (by rw [e]; exact a3)

/-! ## The words before it -/

/-- What they do: the scratch registers and v0, v1 change, and the word is ready. -/
def PreR (o : BOp) (m m' : A) : Prop :=
  (∀ r, ¬ (9 ≤ r ∧ r ≤ 17) → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ (∀ f, m'.q (vf f) = m.q (vf f)) ∧
  ∀ (c : Ctx) (K : Nat → Bool) (B : Act) (w : UInt64), ARep c K B m → FpOk B.fp m.q → (∀ v ∈ o.uses, K v = false) →
    (∀ p ∈ o.reads B.s, ∀ i : Nat, i < 32 → c.O (p + 7 + i.toUInt64)) → o.val B = some w → srcB m' o = w

theorem vf1 (f : Nat) : vf f ≠ 1 := by unfold vf; split <;> omega

theorem seg_preB {o : BOp} (ho : o.ok) : SegF (preB o) (PreR o) := by
  cases o with
  | box d f =>
    refine seg_nil.toF.mono fun m m' ⟨e, _⟩ => ?_
    subst e
    exact ⟨fun _ _ => rfl, rfl, rfl, fun _ => rfl, fun c K B w _ hq _ _ hw => hq f w ho.2 hw⟩
  | sap d v =>
    refine (seg_ensure ho.2 (Or.inr rfl)).toF.mono fun m m' ⟨⟨a1, a2, a3, a4, _⟩, hq⟩ => ?_
    refine ⟨fun r hr => a2 r (by omega), a4, a3, fun _ => by rw [hq], fun c K B w hA _ hu _ hw => ?_⟩
    cases hw
    exact a1.trans (hA.regs v ho.2 (hu v (by simp [BOp.uses])))
  | itof d v =>
    have hl := got_ne v
    refine (((seg_got ho.2).seq (seg_w (dec_asr (d := 9) (k := 1) (by decide) (by omega) (by decide)))).toF.seq (segF_w f_scvtf0)).mono
      fun m m' ⟨m2, ⟨⟨m1, ⟨a1, a2, a3, a4⟩, e⟩, aq⟩, e'⟩ => ?_
    rw [ex_asr (by decide)] at e
    subst e'
    refine ⟨fun r hr => ?_, by subst e; exact a4, by subst e; exact a3, fun f => (setV_ne (vf0 f)).trans (by rw [aq]), fun c K B w hA _ hu _ hw => ?_⟩
    · show m2.reg r = _; subst e; simp only [A.put, upd]; rw [if_neg (by omega)]; exact a2 r (by omega)
    · cases hw
      show ((m2.setV 0 _).q 0).lo = _
      rw [setV_at]; show Ieee.ofInt (ival (m2.reg 9)) = _
      subst e; simp only [A.put, upd, if_true, A.rz, if_neg (show ¬ (ensureSrc v 16).2 = 31 by omega)]
      rw [a1, hA.regs v ho.2 (hu v (by simp [BOp.uses]))]; rfl
  | ar o d a b =>
    obtain ⟨-, ha, hb⟩ := ho
    have ga := got_ne a
    have gb : (ensureSrc b 17).2 < 31 ∧ (ensureSrc b 17).2 ≠ 9 ∧ (ensureSrc b 17).2 ≠ 10 := by
      rcases ensure_reg b 17 with h | h
      · rw [h]; decide
      · have := phys_live h; unfold Live at this; omega
    refine ((seg_two ha hb (Or.inl ⟨rfl, rfl⟩)).toF.seq ((seg_bits ga.1 ga.2.1 ga.2.2).toF.seq ((segF_w f_movDX0).seq
      ((seg_bits gb.1 gb.2.1 gb.2.2).toF.seq ((segF_w f_movDX1).seq (segF_w (f_ar01 o))))))).mono ?_
    rintro m m6 ⟨m1, ⟨⟨a1, a2, a3, a4, a5, -⟩, aq⟩, m2, ⟨⟨b1, b2, b3, b4⟩, bq⟩, m3, e3, m4, ⟨⟨c1, c2, c3, c4⟩, cq⟩, m5, e5, e6⟩
    subst e3 e5 e6
    refine ⟨fun r hr => ?_, ?_, ?_, fun f => ?_, fun c K B w hA _ hu hO hw => ?_⟩
    · show m4.reg r = _; rw [c2 r (by omega) (by omega)]; show m2.reg r = _; rw [b2 r (by omega) (by omega), a3 r (by omega) (by omega)]
    · show m4.sp = _; rw [c4]; show m2.sp = _; rw [b4, a5]
    · show m4.mem = _; rw [c3]; show m2.mem = _; rw [b3, a4]
    · refine (setV_ne (vf0 f)).trans ((setV_ne (vf1 f)).trans ?_)
      rw [cq]; refine (setV_ne (vf0 f)).trans ?_; rw [bq, aq]
    · cases hw
      have hm2 : m2.mem = m.mem := b3.trans a4
      have x1 : m2.reg 9 = fbits B.s.mem (B.s.reg a) := by
        rw [b1, a1, a4]; exact box_bits hA ha (hu a (by simp [BOp.uses])) (hO _ (by simp [BOp.reads]))
      have x2 : m4.reg 9 = fbits B.s.mem (B.s.reg b) := by
        rw [c1]; show fbits m2.mem (m2.reg _) = _
        rw [b2 _ gb.2.1 gb.2.2, a2, hm2]; exact box_bits hA hb (hu b (by simp [BOp.uses])) (hO _ (by simp [BOp.reads]))
      show ((A.setV _ 0 _).q 0).lo = _
      rw [setV_at]
      show arA o ((m4.setV 1 _).q 0).lo ((m4.setV 1 _).q 1).lo = _
      rw [setV_at, setV_ne (by decide), cq]
      show arA o ((m2.setV 0 _).q 0).lo (m4.reg 9) = _
      rw [setV_at]; show arA o (m2.reg 9) _ = _
      rw [x1, x2]

/-! ## All of it -/

variable {code : List UInt32} {base i : Nat} {κ : Nat → Ans} {l : List KEv}

/-- **The words of an operation that makes a box do what `stepB` says.** -/
theorem box_ok {o : BOp} {B' : Act} {ms : Int} (ho : o.ok) (hA : ARep c K B m) (hq : FpOk B.fp m.q) (hu : ∀ v ∈ o.uses, K v = false)
    (hO : ∀ p ∈ o.reads B.s, ∀ i : Nat, i < 32 → c.O (p + 7 + i.toUInt64)) (hH : c.H (B.s.reg 17))
    (hn : ∀ j : Nat, j < o.size → c.O (B.s.reg 17 + j.toUInt64)) (hst : stepB B o = some B')
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (emitB ms o).length) < 2 ^ 64) (hc : emitB ms o <+: code.drop i)
    (hl : LinkedB code base (i + (preB o).length + 1) 0xE18 ms) :
    GoesK κ code base m l (fun m' l' => (m'.pc.toNat = base + 4 * (i + (emitB ms o).length) ∧ (ARep c (kB o K) B' m' ∧ FpOk B'.fp m'.q) ∧
      m'.tp = m.tp) ∧ l' = l) := by
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hst
  have h17 : K 17 = false := hu 17 (by cases o <;> simp [BOp.uses])
  have hd : okReg o.dst ∧ o.dst ≠ 17 := by cases o <;> exact ho.1
  unfold emitB at hb hc ⊢
  have hc1 := prefix_right hc
  have hc2 := prefix_right hc1
  have ls : (siteT ms).length = 2 := rfl
  rw [List.length_append, List.length_append, ls, ← Nat.add_assoc, ← Nat.add_assoc] at hb ⊢
  rw [ls] at hc2
  refine ((seg_preB ho).goes hp (by omega) ((List.prefix_append _ _).trans hc)).bind fun m1 l1 ⟨⟨hp1, ⟨a1, a2, a3, a4, a5⟩, t1⟩, e1⟩ => ?_
  subst e1
  refine (reach_site (by decide) hl hp1 (by omega) ((List.prefix_append _ _).trans hc1) (by rw [a1 18 (by decide), hA.r18])).tq.goesK
    fun m2 hp2 ⟨⟨b1, b2, b3⟩, t2, q2⟩ => ?_
  refine ((seg_postB ho).goes hp2 hb hc2).mono fun m3 l3 ⟨⟨hp3, ⟨h, q3⟩, t3⟩, e3⟩ => ⟨⟨hp3, ?_, t3.trans (t2.trans t1)⟩, e3⟩
  have e24 : m2.reg 24 = B.s.reg 17 := by
    rw [b1 24 (by decide) (by decide), a1 24 (by decide)]; exact hA.regs 17 (by decide) h17
  have ew : srcB m2 o = w := by
    rw [← a5 c K B w hA hq hu hO hw]
    cases o with
    | sap d v =>
      have or' := ens_out v (Or.inr rfl)
      exact b1 _ (by omega) (by omega)
    | _ => unfold srcB; rw [q2]
  have hG := hA.gcOk
  have hH' : c.H (m.reg 24) := by rw [show m.reg 24 = B.s.reg 17 from hA.regs 17 (by decide) h17]; exact hH
  have hmk : ∀ x, ¬ c.C x → m2.mem x.toNat = m.mem x.toNat := fun x hx => by
    rw [b3, a1 24 (by decide), a3]; exact mark_out fun h0 e => hx (e ▸ hG.2.2.2 _ (.inl rfl) h0 _ hH')
  have h' := h.after (m := m) (fun r hr => by rw [b1 r (by omega) (by omega), a1 r hr]) (by rw [b2, a2])
  change AllocR o.dst 9 (UInt64.ofNat o.size) (o.put m2.mem (m2.reg 24) (srcB m2 o)) m m3 at h'
  rw [ew, e24] at h'
  refine ⟨hA.alloc hd.1 hd.2 h17 h' (fun x hx => ?_) (fun x hx hxc => ?_), fun f x hf hx => ?_⟩
  · refine bput_congr ?_
    rw [hmk x fun hc => hx.2 (hA.env.bitsT x hc).1]; exact hA.heap x hx
  · rw [bput_out (outside fun j hj e => hx (by rw [← e]; exact hn j hj)), hmk x hxc]
  · show (m3.q (vf f)).lo = x
    rw [q3, q2, a4]; exact hq f x hf hx

theorem stepB_hd {B B' : Act} {o : BOp} (h : stepB B o = some B') : B'.hd = B.hd ∧ B'.hd0 = B.hd0 ∧ B'.w = B.w := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨rfl, rfl, rfl⟩

theorem CInv.b {C : Cache} {B B' : Act} {K : Nat → Bool} {o : BOp} (h : CInv C B K) (hs : stepB B o = some B') :
    CInv ((C.kill o.dst).kill 17) B' (kB o K) := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hs
  intro e he x hx
  obtain ⟨he, g2, -⟩ := Cache.mem_kill.mp he
  obtain ⟨h1, h2, h3⟩ := Cache.mem_kill.mp he
  obtain ⟨h4, h5⟩ := h e h1 x hx
  refine ⟨kill_keep h4 h2 h3, ?_⟩
  show upd (upd B.s.reg o.dst _) 17 _ e.2 = x
  simp only [upd, if_neg g2, if_neg h2]; exact h5

end A64proof
