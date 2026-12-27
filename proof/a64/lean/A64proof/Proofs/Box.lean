import A64proof.Proofs.BoxWords
import A64proof.Proofs.Fp
import A64proof.Proofs.Lift
import A64proof.BoxM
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

theorem boxH_other (h : UInt64) (M : Nat → UInt8) (a w : UInt64) {x : UInt64} (hx : 48 ≤ (x - a).toNat) : boxH h M a w x.toNat = M x.toNat := by
  have k : ∀ b : UInt64, b.toNat ≤ 40 → 8 ≤ (x - (a + b)).toNat := fun b hb => by
    have := x.toNat_lt; have := a.toNat_lt
    simp only [toNat_sub, toNat_add] at *; omega
  unfold boxH
  rw [write64_out _ _ _ _ (k 40 (by decide)), write64_out _ _ _ _ (k 32 (by decide)), write64_out _ _ _ _ (k 24 (by decide)),
    write64_out _ _ _ _ (k 16 (by decide)), write64_out _ _ _ _ (by omega)]

theorem bput_out {o : BOp} {g : Nat → UInt8} {a w x : UInt64} (h : o.size ≤ (x - a).toNat) : o.put g a w x.toNat = g x.toNat := by
  have h8 : 16 ≤ (x - a).toNat → 8 ≤ (x - (a + 8)).toNat := fun h => by
    simp only [toNat_sub, toNat_add] at *
    rw [show (8 : UInt64).toNat = 8 from rfl]
    have := x.toNat_lt; have := a.toNat_lt; omega
  cases o with
  | sap d v =>
    have h : 16 ≤ (x - a).toNat := h
    exact (write64_out _ _ _ _ (h8 h)).trans (write64_out _ _ _ _ (by omega))
  | _ => exact boxH_other _ _ _ _ h

theorem bput_congr {o : BOp} {g g' : Nat → UInt8} {a w x : UInt64} (h : g x.toNat = g' x.toNat) :
    o.put g a w x.toNat = o.put g' a w x.toNat := by
  cases o with
  | sap d v => exact write64_agree _ _ (write64_agree _ _ h)
  | _ => simp only [BOp.put, boxH, write64, h]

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

theorem seg_boxT {h : Nat} (hh : h < 65536) : Seg (boxT h) (fun m m' => (∀ r, r ≠ 10 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = boxH (UInt64.ofNat h) m.mem (m.reg 24) (m.reg 9)) := by
  have h0 : Seg [eMovz 10 h 0, eStur 3 10 24 0] (fun m m' => (∀ r, r ≠ 10 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
      m'.mem = write64 m.mem (m.reg 24) (UInt64.ofNat h)) := by
    refine (seg_cons (dec_movz (by decide) hh (by decide)) <| seg_w (dec_stur (by decide) (by decide) (by decide) (by decide))).mono fun m m' h => ?_
    rw [ex_movz (by decide), ex_stur (by decide) (by decide), sext_lt (by decide)] at h; subst h
    refine ⟨fun r h => by simp [A.put, upd, h], rfl, ?_⟩
    simp only [A.put, upd, if_true, if_neg (show ¬ (24 : Nat) = 10 by decide)]
    rw [show m.reg 24 + UInt64.ofNat 0 = m.reg 24 from UInt64.add_zero _, show h * 2 ^ (16 * 0) = h by omega]; rfl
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
  AllocR o.dst 9 (UInt64.ofNat o.size) (o.put m.mem (m.reg 24) (w m)) m m' ∧ ∀ f, m'.q (vf f) = m.q (vf f)

theorem seg_boxD {h n d : Nat} (hh : h < 65536) (hw : IsF (eMovXD 9 n) (.movXD 9 n)) (hd : okReg d) (hd17 : d ≠ 17) : SegF (boxD h n d) (fun m m' =>
    AllocR d 9 48 (boxH (UInt64.ofNat h) m.mem (m.reg 24) (m.q n).lo) m m' ∧ m'.q = m.q) := by
  refine ((segF_w hw).seq ((seg_boxT hh).seq (seg_allocEnd (tag := 9) hd hd17 (by decide) (seg_moveI (n := 48) (by decide)) (fun _ _ => rfl))).toF).mono ?_
  rintro m m' ⟨m1, e1, ⟨m2, ⟨a1, a2, a3⟩, h⟩, hq⟩
  have r9 : m1.reg 9 = (m.q n).lo := by rw [e1]; simp [execF, A.wz, upd]
  have r1 : ∀ r, r ≠ 9 → m1.reg r = m.reg r := fun r h => by rw [e1]; simp [execF, A.wz, upd, h]
  refine ⟨?_, by rw [hq, e1]; rfl⟩
  rw [a3, r9, r1 24 (by decide), show m1.mem = m.mem by rw [e1]; rfl] at h
  exact h.after (fun r hr => by rw [a1 r (by omega), r1 r (by omega)]) (by rw [a2, e1]; rfl)

/-- The word, as the words after the mark make it. -/
def srcB (m : A) : BOp → UInt64
  | .box _ f => (m.q (vf f)).lo
  | .ar .. | .itof .. => (m.q 0).lo
  | .sap _ v => m.reg (ensureSrc v 17).2
  | .sqrt _ v => sqrtA (fbits m.mem (m.reg (ensureSrc v 16).2))
  | .fround _ v => sToD (dToS (fbits m.mem (m.reg (ensureSrc v 16).2)))
  | .f32load _ a i => sToD (readZ m.mem (m.reg (ensureSrc a 16).2 + (m.reg (ensureSrc i 17).2 <<< 1) + 7) 4)

/-- A double computed after the mark, to d0. -/
def CalcR (w : A → UInt64) (m m' : A) : Prop :=
  (∀ r, r ≠ 9 → r ≠ 10 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp ∧ (∀ f, m'.q (vf f) = m.q (vf f)) ∧ (m'.q 0).lo = w m

theorem readZ4_and (g : Nat → UInt8) (a : UInt64) : readZ g a 4 &&& 0xFFFFFFFF = readZ g a 4 := by
  have h : (readZ g a 4).toNat < 2 ^ 32 := by
    unfold Mvmproof.readZ
    simp only [List.range, List.range.loop, List.foldr, UInt64.toNat_ofNat']
    have b : ∀ x : UInt8, x.toNat < 256 := fun x => x.toNat_lt
    have h0 := b (g (a + (0 : Nat).toUInt64).toNat); have h1 := b (g (a + (1 : Nat).toUInt64).toNat)
    have h2 := b (g (a + (2 : Nat).toUInt64).toNat); have h3 := b (g (a + (3 : Nat).toUInt64).toNat)
    omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 32).trans (Nat.mod_eq_of_lt h)

theorem seg_calc {c : List UInt32} {w : A → UInt64} {h d : Nat} (hc : SegF c (CalcR w)) (hh : h < 65536) (hd : okReg d) (hd17 : d ≠ 17) :
    SegF (c ++ boxD h 0 d) (fun m m' => AllocR d 9 48 (boxH (UInt64.ofNat h) m.mem (m.reg 24) (w m)) m m' ∧ ∀ f, m'.q (vf f) = m.q (vf f)) := by
  refine (hc.seq (seg_boxD hh f_movXD0 hd hd17)).mono ?_
  rintro m m' ⟨m1, ⟨a1, a2, a3, a4, a5⟩, h, hq⟩
  rw [a2, a5, a1 24 (by decide) (by decide)] at h
  exact ⟨h.after (fun r hr => a1 r (by omega) (by omega)) a3, fun f => by rw [hq, a4]⟩

theorem seg_boxbits {p : Nat} (hp : p < 31) (h9 : p ≠ 9) (h10 : p ≠ 10) :
    SegF (bitsT p ++ [eMovDX 0 9]) (CalcR fun m => fbits m.mem (m.reg p)) := by
  refine ((seg_bits hp h9 h10).toF.seq (segF_w f_movDX0)).mono fun m m' ⟨m1, ⟨⟨a1, a2, a3, a4⟩, aq⟩, e⟩ => ?_
  subst e
  refine ⟨a2, a3, a4, fun f => (setV_ne (vf0 f)).trans (by rw [aq]), ?_⟩
  show ((m1.setV 0 _).q 0).lo = _
  rw [setV_at]; exact a1

/-- One more instruction from d0 to d0. -/
theorem CalcR.next {c : List UInt32} {w : A → UInt64} {x : UInt32} {i : FA} {g : UInt64 → UInt64} (h : SegF c (CalcR w)) (hx : IsF x i)
    (hi : ∀ m, execF i m = m.setV 0 ⟨g (m.q 0).lo, 0⟩) : SegF (c ++ [x]) (CalcR fun m => g (w m)) := by
  refine (h.seq (segF_w hx)).mono fun m m' ⟨m1, ⟨a1, a2, a3, a4, a5⟩, e⟩ => ?_
  rw [hi] at e; subst e
  exact ⟨a1, a2, a3, fun f => (setV_ne (vf0 f)).trans (a4 f), by rw [setV_at, a5]⟩

theorem seg_postB {o : BOp} (ho : o.ok) : SegF (postB o) (PostR o (srcB · o)) := by
  cases o with
  | box d f => exact (seg_boxD (by decide) (f_movXD f ho.2) ho.1.1 ho.1.2).mono fun _ _ h => ⟨h.1, fun f => by rw [h.2]⟩
  | ar _ d _ _ | itof d _ => exact (seg_boxD (by decide) f_movXD0 ho.1.1 ho.1.2).mono fun _ _ h => ⟨h.1, fun f => by rw [h.2]⟩
  | sqrt d v =>
    obtain ⟨p1, p2, p3⟩ := got_ne v
    have := CalcR.next (seg_boxbits p1 p2 p3) f_sqrt0 (g := sqrtA) fun _ => rfl
    rw [List.append_assoc] at this
    exact seg_calc this (by decide) ho.1.1 ho.1.2
  | fround d v =>
    obtain ⟨p1, p2, p3⟩ := got_ne v
    have := CalcR.next (CalcR.next (seg_boxbits p1 p2 p3) f_cvtSD0 (g := dToS) fun _ => rfl) f_cvtDS0 (g := sToD) fun _ => rfl
    simp only [List.append_assoc] at this
    exact seg_calc this (by decide) ho.1.1 ho.1.2
  | f32load d a i =>
    obtain ⟨p1, _, _⟩ := ens_ne a (Or.inl rfl)
    obtain ⟨q1, _, _⟩ := ens_ne i (Or.inr rfl)
    have h1 : SegF ([eAddLsl 9 (ensureSrc a 16).2 (ensureSrc i 17).2 1, eLdur 2 10 9 7] ++ [eMovSW 0 10])
        (CalcR fun m => readZ m.mem (m.reg (ensureSrc a 16).2 + (m.reg (ensureSrc i 17).2 <<< 1) + 7) 4) := by
      refine ((seg_cons (dec_addLsl (d := 9) (n := (ensureSrc a 16).2) (m := (ensureSrc i 17).2) (k := 1) (by decide) (by omega) (by omega) (by decide) (by decide)) <|
        seg_w (dec_ldur (sz := 2) (t := 10) (n := 9) (o := 7) (by decide) (by decide) (by decide) (by decide))).toF.seq (segF_w f_movSW0)).mono
        fun m m' ⟨m1, ⟨e, aq⟩, e'⟩ => ?_
      rw [ex_addlsl (by decide) p1 q1, ex_ldur (by decide) (by decide)] at e
      subst e'
      refine ⟨fun r h9 h10 => ?_, by rw [e]; rfl, by rw [e]; rfl, fun f => (setV_ne (vf0 f)).trans (by rw [aq]), ?_⟩
      · show m1.reg r = _; rw [e]; simp [A.put, upd, h9, h10]
      · show ((m1.setV 0 _).q 0).lo = _
        rw [setV_at]; show m1.reg 10 &&& 0xFFFFFFFF = _
        have : m1.reg 10 = readZ m.mem (m.reg (ensureSrc a 16).2 + (m.reg (ensureSrc i 17).2 <<< 1) + 7) 4 := by
          rw [e]; simp only [A.put, upd, if_true]; rfl
        rw [this]; exact readZ4_and _ _
    have := CalcR.next h1 f_cvtDS0 (g := sToD) fun _ => rfl
    rw [List.append_assoc] at this
    exact seg_calc this (by decide) ho.1.1 ho.1.2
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
    refine ⟨?_, fun f => by rw [hq]⟩
    have r1 : ∀ r, r ≠ 16 → m1.reg r = m.reg r := fun r h => by rw [a1]; simp [upd, h]
    have hm : m2.mem = write64 (write64 m.mem (m.reg 24) 0x116) (m.reg 24 + 8) (m.reg (ensureSrc v 17).2) := by
      rw [e]; show writeN (writeN m1.mem (m1.reg 24 + _) (m1.reg 16) 8) (m1.reg 24 + _) (m1.reg _) 8 = _
      rw [r1 24 (by decide), r1 _ p16, show m.reg 24 + UInt64.ofNat 0 = m.reg 24 from UInt64.add_zero _, a2, a1]; rfl
    rw [hm] at h
    exact h.after (fun r hr => by rw [e]; exact r1 r (by omega)) (by rw [e]; exact a3)

/-! ## The words before it -/

/-- After the mark. -/
def After (c : Ctx) (m m2 : A) : Prop :=
  (∀ r, ¬ (9 ≤ r ∧ r ≤ 15) → m2.reg r = m.reg r) ∧ m2.q = m.q ∧ ∀ x : UInt64, c.O x → m2.mem x.toNat = m.mem x.toNat

/-- What they do: the scratch registers and v0, v1 change, and the word is ready. -/
def PreR (o : BOp) (m m' : A) : Prop :=
  (∀ r, ¬ (9 ≤ r ∧ r ≤ 17) → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ (∀ f, m'.q (vf f) = m.q (vf f)) ∧
  ∀ (c : Ctx) (K : Nat → Bool) (B : Act) (w : UInt64), ARep c K B m → FpOk B.fp m.q → (∀ v ∈ o.uses, K v = false) →
    (∀ p ∈ o.reads B.s, ∀ i : Nat, i < p.2 → c.O (p.1 + i.toUInt64)) → o.val B = some w → ∀ m2, After c m' m2 → srcB m2 o = w

theorem vf1 (f : Nat) : vf f ≠ 1 := by unfold vf; split <;> omega

theorem seg_preB {o : BOp} (ho : o.ok) : SegF (preB o) (PreR o) := by
  cases o with
  | box d f =>
    refine seg_nil.toF.mono fun m m' ⟨e, _⟩ => ?_
    subst e
    exact ⟨fun _ _ => rfl, rfl, rfl, fun _ => rfl, fun c K B w _ hq _ _ hw m2 hm => by
      show (m2.q (vf f)).lo = w; rw [hm.2.1]; exact hq f w ho.2 hw⟩
  | sap d v =>
    refine (seg_ensure ho.2 (Or.inr rfl)).toF.mono fun m m' ⟨⟨a1, a2, a3, a4, _⟩, hq⟩ => ?_
    refine ⟨fun r hr => a2 r (by omega), a4, a3, fun _ => by rw [hq], fun c K B w hA _ hu _ hw m2 hm => ?_⟩
    cases hw
    exact (hm.1 _ (ens_out v (Or.inr rfl))).trans (a1.trans (hA.regs v ho.2 (hu v (by simp [BOp.uses]))))
  | itof d v =>
    have hl := got_ne v
    refine (((seg_got ho.2).seq (seg_w (dec_asr (d := 9) (k := 1) (by decide) (by omega) (by decide)))).toF.seq (segF_w f_scvtf0)).mono
      fun m m' ⟨m2, ⟨⟨m1, ⟨a1, a2, a3, a4⟩, e⟩, aq⟩, e'⟩ => ?_
    rw [ex_asr (by decide)] at e
    subst e'
    refine ⟨fun r hr => ?_, by subst e; exact a4, by subst e; exact a3, fun f => (setV_ne (vf0 f)).trans (by rw [aq]), fun c K B w hA _ hu _ hw m3 hm => ?_⟩
    · show m2.reg r = _; subst e; simp only [A.put, upd]; rw [if_neg (by omega)]; exact a2 r (by omega)
    · cases hw
      show (m3.q 0).lo = _
      rw [hm.2.1]; show ((m2.setV 0 _).q 0).lo = _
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
    refine ⟨fun r hr => ?_, ?_, ?_, fun f => ?_, fun c K B w hA _ hu hO hw m7 hm => ?_⟩
    · show m4.reg r = _; rw [c2 r (by omega) (by omega)]; show m2.reg r = _; rw [b2 r (by omega) (by omega), a3 r (by omega) (by omega)]
    · show m4.sp = _; rw [c4]; show m2.sp = _; rw [b4, a5]
    · show m4.mem = _; rw [c3]; show m2.mem = _; rw [b3, a4]
    · refine (setV_ne (vf0 f)).trans ((setV_ne (vf1 f)).trans ?_)
      rw [cq]; refine (setV_ne (vf0 f)).trans ?_; rw [bq, aq]
    · cases hw
      have hm2 : m2.mem = m.mem := b3.trans a4
      have x1 : m2.reg 9 = fbits B.s.mem (B.s.reg a) := by
        rw [b1, a1, a4]; exact box_bits hA ha (hu a (by simp [BOp.uses])) (hO (_, 32) (by simp only [BOp.reads]; exact .head _))
      have x2 : m4.reg 9 = fbits B.s.mem (B.s.reg b) := by
        rw [c1]; show fbits m2.mem (m2.reg _) = _
        rw [b2 _ gb.2.1 gb.2.2, a2, hm2]; exact box_bits hA hb (hu b (by simp [BOp.uses])) (hO (_, 32) (by simp only [BOp.reads]; exact .tail _ (.head _)))
      show (m7.q 0).lo = _
      rw [hm.2.1]; show ((A.setV _ 0 _).q 0).lo = _
      rw [setV_at]
      show arA o ((m4.setV 1 _).q 0).lo ((m4.setV 1 _).q 1).lo = _
      rw [setV_at, setV_ne (by decide), cq]
      show arA o ((m2.setV 0 _).q 0).lo (m4.reg 9) = _
      rw [setV_at]; show arA o (m2.reg 9) _ = _
      rw [x1, x2]

  | sqrt d v | fround d v =>
    refine (seg_got ho.2).toF.mono fun m m' ⟨⟨a1, a2, a3, a4⟩, hq⟩ => ?_
    refine ⟨fun r hr => a2 r (by omega), a4, a3, fun _ => by rw [hq], fun c K B w hA _ hu hO hw m2 hm => ?_⟩
    cases hw
    have h : fbits m2.mem (m2.reg (ensureSrc v 16).2) = fbits B.s.mem (B.s.reg v) := by
      rw [hm.1 _ (ens_out v (Or.inl rfl)), a1, hA.regs v ho.2 (hu v (by simp [BOp.uses]))]
      refine fbits_congr fun i hi => ?_
      have := hO (B.s.reg v + 7, 32) (.head _) i hi
      rw [hm.2.2 _ this, a3]; exact hA.heap _ this
    simp only [srcB, h]
  | f32load d a i =>
    refine (seg_two ho.2.1 ho.2.2 (Or.inl ⟨rfl, rfl⟩)).toF.mono fun m m' ⟨⟨a1, a2, a3, a4, a5, _⟩, hq⟩ => ?_
    refine ⟨fun r hr => a3 r (by omega) (by omega), a5, a4, fun _ => by rw [hq], fun c K B w hA _ hu hO hw m2 hm => ?_⟩
    cases hw
    simp only [srcB]
    rw [hm.1 _ (ens_out a (Or.inl rfl)), hm.1 _ (ens_out i (Or.inr rfl)), a1, a2, hA.regs a ho.2.1 (hu a (by simp [BOp.uses])),
      hA.regs i ho.2.2 (hu i (by simp [BOp.uses]))]
    congr 1
    unfold Mvmproof.readZ; congr 1
    refine foldr_agree _ fun k hk => ?_
    have := hO (f32a B.s a i, 4) (.head _) k (List.mem_range.mp hk)
    have e : m2.mem (f32a B.s a i + k.toUInt64).toNat = B.s.mem (f32a B.s a i + k.toUInt64).toNat := by
      rw [hm.2.2 _ this, a4]; exact hA.heap _ this
    unfold f32a at e; rw [e]; rfl

/-! ## All of it -/

variable {code : List UInt32} {base i : Nat} {κ : Nat → Ans} {l : List KEv}

/-- **The words of an operation that makes a box do what `stepB` says.** -/
theorem box_ok {o : BOp} {B' : Act} {ms : Int} (ho : o.ok) (hA : ARep c K B m) (hq : FpOk B.fp m.q) (hu : ∀ v ∈ o.uses, K v = false)
    (hO : ∀ p ∈ o.reads B.s, ∀ i : Nat, i < p.2 → c.O (p.1 + i.toUInt64)) (hH : c.H (B.s.reg 17))
    (hn : ∀ j : Nat, j < o.size → c.O (B.s.reg 17 + j.toUInt64)) (hst : stepB B o = some B')
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (emitB ms o).length) < 2 ^ 64) (hc : emitB ms o <+: code.drop i)
    (hl : LinkedB code base (i + (preB o).length + 1) 0xE18 ms) :
    GoesK κ code base m l (fun m' l' => (m'.pc.toNat = base + 4 * (i + (emitB ms o).length) ∧ (ARep c (kB o K) B' m' ∧ FpOk B'.fp m'.q ∧
      ∀ x : UInt64, c.C x → m'.mem x.toNat = mark 0xE18 m.mem (B.s.reg 17) x.toNat) ∧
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
  have hG := hA.gcOk
  have hH' : c.H (m.reg 24) := by rw [show m.reg 24 = B.s.reg 17 from hA.regs 17 (by decide) h17]; exact hH
  have hmk : ∀ x, ¬ c.C x → m2.mem x.toNat = m.mem x.toNat := fun x hx => by
    rw [b3, a1 24 (by decide), a3]; exact mark_out fun h0 e => hx (e ▸ hG.2.2.2 _ (.inl rfl) h0 _ hH')
  have ew : srcB m2 o = w := a5 c K B w hA hq hu hO hw m2 ⟨fun r hr => b1 r (by omega) (by omega), q2, fun x hx => by
    rw [hmk x fun hc => hx.2 (hA.env.bitsT x hc).1, a3]⟩
  have h' := h.after (m := m) (fun r hr => by rw [b1 r (by omega) (by omega), a1 r hr]) (by rw [b2, a2])
  change AllocR o.dst 9 (UInt64.ofNat o.size) (o.put m2.mem (m2.reg 24) (srcB m2 o)) m m3 at h'
  rw [ew, e24] at h'
  refine ⟨hA.alloc hd.1 hd.2 h17 h' (fun x hx => ?_) (fun x hx hxc => ?_), fun f x hf hx => ?_, fun x hx => ?_⟩
  · refine bput_congr ?_
    rw [hmk x fun hc => hx.2 (hA.env.bitsT x hc).1]; exact hA.heap x hx
  · rw [bput_out (outside fun j hj e => hx (by rw [← e]; exact hn j hj)), hmk x hxc]
  · show (m3.q (vf f)).lo = x
    rw [q3, q2, a4]; exact hq f x hf hx
  · have t := hA.env.bitsT x hx
    have hx' := hA.outO (hA.env.apart x t.1)
    have e : m3.mem x.toNat = o.put m2.mem (B.s.reg 17) w x.toNat := by
      cases hp : phys o.dst with
      | some p => rw [(h'.2.2.2.1 p hp).2]
      | none =>
        rw [h'.2.2.2.2 hp]
        rcases phys_none hd.1 hp with e | e <;> rw [e]
        · exact write64_other _ _ _ x hx'.1
        · exact write64_other _ _ _ x hx'.2
    rw [e, bput_out (outside fun j hj e => (e ▸ hn j hj).2 t.1), b3, a1 24 (by decide), a3, show m.reg 24 = B.s.reg 17 from hA.regs 17 (by decide) h17]

theorem stepB_eq {B : Act} {o : BOp} {w : UInt64} (h : o.val B = some w) :
    stepB B o = some { B with s := { B.s.alloc o.dst (B.s.reg 17 + 9) o.size with mem := o.put B.s.mem (B.s.reg 17) w } } := by
  unfold stepB; rw [h]; rfl

/-- **A new box, when the bitmaps count among the program's bytes.** -/
theorem boxM_ok {o : BOp} {B' : Act} {ms : Int} (ho : o.ok) (hA : ARep c K B m) (hq : FpOk B.fp m.q) (hu : ∀ v ∈ o.uses, K v = false)
    (hb0 : ∀ x, Bt c.g (B.s.reg 17) x → c.O x)
    (hO : ∀ p ∈ o.reads B.s, ∀ i : Nat, i < p.2 → (c.toEnv.lend (B.s.reg 17)).O (p.1 + i.toUInt64))
    (hn : ∀ j : Nat, j < o.size → (c.toEnv.lend (B.s.reg 17)).O (B.s.reg 17 + j.toUInt64)) (hst : stepBM c.g B o = some B')
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (emitB ms o).length) < 2 ^ 64) (hc : emitB ms o <+: code.drop i)
    (hl : LinkedB code base (i + (preB o).length + 1) 0xE18 ms) :
    GoesK κ code base m l (fun m' l' => (m'.pc.toNat = base + 4 * (i + (emitB ms o).length) ∧ (ARep c (kB o K) B' m' ∧ FpOk B'.fp m'.q) ∧
      m'.tp = m.tp) ∧ l' = l) := by
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hst
  refine (box_ok ho (hA.lend hb0) hq hu hO rfl hn (stepB_eq hw) hp hb hc hl).mono
    fun m' l' ⟨⟨h1, ⟨h2, h3, h4⟩, h5⟩, h6⟩ => ⟨⟨h1, ⟨?_, h3⟩, h5⟩, h6⟩
  refine h2.got hA.env (N := o.put (markG c.g 0xE18 B.s.mem (B.s.reg 17)) (B.s.reg 17) w) (fun x hx q => ?_) fun x q => ?_
  · exact bput_congr (markG_out fun h0 e => q ⟨_, .inl rfl, h0, e⟩)
  · rw [h4 x q, bput_out (outside fun j hj e => (e ▸ hn j hj).2 (.inr q))]
    exact mark_same (hA.cwE (.inl rfl)) (hA.cwE (.inr (.inl rfl))) (fun h0 => hA.heap _ (hb0 _ ⟨_, .inl rfl, h0, rfl⟩)) (hA.heap x (hb0 x q))

theorem stepBM_of {g : Nat → UInt8} {B B' : Act} {o : BOp} (h : stepBM g B o = some B') : ∃ B1 N, stepB B o = some B1 ∧ B' = { B1 with s := { B1.s with mem := N } } := by
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, _, stepB_eq hw, rfl⟩

theorem stepB_hd {B B' : Act} {o : BOp} (h : stepB B o = some B') : B'.hd = B.hd ∧ B'.hd0 = B.hd0 ∧ B'.w = B.w := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨rfl, rfl, rfl⟩

theorem stepBM_hd {g : Nat → UInt8} {B B' : Act} {o : BOp} (h : stepBM g B o = some B') : B'.hd = B.hd ∧ B'.hd0 = B.hd0 ∧ B'.w = B.w := by
  obtain ⟨_, _, h1, rfl⟩ := stepBM_of h; have t := stepB_hd h1; exact ⟨t.1, t.2.1, t.2.2⟩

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

theorem CInv.bM {C : Cache} {g : Nat → UInt8} {B B' : Act} {K : Nat → Bool} {o : BOp} (h : CInv C B K) (hs : stepBM g B o = some B') :
    CInv ((C.kill o.dst).kill 17) B' (kB o K) := by
  obtain ⟨_, _, h1, rfl⟩ := stepBM_of hs; have t := h.b h1; exact fun e he x hx => t e he x hx

end A64proof
