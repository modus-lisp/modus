import A64proof.Proofs.Ext
import A64proof.Proofs.Stores

/-!
# The CPU's words, `atomic-xchg`, `sap-addr`, `f32-ref` and `f32-set`
-/
namespace A64proof
open Mvmproof

theorem dec_ldaxr {t n : Nat} (ht : t < 32) (hn : n < 32) : decode (eLdaxr t n).toNat = some (.ldaxr t n) := by
  unfold eLdaxr; dec2; simp only [fld_def, Option.some.injEq, I.ldaxr.injEq]; constructor <;> omega
theorem dec_stlxr {s t n : Nat} (hs : s < 32) (ht : t < 32) (hn : n < 32) : decode (eStlxr s t n).toNat = some (.stlxr s t n) := by
  unfold eStlxr; dec2; simp only [fld_def, Option.some.injEq, I.stlxr.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
theorem dec_back2 : decode eBack2.toNat = some (.cbnzw 10 (-2)) := by decide

variable [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m' m1 : A}

theorem ex_ldaxr {t n : Nat} (ht : t < 31) (hn : n < 31) : exec (.ldaxr t n) m = m.put t (read64 m.mem (m.reg n)) := by
  simp only [exec, A.wz, rs_of hn]; rw [if_neg (by omega)]; rfl
theorem ex_stlxr {s t n : Nat} (hs : s < 31) (ht : t < 31) (hn : n < 31) :
    exec (.stlxr s t n) m = { m with pc := m.pc + 4, reg := upd m.reg s 0, mem := write64 m.mem (m.reg n) (m.reg t) } := by
  simp only [exec, A.wz, rs_of hn, rz_of ht]; rw [if_neg (by omega)]

/-- The address of the CPU's words. -/
theorem seg_cpu {r : Nat} (hr : r = 16 ∨ r = 17) : Seg (cpuT r) (fun m m' => m'.reg r = readZ m.mem (m.tp + cpuA) 8 ∧
    (∀ q, q ≠ 9 → q ≠ r → m'.reg q = m.reg q) ∧ m'.mem = m.mem ∧ m'.sp = m.sp ∧ m'.fl = m.fl) := by
  have h31 : r < 31 := by omega
  refine (seg_cons (dec_movz (d := r) (i := 0xFFE8) (hw := 0) (by omega) (by decide) (by decide)) <|
    seg_cons (dec_movk (d := r) (i := 0x1000) (hw := 1) (by omega) (by decide) (by decide)) <|
    seg_cons (dec_mrsTp (t := 9) (by decide)) <|
    seg_cons (dec_addReg (d := r) (n := r) (m := 9) (by omega) (by omega) (by decide)) <|
    seg_w (dec_ldr (t := r) (n := r) (off := 0) (by omega) (by omega) (by decide) (by decide))).mono fun m m' h => ?_
  rw [ex_movz h31, ex_movk h31, ex_mrsTp (by decide), ex_addR h31, rz_of h31, rz_of (by decide), ex_ldr h31 h31] at h
  subst h
  have h9 : r ≠ 9 := by omega
  refine ⟨?_, fun q h1 h2 => by simp [A.put, upd, h1, h2], rfl, rfl, rfl⟩
  simp only [A.put, upd, if_true, if_neg h9]
  rw [readZ_8, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, UInt64.add_comm]
  congr 2

theorem cpuRef_ok {d off : Nat} (hd : okReg d) (h1 : off < 32768) (h8 : off % 8 = 0) : ImplX (.tls (.cpuRef d off)) := by
  refine ImplX.of ?_
  have hl := dregS_lt (Or.inl rfl) d
  refine dst_arm (Or.inl rfl) hd rfl ((seg_cpu (Or.inr rfl)).seq
    (seg_w (dec_ldr (t := dregS 16 d) (n := 17) (off := off) (by omega) (by decide) h1 h8))) ?_
  rintro c K B m m' hp ⟨m1, ⟨a1, a2, a3, a4, a5⟩, e⟩
  have hb : m1.reg 17 = cpuB c.fs B.s := by rw [a1, hp.tp rfl]; exact hp.rep.readO hp.base
  have hr := hp.rep.readO (a := cpuB c.fs B.s + UInt64.ofNat off) (w := 8) hp.span
  rw [ex_ldr hl (by decide), hb, a3, ← readZ_8, hr] at e
  subst e
  refine ⟨readZ B.s.mem (cpuB c.fs B.s + UInt64.ofNat off) 8, ⟨by simp [A.put, upd], fun q h1 h2 => ?_, a3, a4⟩, rfl, rfl, .inr ⟨rfl, rfl, a5⟩⟩
  obtain ⟨q1, _, _, q4⟩ := nf h1
  simp [A.put, upd, h2]; exact a2 q q1 q4

theorem cpuSet_ok {off v : Nat} (hv : okReg v) (h1 : off < 32768) (h8 : off % 8 = 0) : ImplX (.tls (.cpuSet off v)) := by
  refine ImplX.of ?_
  obtain ⟨q1, q2, _⟩ := ens_ne v (Or.inr rfl)
  have q3 := ens_ne16 v
  refine ((seg_ensure hv (Or.inr rfl)).tp.seq ((seg_cpu (Or.inl rfl)).seq
    (seg_w (dec_str (t := (ensureSrc v 17).2) (n := 16) (off := off) (by omega) (by decide) h1 h8)))).mono ?_
  rintro m m' ⟨m1, ⟨⟨b1, b2, b3, b4, b5⟩, b6⟩, m2, ⟨a1, a2, a3, a4, a5⟩, e⟩ c K B hp
  have hb : m2.reg 16 = cpuB c.fs B.s := by rw [a1, b6, b3, hp.tp rfl]; exact hp.rep.readO hp.base
  have rv : m2.reg (ensureSrc v 17).2 = B.s.reg v := by
    rw [a2 _ q2 q3, b1]; exact hp.rep.regs v hv (hp.uses v (by simp [XOp.uses, TOp.uses]))
  rw [ex_str' q1 (by decide), hb, rv, a3, b3] at e
  subst e
  refine hp.rep.store (a := cpuB c.fs B.s + UInt64.ofNat off) (v := B.s.reg v) (w := 8) hp.span (fun r hr => ?_) (a4.trans b4) rfl
    (flagsOk_keep rfl rfl (a5.trans b5) hp.rep.flags) rfl rfl
  obtain ⟨h1, _, _, h2, h3⟩ := lf hr
  exact (a2 r h1 h2).trans (b2 r h3)

theorem sapAddr_ok {d p : Nat} (hd : okReg d) (hq : okReg p) : ImplX (.sapAddr d p) := by
  refine ImplX.of ?_
  have hl := dregS_lt (Or.inr rfl) d
  obtain ⟨p1, _, _⟩ := ens_ne p (Or.inl rfl)
  refine dst_arm (Or.inr rfl) hd rfl ((seg_ensure hq (Or.inl rfl)).seq
    (seg_cons (dec_ldur (sz := 3) (t := dregS 17 d) (n := (ensureSrc p 16).2) (o := 511) (by decide) (by omega) (by omega) (by decide)) <|
     seg_w (dec_lsl (d := dregS 17 d) (n := dregS 17 d) (k := 1) (by omega) (by omega) (by decide) (by decide)))) ?_
  rintro c K B m m' hp ⟨m1, ⟨a1, a2, a3, a4, a5⟩, e⟩
  have hr := hp.rep.readO (a := B.s.reg p - 1) (w := 8) hp.span
  rw [ex_ldur hl p1, ex_lsl hl, rz_of hl, a1, hp.rep.regs p hq (hp.uses p (.head _)), a3,
    show B.s.reg p + UInt64.ofInt (sext 511 9) = B.s.reg p - 1 by rw [UInt64.sub_eq_add_neg]; rfl] at e
  subst e
  refine ⟨readZ B.s.mem (B.s.reg p - 1) 8 <<< 1, ⟨?_, fun q h1 h2 => ?_, a3, a4⟩, rfl, rfl, .inr ⟨rfl, rfl, a5⟩⟩
  · simp only [A.put, upd, if_true]; rw [← hr]; rfl
  · obtain ⟨_, _, q3, _⟩ := nf h1
    simp [A.put, upd, h2]; exact a2 q q3

theorem f32ref_ok {d a i : Nat} (hd : okReg d) (ha : okReg a) (hi : okReg i) : ImplX (.f32ref d a i) := by
  refine ImplX.of ?_
  have hl := dregS_lt (Or.inl rfl) d
  obtain ⟨p1, _, _⟩ := ens_ne a (Or.inl rfl)
  obtain ⟨q1, _, _⟩ := ens_ne i (Or.inr rfl)
  refine dst_arm (Or.inl rfl) hd rfl ((seg_two ha hi (Or.inl ⟨rfl, rfl⟩)).seq
    (seg_cons (dec_addLsl (d := 9) (n := (ensureSrc a 16).2) (m := (ensureSrc i 17).2) (k := 1) (by decide) (by omega) (by omega) (by decide) (by decide)) <|
    seg_cons (dec_ldur (sz := 2) (t := dregS 16 d) (n := 9) (o := 7) (by decide) (by omega) (by decide) (by decide)) <|
    seg_w (dec_lsl (d := dregS 16 d) (n := dregS 16 d) (k := 1) (by omega) (by omega) (by decide) (by decide)))) ?_
  rintro c K B m m' hp ⟨m1, h2, e⟩
  obtain ⟨ra, ri⟩ := two_regs h2 hp.rep ha hi (hp.uses a (by simp [XOp.uses])) (hp.uses i (by simp [XOp.uses]))
  obtain ⟨_, _, a3, a4, a5, a7⟩ := h2
  rw [ex_addlsl (by decide) p1 q1, ex_ldur hl (by decide), ex_lsl hl, rz_of hl, ra, ri] at e
  have hr := hp.rep.readO (a := f32a B.s a i) (w := 4) hp.span
  subst e
  refine ⟨readZ B.s.mem (f32a B.s a i) 4 <<< 1, ⟨?_, fun q h1 h2 => ?_, a4, a5⟩, rfl, rfl, .inr ⟨rfl, rfl, a7⟩⟩
  · simp only [A.put, upd, if_true]; rw [a4, ← hr]; rfl
  · obtain ⟨q1, _, q3, q4⟩ := nf h1
    simp [A.put, upd, h2, q1]; exact a3 q q3 q4

theorem f32set_ok {a i v : Nat} (ha : okReg a) (hi : okReg i) (hv : okReg v) : ImplX (.f32set a i v) := by
  refine ImplX.of ?_
  obtain ⟨p1, p2, _⟩ := ens_ne a (Or.inl rfl)
  obtain ⟨q1, q2, _⟩ := ens_ne i (Or.inr rfl)
  obtain ⟨r1, r2⟩ := ens9_ne v
  refine (((seg_two ha hi (Or.inl ⟨rfl, rfl⟩)).seq (seg_ensure9 hv)).seq
    (seg_cons (dec_addLsl (d := 10) (n := (ensureSrc a 16).2) (m := (ensureSrc i 17).2) (k := 1) (by decide) (by omega) (by omega) (by decide) (by decide)) <|
    seg_cons (dec_asr (d := 11) (n := (ensureSrc v 9).2) (k := 1) (by decide) (by omega) (by decide)) <|
    seg_w (dec_stur (sz := 2) (t := 11) (n := 10) (o := 7) (by decide) (by decide) (by decide) (by decide)))).mono ?_
  rintro m m' ⟨m2, ⟨m1, h2, b1, b2, b3, b4, b5⟩, e⟩ c K B hp
  obtain ⟨ra, ri⟩ := two_regs h2 hp.rep ha hi (hp.uses a (by simp [XOp.uses])) (hp.uses i (by simp [XOp.uses]))
  obtain ⟨_, _, a3, a4, a5, a7⟩ := h2
  have rv : m2.reg (ensureSrc v 9).2 = B.s.reg v := by
    rw [b1, ← hp.rep.regs v hv (hp.uses v (by simp [XOp.uses]))]
    exact vget_congr a4 (a3 29 (by decide) (by decide)) fun p hp' => a3 p (phys_ok hp').2.1 (phys_ok hp').2.2.1
  rw [← b2 _ p2] at ra; rw [← b2 _ q2] at ri
  rw [ex_addlsl (by decide) p1 q1, ex_asr (by decide), ex_stur (by decide) (by decide), ra, ri] at e
  subst e
  refine hp.rep.store (a := f32a B.s a i) (v := sarW (B.s.reg v) 1) (w := 4) hp.span (fun r hr => ?_) (b4.trans a5) ?_
    (flagsOk_keep rfl rfl (b5.trans a7) hp.rep.flags) rfl rfl
  · obtain ⟨h1, h2, h3, h4, h5⟩ := lf hr
    simp [A.put, upd, h2, h3]; rw [b2 r h1]; exact a3 r h4 h5
  · simp only [A.put, upd, A.rz, if_true, Nat.reduceEqDiff, if_false, if_neg (show (ensureSrc v 9).2 ≠ 31 by omega), if_neg r2]
    rw [rv, b3, a4]; rfl

/-- The exchange, the old word in x9. -/
theorem seg_xchg {a v : Nat} (ha : okReg a) (hv : okReg v) : Seg (((ensureSrc a 16).1 ++ (ensureSrc v 17).1) ++ [eLdaxr 9 (ensureSrc a 16).2, eStlxr 10 (ensureSrc v 17).2 (ensureSrc a 16).2])
    (fun m m' => ∃ m1, Two a v (ensureSrc a 16).2 (ensureSrc v 17).2 m m1 ∧ (∀ r, r ≠ 9 → r ≠ 10 → m'.reg r = m1.reg r) ∧ m'.sp = m1.sp ∧ m'.fl = m1.fl ∧
      m'.reg 9 = read64 m1.mem (m1.reg (ensureSrc a 16).2) ∧ m'.reg 10 = 0 ∧
      m'.mem = write64 m1.mem (m1.reg (ensureSrc a 16).2) (m1.reg (ensureSrc v 17).2)) := by
  obtain ⟨p1, p2, p3⟩ := ens_ne a (Or.inl rfl)
  obtain ⟨q1, q2, _⟩ := ens_ne v (Or.inr rfl)
  refine ((seg_two ha hv (Or.inl ⟨rfl, rfl⟩)).seq (seg_cons (dec_ldaxr (t := 9) (n := (ensureSrc a 16).2) (by decide) (by omega)) <|
    seg_w (dec_stlxr (s := 10) (t := (ensureSrc v 17).2) (n := (ensureSrc a 16).2) (by decide) (by omega) (by omega)))).mono ?_
  rintro m m' ⟨m1, h2, e⟩
  rw [ex_ldaxr (by decide) p1, ex_stlxr (by decide) q1 p1] at e
  subst e
  refine ⟨m1, h2, fun r h1 h2 => by simp [A.put, upd, h1, h2], rfl, rfl, by simp [A.put, upd], by simp [A.put, upd], ?_⟩
  simp [A.put, upd, p2, q2]

/-- The old word to Vd. -/
theorem seg_old {d : Nat} (hd : okReg d) : Seg ([eDmb, eMovReg (dregS 16 d) 9] ++ stored 16 d) (fun m m' => ∀ w, m.reg 9 = w → WrH d w m m' ∧ m'.fl = m.fl) := by
  have hl := dregS_lt (Or.inl rfl) d
  refine ((seg_cons dec_dmb <| seg_w (dec_orrReg (d := dregS 16 d) (n := 31) (m := 9) (by omega) (by decide) (by decide))).seq (seg_stored (Or.inl rfl) hd)).mono ?_
  rintro m m' ⟨m1, e, h⟩ w hw
  rw [ex_dmb, ex_mov hl (by decide)] at e
  obtain ⟨W, F⟩ := h m w (by rw [e]; simp only [A.put, upd, if_true]; exact hw) (fun q _ h => by rw [e]; simp [A.put, A.next, upd, h]) (by rw [e]; rfl) (by rw [e]; rfl)
  exact ⟨W, F.trans (by rw [e]; rfl)⟩

theorem xchg_ok {d a v : Nat} (hd : okReg d) (ha : okReg a) (hv : okReg v) : ImplX (.tls (.xchg d a v)) := by
  intro code base i c K B m hp h1 h2 h3
  have hs := seg_xchg ha hv
  have ht := seg_old hd
  have em : emitX (.tls (.xchg d a v)) = (((ensureSrc a 16).1 ++ (ensureSrc v 17).1) ++
      [eLdaxr 9 (ensureSrc a 16).2, eStlxr 10 (ensureSrc v 17).2 (ensureSrc a 16).2]) ++
      (eBack2 :: ([eDmb, eMovReg (dregS 16 d) 9] ++ stored 16 d)) := rfl
  rw [em] at h2 h3 ⊢
  generalize ((ensureSrc a 16).1 ++ (ensureSrc v 17).1) ++
      [eLdaxr 9 (ensureSrc a 16).2, eStlxr 10 (ensureSrc v 17).2 (ensureSrc a 16).2] = T at hs h2 h3 ⊢
  generalize [eDmb, eMovReg (dregS 16 d) 9] ++ stored 16 d = T2 at ht h2 h3 ⊢
  simp only [List.length_append, List.length_cons] at h2 ⊢
  refine (hs.reach h1 (by omega) ((List.prefix_append _ _).trans h3)).trans fun m2 hp2 ⟨m1, h2', b1, b2, b3, b4, b5, b6⟩ => ?_
  obtain ⟨ra, rv⟩ := two_regs h2' hp.rep ha hv (hp.uses a (by simp [XOp.uses, TOp.uses])) (hp.uses v (by simp [XOp.uses, TOp.uses]))
  obtain ⟨_, _, a3, a4, a5, a7⟩ := h2'
  have hr := hp.rep.readO (a := B.s.reg a) (w := 8) hp.span
  rw [ra, a4, ← readZ_8, hr] at b4
  rw [ra, rv, a4] at b6
  have h4 := prefix_right h3
  refine (reach_1 (j := i + T.length + 1) dec_back2 hp2 h4 (by
    simp only [exec, A.rz, b5]; exact pc_next hp2 (by omega))).trans fun m3 hp3 e => ?_
  have e : m3 = { m2 with pc := m2.pc + 4 } := by rw [e]; simp [exec, A.rz, b5]
  have h5 := prefix_right (t := [eBack2]) h4
  rw [show i + (T.length + (T2.length + 1)) = i + T.length + 1 + T2.length by omega]
  have R3 : ARep c K { B with s := { B.s with mem := writeN B.s.mem (B.s.reg a) (B.s.reg v) 8 } } m3 := by
    refine hp.rep.store (a := B.s.reg a) (v := B.s.reg v) (w := 8) hp.span (fun r hr => ?_) (by rw [e]; exact b2.trans a5) (by rw [e]; exact b6)
      (flagsOk_keep rfl rfl (by rw [e]; exact b3.trans a7) hp.rep.flags) rfl rfl
    obtain ⟨h1, h2, _, h4, h5⟩ := lf hr
    rw [e]; exact (b1 r h1 h2).trans (a3 r h4 h5)
  refine (ht.reach hp3 (by omega) h5).mono fun m4 h => ?_
  obtain ⟨W, F⟩ := h (readZ B.s.mem (B.s.reg a) 8) (by rw [e]; exact b4)
  exact R3.wrh hd W (flagsOk_keep rfl rfl F R3.flags) rfl rfl

theorem seg_cvHi {p i : Nat} (hp : p < 27) (hi : i < 2 ^ 21) : Seg (cvHi p i) (fun m m' =>
    m'.reg p = m.reg p + UInt64.ofNat (i / 4096 * 8 * 4096) ∧ (∀ q, q ≠ p → m'.reg q = m.reg q) ∧ m'.mem = m.mem ∧ m'.sp = m.sp) := by
  unfold cvHi
  split
  · refine (seg_w (dec_addImm12 (by omega) (by omega) (by omega))).mono fun m m' e => ?_
    rw [ex_addI (by omega) (by omega)] at e; subst e
    exact ⟨by simp [A.put, upd], fun q h => by simp [A.put, upd, h], rfl, rfl⟩
  · refine seg_nil.mono fun m m' e => ?_
    subst e
    rw [show i / 4096 * 8 * 4096 = 0 by omega]
    exact ⟨(UInt64.add_zero _).symm, fun _ _ => rfl, rfl, rfl⟩

theorem cv_sum (v : UInt64) {i : Nat} (hi : i < 2 ^ 21) :
    v + UInt64.ofNat 7 + UInt64.ofNat (i / 4096 * 8 * 4096) + UInt64.ofNat (i % 4096 * 8) = v + UInt64.ofNat (8 * i + 7) := by
  rw [UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add]
  congr 2; omega

/-- A constant through the vector. -/
theorem constV_ok {d i : Nat} {r : UInt64} (hd : okReg d) (hi : i < 2 ^ 21) : ImplX (.constV d r i) := by
  refine ImplX.of ?_
  have hl := dregS_lt (Or.inl rfl) d
  have hl' : dregS 16 d < 27 := (dst_ok (Or.inl rfl) d).1
  refine dst_arm (Or.inl rfl) hd rfl ((seg_loadImm hl' r.toNat_lt).seq
    (seg_cons (dec_ldr (t := dregS 16 d) (n := dregS 16 d) (off := 0) (by omega) (by omega) (by decide) (by decide)) <|
     seg_cons (dec_addImm (d := dregS 16 d) (n := dregS 16 d) (i := 7) (by omega) (by omega) (by decide)) <|
     (seg_cvHi hl' hi).seq (seg_w (dec_ldr (t := dregS 16 d) (n := dregS 16 d) (off := i % 4096 * 8) (by omega) (by omega) (by omega) (by omega))))) ?_
  rintro c K B m m' hp ⟨m1, ⟨a1, a2, a3, _⟩, m2, ⟨b1, b2, b3, b4⟩, e⟩
  have hb := hp.rep.readO (a := r) (w := 8) hp.base
  have hr := hp.rep.readO (a := cvA B.s r i) (w := 8) hp.span
  rw [ex_ldr hl hl, ex_addI hl hl] at b1 b2 b3 b4
  have r1 : m1.reg (dregS 16 d) + UInt64.ofNat 0 = r := by
    rw [a1]; simp only [upd, if_true]; rw [UInt64.ofNat_toNat, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
  have v : m2.reg (dregS 16 d) + UInt64.ofNat (i % 4096 * 8) = cvA B.s r i := by
    have w : read64 m1.mem r = readZ B.s.mem r 8 := by rw [a2, ← readZ_8, hb]
    have g : ((m1.put (dregS 16 d) (read64 m1.mem (m1.reg (dregS 16 d) + UInt64.ofNat 0))).reg (dregS 16 d)) = readZ B.s.mem r 8 := by
      rw [r1, w]; exact if_pos rfl
    rw [b1, show ∀ (x : A) (w : UInt64), (x.put (dregS 16 d) w).reg (dregS 16 d) = w from fun _ _ => if_pos rfl, g]
    exact cv_sum _ hi
  rw [ex_ldr hl hl, v, b3] at e
  subst e
  refine ⟨readZ B.s.mem (cvA B.s r i) 8, ⟨?_, fun q h1 h2 => ?_, b3.trans a2, b4.trans a3⟩, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  · simp only [A.put, upd, if_true]
    show read64 m1.mem _ = _
    rw [a2, ← readZ_8, hr]
  · simp only [A.put, upd, if_neg h2]
    rw [b2 q h2]; simp only [A.put, upd, if_neg h2]; rw [a1]; simp [upd, h2]

end A64proof
