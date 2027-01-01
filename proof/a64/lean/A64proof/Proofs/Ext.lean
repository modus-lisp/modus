import A64proof.Proofs.MulDiv

/-!
# Slice 7: the templates of `XOp`

`emitX_ok`: each template, run from a machine that represents an activation, ends in one that
represents the activation after it.
-/

namespace A64proof
open Mvmproof

variable [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m' m1 : A}

theorem win_nargs : (0x10000000 : UInt64) + UInt64.ofNat 0x150 = nargsA := by decide
theorem win_mv : (0x10000000 : UInt64) + UInt64.ofNat 0x90 = mvA := by decide
theorem win_stop : (0x10000000 : UInt64) + UInt64.ofNat 0xFC8 = stopFlag := by decide

/-- `ARep.store` with the state after spelled out. -/
theorem ARep.storeK (h : ARep c K B m) {a v : UInt64} {w : Nat} {s' : S} (hO : ∀ i : Nat, i < w → c.O (a + i.toUInt64))
    (hr : ∀ r, Live r → m'.reg r = m.reg r) (hsp : m'.sp = m.sp) (hm : m'.mem = writeN m.mem a v w) (hf : m'.fl = m.fl)
    (e : s' = { B.s with mem := writeN B.s.mem a v w }) : ARep c K { B with s := s' } m' := by
  have hx : FlagsOk s' m' := flagsOk_keep (s := B.s) (by rw [e]) (by rw [e]) hf h.flags
  exact h.store hO hr hsp hm hx (by rw [e]) (by rw [e])

theorem stepX_setNargs (fs : UInt64) (s : S) (n : Nat) : stepX fs s (.tls (.setNargs n)) =
    { s with mem := writeN s.mem (fs + nargsA) (UInt64.ofNat n) 4 } := rfl
theorem stepX_setMv (fs : UInt64) (s : S) (n : Nat) : stepX fs s (.tls (.setMv n)) =
    { s with mem := writeN s.mem (fs + mvA) (UInt64.ofNat (2 * n)) 8 } := rfl

theorem skip_ok (b : Bool) : ImplX (.skip b) := by
  refine ImplX.of ?_
  have key : ∀ m m' : A, (∀ r, m'.reg r = m.reg r) → m'.sp = m.sp → m'.mem = m.mem → m'.fl = m.fl → ∀ c K B, Pre c K B (.skip b) m →
      ARep c (kX (.skip b) K) { B with s := stepX c.fs B.s (.skip b) } m' := fun m m' h1 h2 h3 h4 c K B hp =>
    hp.rep.same (fun r _ => h1 r) h2 h3 (flagsOk_keep rfl rfl h4 hp.rep.flags) rfl rfl
  cases b with
  | false => exact seg_nil.mono fun m m' h => key m m' (by subst h; exact fun _ => rfl) (by rw [h]) (by rw [h]) (by rw [h])
  | true =>
    refine (seg_w dec_dmb).mono fun m m' h => ?_
    rw [ex_dmb] at h; exact key m m' (by subst h; exact fun _ => rfl) (by rw [h]; rfl) (by rw [h]; rfl) (by rw [h]; rfl)

theorem fence_ok : ImplX (.tls .fence) := by
  refine ImplX.of ?_
  refine (seg_w dec_dmb).mono fun m m' h c K B hp => ?_
  rw [ex_dmb] at h; subst h
  exact hp.rep.same (fun _ _ => rfl) rfl rfl (flagsOk_keep rfl rfl rfl hp.rep.flags) rfl rfl

theorem setNargs_ok {n : Nat} (hn : n < 256) : ImplX (.tls (.setNargs n)) := by
  refine ImplX.of ?_
  refine (seg_cons (dec_movz (d := 16) (i := n) (hw := 0) (by decide) (by omega) (by decide)) <|
    (seg_win (off := 0x150) (by decide)).seq (seg_sturS (sz := 2) (t := 16) (n := 17) (by decide) (by decide) (by decide))).mono ?_
  rintro m m' ⟨m1, h, e⟩ c K B hp
  rw [ex_movz (by decide)] at h
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  simp only [A.put, A.fl] at a3 a4 a5
  have r17 : m1.reg 17 = c.fs + nargsA := by
    simp only [A.put, upd, Nat.reduceEqDiff, if_false, hp.tp rfl, hp.rep.r18] at a1
    rw [a1, win_nargs]
  have r16 : m1.reg 16 = UInt64.ofNat n := by
    rw [a2 16 (by decide) (by decide)]; simp [A.put, upd]
  subst e
  refine hp.rep.storeK (a := c.fs + nargsA) (v := UInt64.ofNat n) (w := 4) hp.span (fun r hr => ?_) a4 ?_
    (by simp only [A.st, A.fl]; exact a5) (stepX_setNargs _ _ _)
  · obtain ⟨h1, _, _, h2, h3⟩ := lf hr
    show m1.reg r = _; rw [a2 r h1 h3]; simp [A.put, upd, h2]
  · show writeN m1.mem (m1.reg 17) (m1.reg 16) (2 ^ 2) = _
    rw [r17, r16, a3]

theorem setMv_ok {n : Nat} (hn : n < 256) : ImplX (.tls (.setMv n)) := by
  refine ImplX.of ?_
  refine (seg_cons (dec_movz (d := 16) (i := 2 * n) (hw := 0) (by decide) (by omega) (by decide)) <|
    (seg_win (off := 0x90) (by decide)).seq (seg_w (dec_str (t := 16) (n := 17) (off := 0) (by decide) (by decide) (by decide) (by decide)))).mono ?_
  rintro m m' ⟨m1, h, e⟩ c K B hp
  rw [ex_movz (by decide)] at h
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  simp only [A.put, A.fl] at a3 a4 a5
  have r17 : m1.reg 17 = c.fs + mvA := by
    simp only [A.put, upd, Nat.reduceEqDiff, if_false, hp.tp rfl, hp.rep.r18] at a1
    rw [a1, win_mv]
  have r16 : m1.reg 16 = UInt64.ofNat (2 * n) := by
    rw [a2 16 (by decide) (by decide)]; simp [A.put, upd]
  rw [ex_str' (by decide) (by decide)] at e
  subst e
  refine hp.rep.storeK (a := c.fs + mvA) (v := UInt64.ofNat (2 * n)) (w := 8) hp.span (fun r hr => ?_) a4 ?_
    (by simp only [A.st, A.fl]; exact a5) (stepX_setMv _ _ _)
  · obtain ⟨h1, _, _, h2, h3⟩ := lf hr
    show m1.reg r = _; rw [a2 r h1 h3]; simp [A.put, upd, h2]
  · show write64 m1.mem (m1.reg 17 + UInt64.ofNat 0) (m1.reg 16) = _
    rw [r17, r16, a3, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, writeN_8]

theorem getNargs_ok {d : Nat} (hd : okReg d) : ImplX (.tls (.getNargs d)) := by
  refine ImplX.of ?_
  have hl := dregS_lt (Or.inl rfl) d
  refine dst_arm (Or.inl rfl) hd rfl ((seg_win (off := 0x150) (by decide)).seq ((seg_ldurS (sz := 2) (t := dregS 16 d) (n := 17) (by decide) hl (by decide)).seq
    (seg_w (dec_lsl (d := dregS 16 d) (n := dregS 16 d) (k := 1) (by omega) (by omega) (by decide) (by decide))))) ?_
  rintro c K B m m' hp ⟨m1, ⟨a1, a2, a3, a4, a5⟩, m2, e2, e⟩
  rw [ex_lsl hl, rz_of hl] at e
  have r17 : m1.reg 17 = c.fs + nargsA := by rw [a1, hp.tp rfl, hp.rep.r18, win_nargs]
  have hr := hp.rep.readO (a := c.fs + nargsA) (w := 4) hp.span
  subst e2; subst e
  refine ⟨readZ B.s.mem (c.fs + nargsA) 4 <<< 1, ⟨?_, fun q h1 h2 => ?_, a3, a4⟩, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  · simp only [A.put, upd, if_true]; rw [r17, a3, ← hr]; rfl
  · obtain ⟨q1, _, _, q4⟩ := nf h1
    simp [A.put, upd, h2]; exact a2 q q1 q4

theorem tlsLoad_ok {d a w : Nat} (hd : okReg d) (ha : okReg a) (hw : w < 4) : ImplX (.tls (.load d a w)) := by
  refine ImplX.of ?_
  have hl := dregS_lt (Or.inr rfl) d
  obtain ⟨p1, p2, _⟩ := ens_ne a (Or.inl rfl)
  refine dst_arm (Or.inr rfl) hd rfl ((seg_ensure ha (Or.inl rfl)).tp.seq (seg_cons (dec_mrsTp (t := 9) (by decide)) <|
    seg_cons (dec_addReg (d := 9) (n := 9) (m := (ensureSrc a 16).2) (by decide) (by decide) (by omega)) <|
    seg_ldurS (sz := w) (t := dregS 17 d) (n := 9) hw hl (by decide))) ?_
  rintro c K B m m' hp ⟨m1, ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩, e⟩
  rw [ex_mrsTp (by decide), ex_addR (by decide)] at e
  have tp1 : m1.tp = c.fs := a6.trans (hp.tp rfl)
  have ra : vget m a = B.s.reg a := hp.rep.regs a ha (hp.uses a (.head _))
  have hr := hp.rep.readO (a := c.fs + B.s.reg a) (w := 2 ^ w) hp.span
  subst e
  refine ⟨readZ B.s.mem (c.fs + B.s.reg a) (2 ^ w), ⟨?_, fun q h1 h2 => ?_, a3, a4⟩, rfl, rfl, .inr ⟨rfl, rfl, a5⟩⟩
  · simp only [A.put, upd, A.rz, if_true, Nat.reduceEqDiff, if_false, if_neg (show (ensureSrc a 16).2 ≠ 31 by omega), if_neg p2]
    rw [a1, ra, a3, tp1, ← hr]
  · obtain ⟨q1, _, q3, _⟩ := nf h1
    simp [A.put, upd, h2, q1]; exact a2 q q3

/-- Two operands, then more. -/
theorem two_regs {a b : Nat} (h : Two a b (ensureSrc a 16).2 (ensureSrc b 17).2 m m1) (hp : ARep c K B m) (ha : okReg a) (hb : okReg b)
    (ka : K a = false) (kb : K b = false) : m1.reg (ensureSrc a 16).2 = B.s.reg a ∧ m1.reg (ensureSrc b 17).2 = B.s.reg b :=
  ⟨h.1.trans (hp.regs a ha ka), h.2.1.trans (hp.regs b hb kb)⟩

theorem tlsStore_ok {a v w : Nat} (ha : okReg a) (hv : okReg v) (hw : w < 4) : ImplX (.tls (.store a v w)) := by
  refine ImplX.of ?_
  obtain ⟨p1, p2, _⟩ := ens_ne a (Or.inl rfl)
  obtain ⟨q1, q2, _⟩ := ens_ne v (Or.inr rfl)
  refine ((seg_two ha hv (Or.inl ⟨rfl, rfl⟩)).tp.seq (seg_cons (dec_mrsTp (t := 9) (by decide)) <|
    seg_cons (dec_addReg (d := 9) (n := 9) (m := (ensureSrc a 16).2) (by decide) (by decide) (by omega)) <|
    seg_sturS (sz := w) (t := (ensureSrc v 17).2) (n := 9) hw q1 (by decide))).mono ?_
  rintro m m' ⟨m1, ⟨h2, a6⟩, e⟩ c K B hp
  obtain ⟨ra, rv⟩ := two_regs h2 hp.rep ha hv (hp.uses a (by simp [XOp.uses, TOp.uses])) (hp.uses v (by simp [XOp.uses, TOp.uses]))
  obtain ⟨_, _, a3, a4, a5, a7⟩ := h2
  rw [ex_mrsTp (by decide), ex_addR (by decide)] at e
  have tp1 : m1.tp = c.fs := a6.trans (hp.tp rfl)
  subst e
  refine hp.rep.store (a := c.fs + B.s.reg a) (v := B.s.reg v) (w := 2 ^ w) hp.span (fun r hr => ?_) a5 ?_
    (flagsOk_keep rfl rfl a7 hp.rep.flags) rfl rfl
  · obtain ⟨h1, _, _, h2, h3⟩ := lf hr
    simp [A.st, A.put, upd, h1]; exact a3 r h2 h3
  · simp only [A.st, A.put, upd, A.rz, if_true, Nat.reduceEqDiff, if_false, if_neg (show (ensureSrc a 16).2 ≠ 31 by omega), if_neg p2, if_neg q2]
    rw [ra, rv, a4, tp1]

theorem u8ref_ok {d a i : Nat} (hd : okReg d) (ha : okReg a) (hi : okReg i) : ImplX (.u8ref d a i) := by
  refine ImplX.of ?_
  have hl := dregS_lt (Or.inl rfl) d
  obtain ⟨p1, p2, _⟩ := ens_ne a (Or.inl rfl)
  obtain ⟨q1, q2, _⟩ := ens_ne i (Or.inr rfl)
  refine dst_arm (Or.inl rfl) hd rfl ((seg_two ha hi (Or.inl ⟨rfl, rfl⟩)).seq
    (seg_cons (dec_addAsr (d := 9) (n := (ensureSrc a 16).2) (m := (ensureSrc i 17).2) (k := 1) (by decide) (by omega) (by omega) (by decide)) <|
    seg_cons (dec_ldrbI (t := dregS 16 d) (n := 9) (o := 7) (by omega) (by decide) (by decide)) <|
    seg_w (dec_lsl (d := dregS 16 d) (n := dregS 16 d) (k := 1) (by omega) (by omega) (by decide) (by decide)))) ?_
  rintro c K B m m' hp ⟨m1, h2, e⟩
  obtain ⟨ra, ri⟩ := two_regs h2 hp.rep ha hi (hp.uses a (by simp [XOp.uses])) (hp.uses i (by simp [XOp.uses]))
  obtain ⟨_, _, a3, a4, a5, _⟩ := h2
  rw [ex_addAsr (by decide) p1 q1, ex_ldrb hl (by decide), ex_lsl hl, rz_of hl, ra, ri] at e
  have hr := hp.rep.readO (a := u8a B.s a i) (w := 1) hp.span
  subst e
  refine ⟨readZ B.s.mem (u8a B.s a i) 1 <<< 1, ⟨?_, fun q h1 h2 => ?_, a4, a5⟩, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  · simp only [A.put, upd, if_true]; rw [a4, ← hr]; rfl
  · obtain ⟨q1, _, q3, q4⟩ := nf h1
    simp [A.put, upd, h2, q1]; exact a3 q q3 q4

theorem u8set_ok {a i v : Nat} (ha : okReg a) (hi : okReg i) (hv : okReg v) : ImplX (.u8set a i v) := by
  refine ImplX.of ?_
  obtain ⟨p1, p2, p3⟩ := ens_ne a (Or.inl rfl)
  obtain ⟨q1, q2, q3⟩ := ens_ne i (Or.inr rfl)
  obtain ⟨r1, r2⟩ := ens9_ne v
  refine (((seg_two ha hi (Or.inl ⟨rfl, rfl⟩)).seq (seg_ensure9 hv)).seq
    (seg_cons (dec_addAsr (d := 10) (n := (ensureSrc a 16).2) (m := (ensureSrc i 17).2) (k := 1) (by decide) (by omega) (by omega) (by decide)) <|
    seg_cons (dec_asr (d := 11) (n := (ensureSrc v 9).2) (k := 1) (by decide) (by omega) (by decide)) <|
    seg_w (dec_strbI (t := 11) (n := 10) (o := 7) (by decide) (by decide) (by decide)))).mono ?_
  rintro m m' ⟨m2, ⟨m1, h2, b1, b2, b3, b4, b5⟩, e⟩ c K B hp
  obtain ⟨ra, ri⟩ := two_regs h2 hp.rep ha hi (hp.uses a (by simp [XOp.uses])) (hp.uses i (by simp [XOp.uses]))
  obtain ⟨_, _, a3, a4, a5, a7⟩ := h2
  have rv : m2.reg (ensureSrc v 9).2 = B.s.reg v := by
    rw [b1, ← hp.rep.regs v hv (hp.uses v (by simp [XOp.uses]))]
    exact vget_congr a4 (a3 29 (by decide) (by decide)) fun p hp' => a3 p (phys_ok hp').2.1 (phys_ok hp').2.2.1
  rw [← b2 _ p2] at ra; rw [← b2 _ q2] at ri
  rw [ex_addAsr (by decide) p1 q1, ex_asr (by decide), ex_strb (by decide) (by decide), ra, ri] at e
  subst e
  refine hp.rep.store (a := u8a B.s a i) (v := sarW (B.s.reg v) 1) (w := 1) hp.span (fun r hr => ?_) (b4.trans a5) ?_
    (flagsOk_none _ rfl rfl) rfl rfl
  · obtain ⟨h1, h2, h3, h4, h5⟩ := lf hr
    simp [A.st, A.put, upd, h2, h3]; rw [b2 r h1]; exact a3 r h4 h5
  · simp only [A.st, A.put, upd, A.rz, if_true, Nat.reduceEqDiff, if_false, if_neg (show (ensureSrc v 9).2 ≠ 31 by omega), if_neg r2]
    rw [rv, b3, a4]; rfl

theorem lic_ok {d : Nat} {w : UInt64} {four : Bool} (hd : okReg d) (hw : four = false → w.toNat < 2 ^ 32) :
    ImplX (.lic d w four) := by
  refine ImplX.of ?_
  have hl := dregS_lt (Or.inl rfl) d
  have hl' : dregS 16 d < 27 := (dst_ok (Or.inl rfl) d).1
  have hb : ∀ j, w.toNat / 2 ^ (16 * j) % 65536 < 65536 := fun j => Nat.mod_lt _ (by decide)
  have hv := val_chunks w.toNat_lt
  let cs : List (Nat × Nat) := if four then [(1, w.toNat / 2 ^ (16 * 1) % 65536), (2, w.toNat / 2 ^ (16 * 2) % 65536), (3, w.toNat / 2 ^ (16 * 3) % 65536)]
    else [(1, w.toNat / 2 ^ (16 * 1) % 65536)]
  have hs : UInt64.ofNat (w.toNat / 2 ^ (16 * 0) % 65536 * hwv 0 + val cs) = w := by
    rw [show w.toNat / 2 ^ (16 * 0) % 65536 * hwv 0 + val cs = w.toNat from ?_, UInt64.ofNat_toNat]
    cases four with
    | true =>
      refine Eq.trans ?_ hv
      show w.toNat / 1 % 65536 * hwv 0 + _ = _
      rw [Nat.div_one]; rfl
    | false =>
      have := hw rfl
      show w.toNat / 2 ^ 0 % 65536 * 1 + (w.toNat / 2 ^ 16 % 65536 * 65536 + 0) = w.toNat
      omega
  have hc : ∀ p ∈ cs, 1 ≤ p.1 ∧ p.1 < 4 ∧ p.2 < 65536 := by
    intro p hp
    cases four with
    | true =>
      have hp : p ∈ [(1, w.toNat / 2 ^ (16 * 1) % 65536), (2, w.toNat / 2 ^ (16 * 2) % 65536), (3, w.toNat / 2 ^ (16 * 3) % 65536)] := hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact ⟨by simp, by simp, hb _⟩
    | false =>
      have hp : p ∈ [(1, w.toNat / 2 ^ (16 * 1) % 65536)] := hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; exact ⟨by simp, by simp, hb _⟩
  have ho : cs.Pairwise (·.1 < ·.1) := by cases four <;> simp [cs]
  have h0 : w.toNat / 2 ^ (16 * 0) % 65536 * hwv 0 < hwv 1 := by have := hb 0; show _ * 1 < 65536; omega
  refine dst_arm (Or.inl rfl) hd rfl ((seg_movz_one (j := 0) hl' (by decide) (hb 0)).seq (seg_movks hl' cs 1 _ h0 (by decide) hc ho)) ?_
  rintro c K B m m' hp ⟨m1, ⟨a1, a2, a3, a4⟩, h⟩
  obtain ⟨b1, b2, b3, b4⟩ := h (by
    rw [a1]; simp only [upd, if_true]; rw [UInt64.toNat_ofNat']
    have := hb 0; exact Nat.mod_eq_of_lt (by show _ * 1 < _; omega))
  rw [hs] at b1
  refine ⟨w, ⟨by rw [b1]; simp [upd], fun q _ h2 => ?_, b2.trans a2, b3.trans a3⟩, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  rw [b1, a1]; simp [upd, h2]

theorem logi_ok {k : LogK} {d a : Nat} {w : UInt64} (hd : okReg d) (ha : okReg a) : ImplX (.logi k d a w) := by
  refine ImplX.of ?_
  have hl := dregS_lt (Or.inl rfl) d
  obtain ⟨p1, _, _⟩ := ens_ne a (Or.inl rfl)
  have p17 := (ensure_ne17 a).1
  -- the operation, either way
  have key : Seg (match bmImm w with
      | some f => [eLogi k (dregS 16 d) (ensureSrc a 16).2 f.1 f.2.1 f.2.2]
      | none => loadImm 17 w.toNat ++ [k.eReg (dregS 16 d) (ensureSrc a 16).2 17])
      (fun m m' => m'.reg (dregS 16 d) = k.val (m.reg (ensureSrc a 16).2) w ∧
        (∀ q, q ≠ 17 → q ≠ dregS 16 d → m'.reg q = m.reg q) ∧ m'.mem = m.mem ∧ m'.sp = m.sp) := by
    cases hf : bmImm w with
    | some f =>
      obtain ⟨f1, f2, f3, f4⟩ := bmImm_ok hf
      refine (seg_w (dec_logi (by omega) (by omega) f1 f2 f3 f4) (by cases k <;> rfl)).mono fun m m' e => ?_
      rw [ex_logI hl p1] at e; subst e
      exact ⟨by simp [A.put, upd], fun q _ h => by simp [A.put, upd, h], rfl, rfl⟩
    | none =>
      refine ((seg_loadImm (rd := 17) (by decide) w.toNat_lt).seq (seg_w (dec_logR (k := k) (d := dregS 16 d) (n := (ensureSrc a 16).2) (m := 17)
        (by omega) (by omega) (by decide)) (by cases k <;> rfl))).mono ?_
      rintro m m' ⟨m1, ⟨a1, a2, a3, _⟩, e⟩
      rw [ex_logR hl p1 (by decide)] at e; subst e
      rw [UInt64.ofNat_toNat] at a1
      refine ⟨?_, fun q h1 h => ?_, a2, a3⟩
      · simp only [A.put, upd, if_true]; rw [a1]; simp [upd, p17]
      · simp only [A.put, upd, if_neg h]; rw [a1]; simp [upd, h1]
  refine dst_arm (Or.inl rfl) hd rfl ((seg_ensure ha (Or.inl rfl)).seq key) ?_
  rintro c K B m m' hp ⟨m1, ⟨a1, a2, a3, a4, _⟩, b1, b2, b3, b4⟩
  refine ⟨k.val (B.s.reg a) w, ⟨?_, fun q h1 h2 => ?_, b3.trans a3, b4.trans a4⟩, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  · rw [b1, a1, hp.rep.regs a ha (hp.uses a (.head _))]
  · obtain ⟨_, _, q3, q4⟩ := nf h1
    rw [b2 q q4 h2, a2 q q3]

theorem poll_ok {off : Int} {q : Bool} (ho : r19' off) : ImplX (.poll off q) := by
  intro code base i c K B m hp h1 h2 h3
  have hs : Seg [eAddImm 16 18 0xFC8, eLdur 2 16 16 0, eSubsImm 31 16 0] (fun m m' => (∀ r, r ≠ 16 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧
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
  change base + 4 * (i + (3 + 1)) < 2 ^ 64 at h2
  refine (hs.reach h1 (by show base + 4 * (i + 3) < 2 ^ 64; omega) ((List.prefix_append [_, _, _] [_]).trans h3)).trans fun m1 hp1 ⟨a1, a2, a3, a4⟩ => ?_
  have hz : readZ m.mem (m.reg 18 + UInt64.ofNat 0xFC8) 4 = 0 := by
    rw [hp.rep.r18, win_stop]; exact (hp.rep.readO (a := stopFlag) (w := 4) hp.span).trans hp.pre
  rw [hz] at a4
  have hc : m1.cond 1 = false := by
    have h0 := cond_0 a4
    have : m1.cond 1 = !m1.cond 0 := by simp [A.cond]
    rw [this, h0]; rfl
  refine (reach_bcond (j := i + 4) (cc := 1) (off := off) (dec_bcondOff (by decide) ho.1 ho.2) hp1
    (prefix_right (t := [eAddImm 16 18 0xFC8, eLdur 2 16 16 0, eSubsImm 31 16 0]) h3) (by rw [hc]; simp; omega) (by omega)).mono fun m2 e => ?_
  rw [e]
  exact hp.rep.same (fun r hr => a1 r (lf hr).2.2.2.1) a3 a2 (flagsOk_none _ rfl rfl) rfl rfl

theorem chk_ok {sub : Bool} {d a b : Nat} {off : Int} (hd : okReg d) (ha : okReg a) (hb : okReg b) (ho : r19' off) :
    ImplX (.chk sub d a b off) := by
  intro code base i c K B m hp h1 h2 h3
  obtain ⟨p1, _, _⟩ := ens_ne a (Or.inl rfl)
  obtain ⟨q1, _, _⟩ := ens_ne b (Or.inr rfl)
  -- the sum in x16
  have hs : Seg (((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++ [(if sub then eSubsReg else eAddsReg) 16 (ensureSrc a 16).2 (ensureSrc b 17).2])
      (fun m m' => ∃ m1, Two a b (ensureSrc a 16).2 (ensureSrc b 17).2 m m1 ∧ (∀ r, r ≠ 16 → m'.reg r = m1.reg r) ∧ m'.mem = m1.mem ∧ m'.sp = m1.sp ∧
        m'.reg 16 = (if sub then m1.reg (ensureSrc a 16).2 - m1.reg (ensureSrc b 17).2 else m1.reg (ensureSrc a 16).2 + m1.reg (ensureSrc b 17).2) ∧
        m'.v = (if sub then subOv (m1.reg (ensureSrc a 16).2) (m1.reg (ensureSrc b 17).2) else addOv (m1.reg (ensureSrc a 16).2) (m1.reg (ensureSrc b 17).2))) := by
    refine (seg_two ha hb (Or.inl ⟨rfl, rfl⟩)).seq ?_ |>.mono fun m m' h => h
    cases sub with
    | true =>
      refine (seg_w (dec_subsReg (d := 16) (n := (ensureSrc a 16).2) (m := (ensureSrc b 17).2) (by decide) (by omega) (by omega))).mono fun m m' e => ?_
      rw [ex_subsR (by decide), rz_of p1, rz_of q1] at e; subst e
      refine ⟨fun r hr => by simp [A.put, A.setNZCV, upd, hr], rfl, rfl, by simp [A.put, A.setNZCV, upd], ?_⟩
      simp only [A.setNZCV, subF, awc_sub, if_true]; exact sub_ov _ _
    | false =>
      refine (seg_w (dec_addsReg (d := 16) (n := (ensureSrc a 16).2) (m := (ensureSrc b 17).2) (by decide) (by omega) (by omega))).mono fun m m' e => ?_
      rw [ex_addsR (by decide), rz_of p1, rz_of q1] at e; subst e
      refine ⟨fun r hr => by simp [A.put, A.setNZCV, upd, hr], rfl, rfl, by simp [A.put, A.setNZCV, upd], ?_⟩
      simp only [A.setNZCV, addF, awc_add]; exact add_ov _ _
  have em : emitX (.chk sub d a b off) = (((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++
      [(if sub then eSubsReg else eAddsReg) 16 (ensureSrc a 16).2 (ensureSrc b 17).2]) ++ (eBcondOff 6 off :: storeDst 16 d) := rfl
  rw [em] at h2 h3 ⊢
  generalize ((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++
      [(if sub then eSubsReg else eAddsReg) 16 (ensureSrc a 16).2 (ensureSrc b 17).2] = T at hs h2 h3 ⊢
  simp only [List.length_append, List.length_cons] at h2 ⊢
  refine (hs.reach h1 (by omega) ((List.prefix_append _ _).trans h3)).trans fun m2 hp2 ⟨m1, ht, b1, b2, b3, b4, b5⟩ => ?_
  obtain ⟨ra, rb⟩ := two_regs ht hp.rep ha hb (hp.uses a (by simp [XOp.uses])) (hp.uses b (by simp [XOp.uses]))
  obtain ⟨_, _, a3, a4, a5, _⟩ := ht
  rw [ra, rb] at b4 b5
  have hpre : m2.v = false := b5.trans hp.pre
  have hc : m2.cond 6 = false := by simp [A.cond, hpre]
  have h4 := prefix_right h3
  refine (reach_bcond (j := i + T.length + 1) (cc := 6) (off := off) (dec_bcondOff (by decide) ho.1 ho.2) hp2 h4 (by rw [hc]; simp) (by omega)).trans
    fun m3 hp3 e => ?_
  have h5 := prefix_right (t := [eBcondOff 6 off]) h4
  rw [show i + (T.length + ((storeDst 16 d).length + 1)) = i + T.length + 1 + (storeDst 16 d).length by omega]
  refine ((seg_storeDst (p := 16) (d := d) (by decide) (by decide) hd).reach hp3 (by omega) h5).mono fun m4 ⟨W, _⟩ => ?_
  have W0 : Wr d (m3.reg 16) m2 m4 := Wr.of_load (fun r _ => by rw [e]) (by rw [e]) (by rw [e]) W
  have r16 : m3.reg 16 = if sub then B.s.reg a - B.s.reg b else B.s.reg a + B.s.reg b := by rw [e]; exact b4
  rw [r16] at W0
  have H := W0.toH hd
  have W1 : WrH d (if sub then B.s.reg a - B.s.reg b else B.s.reg a + B.s.reg b) m m4 := by
    refine ⟨fun r hr hd' => ?_, H.2.1.trans (b3.trans a5), fun p hp' => ⟨(H.2.2.1 p hp').1, (H.2.2.1 p hp').2.trans (b2.trans a4)⟩, fun hn => ?_⟩
    · obtain ⟨_, _, q3, q4⟩ := nf hr
      rw [H.1 r hr hd', b1 r q3, a3 r q3 q4]
    · have e29 : vslot m2 d = vslot m d := vslot_eq (by rw [b1 29 (by decide), a3 29 (by decide) (by decide)]) d
      rw [H.2.2.2 hn, b2, a4, e29]
  exact hp.rep.wrh hd W1 (flagsOk_none _ rfl rfl) rfl rfl

theorem ens_ne16 (b : Nat) : (ensureSrc b 17).2 ≠ 16 := by
  rcases ensure_reg b 17 with e | e
  · omega
  · exact (phys_ok e).2.1

theorem arith_ok {k : ArK} {d a b : Nat} (hd : okReg d) (ha : okReg a) (hb : okReg b) : ImplX (.arith k d a b) := by
  refine ImplX.of ?_
  have hl := dregS_lt (Or.inl rfl) d
  obtain ⟨p1, p2, _⟩ := ens_ne a (Or.inl rfl)
  obtain ⟨q1, q2, _⟩ := ens_ne b (Or.inr rfl)
  have q16 := ens_ne16 b
  have key : Seg (match k with
      | .mul => [eAsr 16 (ensureSrc a 16).2 1, eMul (dregS 16 d) 16 (ensureSrc b 17).2]
      | .div => [eSdiv 16 (ensureSrc a 16).2 (ensureSrc b 17).2, eLsl (dregS 16 d) 16 1]
      | .mod => [eSdiv 9 (ensureSrc a 16).2 (ensureSrc b 17).2, eMsub (dregS 16 d) 9 (ensureSrc b 17).2 (ensureSrc a 16).2])
      (fun m m' => ((∀ fs s, s.reg a = m.reg (ensureSrc a 16).2 → s.reg b = m.reg (ensureSrc b 17).2 → XOp.pre s (.arith k d a b) →
          m'.reg (dregS 16 d) = (stepX fs s (.arith k d a b)).reg d)) ∧
        (∀ q, q ≠ 9 → q ≠ 16 → q ≠ dregS 16 d → m'.reg q = m.reg q) ∧ m'.mem = m.mem ∧ m'.sp = m.sp) := by
    have st : ∀ fs s, (stepX fs s (.arith k d a b)).reg d = k.val (s.reg a) (s.reg b) := fun fs s => by simp [stepX, S.set, S.clobber, upd]
    cases k with
    | mul =>
      refine (seg_cons (dec_asr (d := 16) (n := (ensureSrc a 16).2) (k := 1) (by decide) (by omega) (by decide)) <|
        seg_w (dec_mul (d := dregS 16 d) (n := 16) (m := (ensureSrc b 17).2) (by omega) (by decide) (by omega))).mono fun m m' e => ?_
      rw [ex_asr (by decide), ex_mul hl (by decide) q1, rz_of p1] at e; subst e
      refine ⟨fun fs s ea eb _ => ?_, fun q _ h1 h2 => by simp [A.put, upd, h1, h2], rfl, rfl⟩
      rw [st, ea, eb]; simp only [A.put, upd, if_true, if_neg q16]; rfl
    | div =>
      refine (seg_cons (dec_sdiv (d := 16) (n := (ensureSrc a 16).2) (m := (ensureSrc b 17).2) (by decide) (by omega) (by omega)) <|
        seg_w (dec_lsl (d := dregS 16 d) (n := 16) (k := 1) (by omega) (by decide) (by decide) (by decide))).mono fun m m' e => ?_
      rw [ex_sdiv (by decide) p1 q1, ex_lsl hl, rz_of (by decide)] at e; subst e
      refine ⟨fun fs s ea eb hp => ?_, fun q _ h1 h2 => by simp [A.put, upd, h1, h2], rfl, rfl⟩
      rw [st]; simp only [A.put, upd, if_true]
      rw [← ea, ← eb, sdiv_fix hp.1 hp.2.1 hp.2.2]; exact lsl1 _
    | mod =>
      refine (seg_cons (dec_sdiv (d := 9) (n := (ensureSrc a 16).2) (m := (ensureSrc b 17).2) (by decide) (by omega) (by omega)) <|
        seg_w (dec_msub (d := dregS 16 d) (n := 9) (m := (ensureSrc b 17).2) (a := (ensureSrc a 16).2) (by omega) (by decide) (by omega) (by omega))).mono
        fun m m' e => ?_
      rw [ex_sdiv (by decide) p1 q1, ex_msub hl (by decide) q1 p1] at e; subst e
      refine ⟨fun fs s ea eb hp => ?_, fun q h0 _ h2 => by simp [A.put, upd, h0, h2], rfl, rfl⟩
      rw [st]; simp only [A.put, upd, if_true, if_neg p2, if_neg q2]
      rw [← ea, ← eb, sdiv_fix hp.1 hp.2.1 hp.2.2]; exact msub_fix hp.1 hp.2.1
  refine dst_arm (Or.inl rfl) hd rfl ((seg_two ha hb (Or.inl ⟨rfl, rfl⟩)).seq key) ?_
  rintro c K B m m' hp ⟨m1, h2, b1, b2, b3, b4⟩
  obtain ⟨ra, rb⟩ := two_regs h2 hp.rep ha hb (hp.uses a (by simp [XOp.uses])) (hp.uses b (by simp [XOp.uses]))
  obtain ⟨_, _, a3, a4, a5, _⟩ := h2
  refine ⟨k.val (B.s.reg a) (B.s.reg b), ⟨?_, fun q h1 h2 => ?_, b3.trans a4, b4.trans a5⟩, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  · rw [b1 c.fs B.s ra.symm rb.symm hp.pre]; simp [stepX, S.set, S.clobber, upd]
  · obtain ⟨q1, _, q3, q4⟩ := nf h1
    rw [b2 q q1 q3 h2, a3 q q3 q4]

theorem dec_lslv {d n m : Nat} (hd : d < 32) (hn : n < 32) (hm : m < 32) : decode (eLslv d n m).toNat = some (.lslv d n m) := by
  unfold eLslv; dec2; simp only [fld_def, Option.some.injEq, I.lslv.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega
theorem dec_asrv {d n m : Nat} (hd : d < 32) (hn : n < 32) (hm : m < 32) : decode (eAsrv d n m).toNat = some (.asrv d n m) := by
  unfold eAsrv; dec2; simp only [fld_def, Option.some.injEq, I.asrv.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem and63 {w : UInt64} (h : w.toNat < 64) : w &&& 63 = w := by
  apply u64_eq; rw [UInt64.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod _ 6).trans (Nat.mod_eq_of_lt h)

theorem shv_ok {k : Bool} {d a r : Nat} (hd : okReg d) (ha : okReg a) (hr : okReg r) : ImplX (.shv k d a r) := by
  refine ImplX.of ?_
  have hl := dregS_lt (Or.inl rfl) d
  obtain ⟨p1, _, _⟩ := ens_ne a (Or.inl rfl)
  obtain ⟨q1, _, _⟩ := ens_ne r (Or.inr rfl)
  have p17 := (ensure_ne17 a).1
  have key : Seg [eAsr 17 (ensureSrc r 17).2 1, (if k then eAsrv else eLslv) (dregS 16 d) (ensureSrc a 16).2 17]
      (fun m m' => (shC (m.reg (ensureSrc r 17).2) < 64 → m'.reg (dregS 16 d) = shvW k (m.reg (ensureSrc a 16).2) (m.reg (ensureSrc r 17).2)) ∧
        (∀ q, q ≠ 17 → q ≠ dregS 16 d → m'.reg q = m.reg q) ∧ m'.mem = m.mem ∧ m'.sp = m.sp) := by
    have h17 : ∀ m : A, (m.put 17 (sarW (m.reg (ensureSrc r 17).2) 1)).rz 17 = sarW (m.reg (ensureSrc r 17).2) 1 := fun m => by simp [A.rz, A.put, upd]
    have ha' : ∀ m : A, (m.put 17 (sarW (m.reg (ensureSrc r 17).2) 1)).rz (ensureSrc a 16).2 = m.reg (ensureSrc a 16).2 := fun m => by rw [rz_of p1]; simp [A.put, upd, p17]
    cases k with
    | true =>
      refine (seg_cons (dec_asr (d := 17) (n := (ensureSrc r 17).2) (k := 1) (by decide) (by omega) (by decide)) <|
        seg_w (dec_asrv (d := dregS 16 d) (n := (ensureSrc a 16).2) (m := 17) (by omega) (by omega) (by decide))).mono fun m m' e => ?_
      rw [ex_asr (by decide), rz_of q1] at e
      simp only [exec, A.wz, h17, ha'] at e; rw [if_neg (by omega)] at e; subst e
      refine ⟨fun h => ?_, fun q h1 h2 => by simp [A.put, upd, h1, h2], rfl, rfl⟩
      simp only [upd, if_true]; rw [and63 h]; rfl
    | false =>
      refine (seg_cons (dec_asr (d := 17) (n := (ensureSrc r 17).2) (k := 1) (by decide) (by omega) (by decide)) <|
        seg_w (dec_lslv (d := dregS 16 d) (n := (ensureSrc a 16).2) (m := 17) (by omega) (by omega) (by decide))).mono fun m m' e => ?_
      rw [ex_asr (by decide), rz_of q1] at e
      simp only [exec, A.wz, h17, ha'] at e; rw [if_neg (by omega)] at e; subst e
      refine ⟨fun h => ?_, fun q h1 h2 => by simp [A.put, upd, h1, h2], rfl, rfl⟩
      simp only [upd, if_true]; rw [and63 h]; unfold shvW shC; rw [UInt64.ofNat_toNat]; rfl
  refine dst_arm (Or.inl rfl) hd rfl ((seg_two ha hr (Or.inl ⟨rfl, rfl⟩)).seq key) ?_
  rintro c K B m m' hp ⟨m1, h2, b1, b2, b3, b4⟩
  obtain ⟨ra, rb⟩ := two_regs h2 hp.rep ha hr (hp.uses a (by simp [XOp.uses])) (hp.uses r (by simp [XOp.uses]))
  obtain ⟨_, _, a3, a4, a5, _⟩ := h2
  refine ⟨shvW k (B.s.reg a) (B.s.reg r), ⟨?_, fun q h1 h2 => ?_, b3.trans a4, b4.trans a5⟩, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  · rw [b1 (by rw [rb]; exact hp.pre), ra, rb]
  · obtain ⟨_, _, q3, q4⟩ := nf h1
    rw [b2 q q4 h2, a3 q q3 q4]

theorem addi_ok {d a : Nat} {k : Int} (hd : okReg d) (ha : okReg a) : ImplX (.addi d a k) := by
  refine ImplX.of ?_
  have hl := dregS_lt (Or.inl rfl) d
  obtain ⟨p1, _, _⟩ := ens_ne a (Or.inl rfl)
  have p17 := (ensure_ne17 a).1
  have key : Seg (addiT (dregS 16 d) (ensureSrc a 16).2 k)
      (fun m m' => m'.reg (dregS 16 d) = m.reg (ensureSrc a 16).2 + UInt64.ofInt k ∧
        (∀ q, q ≠ 17 → q ≠ dregS 16 d → m'.reg q = m.reg q) ∧ m'.mem = m.mem ∧ m'.sp = m.sp) := by
    unfold addiT
    split
    · refine (seg_w (dec_addImm (by omega) (by omega) (by omega))).mono fun m m' e => ?_
      rw [ex_addI hl p1, addI_pos _ (by omega)] at e; subst e
      exact ⟨by simp [A.put, upd], fun q _ h => by simp [A.put, upd, h], rfl, rfl⟩
    split
    · refine (seg_w (dec_subImm (by omega) (by omega) (by omega))).mono fun m m' e => ?_
      rw [ex_subI hl p1, addI_neg _ (by omega)] at e; subst e
      exact ⟨by simp [A.put, upd], fun q _ h => by simp [A.put, upd, h], rfl, rfl⟩
    split
    · refine (seg_w (dec_addImm12 (by omega) (by omega) (by omega))).mono fun m m' e => ?_
      rw [ex_addI hl p1, show (k / 4096).toNat * 4096 = k.toNat by omega, addI_pos _ (by omega)] at e; subst e
      exact ⟨by simp [A.put, upd], fun q _ h => by simp [A.put, upd, h], rfl, rfl⟩
    split
    · refine (seg_w (dec_subImm12 (by omega) (by omega) (by omega))).mono fun m m' e => ?_
      rw [ex_subI hl p1, show (-k / 4096).toNat * 4096 = (-k).toNat by omega, addI_neg _ (by omega)] at e; subst e
      exact ⟨by simp [A.put, upd], fun q _ h => by simp [A.put, upd, h], rfl, rfl⟩
    · refine ((seg_loadImm (rd := 17) (by decide) (UInt64.ofInt k).toNat_lt).seq
        (seg_w (dec_addReg (d := dregS 16 d) (n := (ensureSrc a 16).2) (m := 17) (by omega) (by omega) (by decide)))).mono ?_
      rintro m m' ⟨m1, ⟨a1, a2, a3, _⟩, e⟩
      rw [ex_addR hl, rz_of p1, rz_of (by decide)] at e; subst e
      rw [UInt64.ofNat_toNat] at a1
      refine ⟨?_, fun q h1 h => ?_, a2, a3⟩
      · simp only [A.put, upd, if_true]; rw [a1]; simp [upd, p17]
      · simp only [A.put, upd, if_neg h]; rw [a1]; simp [upd, h1]
  refine dst_arm (Or.inl rfl) hd rfl ((seg_ensure ha (Or.inl rfl)).seq key) ?_
  rintro c K B m m' hp ⟨m1, ⟨a1, a2, a3, a4, _⟩, b1, b2, b3, b4⟩
  refine ⟨B.s.reg a + UInt64.ofInt k, ⟨?_, fun q h1 h2 => ?_, b3.trans a3, b4.trans a4⟩, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  · rw [b1, a1, hp.rep.regs a ha (hp.uses a (.head _))]
  · obtain ⟨_, _, q3, q4⟩ := nf h1
    rw [b2 q q4 h2, a2 q q3]

theorem mulc_ok {d a b : Nat} {off : Int} (hd : okReg d) (ha : okReg a) (hb : okReg b) (ho : r19' off) :
    ImplX (.mulc d a b off) := by
  intro code base i c K B m hp h1 h2 h3
  obtain ⟨p1, _, _⟩ := ens_ne a (Or.inl rfl)
  obtain ⟨q1, q2, _⟩ := ens_ne b (Or.inr rfl)
  -- the product in x16, and the test
  have hs : Seg (((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++
      [eAsr 9 (ensureSrc a 16).2 1, eMovReg 10 (ensureSrc b 17).2, eMul 16 9 10, eSmulh 11 9 10, eSubsAsr 31 11 16 63])
      (fun m m' => ∃ m1, Two a b (ensureSrc a 16).2 (ensureSrc b 17).2 m m1 ∧ (∀ r, Live r → m'.reg r = m1.reg r) ∧ m'.mem = m1.mem ∧ m'.sp = m1.sp ∧
        m'.reg 16 = mulW (m1.reg (ensureSrc a 16).2) (m1.reg (ensureSrc b 17).2) ∧
        m'.fl = subF (wOfInt (ival (sarW (m1.reg (ensureSrc a 16).2) 1) * ival (m1.reg (ensureSrc b 17).2) / 2 ^ 64))
          (sarW (mulW (m1.reg (ensureSrc a 16).2) (m1.reg (ensureSrc b 17).2)) 63)) := by
    refine (seg_two ha hb (Or.inl ⟨rfl, rfl⟩)).seq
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
    refine ⟨fun r hr => ?_, rfl, rfl, ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4, _⟩ := lf hr
      simp [A.put, A.next, A.setNZCV, upd, h1, h2, h3, h4]
    · simp only [A.put, A.next, A.setNZCV, upd, Nat.reduceEqDiff, if_false, if_true, if_neg q2]; rfl
    · simp only [A.put, A.next, A.setNZCV, A.fl, upd, Nat.reduceEqDiff, if_false, if_true, if_neg q2]; rfl
  have em : emitX (.mulc d a b off) = (((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++
      [eAsr 9 (ensureSrc a 16).2 1, eMovReg 10 (ensureSrc b 17).2, eMul 16 9 10, eSmulh 11 9 10, eSubsAsr 31 11 16 63]) ++
      (eBcondOff 1 off :: storeDst 16 d) := rfl
  rw [em] at h2 h3 ⊢
  generalize ((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++
      [eAsr 9 (ensureSrc a 16).2 1, eMovReg 10 (ensureSrc b 17).2, eMul 16 9 10, eSmulh 11 9 10, eSubsAsr 31 11 16 63] = T at hs h2 h3 ⊢
  simp only [List.length_append, List.length_cons] at h2 ⊢
  refine (hs.reach h1 (by omega) ((List.prefix_append _ _).trans h3)).trans fun m2 hp2 ⟨m1, ht, b1, b2, b3, b4, b5⟩ => ?_
  obtain ⟨ra, rb⟩ := two_regs ht hp.rep ha hb (hp.uses a (by simp [XOp.uses])) (hp.uses b (by simp [XOp.uses]))
  obtain ⟨_, _, a3, a4, a5, _⟩ := ht
  rw [ra, rb] at b4 b5
  have hpre : mulOv (sarW (B.s.reg a) 1) (B.s.reg b) = false := hp.pre
  have hc : m2.cond 1 = false := by
    have h0 := cond_0 b5
    rw [mul_fits hpre] at h0
    have : m2.cond 1 = !m2.cond 0 := by simp [A.cond]
    rw [this, h0]; simp [mulW]
  have h4 := prefix_right h3
  refine (reach_bcond (j := i + T.length + 1) (cc := 1) (off := off) (dec_bcondOff (by decide) ho.1 ho.2) hp2 h4 (by rw [hc]; simp) (by omega)).trans
    fun m3 hp3 e => ?_
  have h5 := prefix_right (t := [eBcondOff 1 off]) h4
  rw [show i + (T.length + ((storeDst 16 d).length + 1)) = i + T.length + 1 + (storeDst 16 d).length by omega]
  have R3 : ARep c K { B with s := B.s.clobber } m3 := by
    refine hp.rep.same (fun r hr => ?_) (by rw [e]; exact b3.trans a5) (by rw [e]; exact b2.trans a4) (flagsOk_none _ rfl rfl) rfl rfl
    obtain ⟨_, _, _, h2, h3⟩ := lf hr
    rw [e]; exact (b1 r hr).trans (a3 r h2 h3)
  have r16 : m3.reg 16 = mulW (B.s.reg a) (B.s.reg b) := by rw [e]; exact b4
  refine ((seg_storeDst (p := 16) (d := d) (by decide) (by decide) hd).reach hp3 (by omega) h5).mono fun m4 ⟨W, _⟩ => ?_
  rw [r16] at W
  exact R3.wrh hd (W.toH hd) (flagsOk_none _ rfl rfl) rfl rfl

/-! ## The closure environment -/

theorem setCenv_seg {q : Nat} (hq : okReg q) : Seg (setCenvT q) (fun m m' => ∀ c K B, ARep c K B m → K q = false →
    ARep c K { B with cenv := some (B.s.reg q) } m') := by
  have p1 := (ens_ne q (sc := 16) (Or.inl rfl)).1
  refine ((seg_ensure hq (Or.inl rfl)).seq
    (seg_w (dec_orrReg (d := 27) (n := 31) (m := (ensureSrc q 16).2) (by decide) (by decide) (by omega)))).mono ?_
  rintro m m' ⟨m1, ⟨a1, a2, a3, a4, a5⟩, e⟩ c K B h hk
  rw [ex_mov (by decide) p1] at e
  have hr : ∀ r, r ≠ 16 → r ≠ 27 → m'.reg r = m.reg r := fun r h1 h2 => by rw [e]; simp only [A.put, upd, if_neg h2]; exact a2 r h1
  have hm : m'.mem = m.mem := by rw [e]; exact a3
  have hs : m'.sp = m.sp := by rw [e]; exact a4
  have hf : m'.fl = m.fl := by rw [e]; exact a5
  have r29 := hr 29 (by decide) (by decide)
  refine ⟨h.env, fun v hv hk => ?_, flagsOk_keep rfl rfl hf h.flags, (hr 18 (by decide) (by decide)).trans h.r18,
    (hr 28 (by decide) (by decide)).trans h.r28, by rw [r29]; exact h.fp, by rw [r29, hs]; exact h.geo, by rw [hs]; exact h.low, h.top,
    by rw [hm]; exact h.heap, by rw [hm]; exact h.cfg, by rw [hm, hs]; exact h.stk, by rw [hm, r29]; exact h.slots,
    by rw [hm, r29]; exact h.save, by rw [hm]; exact h.up, h.args, fun w hw => ?_, by rw [hm]; exact h.win, by rw [hm, r29]; exact h.park⟩
  · refine Eq.trans ?_ (h.regs v hv hk)
    exact vget_congr hm r29 fun p hp => hr p (phys_ok hp).2.1 (by have := phys_cases hp; omega)
  · cases hw
    rw [e]; simp only [A.put, upd, if_true]
    exact a1.trans (h.regs q hq hk)

theorem getCenv_seg {d : Nat} (hd : okReg d) : Seg (getCenvT d) (fun m m' => ∀ c K B w, ARep c K B m → B.cenv = some w →
    ARep c (kill K d) { B with s := B.s.set d w } m') := by
  have hl := dregS_lt (Or.inl rfl) d
  refine ((seg_w (dec_orrReg (d := dregS 16 d) (n := 31) (m := 27) (by omega) (by decide) (by decide))).seq (seg_stored (Or.inl rfl) hd)).mono ?_
  rintro m m' ⟨m1, e, h2⟩ c K B w h hw
  rw [ex_mov hl (by decide)] at e
  obtain ⟨W, F⟩ := h2 m w (by rw [e]; simp only [A.put, upd, if_true]; exact h.cenv w hw)
    (fun q _ h2 => by rw [e]; simp [A.put, upd, h2]) (by rw [e]; rfl) (by rw [e]; rfl)
  exact h.wrh hd W (flagsOk_keep rfl rfl (F.trans (by rw [e]; rfl)) h.flags) rfl rfl

end A64proof
