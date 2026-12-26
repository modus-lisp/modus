import Mvmproof.Proofs.FpLane

/-!
# The float templates
-/
namespace Mvmproof
variable [Gca]

theorem fp_seg {gc t : Bool} {o : FpOp} (ho : o.ok) : FSeg (emitFp gc o) (FpDoes gc t o) := by
  cases o with
  | mov d s =>
    refine (movaps_seg ho.1 ho.2).mono fun m m' ⟨h1, h2, h3, h4, h5⟩ c K A A' hA _ _ _ hF _ _ _ hst => ?_
    simp only [stepFp, Option.some.injEq] at hst; subst hst
    exact ⟨(hA.same h1 h2 h3).fpw _, hF.set (fun w e => by rw [h4]; exact hF s w e) fun q hq _ => h5 q hq⟩
  | li d w =>
    refine ((seg_movImm (by decide : R16 0) w).toF.seq (.sse (f_movqX ho (.inl rfl)))).mono
      fun m m' ⟨m1, ⟨h1, x1⟩, n, h2⟩ c K A A' hA _ _ _ hF _ _ _ hst => ?_
    simp only [stepFp, Option.some.injEq] at hst; subst hst
    subst h2
    have r1 : m1.reg = upd m.reg 0 w := by rw [h1]
    have a1 := (hA.rax (m' := m1) r1 (by rw [h1]) (by rw [h1]; rfl)).same (m' := (FI.movqX (xp d) 0).exec n m1) rfl rfl rfl
    refine ⟨a1.fpw _, hF.set (fun w' e => ?_) fun q hq _ => ?_⟩
    · cases e; show _ = _; simp [FI.exec, X.setX, r1, upd]
    · simp [FI.exec, X.setX, hq, x1]
  | itof d v =>
    refine ((seg_loadV (v := v) (by decide : R16 0)).toF.seq ((seg_shImm .sar (by decide : R16 0) (n := 1) (by decide)).toF.seq
      (.sse (f_cvt ho.1)))).mono fun m m' ⟨m1, ⟨h1, x1⟩, m2, ⟨h2, x2⟩, n, h3⟩ c K A A' hA _ _ _ hF hu _ _ hst => ?_
    simp only [stepFp, Option.some.injEq] at hst; subst hst
    subst h3
    have va : vget m v = A.s.reg v := hA.regs v ho.2 (hu v (by simp [FpOp.uses]))
    have r2 : m2.reg = upd m.reg 0 (sarW (A.s.reg v) 1) := by rw [h2.1, h1.1, upd_eq, upd_upd, va]; rfl
    refine ⟨(hA.scratch hA.room0 (fun p hp => by show m2.reg p = _; rw [r2, upd_ne hp])
      fun x _ => by show m2.mem x = _; rw [h2.2, h1.2.1]).fpw _, hF.set (fun w' e => ?_) fun q hq _ => ?_⟩
    · cases e; show _ = _; simp [FI.exec, X.setX, r2, upd, untag]
    · simp [FI.exec, X.setX, hq, x2, x1]
  | ar o d a b =>
    refine ((FSeg.sse (f_movaps0 ho.2.2)).seq ((movaps_seg ho.1 ho.2.1).seq (.sse (f_ar o ho.1)))).mono
      fun m m' ⟨m1, ⟨n1, h1⟩, m2, ⟨r2, mm2, f2, d2, q2⟩, n, h3⟩ c K A A' hA _ _ _ hF _ _ _ hst => ?_
    subst h1; subst h3
    simp only [stepFp] at hst
    split at hst <;> cases hst
    rename_i x y hx hy
    have a1 := hA.same (m' := (FI.ar o (xp d) 0).exec n m2) r2 mm2 f2
    refine ⟨a1.fpw _, hF.set (fun w' e => ?_) fun q hq h0 => ?_⟩
    · cases e
      have e1 : (m2.xmm (xp d)).lo = x := by
        have ne : ¬ xp a = 0 := by unfold xp; omega
        rw [d2]; simp only [FI.exec, X.setX, ne, ↓reduceIte]; exact hF.dbl hx
      have e0 : (m2.xmm 0).lo = y := by
        rw [q2 0 (by unfold xp; omega)]; exact hF.dbl hy
      show _ = _; simp [FI.exec, X.setX, e1, e0]
    · exact (if_neg hq).trans ((q2 q hq).trans (if_neg h0))
  | cmp le v a b =>
    have hset : ∀ here rest, fetch here ([0x0F, if le then 0x93 else 0x97, 0xC0] ++ rest) =
        some (.sse (.setcc (if le then .ae else .a) 0), 3) := by intro here rest; cases le <;> rfl
    have hzx : ∀ here rest, fetch here ([0x0F, 0xB6, 0xC0] ++ rest) = some (.sse (.movzx8 0 0), 3) := fun _ _ => rfl
    refine ((FSeg.sse (f_ucomi ho.2.2 ho.2.1)).seq ((FSeg.sse hset).seq ((FSeg.sse hzx).seq
      ((seg_shImm .shl (by decide : R16 0) (n := 1) (by decide)).toF.seq (fromRax_seg ho.1).toF)))).mono
      fun m m' ⟨m1, ⟨n1, h1⟩, m2, ⟨n2, h2⟩, m3, ⟨n3, h3⟩, m4, ⟨h4, x4⟩, h5, x5⟩ c K A A' hA _ _ _ hF _ _ _ hst => ?_
    subst h1; subst h2; subst h3
    simp only [stepFp] at hst
    split at hst <;> cases hst
    rename_i x y hx hy
    have ex := hF.dbl hx
    have ey := hF.dbl hy
    have q4 : ∀ p, p ≠ 0 → m4.reg p = m.reg p := fun p hp => by
      rw [h4.1, upd_ne hp]; show upd (upd _ _ _) _ _ p = _; rw [upd_ne hp, upd_ne hp]; rfl
    have low : ∀ (t : Bool) (z : UInt64), ((z &&& 0xFFFFFFFFFFFFFF00 ||| if t then 1 else 0) &&& 0xFF) <<< (1 &&& 63) = if t then 2 else 0 := by
      intro t z
      rw [or_and8 _ _ (by cases t <;> decide)]; cases t <;> rfl
    have r0 : m4.reg 0 = if fcmp le x y then 2 else 0 := by
      rw [h4.1, upd_eq]
      refine (low _ _).trans ?_
      congr 2
      cases le
      · show (!(ucomi _ _).2 && !(ucomi _ _).1) = Ieee.lt x y
        rw [ex, ey]; exact ucomi_a x y
      · show (!(ucomi _ _).2) = Ieee.le x y
        rw [ex, ey]; exact ucomi_ae x y
    have hA4 := h5 c _ _ (hA.scratch (m' := m4) hA.room0 q4 fun x _ => by rw [h4.2]; rfl)
    rw [r0] at hA4
    refine ⟨hA4.mono fun v' _ hk => ?_, hF.same (x5.trans x4)⟩
    simpa only [kFp, Bool.or_assoc, Bool.or_self] using hk
  | unbox d v =>
    refine (unboxG_seg ho.2 ((FSeg.sse (f_movqX ho.1 (.inr rfl))).mono (R' := fun m m' => (m'.reg = m.reg ∧ m'.mem = m.mem) ∧
        m'.xmm = fun q => if q = xp d then ⟨m.reg 1, 0⟩ else m.xmm q) fun m m' ⟨n, h⟩ => by subst h; exact ⟨⟨rfl, rfl⟩, rfl⟩)).mono
      fun m m' h c K A A' hA hz _ _ hF hu hO _ hst => ?_
    simp only [stepFp, Option.some.injEq] at hst; subst hst
    obtain ⟨h1, m4, m5, x4, b4, x5, e5⟩ := h c K A hA hz (hu v (by simp [FpOp.uses])) (hO (_, 32) (by simp [FpOp.reads]))
    refine ⟨h1.fpw _, hF.set (fun w' e => ?_) fun q hq _ => ?_⟩
    · cases e; rw [x5, e5]; simp only [↓reduceIte]; exact b4
    · rw [x5, e5]; simp only [hq, ↓reduceIte]; rw [x4]
  | box d f =>
    refine (save_seg.toF.seq (boxTo_seg gc t false (.inr ⟨f, ho.2, rfl⟩) ho.1)).mono
      fun m m' ⟨m1, ⟨h1, x1⟩, h2⟩ c K A A' hA hz hap hcf hF hu _ hB hst => ?_
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hst
    obtain ⟨S, _⟩ := h1 x1 (by unfold Env.room at hz; omega)
    have := h2 c K A m hA hz hap hcf (hB rfl) (hu 17 (by simp [FpOp.uses])) S hF
    rwa [show (m1.xmm (xp f)).lo = w by rw [x1]; exact hF.dbl hw] at this
  | itofB d v =>
    refine ((save_seg.toF.seq ((seg_loadV (v := v) (by decide : R16 0)).toF.seq sar1_seg.toF)).seq ((FSeg.sse f_cvt0).seq
      (boxTo_seg gc t false (.inl rfl) ho.1))).mono
      fun m m' ⟨m3, ⟨m1, ⟨h1, x1⟩, m2, ⟨h2, x2⟩, h3, x3⟩, m4, ⟨n, h4⟩, h5⟩ c K A A' hA hz hap hcf hF hu _ hB hst => ?_
    cases hst; subst h4
    obtain ⟨S, r1⟩ := h1 x1 (by unfold Env.room at hz; omega)
    have va : m2.reg 0 = A.s.reg v := by
      rw [h2.1, upd_eq, S.vget hA.slotsUp ho.2 fun p hp _ => r1 p (by omega)]; exact hA.regs v ho.2 (hu v (by simp [FpOp.uses]))
    have S3 : Scr m 16 m3 := (S.step (m2 := m2) (fun p h0 _ _ => by rw [h2.1, upd_ne h0]) h2.2.1 fun q _ _ => by rw [x2]).step
      (fun p h0 _ _ => by rw [h3.1, upd_ne h0]) h3.2 fun q _ _ => by rw [x3]
    have S4 : Scr m 16 ((FI.cvtsi2sd 0 0).exec n m3) := S3.step (fun _ _ _ _ => rfl) rfl fun q h0 _ => if_neg h0
    have := h5 c K A m hA hz hap hcf (hB rfl) (hu 17 (by simp [FpOp.uses])) S4 hF
    rwa [show (((FI.cvtsi2sd 0 0).exec n m3).xmm 0).lo = Ieee.ofInt (untag (A.s.reg v)) by
      show Ieee.ofInt (ival (m3.reg 0)) = _; rw [h3.1, upd_eq, va]; rfl] at this
  | arB o d a b =>
    refine (((save_seg.toF.seq (stage_seg ho.2.1 ho.2.2)).seq popbits_seg.toF).seq ((FSeg.sse f_movq1).seq (popbits_seg.toF.seq
      ((FSeg.sse f_movq0).seq ((FSeg.sse (f_ar01 o)).seq (boxTo_seg gc t false (.inl rfl) ho.1)))))).mono
      fun m m' ⟨m3, ⟨m2, ⟨m1, ⟨h1, x1⟩, h2⟩, ⟨b3, s3, r3, e3⟩, x3⟩, m4, ⟨n4, h4⟩, m5, ⟨⟨b5, s5, r5, e5⟩, x5⟩, m6, ⟨n6, h6⟩, m7, ⟨n7, h7⟩, h8⟩
        c K A A' hA hz hap hcf hF hu hO hB hst => ?_
    cases hst
    have r40 : 40 ≤ (m.reg 4).toNat := by unfold Env.room at hz; omega
    have hlt := toNat_lt64 (m.reg 4)
    obtain ⟨S1, r1⟩ := h1 x1 r40
    obtain ⟨S2, wa, wb⟩ := h2 m S1 hA.slotsUp r1
    have up : ∀ k k' : UInt64, k.toNat ≤ 40 → k.toNat = k'.toNat + 8 → m.reg 4 - k + 8 = m.reg 4 - k' := fun k k' hk e => by
      apply u64_eq; rw [UInt64.toNat_add, subk_toNat r40 hk, subk_toNat r40 (by omega)]; simp only [UInt64.reduceToNat]; omega
    have S3 : Scr m 24 m3 := S2.pop (up 32 24 (by decide) (by decide)) s3 r3 e3 x3
    have S4 : Scr m 24 m4 := by subst h4; exact S3.step (fun _ _ _ _ => rfl) rfl fun q _ h => if_neg h
    have S5 : Scr m 16 m5 := S4.pop (up 24 16 (by decide) (by decide)) s5 r5 e5 x5
    have S6 : Scr m 16 m6 := by subst h6; exact S5.step (fun _ _ _ _ => rfl) rfl fun q h _ => if_neg h
    have S7 : Scr m 16 m7 := by subst h7; exact S6.step (fun _ _ _ _ => rfl) rfl fun q h _ => if_neg h
    have va : vget m a = A.s.reg a := hA.regs a ho.2.1 (hu a (by simp [FpOp.uses]))
    have vb : vget m b = A.s.reg b := hA.regs b ho.2.2 (hu b (by simp [FpOp.uses]))
    have e4 : m4.mem = m2.mem := by subst h4; exact e3
    have bb : m3.reg 1 = fbits A.s.mem (A.s.reg b) := by
      rw [b3, S2.rsp, wb, vb]; exact S2.bits hA hz (hO (_, 32) (by simp [FpOp.reads]))
    have ba : m5.reg 1 = fbits A.s.mem (A.s.reg a) := by
      rw [b5, S4.rsp, e4, wa, va]; exact S2.bits hA hz (hO (_, 32) (by simp [FpOp.reads]))
    have := h8 c K A m hA hz hap hcf (hB rfl) (hu 17 (by simp [FpOp.uses])) S7 hF
    rwa [show (m7.xmm 0).lo = o.val (fbits A.s.mem (A.s.reg a)) (fbits A.s.mem (A.s.reg b)) by
      subst h7; show o.val (m6.xmm 0).lo (m6.xmm 1).lo = _
      subst h6; show o.val (m5.reg 1) (m5.xmm 1).lo = _
      rw [x5, ba]; subst h4; show o.val _ (m3.reg 1) = _; rw [bb]] at this
  | ftoi d v =>
    refine ((save_seg.toF.seq ((seg_loadV (v := v) (by decide : R16 0)).toF.seq bits_seg.toF)).seq ((FSeg.sse f_movq0).seq ((FSeg.sse f_toi0).seq
      ((shl1_seg.toF.seq back_seg.toF).seq (fromRax_seg ho.1).toF)))).mono
      fun m m' ⟨m3, ⟨m1, ⟨h1, x1⟩, m2, ⟨h2, x2⟩, ⟨b3, r3, e3⟩, x3⟩, m4, ⟨n4, h4⟩, m5, ⟨n5, h5⟩, m7, ⟨m6, ⟨h6, x6⟩, ⟨s7, d7, c7, r7, e7⟩, x7⟩, h8, x8⟩
        c K A A' hA hz _ _ hF hu hO _ hst => ?_
    cases hst
    obtain ⟨S1, r1⟩ := h1 x1 (by unfold Env.room at hz; omega)
    have va : m2.reg 0 = A.s.reg v := by
      rw [h2.1, upd_eq, S1.vget hA.slotsUp ho.2 fun p hp _ => r1 p (by omega)]; exact hA.regs v ho.2 (hu v (by simp [FpOp.uses]))
    have S2 : Scr m 16 m2 := S1.step (fun p h0 _ _ => by rw [h2.1, upd_ne h0]) h2.2.1 fun q _ _ => by rw [x2]
    have S3 : Scr m 16 m3 := S2.step (fun p _ h1 h2 => r3 p h1 h2) e3 fun q _ _ => by rw [x3]
    have S4 : Scr m 16 m4 := by subst h4; exact S3.step (fun _ _ _ _ => rfl) rfl fun q h _ => if_neg h
    have S5 : Scr m 16 m5 := by subst h5; exact S4.step (fun p h _ _ => upd_ne h _) rfl fun _ _ _ => rfl
    have S6 : Scr m 16 m6 := S5.step (fun p h _ _ => by rw [h6.1, upd_ne h]) h6.2 fun q _ _ => by rw [x6]
    have r0 : m7.reg 0 = fix (Ieee.toInt (fbits A.s.mem (A.s.reg v))) := by
      rw [r7 0 (by decide) (by decide) (by decide), h6.1, upd_eq]; subst h5
      show fix (upd _ _ _ 0) = _; rw [upd_eq]; subst h4
      show fix (Ieee.toInt (m3.reg 1)) = _
      rw [b3, va, S2.bits hA hz (hO (_, 32) (by simp [FpOp.reads]))]
    have := h8 c _ _ (hA.scratch (m' := m7) hz (S6.back s7 d7 c7 r7) fun x hx => by rw [e7]; exact S6.mem x hx)
    rw [r0] at this
    refine ⟨this.mono fun v' _ hk => ?_, fun f w hf => ?_⟩
    · simpa only [kFp, Bool.or_assoc, Bool.or_self] using hk
    · rw [x8, x7, S6.xmm _ (by unfold xp; omega) (by unfold xp; omega)]; exact hF f w hf
  | toi d f =>
    refine ((FSeg.sse (f_toi ho.2)).seq (shl1_seg.toF.seq (fromRax_seg ho.1).toF)).mono
      fun m m' ⟨m1, ⟨n, h1⟩, m2, ⟨h2, x2⟩, h3, x3⟩ c K A A' hA _ _ _ hF _ _ _ hst => ?_
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hst
    subst h1
    have := h3 c _ _ (hA.scratch (m' := m2) hA.room0 (fun p hp => by rw [h2.1, upd_ne hp]; exact upd_ne hp _) fun x _ => by rw [h2.2]; rfl)
    rw [h2.1, upd_eq, show ((FI.cvttsd2si 0 (xp f)).exec n m).reg 0 = Ieee.toInt w by
      show upd m.reg 0 (Ieee.toInt (m.xmm (xp f)).lo) 0 = _; rw [upd_eq, hF.dbl hw]] at this
    refine ⟨this.mono fun v' _ hk => ?_, hF.same (x3.trans x2)⟩
    simpa only [kFp, Bool.or_assoc, Bool.or_self] using hk
  | abs d s =>
    refine ((FSeg.sse (f_movqR0 ho.2)).seq ((FSeg.sse f_btr).seq (.sse (f_movqX ho.1 (.inl rfl))))).mono
      fun m m' ⟨m1, ⟨n1, h1⟩, m2, ⟨n2, h2⟩, n3, h3⟩ c K A A' hA _ _ _ hF _ _ _ hst => ?_
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hst
    subst h1; subst h2; subst h3
    refine ⟨(hA.scratch (m' := (FI.movqX (xp d) 0).exec n3 ((FI.btr 0 63).exec n2 ((FI.movqR 0 (xp s)).exec n1 m))) hA.room0 (fun p hp => (upd_ne hp _).trans (upd_ne hp _)) fun _ _ => rfl).fpw _, hF.set (fun w' e => ?_) fun q hq _ => if_neg hq⟩
    cases e
    rw [show Ieee.abs w = (m.xmm (xp s)).lo &&& ~~~(1 <<< ((63 : UInt8).toUInt64 &&& 63)) by rw [hF.dbl hw]; rfl]
    show _ = _; simp [FI.exec, X.setX, upd]
  | scale d v =>
    refine (((seg_loadV (v := v) (by decide : R16 0)).toF.seq scale_seg.toF).seq ((FSeg.sse f_movq00).seq (.sse (f_ar .mul ho.1)))).mono
      fun m m' ⟨m2, ⟨m1, ⟨h1, x1⟩, h2, x2⟩, m3, ⟨n3, h3⟩, n4, h4⟩ c K A A' hA _ _ _ hF hu _ _ hst => ?_
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hst
    subst h3; subst h4
    have va : vget m v = A.s.reg v := hA.regs v ho.2 (hu v (by simp [FpOp.uses]))
    have r2 : m2.reg = upd m.reg 0 (pow2 (A.s.reg v)) := by rw [h2.1, h1.1, upd_eq, upd_upd, va]
    have ne : ¬ xp d = 0 := by unfold xp; omega
    refine ⟨(hA.scratch hA.room0 (fun p hp => by show m2.reg p = _; rw [r2, upd_ne hp])
      fun x _ => by show m2.mem x = _; rw [h2.2, h1.2.1]).fpw _, hF.set (fun w' e => ?_) fun q hq h0 => ?_⟩
    · cases e
      have ed : (m2.xmm (xp d)).lo = w := by rw [x2, x1]; exact hF.dbl hw
      show _ = _; simp [FI.exec, X.setX, r2, upd, ne, ed, FAr.val]
    · exact (if_neg hq).trans ((if_neg h0).trans (by rw [x2, x1]))
  | refS d o i => exact refS_seg ho
  | setS o i v => exact setS_seg ho
  | loadS d o i => exact loadS_seg ho
  | storeS o i v => exact storeS_seg ho
  | roundS d v => exact roundS_seg ho
  | sqrt d v => exact sqrt_seg ho
  | unboxS d v => exact unboxS_seg ho
  | laneLd d o i => exact laneLd_seg ho
  | laneSt four o i f => exact laneSt_seg ho

end Mvmproof
