import Mvmproof.Proofs.Lane

/-!
# Lanes and singles: the templates

`f32-ref f32-set f32-load f32-store fround32 fsqrt fp-unbox fp-lane-store fpd-lane-load
fpd-lane-store`.
-/
namespace Mvmproof
variable [Gca]

theorem f_movd0 (here : Nat) (rest : List UInt8) : fetch here (eSse [0x66] false 0x6E 0 0 ++ rest) = some (.sse (.movdX 0 0), 4) := rfl
theorem f_movdC (here : Nat) (rest : List UInt8) : fetch here (eSse [0x66] false 0x7E 0 1 ++ rest) = some (.sse (.movdR 1 0), 4) := rfl
theorem f_ss2sd (here : Nat) (rest : List UInt8) : fetch here (eSse [0xF3] false 0x5A 0 0 ++ rest) = some (.sse (.cvtss2sd 0 0), 4) := rfl
theorem f_sd2ss (here : Nat) (rest : List UInt8) : fetch here (eSse [0xF2] false 0x5A 0 0 ++ rest) = some (.sse (.cvtsd2ss 0 0), 4) := rfl
theorem f_sqrt (here : Nat) (rest : List UInt8) : fetch here (eSse [0xF2] false 0x51 0 0 ++ rest) = some (.sse (.sqrtsd 0 0), 4) := rfl
theorem f_sd2ssD {d : Nat} (hd : d < 12) (here : Nat) (rest : List UInt8) :
    fetch here (eSse [0xF2] false 0x5A (xp d) 0 ++ rest) = some (.sse (.cvtsd2ss (xp d) 0), (eSse [0xF2] false 0x5A (xp d) 0).length) := by
  xregs hd <;> rfl

theorem up32 (x : UInt32) : x.toUInt64.toUInt32 = x := by simp

theorem add_fix (x : UInt64) : x + x = fix x := by
  apply u64_eq; unfold fix
  rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.pow_one]; omega

section
variable {c : Ctx} {K : Nat → Bool} {A : Act} {m m1 m2 : X} {k : UInt64}

/-- The program's bytes read the same in a template that saved RCX and RDX. -/
theorem Scr.heapZ (h : Scr m k m1) (hA : ARep c K A m) (hz : c.room m 40) {a : UInt64} {n : Nat}
    (hO : ∀ i : Nat, i < n → c.O (a + i.toUInt64)) : readZ m1.mem a n = readZ A.s.mem a n :=
  readZ_congr fun i hi => (h.mem _ (hA.sOut hz (hO i hi).1)).trans (hA.heap _ (hO i hi).1 (hO i hi).2)

end

/-- RCX and RDX saved, a box's bits in RCX. -/
theorem savebits_seg {v : Nat} (hv : okReg v) : FSeg (saveT ++ (loadV v 0 ++ bitsT)) (fun m m3 => ∀ c K A, ARep c K A m → c.room m 40 →
    K v = false → (∀ i : Nat, i < 32 → c.O (A.s.reg v + 7 + i.toUInt64)) → Scr m 16 m3 ∧ m3.reg 1 = fbits A.s.mem (A.s.reg v)) := by
  refine (save_seg.toF.seq ((seg_loadV (v := v) (by decide : R16 0)).toF.seq bits_seg.toF)).mono
    fun m m3 ⟨m1, ⟨h1, x1⟩, m2, ⟨h2, x2⟩, ⟨b3, r3, e3⟩, x3⟩ c K A hA hz hk hO => ?_
  obtain ⟨S1, r1⟩ := h1 x1 (hA.r40 hz)
  have va : m2.reg 0 = A.s.reg v := by
    rw [h2.1, upd_eq, S1.vget hA.slotsUp hv fun p hp _ => r1 p (by omega)]; exact hA.regs v hv hk
  have S2 : Scr m 16 m2 := S1.step (fun p h0 _ _ => by rw [h2.1, upd_ne h0]) h2.2.1 fun q _ _ => by rw [x2]
  exact ⟨S2.step (fun p _ h1 h2 => r3 p h1 h2) e3 fun q _ _ => by rw [x3], by rw [b3, va, S2.bits hA hz hO]⟩

variable {gc t : Bool}

theorem refS_seg {d o i : Nat} (ho : (FpOp.refS d o i).ok) : FSeg (emitFp gc (.refS d o i)) (FpDoes gc t (.refS d o i)) := by
  have dbl : Seg [0x48, 0x01, 0xC0] (fun m m' => m'.reg = upd m.reg 0 (fix (m.reg 0)) ∧ m'.mem = m.mem) :=
    (seg_alu (op := .add) (by decide) (by decide : R16 0) (by decide : R16 0)).mono fun m m' h => ⟨by rw [h, ← add_fix]; rfl, by rw [h]; rfl⟩
  refine ((lane_seg true true ho.2.1 ho.2.2).seq ((ld32_seg.seq dbl).seq (toDest_seg ho.1))).toF.mono
    fun m m' ⟨⟨m1, h1, m3, ⟨m2, h2, h3⟩, h4⟩, x4⟩ c K A A' hA hz _ _ hF hu hO _ hst => ?_
  cases hst
  obtain ⟨a1, e7, -⟩ := hA.lane hz ho.2.1 ho.2.2 (hu o (by simp [FpOp.uses])) (hu i (by simp [FpOp.uses])) h1
  have r3 : m3.reg = upd m1.reg 0 (fix (readZ A.s.mem (laneA true (A.s.reg o) (A.s.reg i)) 4)) := by
    rw [h3.1, h2.1, upd_eq, upd_upd, e7, a1.heapZ (hO (_, 4) (by simp [FpOp.reads, laneA]))]; rfl
  have := h4 c _ _ (a1.raxF (m' := m3) r3 (h3.2.trans h2.2))
  rw [r3, upd_eq] at this
  refine ⟨this.mono fun v _ hk => ?_, hF.same x4⟩
  simpa only [kFp, Bool.or_assoc, Bool.or_self] using hk

theorem setS_seg {o i v : Nat} (ho : (FpOp.setS o i v).ok) : FSeg (emitFp gc (.setS o i v)) (FpDoes gc t (.setS o i v)) := by
  refine (((seg_setG ho.1 ho.2.1 ho.2.2 (g := scl true) (lane_seg true true ho.1 ho.2.1) st32_seg).cast
    (by show _ = setST o i v; unfold setST; rfl) : Seg (emitFp gc (.setS o i v)) _)).toF.mono fun m m' ⟨h1, x1⟩ c K A A' hA hz _ _ hF hu hO _ hst => ?_
  cases hst
  refine (show ∀ {B : Act} {va K' m'' q}, ARep c K' B m'' ∧ q → ARep c K' (B.bit false va) m'' ∧ q from id) ?_
  have hO' : ∀ j : Nat, j < 4 → c.O (laneA true (A.s.reg o) (A.s.reg i) + j.toUInt64) := hO (_, 4) (by simp [FpOp.reads, laneA])
  have e : vget m o + scl true (vget m i) + 7 = laneA true (A.s.reg o) (A.s.reg i) := by
    rw [hA.regs o ho.1 (hu o (by simp [FpOp.uses])), hA.regs i ho.2.1 (hu i (by simp [FpOp.uses]))]; rfl
  obtain ⟨rg, M, hj, mem⟩ := h1 (hA.stackOk hz) fun j hj => by
    have := hA.out hz (hO' j hj).1
    rw [e]; exact ⟨this.1, red16 this.2⟩
  rw [e, hA.regs v ho.2.2 (hu v (by simp [FpOp.uses]))] at mem
  have h2 := hA.windowJ (m' := { m with mem := m'.mem }) hz hO' rfl rfl hj mem
  exact ⟨h2.raxF (m' := m') (w := m'.reg 0) (funext fun q => by
    by_cases h : q = 0
    · subst h; rw [upd_eq]
    · rw [upd_ne h]; exact rg q h) rfl, hF.same x1⟩

theorem laneLd_seg {d o i : Nat} (ho : (FpOp.laneLd d o i).ok) : FSeg (emitFp gc (.laneLd d o i)) (FpDoes gc t (.laneLd d o i)) := by
  refine ((lane_seg false false ho.2.1 ho.2.2).toF.seq (.sse (f_ldLane ho.1))).mono
    fun m m' ⟨m1, ⟨h1, x1⟩, n, h2⟩ c K A A' hA hz _ _ hF hu hO _ hst => ?_
  cases hst
  obtain ⟨a1, e7, -⟩ := hA.lane hz ho.2.1 ho.2.2 (hu o (by simp [FpOp.uses])) (hu i (by simp [FpOp.uses])) h1
  subst h2
  refine ⟨((a1.scratch (m' := (FI.loadSd (xp d) 0 (sx8 7)).exec n m1) a1.room0 (fun _ _ => rfl) fun _ _ => rfl).fpw _).mono fun v _ hk => ?_,
    hF.set (fun w' e => ?_) fun q hq _ => ?_⟩
  · simpa only [kFp, Bool.or_assoc, Bool.or_self] using hk
  · cases e
    show (if xp d = xp d then _ else _ : XV).lo = _
    rw [if_pos rfl]; show read64 m1.mem (m1.reg 0 + 7) = _
    rw [e7]; exact a1.heap64 (hO (_, 8) (by simp [FpOp.reads, laneA]))
  · exact (if_neg hq).trans (by rw [x1])

theorem laneSt_seg {four : Bool} {o i f : Nat} (ho : (FpOp.laneSt four o i f).ok) :
    FSeg (emitFp gc (.laneSt four o i f)) (FpDoes gc t (.laneSt four o i f)) := by
  refine ((lane_seg false four ho.2.1 ho.2.2).toF.seq (.sse (f_stLane four ho.1))).mono
    fun m m' ⟨m1, ⟨h1, x1⟩, n, h2⟩ c K A A' hA hz _ _ hF hu hO _ hst => ?_
  obtain ⟨a1, e7, -⟩ := hA.lane hz ho.2.1 ho.2.2 (hu o (by simp [FpOp.uses])) (hu i (by simp [FpOp.uses])) h1
  have hO' := hO (laneA four (A.s.reg o) (A.s.reg i), if four then 4 else 8) (by simp [FpOp.reads])
  have r2 : m'.reg = m1.reg := by subst h2; rfl
  have xm : m'.xmm = m.xmm := by subst h2; exact x1
  have e2 : m'.mem = writeN m1.mem (laneA four (A.s.reg o) (A.s.reg i)) (m.xmm (xp f)).lo (if four then 4 else 8) := by
    subst h2; show writeN m1.mem (m1.reg 0 + 7) (m1.xmm (xp f)).lo _ = _; rw [e7, x1]
  have fin : ∀ v n, (∀ j : Nat, j < n → c.O (laneA four (A.s.reg o) (A.s.reg i) + j.toUInt64)) →
      m'.mem = writeN m1.mem (laneA four (A.s.reg o) (A.s.reg i)) v n →
      ARep c (fun v => K v || v == 16) { A with s := A.s.put (laneA four (A.s.reg o) (A.s.reg i)) v n } m' := fun v n hO e =>
    (a1.scratch (m' := { m' with mem := m1.mem }) a1.room0 (fun p _ => by rw [← r2]) fun _ _ => rfl).window (m' := m') hO rfl rfl e |>.mono
      fun u _ hk => by simpa only [Bool.or_assoc, Bool.or_self] using hk
  cases four
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hst
    rw [hF.dbl hw] at e2
    exact ⟨fin _ _ hO' e2, hF.same xm⟩
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hst
    exact ⟨fin _ _ hO' (e2.trans (writeN4 _ _ ((hF.sgl hw).trans (by simp)))), hF.same xm⟩

theorem unboxS_seg {d v : Nat} (ho : (FpOp.unboxS d v).ok) : FSeg (emitFp gc (.unboxS d v)) (FpDoes gc t (.unboxS d v)) := by
  refine (unboxG_seg ho.2 (((FSeg.sse f_movq0).seq (.sse (f_sd2ssD ho.1))).mono (R' := fun m m' => (m'.reg = m.reg ∧ m'.mem = m.mem) ∧
      (m'.xmm (xp d)).lo.toUInt32 = Ieee.toSingle (m.reg 1) ∧ ∀ q, q ≠ xp d → q ≠ 0 → m'.xmm q = m.xmm q)
      fun m m' ⟨m1, ⟨n1, h1⟩, n2, h2⟩ => by
        subst h1; subst h2
        refine ⟨⟨rfl, rfl⟩, ?_, fun q hq h0 => (if_neg hq).trans (if_neg h0)⟩
        show (if xp d = xp d then _ else _ : XV).lo.toUInt32 = _
        rw [if_pos rfl]; exact low_single _ _)).mono
    fun m m' h c K A A' hA hz _ _ hF hu hO _ hst => ?_
  cases hst
  obtain ⟨h1, m4, m5, x4, b4, x5, e5, q5⟩ := h c K A hA hz (hu v (by simp [FpOp.uses])) (hO (_, 32) (by simp [FpOp.reads]))
  refine ⟨h1.fpw _, hF.set (fun w' e => ?_) fun q hq h0 => ?_⟩
  · cases e; show _ = _; rw [x5, e5, b4]
  · rw [x5, q5 q hq h0, x4]

theorem sqrt_seg {d v : Nat} (ho : (FpOp.sqrt d v).ok) : FSeg (emitFp gc (.sqrt d v)) (FpDoes gc t (.sqrt d v)) := by
  refine ((savebits_seg ho.2).seq ((FSeg.sse f_movq0).seq ((FSeg.sse f_sqrt).seq (boxTo_seg gc t false (.inl rfl) ho.1)))).mono
    fun m m' ⟨m3, h3, m4, ⟨n4, h4⟩, m5, ⟨n5, h5⟩, h6⟩ c K A A' hA hz hap hcf hF hu hO hB hst => ?_
  cases hst
  obtain ⟨S3, b3⟩ := h3 c K A hA hz (hu v (by simp [FpOp.uses])) (hO (_, 32) (by simp [FpOp.reads]))
  have S4 : Scr m 16 m4 := by subst h4; exact S3.step (fun _ _ _ _ => rfl) rfl fun q h _ => if_neg h
  have S5 : Scr m 16 m5 := by subst h5; exact S4.step (fun _ _ _ _ => rfl) rfl fun q h _ => if_neg h
  have := h6 c K A m hA hz hap hcf (hB rfl) (hu 17 (by simp [FpOp.uses])) S5 hF
  rwa [show (m5.xmm 0).lo = Ieee.sqrt (fbits A.s.mem (A.s.reg v)) by
    subst h5; show Ieee.sqrt (m4.xmm 0).lo = _; subst h4; show Ieee.sqrt (m3.reg 1) = _; rw [b3]] at this

theorem roundS_seg {d v : Nat} (ho : (FpOp.roundS d v).ok) : FSeg (emitFp gc (.roundS d v)) (FpDoes gc t (.roundS d v)) := by
  refine ((savebits_seg ho.2).seq ((FSeg.sse f_movq0).seq ((FSeg.sse f_sd2ss).seq ((FSeg.sse f_ss2sd).seq (boxTo_seg gc t true (.inl rfl) ho.1))))).mono
    fun m m' ⟨m3, h3, m4, ⟨n4, h4⟩, m5, ⟨n5, h5⟩, m6, ⟨n6, h6⟩, h7⟩ c K A A' hA hz hap hcf hF hu hO hB hst => ?_
  cases hst
  obtain ⟨S3, b3⟩ := h3 c K A hA hz (hu v (by simp [FpOp.uses])) (hO (_, 32) (by simp [FpOp.reads]))
  have S4 : Scr m 16 m4 := by subst h4; exact S3.step (fun _ _ _ _ => rfl) rfl fun q h _ => if_neg h
  have S5 : Scr m 16 m5 := by subst h5; exact S4.step (fun _ _ _ _ => rfl) rfl fun q h _ => if_neg h
  have S6 : Scr m 16 m6 := by subst h6; exact S5.step (fun _ _ _ _ => rfl) rfl fun q h _ => if_neg h
  have := h7 c K A m hA hz hap hcf (hB rfl) (hu 17 (by simp [FpOp.uses])) S6 hF
  rwa [show (m6.xmm 0).lo = Ieee.ofSingle (Ieee.toSingle (fbits A.s.mem (A.s.reg v))) by
    subst h6; show Ieee.ofSingle (m5.xmm 0).lo.toUInt32 = _
    subst h5; show Ieee.ofSingle (_ &&& _ ||| _ : UInt64).toUInt32 = _; rw [low_single]
    subst h4; show Ieee.ofSingle (Ieee.toSingle (m3.reg 1)) = _; rw [b3]] at this

theorem loadS_seg {d o i : Nat} (ho : (FpOp.loadS d o i).ok) : FSeg (emitFp gc (.loadS d o i)) (FpDoes gc t (.loadS d o i)) := by
  refine ((save_seg.toF.seq ((lane_seg true true ho.2.1 ho.2.2).toF.seq ld32_seg.toF)).seq ((FSeg.sse f_movd0).seq ((FSeg.sse f_ss2sd).seq
    (boxTo_seg gc t true (.inl rfl) ho.1)))).mono
    fun m m' ⟨m3, ⟨m1, ⟨h1, x1⟩, m2, ⟨h2, x2⟩, h3, x3⟩, m4, ⟨n4, h4⟩, m5, ⟨n5, h5⟩, h6⟩ c K A A' hA hz hap hcf hF hu hO hB hst => ?_
  cases hst
  obtain ⟨S1, r1⟩ := h1 x1 (hA.r40 hz)
  obtain ⟨r2, w2⟩ := h2 (S1.room8 hA.slotsUp)
  rw [S1.vget hA.slotsUp ho.2.1 fun p hp _ => r1 p (by omega), S1.vget hA.slotsUp ho.2.2 fun p hp _ => r1 p (by omega),
    hA.regs o ho.2.1 (hu o (by simp [FpOp.uses])), hA.regs i ho.2.2 (hu i (by simp [FpOp.uses]))] at r2
  have S2 : Scr m 16 m2 := S1.push1 (fun p h => by rw [r2, upd_ne h]) w2 x2
  have S3 : Scr m 16 m3 := S2.step (fun p h0 _ _ => by rw [h3.1, upd_ne h0]) h3.2 fun q _ _ => by rw [x3]
  have S4 : Scr m 16 m4 := by subst h4; exact S3.step (fun _ _ _ _ => rfl) rfl fun q h _ => if_neg h
  have S5 : Scr m 16 m5 := by subst h5; exact S4.step (fun _ _ _ _ => rfl) rfl fun q h _ => if_neg h
  have v3 : m3.reg 0 = readZ A.s.mem (laneA true (A.s.reg o) (A.s.reg i)) 4 := by
    rw [h3.1, upd_eq, r2, upd_eq]; exact S2.heapZ hA hz (hO (_, 4) (by simp [FpOp.reads, laneA]))
  have := h6 c K A m hA hz hap hcf (hB rfl) (hu 17 (by simp [FpOp.uses])) S5 hF
  rwa [show (m5.xmm 0).lo = Ieee.ofSingle (readZ A.s.mem (laneA true (A.s.reg o) (A.s.reg i)) 4).toUInt32 by
    subst h5; show Ieee.ofSingle (m4.xmm 0).lo.toUInt32 = _
    subst h4; show Ieee.ofSingle (m3.reg 0 &&& 0xFFFFFFFF).toUInt32 = _; rw [and_single, v3, up32]] at this

/-- `f32-store`'s end: the lane's address from the stack. -/
theorem popLane_seg : Seg [0x58, 0x48, 0xD1, 0xF8, 0x48, 0xC1, 0xE0, 0x02, 0x5A, 0x48, 0x01, 0xD0] (fun m m' =>
    m'.reg 0 = read64 m.mem (m.reg 4 + 8) + scl true (read64 m.mem (m.reg 4)) ∧ m'.reg 4 = m.reg 4 + 8 + 8 ∧
    (∀ p, p ≠ 0 → p ≠ 2 → p ≠ 4 → m'.reg p = m.reg p) ∧ m'.mem = m.mem) := by
  refine (rl_seg (is := [.pop 0, .shImm .sar 0 1, .shImm .shl 0 2, .pop 2, .alu .add 0 2]) (by dec)
    (Q := fun s s' => s'.1 0 = read64 s.2 (s.1 4 + 8) + scl true (read64 s.2 (s.1 4)) ∧ s'.1 4 = s.1 4 + 8 + 8 ∧
      (∀ p, p ≠ 0 → p ≠ 2 → p ≠ 4 → s'.1 p = s.1 p) ∧ s'.2 = s.2)
    fun ⟨R, M⟩ => ⟨_, rfl, ?_, rfl, fun p h0 h2 h4 => ?_, rfl⟩).mono fun _ _ h => h
  · exact UInt64.add_comm _ _
  · simp only [upd, h0, h2, h4, ↓reduceIte]

theorem storeS_seg {o i v : Nat} (ho : (FpOp.storeS o i v).ok) : FSeg (emitFp gc (.storeS o i v)) (FpDoes gc t (.storeS o i v)) := by
  refine (((save_seg.toF.seq (stage3_seg ho.1 ho.2.1 ho.2.2)).seq bits_seg.toF).seq ((FSeg.sse f_movq0).seq ((FSeg.sse f_sd2ss).seq
    ((FSeg.sse f_movdC).seq (popLane_seg.toF.seq (st32c_seg.toF.seq back_seg.toF)))))).mono
    fun m m' ⟨m3, ⟨m2, ⟨m1, ⟨h1, x1⟩, h2⟩, ⟨b3, r3, e3⟩, x3⟩, m4, ⟨n4, h4⟩, m5, ⟨n5, h5⟩, m6, ⟨n6, h6⟩, m7, ⟨⟨a7, s7, r7, e7⟩, x7⟩,
      m8, ⟨⟨r8, e8⟩, x8⟩, ⟨s9, d9, c9, r9, e9⟩, x9⟩ c K A A' hA hz _ _ hF hu hO _ hst => ?_
  cases hst
  have r40 := hA.r40 hz
  have hlt := toNat_lt64 (m.reg 4)
  obtain ⟨S1, r1⟩ := h1 x1 r40
  obtain ⟨S2, wo, wi, wv⟩ := h2 m S1 hA.slotsUp r1
  rw [hA.regs o ho.1 (hu o (by simp [FpOp.uses]))] at wo
  rw [hA.regs i ho.2.1 (hu i (by simp [FpOp.uses]))] at wi
  rw [hA.regs v ho.2.2 (hu v (by simp [FpOp.uses]))] at wv
  have S3 : Scr m 32 m3 := S2.step (fun p _ h1 h2 => r3 p h1 h2) e3 fun q _ _ => by rw [x3]
  have S4 : Scr m 32 m4 := by subst h4; exact S3.step (fun _ _ _ _ => rfl) rfl fun q h _ => if_neg h
  have S5 : Scr m 32 m5 := by subst h5; exact S4.step (fun _ _ _ _ => rfl) rfl fun q h _ => if_neg h
  have S6 : Scr m 32 m6 := by subst h6; exact S5.step (fun p _ h _ => upd_ne h _) rfl fun _ _ _ => rfl
  have c6 : m6.reg 1 = (Ieee.toSingle (fbits A.s.mem (A.s.reg v))).toUInt64 := by
    subst h6; show upd m5.reg 1 ((m5.xmm 0).lo &&& 0xFFFFFFFF) 1 = _; rw [upd_eq, and_single]
    subst h5; show (_ &&& _ ||| _ : UInt64).toUInt32.toUInt64 = _; rw [low_single]
    subst h4; show (Ieee.toSingle (m3.reg 1)).toUInt64 = _
    rw [b3, wv, S2.bits hA hz (hO (_, 32) (by simp [FpOp.reads]))]
  have e6 : m6.mem = m2.mem := by subst h6; subst h5; subst h4; exact e3
  have up : ∀ k k' : UInt64, k.toNat ≤ 40 → k.toNat = k'.toNat + 8 → m.reg 4 - k + 8 = m.reg 4 - k' := fun k k' hk e => by
    apply u64_eq; rw [UInt64.toNat_add, subk_toNat r40 hk, subk_toNat r40 (by omega)]; simp only [UInt64.reduceToNat]; omega
  have u1 := up 32 24 (by decide) (by decide)
  have u2 := up 24 16 (by decide) (by decide)
  have S7 : Scr m 16 m7 := ⟨r40, fun p h0 h1 h2 h4 => (r7 p h0 h2 h4).trans (S6.regs p h0 h1 h2 h4), by rw [s7, S6.rsp, u1, u2],
    by rw [e7]; exact S6.s1, by rw [e7]; exact S6.s2, fun x hb => by rw [e7]; exact S6.mem x hb, fun q h0 h1 => by rw [x7]; exact S6.xmm q h0 h1⟩
  have ad : m7.reg 0 + 7 = laneA true (A.s.reg o) (A.s.reg i) := by
    rw [a7, S6.rsp, u1, e6, wo, wi]; rfl
  have hO' : ∀ j : Nat, j < 4 → c.O (laneA true (A.s.reg o) (A.s.reg i) + j.toUInt64) := hO (_, 4) (by simp [FpOp.reads, laneA])
  rw [ad, r7 1 (by decide) (by decide) (by decide), c6] at e8
  -- the saved words are the stack's, so the store left them
  have lo := hz; unfold Env.room at lo
  have top : (m.reg 4).toNat ≤ c.hi := by have := hA.geo; have := hA.top; omega
  have t16 : (m.reg 4 - 16).toNat = _ := subk_toNat r40 (by decide)
  have t8 : (m.reg 4 - 8).toNat = _ := subk_toNat r40 (by decide)
  simp only [UInt64.reduceToNat] at t16 t8
  have st : ∀ a : UInt64, a = m.reg 4 - 16 ∨ a = m.reg 4 - 8 → read64 m8.mem a = read64 m7.mem a := fun a ha => read64_agree fun j hj => by
    have : (a + j.toUInt64).toNat = a.toNat + j := by rw [UInt64.toNat_add, toU hj]; rcases ha with rfl | rfl <;> omega
    rw [e8]; exact writeN_stack hO' (by rcases ha with rfl | rfl <;> omega) (by rcases ha with rfl | rfl <;> omega)
  have s4 : m8.reg 4 = m.reg 4 - 16 := by rw [r8]; exact S7.rsp
  have back := S7.back (m2 := m') (by rw [s9, r8]) (by rw [d9, s4, st _ (.inl rfl), S7.rsp])
    (by rw [c9, s4, up 16 8 (by decide) (by decide), st _ (.inr rfl), S7.rsp, up 16 8 (by decide) (by decide)])
    fun p h1 h2 h4 => by rw [r9 p h1 h2 h4, r8]
  refine ⟨hA.put hz hO' back S7.mem (e9.trans e8), fun f w hf => ?_⟩
  rw [x9, x8, S7.xmm _ (by unfold xp; omega) (by unfold xp; omega)]; exact hF f w hf

end Mvmproof
