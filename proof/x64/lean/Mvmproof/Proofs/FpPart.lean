import Mvmproof.Proofs.FpBox

/-!
# The parts of the float templates
-/
namespace Mvmproof
variable [Gca]

/-- What a float instruction does, for `fp_seg`; with `t` the program finds a new box's start bit set. -/
def FpDoes (gc t : Bool) (o : FpOp) (m m' : X) : Prop :=
  ∀ c K A A', ARep c K A m → c.room m 40 →
    c.Apart → (gc = true → c.Cfg) → FRep A.fp m → (∀ v ∈ o.uses, K v = false) →
    (∀ p ∈ o.reads A.s, ∀ i : Nat, i < p.2 → c.O (p.1 + i.toUInt64)) → (o.boxes = true → BoxC gc t c.toEnv A.s) →
    stepFp A o = some A' → ARep c (kFp o K) (A'.bit (o.boxes && t) (A.s.reg 17)) m' ∧ FRep A'.fp m'

/-- `movaps` between vregs. -/
theorem movaps_seg {d s : Nat} (hd : d < 12) (hs : s < 12) : FSeg (movaps d s) (fun m m' =>
    m'.reg = m.reg ∧ m'.mem = m.mem ∧ Fl m' = Fl m ∧ m'.xmm (xp d) = m.xmm (xp s) ∧ ∀ q, q ≠ xp d → m'.xmm q = m.xmm q) := by
  unfold movaps
  split
  · rename_i e; subst e
    exact Seg.nil.toF.mono fun m m' ⟨h, _⟩ => by subst h; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · refine (FSeg.sse (f_movaps hd hs)).mono fun m m' ⟨n, h⟩ => ?_
    subst h
    exact ⟨rfl, rfl, rfl, by simp [FI.exec, X.setX], fun q hq => by simp [FI.exec, X.setX, hq]⟩

theorem sar1_seg : Seg [0x48, 0xD1, 0xF8] (fun m m' => m'.reg = upd m.reg 0 (sarW (m.reg 0) 1) ∧ m'.mem = m.mem) :=
  (seg_shImm .sar (by decide : R16 0) (n := 1) (by decide)).mono fun _ _ h => h
theorem shl1_seg : Seg [0x48, 0xD1, 0xE0] (fun m m' => m'.reg = upd m.reg 0 (fix (m.reg 0)) ∧ m'.mem = m.mem) :=
  (seg_shImm .shl (by decide : R16 0) (n := 1) (by decide)).mono fun _ _ h => h

theorem back_seg : Seg backT (fun m m' => m'.reg 4 = m.reg 4 + 8 + 8 ∧ m'.reg 2 = read64 m.mem (m.reg 4) ∧ m'.reg 1 = read64 m.mem (m.reg 4 + 8) ∧
    (∀ p, p ≠ 1 → p ≠ 2 → p ≠ 4 → m'.reg p = m.reg p) ∧ m'.mem = m.mem) := by
  refine (rl_seg (is := [.pop 2, .pop 1]) (by dec) (Q := fun s s' => s'.1 4 = s.1 4 + 8 + 8 ∧ s'.1 2 = read64 s.2 (s.1 4) ∧
    s'.1 1 = read64 s.2 (s.1 4 + 8) ∧ (∀ p, p ≠ 1 → p ≠ 2 → p ≠ 4 → s'.1 p = s.1 p) ∧ s'.2 = s.2)
    fun ⟨R, M⟩ => ⟨_, rfl, rfl, rfl, rfl, fun p h1 h2 h4 => ?_, rfl⟩).mono fun _ _ h => h
  simp only [upd, h1, h2, h4, ↓reduceIte]

/-- RCX and RDX back: all but RAX, xmm0, xmm1 and the flags as they were. -/
theorem Scr.back {m m1 m2 : X} (h : Scr m 16 m1) (h4 : m2.reg 4 = m1.reg 4 + 8 + 8) (h2 : m2.reg 2 = read64 m1.mem (m1.reg 4))
    (h1 : m2.reg 1 = read64 m1.mem (m1.reg 4 + 8)) (hr : ∀ p, p ≠ 1 → p ≠ 2 → p ≠ 4 → m2.reg p = m1.reg p) :
    ∀ p, p ≠ 0 → m2.reg p = m.reg p := fun p p0 => by
  have r40 := h.room
  have t8 : (m.reg 4 - 8).toNat = _ := subk_toNat r40 (by decide)
  have t16 : (m.reg 4 - 16).toNat = _ := subk_toNat r40 (by decide)
  simp only [UInt64.reduceToNat] at t8 t16
  have a8 : m.reg 4 - 16 + 8 = m.reg 4 - 8 := by
    have := toNat_lt64 (m.reg 4)
    apply u64_eq; rw [UInt64.toNat_add, t16, t8]; simp only [UInt64.reduceToNat]; omega
  by_cases p1 : p = 1
  · subst p1; rw [h1, h.rsp, a8, h.s1]
  by_cases p2 : p = 2
  · subst p2; rw [h2, h.rsp, h.s2]
  by_cases p4 : p = 4
  · subst p4; rw [h4, h.rsp, a8, UInt64.sub_add_cancel]
  rw [hr p p1 p2 p4]; exact h.regs p p0 p1 p2 p4

theorem scale_seg : Seg [0x48, 0xD1, 0xF8, 0x48, 0x05, 0xFF, 0x03, 0, 0, 0x48, 0xC1, 0xE0, 0x34]
    (fun m m' => m'.reg = upd m.reg 0 (pow2 (m.reg 0)) ∧ m'.mem = m.mem) := by
  refine (rl_seg (is := [.shImm .sar 0 1, .aluImm .add 0 1023, .shImm .shl 0 52]) (by dec)
    (Q := fun s s' => s'.1 = upd s.1 0 (pow2 (s.1 0)) ∧ s'.2 = s.2) fun ⟨R, M⟩ => ⟨_, rfl, ?_, rfl⟩).mono fun _ _ h => h
  show upd (upd (upd R 0 _) 0 _) 0 _ = _
  rw [upd_upd, upd_upd]; rfl

theorem f_movq1 (here : Nat) (rest : List UInt8) : fetch here (eSse [0x66] true 0x6E 1 1 ++ rest) = some (.sse (.movqX 1 1), 5) := rfl
theorem f_movq0 (here : Nat) (rest : List UInt8) : fetch here (eSse [0x66] true 0x6E 0 1 ++ rest) = some (.sse (.movqX 0 1), 5) := rfl
theorem f_movq00 (here : Nat) (rest : List UInt8) : fetch here (eSse [0x66] true 0x6E 0 0 ++ rest) = some (.sse (.movqX 0 0), 5) := rfl
theorem f_ar01 (o : FAr) (here : Nat) (rest : List UInt8) :
    fetch here (eSse [0xF2] false o.opc 0 1 ++ rest) = some (.sse (.ar o 0 1), (eSse [0xF2] false o.opc 0 1).length) := by cases o <;> rfl
theorem f_cvt0 (here : Nat) (rest : List UInt8) : fetch here (eSse [0xF2] true 0x2A 0 0 ++ rest) = some (.sse (.cvtsi2sd 0 0), 5) := rfl
theorem f_toi0 (here : Nat) (rest : List UInt8) : fetch here (eSse [0xF2] true 0x2C 0 0 ++ rest) = some (.sse (.cvttsd2si 0 0), 5) := rfl
theorem f_toi {f : Nat} (hf : f < 12) (here : Nat) (rest : List UInt8) :
    fetch here (eSse [0xF2] true 0x2C 0 (xp f) ++ rest) = some (.sse (.cvttsd2si 0 (xp f)), (eSse [0xF2] true 0x2C 0 (xp f)).length) := by
  xregs hf <;> rfl
theorem f_movqR0 {f : Nat} (hf : f < 12) (here : Nat) (rest : List UInt8) :
    fetch here (eSse [0x66] true 0x7E (xp f) 0 ++ rest) = some (.sse (.movqR 0 (xp f)), (eSse [0x66] true 0x7E (xp f) 0).length) := by
  xregs hf <;> rfl
theorem f_btr (here : Nat) (rest : List UInt8) : fetch here ([0x48, 0x0F, 0xBA, 0xF0, 0x3F] ++ rest) = some (.sse (.btr 0 63), 5) := rfl

/-- From a box's address in Vv, its bits in RCX while `mid` runs, RCX and RDX saved around it. -/
theorem unboxG_seg {v : Nat} (hv : okReg v) {mid : List UInt8} {R : X → X → Prop}
    (hmid : FSeg mid (fun m m' => (m'.reg = m.reg ∧ m'.mem = m.mem) ∧ R m m')) :
    FSeg (loadV v 0 ++ (ePush 1 ++ (ePush 2 ++ (bitsT ++ (mid ++ (ePop 2 ++ ePop 1)))))) (fun m m' => ∀ c K A, ARep c K A m →
      c.room m 40 → K v = false → (∀ i : Nat, i < 32 → c.O (A.s.reg v + 7 + i.toUInt64)) →
      ARep c (fun v => K v || v == 16) { A with s := A.s.clobber } m' ∧
      ∃ m4 m5, m4.xmm = m.xmm ∧ m4.reg 1 = fbits A.s.mem (A.s.reg v) ∧ m'.xmm = m5.xmm ∧ R m4 m5) := by
  refine ((seg_loadV (v := v) (by decide : R16 0)).toF.seq ((seg_push (by decide : R16 1)).toF.seq ((seg_push (by decide : R16 2)).toF.seq
    (bits_seg.toF.seq (hmid.seq ((seg_pop (by decide : R16 2) (by decide)).toF.seq
      (seg_pop (by decide : R16 1) (by decide)).toF)))))).mono
    fun m m' ⟨m1, ⟨h1, x1⟩, m2, ⟨h2, x2⟩, m3, ⟨h3, x3⟩, m4, ⟨h4, x4⟩, m5, ⟨⟨g5, e5⟩, hR⟩, m6, ⟨h6, x6⟩, h7, x7⟩ c K A hA hz hk hO => ?_
  have va : vget m v = A.s.reg v := hA.regs v hv hk
  have hsp : 16 ≤ (m.reg 4).toNat := by unfold Env.room at hz; omega
  have r1 : m1.reg = upd m.reg 0 (A.s.reg v) := by rw [h1.1, va]
  have r14 : m1.reg 4 = m.reg 4 := by rw [r1, upd_ne (by decide)]
  have r2 : m2.reg = upd m1.reg 4 (m.reg 4 - 8) := by rw [h2, r14]
  have mm2 : m2.mem = write64 m.mem (m.reg 4 - 8) (m.reg 1) := by
    rw [h2]; show write64 m1.mem (m1.reg 4 - 8) (m1.reg 1) = _; rw [r14, h1.2.1, r1, upd_ne (by decide)]
  have r3 : m3.reg = upd m1.reg 4 (m.reg 4 - 8 - 8) := by rw [h3]; show upd m2.reg 4 (m2.reg 4 - 8) = _; rw [r2, upd_eq, upd_upd]
  have mm3 : m3.mem = write64 m2.mem (m.reg 4 - 8 - 8) (m.reg 2) := by
    rw [h3]; show write64 m2.mem (m2.reg 4 - 8) (m2.reg 2) = _
    rw [r2, upd_eq, upd_ne (by decide), r1, upd_ne (by decide)]
  have e8 := sub8_toNat (r := m.reg 4) (by omega)
  have e16 := sub8_toNat (r := m.reg 4 - 8) (by omega)
  have hlt := toNat_lt64 (m.reg 4)
  have r44' : m4.reg 4 = m.reg 4 - 8 - 8 := by rw [h4.2.1 4 (by decide) (by decide), r3, upd_eq]
  have r44 : m5.reg 4 = m.reg 4 - 8 - 8 := by rw [g5]; exact r44'
  have r6 : m6.reg = upd (upd m4.reg 4 (m.reg 4 - 8)) 2 (m.reg 2) := by
    rw [h6]; show upd (upd m5.reg 4 (m5.reg 4 + 8)) 2 (read64 m5.mem (m5.reg 4)) = _
    rw [r44, e5, g5, h4.2.2, mm3, read64_write64, UInt64.sub_add_cancel]
  have mm6 : m6.mem = m3.mem := by rw [h6]; exact e5.trans h4.2.2
  have r7 : m'.reg = upd (upd m6.reg 4 (m.reg 4)) 1 (m.reg 1) := by
    rw [h7]; show upd (upd m6.reg 4 (m6.reg 4 + 8)) 1 (read64 m6.mem (m6.reg 4)) = _
    have : m6.reg 4 = m.reg 4 - 8 := by rw [r6, upd_ne (by decide), upd_eq]
    rw [this, mm6, mm3, rd_other _ _ (by omega) (by omega) (by omega), mm2, read64_write64, UInt64.sub_add_cancel]
  have oth : ∀ x, Below m 40 x → m3.mem x = m.mem x := fun x hx => by
    unfold Below at hx
    rw [mm3, wr_byte _ _ (by omega) (by omega), mm2, wr_byte _ _ (by omega) (by omega)]
  have rr : ∀ p, p ≠ 0 → m'.reg p = m.reg p := fun p hp => by
    rw [r7]; simp only [upd]
    split
    · rename_i e; rw [e]
    split
    · rename_i e; rw [e]
    rename_i p1 p4
    rw [r6]; simp only [upd, p4, ↓reduceIte]
    split
    · rename_i e; rw [e]
    rename_i p2
    rw [h4.2.1 p p1 p2, r3, upd_ne p4, r1, upd_ne hp]
  have m7 : m'.mem = m3.mem := by rw [h7]; exact mm6
  have p0 : m3.reg 0 = A.s.reg v := by rw [r3, upd_ne (by decide), r1, upd_eq]
  have bits : fbits m3.mem (m3.reg 0) = fbits A.s.mem (A.s.reg v) := by
    rw [p0]
    refine fbits_congr fun i hi => ?_
    have h := hO i hi
    exact (oth _ (hA.sOut hz h.1)).trans (hA.heap _ h.1 h.2)
  exact ⟨hA.scratch hz rr fun x hx => by rw [m7]; exact oth x hx, m4, m5, by rw [x4, x3, x2, x1], h4.1.trans bits, by rw [x7, x6], hR⟩

end Mvmproof
