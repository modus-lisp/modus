import Mvmproof.Proofs.Imm

/-!
# `mul div mod`

`mul d a b` is Va into Vd's working register `dd`, `sar dd, 1` (untag), `imul dd, Vb` (Vb
tagged, so the product comes out tagged), the spill store.  When Vb lives in `dd` the untag
would halve Vb before `imul` reads it (bug 6, `docs/divergence.md`), so Vb is saved in R13
first.

`div`/`mod` push Va and Vb through RAX, pop them into RCX (divisor) and RAX (dividend), untag
both, `cqo; idiv rcx`, retag RAX (quotient) or RDX (remainder) and store it.  RAX, RCX and RDX
are clobbered (the front end saves around them).  When Vb is VR and Va is not, loading Va into
RAX would overwrite Vb (bug 7), so Vb is pushed first and Va loaded after.  `idiv` faults on a zero divisor, so these templates
are proved from every state the spec defines a result for (`SegP`, `ImplP`).
-/

namespace Mvmproof

/-! ## Decoding -/

theorem decode_imul (here : Nat) (rest : List UInt8) {d s : Nat} (hd : d < 16) (hs : s < 16) :
    decode here (eImul d s ++ rest) = some (.imul d s, 4) := by
  simp only [eImul]; dec_tac

theorem decode_cqo (here : Nat) (rest : List UInt8) :
    decode here ([0x48, 0x99] ++ rest) = some (.cqo, 2) := rfl

theorem decode_idiv (here : Nat) (rest : List UInt8) :
    decode here ([0x48, 0xF7, 0xF9] ++ rest) = some (.idiv 1, 3) := rfl

/-! ## Segments -/

theorem seg_imul {d s : Nat} (hd : R16 d) (hs : R16 s) :
    Seg (eImul d s) (fun m m' => m'.reg = upd m.reg d (m.reg d * m.reg s) ∧ m'.mem = m.mem) :=
  Seg.one (fun h r => decode_imul h r hd hs)
    (fun m => ⟨_, .imul (zf := m.zf) (sf := m.sf) (cf := m.cf) (of := m.of)⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)

/-- RDX: the sign of RAX. -/
def cqoHi (w : UInt64) : UInt64 := if sgn w then 0xFFFFFFFFFFFFFFFF else 0

theorem seg_cqo : Seg [0x48, 0x99] (fun m m' => m'.reg = upd m.reg 2 (cqoHi (m.reg 0)) ∧ m'.mem = m.mem) :=
  Seg.one (fun h r => decode_cqo h r) (fun _ => ⟨_, .cqo⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)

theorem sar1 (w : UInt64) : Sh.val .sar w (UInt8.ofNat 1).toUInt64 = sarW w 1 := rfl

/-! ## `mul` -/

/-- The multiply with Vb, through a pushed temporary when Vb is spilled. -/
theorem seg_mulb {dd b : Nat} (hdd : dd < 16) (hd4 : dd ≠ 4) (hb : okReg b) :
    Seg (match phys b with
      | some q => eImul dd q
      | none =>
        let tmp := if dd = 0 then 13 else 0
        ePush tmp ++ loadV b tmp ++ eImul dd tmp ++ ePop tmp)
      (fun m1 m2 => StackOk m1 → m2.reg = upd m1.reg dd (m1.reg dd * vget m1 b) ∧ StackW m1 m2) := by
  split
  · rename_i q hq
    refine (seg_imul hdd (phys_lt hq)).mono fun m1 m2 h _ => ?_
    rw [vget_phys hq]; exact ⟨h.1, .inl h.2⟩
  · rename_i hq
    have hbs := phys_none hb hq
    simp only [loadV, hq]
    have ht : (if dd = 0 then 13 else 0) < 16 := by split <;> decide
    have ht4 : (if dd = 0 then 13 else 0) ≠ 4 := by split <;> decide
    have ht5 : (if dd = 0 then 13 else 0) ≠ 5 := by split <;> decide
    have htd : (if dd = 0 then 13 else 0) ≠ dd := by split <;> omega
    generalize (if dd = 0 then 13 else 0) = tmp at ht ht4 ht5 htd
    refine ((((seg_push ht).seq (seg_load ht _)).seq (seg_imul hdd ht)).seq (seg_pop ht ht4)).mono ?_
    rintro m1 m2 ⟨mC, ⟨mB, ⟨mA, hA, hB⟩, hC⟩, hD⟩ hst
    obtain ⟨rC, memC⟩ := hC
    cases mA; st hA; cases mB; st hB; cases m2; st hD
    have e1 : read64 (write64 m1.mem (m1.reg 4 - 8) (m1.reg tmp)) (m1.reg 5 + sx8 (spillDisp b)) =
        vget m1 b := by
      rw [vget_spill hq]; exact read64_write64_dj _ _ (hst b hbs).1
    simp (disch := omega) only [upd_eq, upd_ne, e1] at rC
    dsimp only at memC
    have c4 : mC.reg 4 = m1.reg 4 - 8 := by
      rw [rC, upd_ne (Ne.symm hd4), upd_ne (Ne.symm ht4), upd_eq]
    refine ⟨?_, .inr (.inl ⟨m1.reg tmp, by rw [memC]⟩)⟩
    funext q
    dsimp only
    by_cases hqt : q = tmp
    · subst hqt; rw [upd_eq, upd_ne htd, c4, memC, read64_write64]
    · rw [upd_ne hqt]
      by_cases h4 : q = 4
      · subst h4; rw [upd_eq, c4, UInt64.sub_add_cancel, upd_ne (Ne.symm hd4)]
      · rw [upd_ne h4, rC]
        by_cases hqd : q = dd
        · subst hqd; rw [upd_eq, upd_eq]
        · rw [upd_ne hqd, upd_ne hqd, upd_ne hqt, upd_ne h4]

/-- What the `mul` body (before the spill store) does. -/
def MulOut (dd a b : Nat) (m m2 : X) : Prop :=
  StackOk m → m2.reg = upd m.reg dd (sarW (vget m a) 1 * vget m b) ∧ StackW m m2

/-- Vb lives in `dd`: saved in R13, Va into `dd`, untag, `imul dd, r13`. -/
theorem seg_mulAlias {dd a b : Nat} (hdd : dd < 16) (hdn : dd ≠ 4 ∧ dd ≠ 5 ∧ dd ≠ 13) (ha : okReg a)
    (hb : phys b = some dd) :
    Seg (ePush 13 ++ eMovRR 13 dd ++ loadV a dd ++ eShImm Sh.sar.ext dd 1 ++ eImul dd 13 ++ ePop 13)
      (MulOut dd a b) := by
  have h13 : R16 13 := by decide
  refine ((((((seg_push h13).seq (seg_movRR h13 hdd)).seq (seg_loadV hdd)).seq
    (seg_shImm .sar hdd (by decide))).seq (seg_imul hdd h13)).seq (seg_pop h13 (by decide))).mono ?_
  rintro m m2 ⟨mE, ⟨mD, ⟨mC, ⟨mB, ⟨mA, hA, hB⟩, hC⟩, hD⟩, hE⟩, hF⟩ hst
  have rA : mA.reg = upd m.reg 4 (m.reg 4 - 8) := by rw [hA]
  have memA : mA.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13) := by rw [hA]
  have rB : mB.reg = upd mA.reg 13 (mA.reg dd) := by rw [hB]
  have memB : mB.mem = mA.mem := by rw [hB]
  obtain ⟨rC, memC, -⟩ := hC
  obtain ⟨rD, memD⟩ := hD
  obtain ⟨rE, memE⟩ := hE
  have r2 : m2.reg = upd (upd mE.reg 4 (mE.reg 4 + 8)) 13 (read64 mE.mem (mE.reg 4)) := by rw [hF]
  have mem2 : m2.mem = mE.mem := by rw [hF]
  have vaB : vget mB a = vget m a := by
    cases hpa : phys a with
    | some q =>
      rw [vget_phys hpa, vget_phys hpa, rB, upd_ne (phys_ne hpa).2.2, rA, upd_ne (phys_ne hpa).1]
    | none =>
      rw [vget_spill hpa, vget_spill hpa]
      unfold vslot
      rw [memB, memA, rB, upd_ne (by decide), rA, upd_ne (by decide)]
      exact read64_write64_dj _ _ (hst a (phys_none ha hpa)).1
  have ddD : mD.reg dd = sarW (vget m a) 1 := by rw [rD, upd_eq, rC, upd_eq, vaB, sar1]
  have d13 : mD.reg 13 = vget m b := by
    rw [rD, upd_ne (Ne.symm hdn.2.2), rC, upd_ne (Ne.symm hdn.2.2), rB, upd_eq, rA, upd_ne hdn.1,
      vget_phys hb]
  have e4 : mE.reg 4 = m.reg 4 - 8 := by
    rw [rE, upd_ne (Ne.symm hdn.1), rD, upd_ne (Ne.symm hdn.1), rC, upd_ne (Ne.symm hdn.1), rB,
      upd_ne (by decide), rA, upd_eq]
  have memE' : mE.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13) := by
    rw [memE, memD, memC, memB, memA]
  refine ⟨?_, .inr (.inl ⟨m.reg 13, by rw [mem2, memE']⟩)⟩
  funext q
  rw [r2]
  by_cases q13 : q = 13
  · subst q13; rw [upd_eq, upd_ne (Ne.symm hdn.2.2), e4, memE', read64_write64]
  rw [upd_ne q13]
  by_cases q4 : q = 4
  · subst q4; rw [upd_eq, e4, UInt64.sub_add_cancel, upd_ne (Ne.symm hdn.1)]
  rw [upd_ne q4, rE]
  by_cases qd : q = dd
  · subst qd; rw [upd_eq, upd_eq, ddD, d13]
  rw [upd_ne qd, upd_ne qd, rD, upd_ne qd, rC, upd_ne qd, rB, upd_ne q13, rA, upd_ne q4]

theorem mul_impl {d a b : Nat} (hd : okReg d) (ha : okReg a) (hb : okReg b) :
    Impl (clob d) (.mul d a b) := by
  have hdl := dest_lt d
  have hdn := dest_ne d
  have hbody : Seg (if phys b = some (dest d) then
      ePush 13 ++ eMovRR 13 (dest d) ++ loadV a (dest d) ++ eShImm Sh.sar.ext (dest d) 1 ++
        eImul (dest d) 13 ++ ePop 13
    else loadV a (dest d) ++ eShImm Sh.sar.ext (dest d) 1 ++
      (match phys b with
       | some q => eImul (dest d) q
       | none =>
         let tmp := if dest d = 0 then 13 else 0
         ePush tmp ++ loadV b tmp ++ eImul (dest d) tmp ++ ePop tmp)) (MulOut (dest d) a b) := by
    split
    · rename_i hmb; exact seg_mulAlias hdl hdn ha hmb
    · rename_i hmb
      refine (((seg_loadV hdl).seq (seg_shImm .sar hdl (by decide))).seq (seg_mulb hdl hdn.1 hb)).mono ?_
      rintro m m3 ⟨m2, ⟨m1, ⟨r1, mem1, -⟩, r2, mem2⟩, h3⟩ hso
      have hst1 : StackOk m1 := hso.of_regs (by rw [r1, upd_ne (Ne.symm hdn.1)])
        (by rw [r1, upd_ne (Ne.symm hdn.2.1)])
      have hst2 : StackOk m2 := hst1.of_regs (by rw [r2, upd_ne (Ne.symm hdn.1)])
        (by rw [r2, upd_ne (Ne.symm hdn.2.1)])
      obtain ⟨r3, w3⟩ := h3 hst2
      have r2' : m2.reg = upd m.reg (dest d) (sarW (vget m a) 1) := by
        rw [r2, r1, upd_eq, upd_upd, sar1]
      have vb : vget m2 b = vget m b := by
        rw [vget_of_reg hdn.2.1 r2' (mem2.trans mem1) b]
        split
        · rename_i h; exact absurd h hmb
        · rfl
      have d2 : m2.reg (dest d) = sarW (vget m a) 1 := by rw [r2', upd_eq]
      exact ⟨by rw [r3, d2, vb, r2', upd_upd],
        w3.of (mem2.trans mem1) (by rw [r2', upd_ne (Ne.symm hdn.1)])⟩
  unfold Impl
  show Seg (_ ++ storeScratch d) _
  refine (hbody.seq (seg_finish hd)).mono ?_
  rintro m m4 ⟨m3, h3, h4⟩ s s' hst hrep hso
  simp only [step, Res.next.injEq] at hst; subst hst
  obtain ⟨r3, w3⟩ := h3 hso
  obtain ⟨hv, -, hf⟩ := h4 m s (mulW (s.reg a) (s.reg b)) hrep hso
    (by rw [r3, hrep.1 a ha rfl, hrep.1 b hb rfl]; rfl) w3
  refine ⟨hv, ?_, hf⟩
  unfold FlagsOk
  exact ⟨fun c hc => by simp [S.clobber] at hc, fun v hv' => by simp [S.clobber] at hv'⟩

/-! ## Arithmetic for `div` / `mod` -/

theorem ival_eq (x : UInt64) : ival x = if x.toNat < 2^63 then (x.toNat : Int) else x.toNat - 2^64 := by
  unfold ival
  simp only [Int64.toInt, UInt64.toInt64, BitVec.toInt_eq_toNat_cond]
  have e : ({ toUInt64 := x } : Int64).toBitVec.toNat = x.toNat := rfl
  rw [e]; have := x.toNat_lt
  split <;> split <;> omega

/-- Untagging halves the signed value (rounding down). -/
theorem ival_sar1 (w : UInt64) : ival (sarW w 1) = ival w / 2 := by
  unfold ival sarW
  have h1 : (min 1 63 : Nat).toUInt64.toInt64 = 1 := rfl
  rw [h1]
  have h2 : ∀ y : Int64, y.toUInt64.toInt64 = y := fun y => rfl
  rw [h2]
  simp only [Int64.toInt, Int64.toBitVec_shiftRight]
  have h3 : (Int64.toBitVec 1).smod 64 = 1#64 := by decide
  rw [h3, BitVec.sshiftRight', BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  rfl

theorem ival_lt (x : UInt64) : -2^63 ≤ ival x ∧ ival x < 2^63 := by
  rw [ival_eq]; have := x.toNat_lt; split <;> omega

theorem ival_sar1_bound (w : UInt64) : -2^62 ≤ ival (sarW w 1) ∧ ival (sarW w 1) < 2^62 := by
  rw [ival_sar1]; have := ival_lt w; omega

/-- `cqo` makes RDX:RAX the signed value of RAX. -/
theorem dividend_cqo (x : UInt64) : dividend (cqoHi x) x = ival x := by
  unfold dividend cqoHi
  rw [sgn_toNat, ival_eq, ival_eq]
  have := x.toNat_lt
  by_cases h : 2^63 ≤ x.toNat <;> simp [h] <;> omega

/-- Retagging: `shl 1` of a wrapped integer is the wrapped double. -/
theorem shl1_wOfInt (q : Int) : Sh.val .shl (wOfInt q) (UInt8.ofNat 1).toUInt64 = wOfInt (2 * q) := by
  apply UInt64.toNat_inj.mp
  simp only [Sh.val, wOfInt]
  have h1 : (UInt8.ofNat 1).toUInt64 &&& 63 = 1 := rfl
  rw [h1, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, Nat.pow_one]
  omega

/-- Untagged operands never overflow `idiv`: the quotient is no larger than the dividend. -/
theorem idivOk_untag {a b : UInt64} (hb : ival (sarW b 1) ≠ 0) :
    idivOk (cqoHi (sarW a 1)) (sarW a 1) (sarW b 1) := by
  unfold idivOk
  rw [dividend_cqo]
  have hq := Int.natAbs_tdiv_le_natAbs (ival (sarW a 1)) (ival (sarW b 1))
  have := ival_sar1_bound a
  refine ⟨hb, ?_, ?_⟩ <;> omega

/-! ## Segments with a precondition -/

/-- `Seg` from the states satisfying `P` (an instruction that can fault). -/
def SegP (P : X → Prop) (c : List UInt8) (R : X → X → Prop) : Prop :=
  ∀ (code rest : List UInt8) (base a : Nat), base ≤ a → code.drop (a - base) = c ++ rest →
    ∀ m : X, m.rip = a → P m → Reaches code base (fun m' => m'.rip = a + c.length ∧ R m m') m

theorem Seg.toP {c : List UInt8} {R : X → X → Prop} (h : Seg c R) (P : X → Prop) : SegP P c R :=
  fun code rest base a hb hd m hm _ => h code rest base a hb hd m hm

theorem SegP.mono {P : X → Prop} {c : List UInt8} {R R' : X → X → Prop} (h : SegP P c R)
    (hr : ∀ m m', P m → R m m' → R' m m') : SegP P c R' := fun code rest base a hb hd m hm hp =>
  (h code rest base a hb hd m hm hp).mono fun _ ⟨h1, h2⟩ => ⟨h1, hr _ _ hp h2⟩

/-- Sequence: the second segment's precondition must follow from the first's. -/
theorem SegP.seq {P Q : X → Prop} {c1 c2 : List UInt8} {R1 R2 : X → X → Prop} (h1 : SegP P c1 R1)
    (hq : ∀ m m', P m → R1 m m' → Q m') (h2 : SegP Q c2 R2) :
    SegP P (c1 ++ c2) (fun m m'' => ∃ m', R1 m m' ∧ R2 m' m'') := by
  intro code rest base a hb hd m hm hp
  refine (h1 code (c2 ++ rest) base a hb (by rw [hd, List.append_assoc]) m hm hp).trans ?_
  rintro m' ⟨hr', hR1⟩
  have hd2 : code.drop (a + c1.length - base) = c2 ++ rest := by
    rw [show a + c1.length - base = (a - base) + c1.length by omega, ← List.drop_drop, hd,
      List.append_assoc, List.drop_left]
  refine (h2 code rest base (a + c1.length) (by omega) hd2 m' hr' (hq m m' hp hR1)).mono ?_
  rintro m'' ⟨hr'', hR2⟩
  exact ⟨by rw [hr'', List.length_append, Nat.add_assoc], m', hR1, hR2⟩

/-- `idiv rcx`, from a state where it does not fault. -/
theorem segP_idiv : SegP (fun m => idivOk (m.reg 2) (m.reg 0) (m.reg 1)) [0x48, 0xF7, 0xF9]
    (fun m m' => m'.reg = upd (upd m.reg 0 (wOfInt ((dividend (m.reg 2) (m.reg 0)).tdiv (ival (m.reg 1)))))
      2 (wOfInt ((dividend (m.reg 2) (m.reg 0)).tmod (ival (m.reg 1)))) ∧ m'.mem = m.mem) := by
  intro code rest base a hb hdrop m hm hp
  refine Reaches.at hm hb (by rw [hdrop]; exact decode_idiv a rest)
    ⟨_, .idiv (zf := m.zf) (sf := m.sf) (cf := m.cf) (of := m.of) hp⟩ fun m' hx => ?_
  cases hx
  exact .done ⟨rfl, rfl, rfl⟩

/-- The template implements `step` from every representing state the spec defines a result
for (a template that can fault: `div`, `mod`). -/
def ImplP (k : Nat → Bool) (o : Op) : Prop :=
  SegP (fun m => ∃ s s', step s o = .next s' ∧ Rep s m ∧ StackOk m) (emit o)
    (fun m m' => ∀ s s', step s o = .next s' → Rep s m → StackOk m →
      VRep k s' m' ∧ FlagsOk s' m' ∧ Frame m m')

theorem Impl.toP {k : Nat → Bool} {o : Op} (h : Impl k o) : ImplP k o :=
  (Seg.toP h _).mono fun _ _ _ h => h

/-! ## `div` / `mod` -/

theorem phys_one {v : Nat} (h : phys v = some 1) : v = 5 := by
  revert h; unfold phys; split <;> intro h <;> simp_all
theorem phys_two {v : Nat} (h : phys v = some 2) : v = 6 := by
  revert h; unfold phys; split <;> intro h <;> simp_all

/-- `emit-store-vreg d p` -/
theorem seg_storeV {d p : Nat} (hp : R16 p) :
    Seg (storeV d p) (fun m m' =>
      (∀ q, phys d = some q → m'.reg = upd m.reg q (m.reg p) ∧ m'.mem = m.mem) ∧
      (phys d = none → m'.reg = m.reg ∧ m'.mem = write64 m.mem (vslot m d) (m.reg p))) := by
  unfold storeV
  split
  · rename_i q hq
    split
    · rename_i he; subst he
      refine Seg.nil.mono fun m m' h => ?_
      subst h
      exact ⟨fun q' hq' => by rw [hq] at hq'; cases hq'; exact ⟨(upd_self _ _).symm, rfl⟩,
        fun h' => by rw [hq] at h'; cases h'⟩
    · refine (seg_movRR (phys_lt hq) hp).mono fun m m' h => ?_
      exact ⟨fun q' hq' => by rw [hq] at hq'; cases hq'; exact ⟨by rw [h], by rw [h]⟩,
        fun h' => by rw [hq] at h'; cases h'⟩
  · rename_i hq
    refine (seg_store hp _).mono fun m m' h => ?_
    exact ⟨fun q' hq' => (by rw [hq] at hq'; cases hq'), fun _ => ⟨by rw [h], by rw [h]; rfl⟩⟩

/-- A slot read is the same after StackW (the slots are clear of the pushes). -/
theorem StackW.slot {m m' : X} (hw : StackW m m') (hst : StackOk m) {v : Nat} (hv : spilled v = true) :
    read64 m'.mem (vslot m v) = read64 m.mem (vslot m v) := by
  rcases hw with h | ⟨w, h⟩ | ⟨w1, w2, h⟩ <;> rw [h]
  · exact read64_write64_dj _ _ (hst v hv).1
  · rw [read64_write64_dj _ _ (hst v hv).2, read64_write64_dj _ _ (hst v hv).1]

/-- Va into RAX and Vb into RCX, through the stack; Vb first when it is VR and Va is not. -/
theorem seg_divLoad {a b : Nat} (ha : okReg a) (hb : okReg b) :
    Seg (if phys b = some 0 ∧ phys a ≠ some 0 then ePush 0 ++ loadV a 0 ++ ePop 1
      else loadV a 0 ++ ePush 0 ++ loadV b 0 ++ ePush 0 ++ ePop 1 ++ ePop 0)
    (fun m m1 => StackOk m → m1.reg = upd (upd m.reg 0 (vget m a)) 1 (vget m b) ∧ StackW m m1) := by
  have s0 : R16 0 := by decide
  have s1 : R16 1 := by decide
  split
  · rename_i hc
    refine (((seg_push s0).seq (seg_loadV (by decide : (0:Nat) < 16))).seq (seg_pop s1 (by decide))).mono ?_
    rintro m m1 ⟨mB, ⟨mA, hA, hB⟩, hC⟩ hst
    have rA : mA.reg = upd m.reg 4 (m.reg 4 - 8) := by rw [hA]
    have memA : mA.mem = write64 m.mem (m.reg 4 - 8) (m.reg 0) := by rw [hA]
    obtain ⟨rB, memB, -⟩ := hB
    have r1 : m1.reg = upd (upd mB.reg 4 (mB.reg 4 + 8)) 1 (read64 mB.mem (mB.reg 4)) := by rw [hC]
    have mem1 : m1.mem = mB.mem := by rw [hC]
    have vaA : vget mA a = vget m a := by
      cases hpa : phys a with
      | some q => rw [vget_phys hpa, vget_phys hpa, rA, upd_ne (phys_ne hpa).1]
      | none =>
        rw [vget_spill hpa, vget_spill hpa]
        unfold vslot
        rw [memA, rA, upd_ne (by decide)]
        exact read64_write64_dj _ _ (hst a (phys_none ha hpa)).1
    have b4 : mB.reg 4 = m.reg 4 - 8 := by rw [rB, upd_ne (by decide), rA, upd_eq]
    have memB' : mB.mem = write64 m.mem (m.reg 4 - 8) (m.reg 0) := by rw [memB, memA]
    refine ⟨?_, .inr (.inl ⟨m.reg 0, by rw [mem1, memB']⟩)⟩
    funext q
    rw [r1]
    by_cases q1 : q = 1
    · subst q1; rw [upd_eq, upd_eq, b4, memB', read64_write64, vget_phys hc.1]
    rw [upd_ne q1, upd_ne q1]
    by_cases q4 : q = 4
    · subst q4; rw [upd_eq, b4, UInt64.sub_add_cancel, upd_ne (by decide)]
    rw [upd_ne q4, rB]
    by_cases q0 : q = 0
    · subst q0; rw [upd_eq, upd_eq, vaA]
    rw [upd_ne q0, upd_ne q0, rA, upd_ne q4]
  · rename_i hc
    refine ((((((seg_loadV (by decide : (0:Nat) < 16)).seq (seg_push s0)).seq
      (seg_loadV (by decide : (0:Nat) < 16))).seq (seg_push s0)).seq (seg_pop s1 (by decide))).seq
      (seg_pop s0 (by decide))).mono ?_
    rintro m m1 ⟨mE, ⟨mD, ⟨mC, ⟨mB, ⟨mA, hA, hB⟩, hC⟩, hD⟩, hE⟩, hG⟩ hst
    obtain ⟨rA, memA, -⟩ := hA
    have rB : mB.reg = upd mA.reg 4 (mA.reg 4 - 8) := by rw [hB]
    have memB : mB.mem = write64 mA.mem (mA.reg 4 - 8) (mA.reg 0) := by rw [hB]
    obtain ⟨rC, memC, -⟩ := hC
    have rD : mD.reg = upd mC.reg 4 (mC.reg 4 - 8) := by rw [hD]
    have memD : mD.mem = write64 mC.mem (mC.reg 4 - 8) (mC.reg 0) := by rw [hD]
    have rE : mE.reg = upd (upd mD.reg 4 (mD.reg 4 + 8)) 1 (read64 mD.mem (mD.reg 4)) := by rw [hE]
    have memE : mE.mem = mD.mem := by rw [hE]
    have r1 : m1.reg = upd (upd mE.reg 4 (mE.reg 4 + 8)) 0 (read64 mE.mem (mE.reg 4)) := by rw [hG]
    have mem1 : m1.mem = mE.mem := by rw [hG]
    have a4 : mA.reg 4 = m.reg 4 := by rw [rA, upd_ne (by decide)]
    have a0 : mA.reg 0 = vget m a := by rw [rA, upd_eq]
    have b4 : mB.reg 4 = m.reg 4 - 8 := by rw [rB, upd_eq, a4]
    have mB' : mB.mem = write64 m.mem (m.reg 4 - 8) (vget m a) := by rw [memB, memA, a4, a0]
    have vbB : vget mB b = vget m b := by
      cases hpb : phys b with
      | some p =>
        rw [vget_phys hpb, vget_phys hpb, rB, upd_ne (phys_ne hpb).1, rA]
        by_cases hp0 : p = 0
        · subst hp0
          have hpa : phys a = some 0 := Classical.byContradiction fun h => hc ⟨hpb, h⟩
          rw [upd_eq]; exact vget_phys hpa
        · rw [upd_ne hp0]
      | none =>
        rw [vget_spill hpb, vget_spill hpb]
        unfold vslot
        rw [mB', rB, upd_ne (by decide), rA, upd_ne (by decide)]
        exact read64_write64_dj _ _ (hst b (phys_none hb hpb)).1
    have c0 : mC.reg 0 = vget m b := by rw [rC, upd_eq, vbB]
    have c4 : mC.reg 4 = m.reg 4 - 8 := by rw [rC, upd_ne (by decide), b4]
    have d4 : mD.reg 4 = m.reg 4 - 16 := by rw [rD, upd_eq, c4, sub8_8]
    have mD' : mD.mem = write64 (write64 m.mem (m.reg 4 - 8) (vget m a)) (m.reg 4 - 16) (vget m b) := by
      rw [memD, memC, mB', c4, c0, sub8_8]
    have e1 : mE.reg 1 = vget m b := by rw [rE, upd_eq, mD', d4, read64_write64]
    have e4 : mE.reg 4 = m.reg 4 - 8 := by rw [rE, upd_ne (by decide), upd_eq, d4, sub16_8]
    have mE' : mE.mem = write64 (write64 m.mem (m.reg 4 - 8) (vget m a)) (m.reg 4 - 16) (vget m b) := by
      rw [memE, mD']
    refine ⟨?_, .inr (.inr ⟨_, _, by rw [mem1, mE']⟩)⟩
    funext q
    rw [r1]
    by_cases q0 : q = 0
    · subst q0; rw [upd_eq, upd_ne (by decide), upd_eq, mE', e4,
        read64_write64_dj _ _ (dj16_8 _), read64_write64]
    rw [upd_ne q0]
    by_cases q4 : q = 4
    · subst q4; rw [upd_eq, e4, UInt64.sub_add_cancel, upd_ne (by decide), upd_ne (by decide)]
    rw [upd_ne q4]
    by_cases q1 : q = 1
    · subst q1; rw [e1, upd_eq]
    rw [upd_ne q1, upd_ne q0, rE, upd_ne q1, upd_ne q4, rD, upd_ne q4, rC, upd_ne q0, rB, upd_ne q4,
      rA, upd_ne q0]

/-- Everything before `idiv`: Va and Vb into RAX and RCX, both untagged, RDX the sign of RAX;
RSP back where it was, one or two words written below it. -/
theorem seg_divPre {a b : Nat} (ha : okReg a) (hb : okReg b) :
    Seg ((if phys b = some 0 ∧ phys a ≠ some 0 then ePush 0 ++ loadV a 0 ++ ePop 1
      else loadV a 0 ++ ePush 0 ++ loadV b 0 ++ ePush 0 ++ ePop 1 ++ ePop 0) ++
      eShImm Sh.sar.ext 1 1 ++ eShImm Sh.sar.ext 0 1 ++ [0x48, 0x99])
    (fun m m1 => StackOk m →
      m1.reg = upd (upd (upd m.reg 0 (sarW (vget m a) 1)) 1 (sarW (vget m b) 1)) 2
        (cqoHi (sarW (vget m a) 1)) ∧ StackW m m1) := by
  refine ((((seg_divLoad ha hb).seq (seg_shImm .sar (by decide : R16 1) (by decide))).seq
    (seg_shImm .sar (by decide : R16 0) (by decide))).seq seg_cqo).mono ?_
  rintro m m1 ⟨mC, ⟨mB, ⟨mA, hA, rB, memB⟩, rC, memC⟩, r1, mem1⟩ hst
  obtain ⟨rA, wA⟩ := hA hst
  have b1 : mB.reg 1 = sarW (vget m b) 1 := by rw [rB, upd_eq, rA, upd_eq, sar1]
  have c0 : mC.reg 0 = sarW (vget m a) 1 := by
    rw [rC, upd_eq, rB, upd_ne (by decide), rA, upd_ne (by decide), upd_eq, sar1]
  refine ⟨?_, by
    rcases wA with h | ⟨w, h⟩ | ⟨w1, w2, h⟩
    · exact .inl (by rw [mem1, memC, memB, h])
    · exact .inr (.inl ⟨w, by rw [mem1, memC, memB, h]⟩)
    · exact .inr (.inr ⟨w1, w2, by rw [mem1, memC, memB, h]⟩)⟩
  funext q
  rw [r1]
  by_cases q2 : q = 2
  · subst q2; rw [upd_eq, upd_eq, c0]
  rw [upd_ne q2, upd_ne q2, rC]
  by_cases q0 : q = 0
  · subst q0; rw [upd_eq, upd_ne (by decide), upd_eq, sar1, rB, upd_ne (by decide), rA,
      upd_ne (by decide), upd_eq]
  rw [upd_ne q0, rB]
  by_cases q1 : q = 1
  · subst q1; rw [upd_eq, upd_eq, rA, upd_eq, sar1]
  rw [upd_ne q1, upd_ne q1, upd_ne q0, rA, upd_ne q1, upd_ne q0]

/-- The clobber set of `div`/`mod`: V5 (RCX), V6 (RDX), VR (RAX), unless one is the destination. -/
def kdiv (d : Nat) : Nat → Bool := fun v => (v == 5 || v == 6 || v == 16) && v != d

theorem divmod_implP (rem : Bool) {o : Op} {d a b : Nat} (hd : okReg d) (ha : okReg a) (hb : okReg b)
    (he : emit o = divT rem d a b)
    (hs : ∀ s, step s o = if untag (s.reg b) = 0 then .undef else
      .next (s.set d ((if rem then modW else divW) (s.reg a) (s.reg b))).clobber) :
    ImplP (kdiv d) o := by
  unfold ImplP; rw [he]; unfold divT
  generalize hr : (if rem then 2 else 0) = r
  have hr16 : R16 r := by subst hr; split <;> decide
  have hr02 : r = 0 ∨ r = 2 := by subst hr; split <;> simp
  show SegP _ ((if phys b = some 0 ∧ phys a ≠ some 0 then ePush 0 ++ loadV a 0 ++ ePop 1
      else loadV a 0 ++ ePush 0 ++ loadV b 0 ++ ePush 0 ++ ePop 1 ++ ePop 0) ++
      eShImm Sh.sar.ext 1 1 ++ eShImm Sh.sar.ext 0 1 ++ [0x48, 0x99] ++ [0x48, 0xF7, 0xF9] ++
      eShImm Sh.shl.ext r 1 ++ storeV d r) _
  refine ((((seg_divPre ha hb).toP _).seq ?_ segP_idiv).seq (Q := fun _ => True) (fun _ _ _ _ => trivial)
    ((seg_shImm .shl hr16 (by decide)).toP _)).seq (Q := fun _ => True) (fun _ _ _ _ => trivial)
    ((seg_storeV hr16).toP _) |>.mono ?_
  · rintro m m1 ⟨s, s', hst, hrep, hso⟩ h1
    obtain ⟨r1, -⟩ := h1 hso
    rw [hs] at hst
    split at hst
    · cases hst
    rename_i hnz
    have e2 : m1.reg 2 = cqoHi (sarW (vget m a) 1) := by rw [r1, upd_eq]
    have e1 : m1.reg 1 = sarW (vget m b) 1 := by rw [r1, upd_ne (by decide), upd_eq]
    have e0 : m1.reg 0 = sarW (vget m a) 1 := by
      rw [r1, upd_ne (by decide), upd_ne (by decide), upd_eq]
    rw [e0, e1, e2, hrep.1 a ha rfl, hrep.1 b hb rfl]
    exact idivOk_untag hnz
  rintro m m4 - ⟨m3, ⟨m2, ⟨m1, h1, r2, mem2⟩, r3, mem3⟩, h4⟩ s s' hst hrep hso
  obtain ⟨r1, w1⟩ := h1 hso
  rw [hs] at hst
  split at hst
  · cases hst
  simp only [Res.next.injEq] at hst; subst hst
  have va : vget m a = s.reg a := hrep.1 a ha rfl
  have vb : vget m b = s.reg b := hrep.1 b hb rfl
  -- the result, in register r of m3
  have res : m3.reg r = (if rem then modW else divW) (s.reg a) (s.reg b) := by
    rw [r3, upd_eq, r2]
    have e1 : m1.reg 1 = sarW (vget m b) 1 := by
      rw [r1, upd_ne (by decide), upd_eq]
    have e0 : m1.reg 0 = sarW (vget m a) 1 := by
      rw [r1, upd_ne (by decide), upd_ne (by decide), upd_eq]
    have e2 : m1.reg 2 = cqoHi (sarW (vget m a) 1) := by rw [r1, upd_eq]
    rw [e0, e1, e2, dividend_cqo, va, vb]
    subst hr
    cases rem
    · simp only [Bool.false_eq_true, ↓reduceIte, upd_ne (show (0:Nat) ≠ 2 by decide), upd_eq,
        shl1_wOfInt]; rfl
    · simp only [↓reduceIte, upd_eq, shl1_wOfInt]; rfl
  -- every other register but 0, 1, 2 is as in m
  have oth : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → m3.reg p = m.reg p := by
    intro p p0 p1 p2
    have pr : p ≠ r := by rcases hr02 with rfl | rfl <;> assumption
    rw [r3, upd_ne pr, r2, upd_ne p2, upd_ne p0, r1, upd_ne p2, upd_ne p1, upd_ne p0]
  have h4' : m3.reg 4 = m.reg 4 := oth 4 (by decide) (by decide) (by decide)
  have h5' : m3.reg 5 = m.reg 5 := oth 5 (by decide) (by decide) (by decide)
  have h13' : m3.reg 13 = m.reg 13 := oth 13 (by decide) (by decide) (by decide)
  have w3 : StackW m m3 := by
    rcases w1 with h | ⟨w, h⟩ | ⟨w1, w2, h⟩
    · exact .inl (by rw [mem3, mem2, h])
    · exact .inr (.inl ⟨w, by rw [mem3, mem2, h]⟩)
    · exact .inr (.inr ⟨w1, w2, by rw [mem3, mem2, h]⟩)
  have fr3 : Frame m m3 := Frame.stackw h4' h5' h13' w3
  -- a vreg outside the clobber set, other than d, read through m3's registers or memory
  have keep : ∀ v, okReg v → kdiv d v = false → v ≠ d → (∀ p, phys v = some p → p ≠ 0 ∧ p ≠ 1 ∧ p ≠ 2) := by
    intro v _ hk hvd p hp
    simp only [kdiv, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
      bne_eq_false_iff_eq] at hk
    rcases hk with ⟨⟨h5, h6⟩, h16⟩ | h
    · exact ⟨fun h0 => h16 (phys_zero (h0 ▸ hp)), fun h1 => h5 (phys_one (h1 ▸ hp)),
        fun h2 => h6 (phys_two (h2 ▸ hp))⟩
    · exact absurd h hvd
  have slot3 : ∀ v, spilled v = true → read64 m3.mem (vslot m3 v) = read64 m.mem (vslot m v) := by
    intro v hv
    have : vslot m3 v = vslot m v := by unfold vslot; rw [h5']
    rw [this, w3.slot hso hv]
  have flags : FlagsOk (s.set d ((if rem then modW else divW) (s.reg a) (s.reg b))).clobber m4 := by
    unfold FlagsOk
    exact ⟨fun c hc => by simp [S.clobber] at hc, fun v hv' => by simp [S.clobber] at hv'⟩
  obtain ⟨hsome, hnone⟩ := h4
  cases hpd : phys d with
  | some q =>
    obtain ⟨r4, mem4⟩ := hsome q hpd
    refine ⟨fun v hv hk => ?_, flags, fr3.trans (Frame.reg (phys_ne hpd) r4 mem4)⟩
    simp only [S.clobber, S.set, upd]
    by_cases hvd : v = d
    · subst hvd; simp only [↓reduceIte]; rw [vget_phys hpd, r4, upd_eq, res]
    · rw [if_neg hvd, ← hrep.1 v hv rfl]
      cases hpv : phys v with
      | some p =>
        obtain ⟨p0, p1, p2⟩ := keep v hv hk hvd p hpv
        have pq : p ≠ q := fun h => hvd (phys_inj hpv (h ▸ hpd))
        rw [vget_phys hpv, vget_phys hpv, r4, upd_ne pq, oth p p0 p1 p2]
      | none =>
        have : vslot m4 v = vslot m3 v := by unfold vslot; rw [r4, upd_ne (Ne.symm (phys_ne hpd).2.1)]
        rw [vget_spill hpv, vget_spill hpv, this, mem4, slot3 v (phys_none hv hpv)]
  | none =>
    have hds := phys_none hd hpd
    obtain ⟨r4, mem4⟩ := hnone hpd
    refine ⟨fun v hv hk => ?_, flags, fr3.trans (Frame.slot hds r4 mem4)⟩
    simp only [S.clobber, S.set, upd]
    by_cases hvd : v = d
    · subst hvd; simp only [↓reduceIte]
      rw [vget_spill hpd]
      have : vslot m4 v = vslot m3 v := by unfold vslot; rw [r4]
      rw [this, mem4, read64_write64, res]
    · rw [if_neg hvd, ← hrep.1 v hv rfl]
      cases hpv : phys v with
      | some p =>
        obtain ⟨p0, p1, p2⟩ := keep v hv hk hvd p hpv
        rw [vget_phys hpv, vget_phys hpv, r4, oth p p0 p1 p2]
      | none =>
        have hvs := phys_none hv hpv
        have : vslot m4 v = vslot m3 v := by unfold vslot; rw [r4]
        rw [vget_spill hpv, vget_spill hpv, this, mem4, read64_write64_dj _ _ (slot_dj hds hvs (Ne.symm hvd)), slot3 v hvs]

theorem div_implP {d a b : Nat} (hd : okReg d) (ha : okReg a) (hb : okReg b) :
    ImplP (kdiv d) (.div d a b) :=
  divmod_implP false hd ha hb rfl fun _ => rfl

theorem mod_implP {d a b : Nat} (hd : okReg d) (ha : okReg a) (hb : okReg b) :
    ImplP (kdiv d) (.mod d a b) :=
  divmod_implP true hd ha hb rfl fun _ => rfl

end Mvmproof