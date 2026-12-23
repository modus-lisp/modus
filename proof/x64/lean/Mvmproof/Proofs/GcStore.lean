import Mvmproof.Proofs.Coll

/-!
# Stores of tagged words, with the collector on

`:setcar :setcdr :obj-set :aset` as the hosted CLI has them: the shared-store guard, then the
card barrier, then the store.  The guard calls its routine only when a second thread was ever
started (`livesA`); these theorems are for a process with one thread, where it is a compare and
a jump.  The stores lose the flags, which the older build's kept.
-/
namespace Mvmproof

/-! ## The templates -/

/-- `%gen-load` to RAX, whose own value was just pushed. -/
def gcLoadV (v : Nat) : List UInt8 := if phys v = some 0 then eLoadM 0 4 0 else loadV v 0

/-- `emit-x64-card-barrier` -/
def barrierT (v : Nat) (disp : Int) : List UInt8 :=
  ePush 0 ++ ((gcLoadV v ++ eAluImm 0 0x05 0 disp) ++ cardMarkT) ++ ePop 0

/-- `%ssg-load-rax` -/
def ssgLoad (v : Nat) (d : UInt8) : List UInt8 :=
  if phys v = some 0 then [0x48, 0x8B, 0x44, 0x24, d] else loadV v 0

/-- What the guard does with threads live: target and value pushed, the routine `off` after
the call. -/
def guardCallT (t v : Nat) (off : Int) : List UInt8 :=
  ePush 0 ++ ssgLoad t 0 ++ ePush 0 ++ ssgLoad v 8 ++ ePush 0 ++ eCallTo off ++ [0x48, 0x83, 0xC4, 0x10] ++ ePop 0

def livesT : List UInt8 := [0x83, 0x3C, 0x25] ++ le32 0x10000DB8 ++ [0]

/-- `emit-shared-store-guard` -/
def guardT (t v : Nat) (off : Int) : List UInt8 :=
  livesT ++ (eJccTo 4 (guardCallT t v off).length ++ guardCallT t v off)

/-- `:setcar`, `:setcdr`, `:obj-set` -/
def setAtG (d s : Nat) (disp g : Int) : List UInt8 := guardT d s g ++ (barrierT d disp ++ setAt d s disp)

/-- The card mark in the middle of `:aset`: the slot is at `[r + 7]`. -/
def barrierR (r : Nat) : List UInt8 := ePush 0 ++ (eLea 0 r 7 ++ cardMarkT) ++ ePop 0

def asetG (o i v : Nat) (g : Int) : List UInt8 :=
  guardT o v g ++
  (if phys o = some 0 ∨ phys v = some 0 then
    ePush 13 ++ loadV i 13 ++ eShImm 4 13 2 ++
    (match phys o with
     | some po => eAlu 0x01 13 po
     | none => ePush 0 ++ loadV o 0 ++ eAlu 0x01 13 0 ++ ePop 0) ++
    barrierR 13 ++
    (match phys v with
     | some ps => eStoreM 13 ps 7
     | none => ePush 0 ++ loadV v 0 ++ eStoreM 13 0 7 ++ ePop 0) ++
    ePop 13
  else
  (match phys i with
   | some q => eMovRR 0 q
   | none => loadV i 0) ++
  eShImm 4 0 2 ++
  (match phys o with
   | some po => eAlu 0x01 0 po
   | none => ePush 13 ++ loadV o 13 ++ eAlu 0x01 0 13 ++ ePop 13) ++
  barrierR 0 ++
  (match phys v with
   | some ps => eStoreM 0 ps 7
   | none => ePush 13 ++ loadV v 13 ++ eStoreM 0 13 7 ++ ePop 13))

theorem SegP.pre {P P' : X → Prop} {c : List UInt8} {R : X → X → Prop} (h : SegP P c R) (hp : ∀ m, P' m → P m) :
    SegP P' c R := fun code rest base a hb hd m hm p => h code rest base a hb hd m hm (hp m p)

/-! ## The guard, one thread -/

/-- No second thread: the dword the guard tests is 0. -/
def Single (m : X) : Prop := (read64 m.mem livesA).toUInt32 = 0

theorem loadV_length (v p : Nat) : (loadV v p).length ≤ 4 := by
  unfold loadV; split
  · split <;> simp [eMovRR]
  · simp [eLoad]

theorem guardCallT_length (t v : Nat) (off : Int) : (guardCallT t v off).length ≤ 40 := by
  have h : ∀ v d, (ssgLoad v d).length ≤ 5 := fun v d => by
    unfold ssgLoad; split
    · simp
    · have := loadV_length v 0; omega
  have a := h t 0; have b := h v 8
  simp only [guardCallT, List.length_append, ePush, ePop, eCallTo, le32_length, List.length_cons, List.length_nil]
  simp only [show (0 : Nat) < 8 by decide, ↓reduceIte, List.length_cons, List.length_nil]
  omega

theorem seg_lives : Seg livesT (fun m m' =>
    m'.reg = m.reg ∧ m'.mem = m.mem ∧ m'.zf = ((read64 m.mem livesA).toUInt32 == 0)) :=
  Seg.oneX (i := .cmpAbs32 livesA 0) (fun _ _ => rfl)
    (fun m => ⟨_, .cmpAbs32 (sf := m.sf) (cf := m.cf) (of := m.of)⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl, rfl⟩)

theorem segP_guard (t v : Nat) (off : Int) : SegP Single (guardT t v off) (fun m m' =>
    m'.reg = m.reg ∧ m'.mem = m.mem) := by
  intro code rest base a hb hd m hm h1
  have hl := guardCallT_length t v off
  unfold guardT at hd ⊢
  rw [List.append_assoc] at hd
  refine (seg_lives code _ base a hb hd m hm).trans ?_
  rintro m1 ⟨r1, g1, e1, z1⟩
  have d2 := drop_at hb hd
  rw [List.append_assoc] at d2
  refine (reach_jcc .e (off := (guardCallT t v off).length) (by omega) (by omega) (by omega) d2 r1).mono ?_
  rintro m2 e2
  refine ⟨?_, by rw [e2]; exact g1, by rw [e2]; exact e1⟩
  rw [e2]; show jccTo _ _ _ _ = _
  have : Cc.e.holds m1 = true := by
    show m1.zf = true
    rw [z1, show (read64 m.mem livesA).toUInt32 = 0 from h1]; rfl
  unfold jccTo
  rw [if_pos this]
  simp only [List.length_append, show ∀ o, (eJccTo 4 o).length = 6 from fun _ => rfl]
  omega

/-! ## The barrier -/

theorem seg_barrier {v : Nat} (hv : okReg v) {disp : Int} (h1 : -2^31 ≤ disp) (h2 : disp < 2^31) :
    Seg (barrierT v disp) (fun m m' => ∀ C, Coll C m → CardIn C m.mem (vget m v + wOfInt disp) →
      m'.reg = m.reg ∧ ∀ x, Far C m x → m'.mem x.toNat = m.mem x.toNat) := by
  -- the load reads the vreg's value from before the push
  have hL : Seg (gcLoadV v) (fun m m' =>
      m'.reg = upd m.reg 0 (if phys v = some 0 then read64 m.mem (m.reg 4) else vget m v) ∧ m'.mem = m.mem) := by
    unfold gcLoadV
    split
    · refine (seg_loadM (d := 0) (base := 4) (by decide) (by decide) (off := 0) (by decide) (by decide)).mono ?_
      intro m m' h
      rw [h, show wOfInt 0 = 0 from by decide, UInt64.add_zero]; exact ⟨rfl, rfl⟩
    · exact (seg_loadV (by decide : 0 < 16)).mono fun m m' h => ⟨h.1, h.2.1⟩
  have hA : Seg (gcLoadV v ++ eAluImm 0 0x05 0 disp) (fun m m' =>
      m'.reg = upd m.reg 0 ((if phys v = some 0 then read64 m.mem (m.reg 4) else vget m v) + wOfInt disp) ∧
      m'.mem = m.mem) := by
    refine (hL.seq (seg_aluImm (op := .add) (by decide) (r := 0) (by decide) h1 h2)).mono ?_
    rintro m m' ⟨m1, ⟨r1, e1⟩, r2, e2⟩
    exact ⟨by rw [r2, r1, upd_eq, upd_upd]; rfl, by rw [e2, e1]⟩
  refine (seg_mark hA).mono ?_
  rintro m m' ⟨mA, rA, eA, H⟩ C hc hcard
  have val : (if phys v = some 0 then read64 mA.mem (mA.reg 4) else vget mA v) = vget m v := by
    split
    · rename_i h0; rw [vget_phys h0, rA, upd_eq, eA, read64_write64]
    · cases hp : phys v with
      | some p => rw [vget_phys hp, vget_phys hp, rA, upd_ne (phys_ne hp).1]
      | none =>
        rw [vget_spill hp, vget_spill hp, vslot_regs (m := m) (m' := mA) (by rw [rA, upd_ne (by decide)]), eA]
        exact read64_write64_dj _ _ (hc.stackOk v (phys_none hv hp)).1
  obtain ⟨r, e⟩ := H C m 0 (.inl rfl) hc (UInt64.sub_zero _).symm (by rw [val]; exact hcard)
  exact ⟨r, fun x hx => e x hx.2 (hx.low (.inl rfl))⟩

/-! ## What a template leaves -/

/-- The spec's registers, memory but for the collector's tables, and the setting as it was. -/
structure GcPost (C : UInt64 → Prop) (k : Nat → Bool) (s' : S) (m m' : X) : Prop where
  regs : VRep k s' m'
  keeps : Keeps m m'
  mem : MemRepC C s' m'
  coll : Coll C m'
  cfg : ∀ a ∈ cfgWords, read64 m'.mem a = read64 m.mem a

theorem storeC_finish {C : UInt64 → Prop} {k : Nat → Bool} {m m' : X} {s s' : S} {a v : UInt64} {W : Nat}
    {M : Nat → UInt8} (hrep : Rep s m) (hmem : MemRepC C s m) (hc : Coll C m)
    (hH : ∀ i : Nat, i < W → Heapy C m (a + i.toUInt64))
    (hr : ∀ q, (q = 0 → k 16 = false) → m'.reg q = m.reg q)
    (hM : ∀ x, Far C m x → M x.toNat = m.mem x.toNat) (hm : m'.mem = writeN M a v W)
    (hreg : s'.reg = s.reg) (hsm : s'.mem = writeN s.mem a v W) : GcPost C k s' m m' := by
  have r4 : m'.reg 4 = m.reg 4 := hr 4 fun h => absurd h (by decide)
  have r5 : m'.reg 5 = m.reg 5 := hr 5 fun h => absurd h (by decide)
  refine ⟨fun v hv hk => ?_, ⟨r4, r5, hr 13 fun h => absurd h (by decide)⟩, fun x hx hs => ?_, hc.of_regs r4 r5,
    fun b hb => ?_⟩
  · rw [hreg, ← hrep.1 v hv rfl]
    cases hp : phys v with
    | some q =>
      rw [vget_phys hp, vget_phys hp]
      exact hr q fun h0 => by rw [h0] at hp; rw [← phys_zero hp]; exact hk
    | none =>
      have hs := phys_none hv hp
      rw [vget_spill hp, vget_spill hp, vslot_regs r5, hm, read64_writeN _ _ fun i hi => (hH i hi).2.1 v hs]
      exact hc.slotEq hM hs
  · rw [Far.regs r4] at hx
    rw [hm, hsm]
    exact writeN_congr _ _ _ _ ((hM x hx).trans (hmem x hx fun v hv => by
      have := hs v hv; rwa [vslot_regs r5] at this))
  · rw [hm, read64_writeN _ _ (Heapy.clearCfg hH hb)]
    exact hc.cfgEq hM hb

/-- The marks an op makes are in the tables. -/
def MarksIn (C : UInt64 → Prop) (s : S) (M : Nat → UInt8) : Op → Prop
  | .setcar d _ => CardIn C M (s.reg d - 1)
  | .setcdr d _ => CardIn C M (s.reg d + 7)
  | .objSet o idx _ => CardIn C M (s.reg o + UInt64.ofNat (8 * idx + 7))
  | .aset o i _ => CardIn C M (s.reg o + (s.reg i <<< 2) + 7)
  | .cons .. | .allocCons _ => BitIn C false M (s.reg 17) ∧ BitIn C true M (s.reg 17)
  | .allocObj .. | .sapNew .. | .allocVec .. => BitIn C false M (s.reg 17)
  | _ => True

/-- The start of every theorem here. -/
structure GcPre (C : UInt64 → Prop) (o : Op) (s : S) (m : X) : Prop where
  rep : Rep s m
  mem : MemRepC C s m
  coll : Coll C m
  heap : ∀ p ∈ reads s o ++ writes s o, ∀ i : Nat, i < p.2 → Heapy C m (p.1 + i.toUInt64)
  marks : MarksIn C s m.mem o

/-- `c` implements `o` in the build with the collector on, for one thread. -/
def ImplG (k : Nat → Bool) (o : Op) (c : List UInt8) : Prop :=
  SegP (fun m => Single m ∧ ∃ C s s', step s o = .next s' ∧ GcPre C o s m) c
    (fun m m' => ∀ C s s', step s o = .next s' → GcPre C o s m → GcPost C k s' m m')

/-! ## `setcar`, `setcdr`, `obj-set` -/

theorem setAtG_impl {o : Op} {d r : Nat} {off : Int} (g : Int) (hd : okReg d) (hr : okReg r)
    (h1 : -2^31 ≤ off) (h2 : off < 2^31)
    (hs : ∀ s, step s o = .next { s with mem := write64 s.mem (s.reg d + wOfInt off) (s.reg r) })
    (hrw : ∀ s, reads s o ++ writes s o = [(s.reg d + wOfInt off, 8)])
    (hmk : ∀ C s M, MarksIn C s M o → CardIn C M (s.reg d + wOfInt off)) :
    ImplG (fun _ => false) o (setAtG d r off g) := by
  refine (((segP_guard d r g).seq (Q := fun _ => True) (fun _ _ _ _ => trivial)
    (((seg_barrier hd h1 h2).seq (seg_setAt hd hr h1 h2)).toP _)).pre fun m h => h.1).mono ?_
  rintro m m' - ⟨m1, ⟨g1, e1⟩, m2, hB, hS⟩ C s s' hst hp
  rw [hs, Res.next.injEq] at hst; subst hst
  have hc := hp.coll
  have hH : ∀ i : Nat, i < 8 → Heapy C m (s.reg d + wOfInt off + i.toUInt64) :=
    hp.heap (s.reg d + wOfInt off, 8) (by rw [hrw]; exact List.mem_singleton.mpr rfl)
  have v1 : ∀ v, okReg v → vget m1 v = s.reg v := fun v hv => by
    rw [hc.vgetEq g1 (fun x _ => by rw [e1]) hv]; exact hp.rep.1 v hv rfl
  obtain ⟨g2, e2⟩ := hB C (hc.of_regs (by rw [g1]) (by rw [g1])) (by rw [v1 d hd, e1]; exact hmk _ _ _ hp.marks)
  have g2' : m2.reg = m.reg := g2.trans g1
  have e2' : ∀ x, Far C m x → m2.mem x.toNat = m.mem x.toNat := fun x hx => by
    rw [e2 x (by rw [Far.regs (m := m) (by rw [g1])]; exact hx), e1]
  have c2 : Coll C m2 := hc.of_regs (by rw [g2']) (by rw [g2'])
  have v2 : ∀ v, okReg v → vget m2 v = s.reg v := fun v hv => by rw [hc.vgetEq g2' e2' hv]; exact hp.rep.1 v hv rfl
  have hR : Readable m2 (s.reg d + wOfInt off) 8 := fun i hi => by
    have := Heapy.readable hH i hi
    unfold Out at this ⊢
    simp only [vslot_regs (m := m) (m' := m2) (by rw [g2']), g2']; exact this
  rw [v2 d hd, v2 r hr] at hS
  obtain ⟨rg, -, M, hj, mem⟩ := hS c2.stackOk hR
  refine storeC_finish (W := 8) hp.rep hp.mem hc hH (fun q _ => by rw [rg, g2']) (fun x hx => ?_) mem rfl rfl
  rw [hj x (by rw [g2']; exact hx.two), e2' x hx]

theorem setcarG_impl {d r : Nat} (g : Int) (hd : okReg d) (hr : okReg r) :
    ImplG (fun _ => false) (.setcar d r) (setAtG d r (-1) g) := by
  have e : ∀ a : UInt64, a + wOfInt (-1) = a - 1 := fun a => by
    rw [show wOfInt (-1) = -1 from by decide, ← UInt64.sub_eq_add_neg]
  exact setAtG_impl g hd hr (by decide) (by decide) (fun s => by rw [e]; rfl) (fun s => by rw [e]; rfl)
    (fun _ _ _ h => by rw [e]; exact h)

theorem setcdrG_impl {d r : Nat} (g : Int) (hd : okReg d) (hr : okReg r) :
    ImplG (fun _ => false) (.setcdr d r) (setAtG d r 7 g) :=
  setAtG_impl g hd hr (by decide) (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ h => h)

theorem objSetG_impl {o r idx : Nat} (g : Int) (ho : okReg o) (hr : okReg r) (hi : idx < 256) :
    ImplG (fun _ => false) (.objSet o idx r) (setAtG o r (8 * idx + 7 : Nat) g) := by
  have e : wOfInt ((8 * idx + 7 : Nat) : Int) = UInt64.ofNat (8 * idx + 7) := wOfInt_natCast _
  exact setAtG_impl g ho hr (by omega) (by omega) (fun s => by rw [e]; rfl) (fun s => by rw [e]; rfl)
    (fun _ _ _ h => by rw [e]; exact h)

/-! ## `aset` -/

theorem CardIn.congr {C : UInt64 → Prop} {M M' : Nat → UInt8} {a : UInt64}
    (h : ∀ b ∈ cfgWords, read64 M' b = read64 M b) (hb : CardIn C M a) : CardIn C M' a := by
  unfold CardIn cardIx at *
  rw [h _ (by simp [cfgWords]), h _ (by simp [cfgWords]), h _ (by simp [cfgWords])]; exact hb

/-- `barrierR r`: the card of `r + 7` marked. -/
theorem seg_barrierR {r : Nat} (hr : r < 16) (h4 : r ≠ 4) : Seg (barrierR r) (fun m1 m' =>
    ∀ (C : UInt64 → Prop) (m : X) (d : UInt64), d = 0 ∨ d = 8 → Coll C m → m1.reg 4 = m.reg 4 - d →
      CardIn C m1.mem (m1.reg r + 7) →
      m'.reg = m1.reg ∧ ∀ x, ¬ C x → 8 ≤ (x - (m1.reg 4 - 8)).toNat → m'.mem x.toNat = m1.mem x.toNat) := by
  refine (seg_mark (seg_lea (d := 0) (base := r) (by decide) hr (off := 7) (by decide) (by decide) (by decide))).mono ?_
  rintro m m' ⟨mA, rA, -, H⟩ C m0 d hd hc h hcard
  refine H C m0 d hd hc h ?_
  rw [rA, upd_ne h4, show wOfInt 7 = 7 from by decide]; exact hcard

/-- The object or the value in RAX: the address in R13. -/
theorem seg_asetNewG {o i v : Nat} (ho : okReg o) (hi : okReg i) (hv : okReg v) :
    Seg (ePush 13 ++ loadV i 13 ++ eShImm Sh.shl.ext 13 2 ++
        (match phys o with
         | some po => eAlu Alu.add.opc 13 po
         | none => ePush 0 ++ loadV o 0 ++ eAlu Alu.add.opc 13 0 ++ ePop 0) ++
        barrierR 13 ++
        (match phys v with
         | some ps => eStoreM 13 ps 7
         | none => ePush 0 ++ loadV v 0 ++ eStoreM 13 0 7 ++ ePop 0) ++ ePop 13)
      (fun m m' => ∀ C, Coll C m → CardIn C m.mem (vget m o + (vget m i <<< 2) + 7) →
        (∀ j : Nat, j < 8 → Heapy C m (vget m o + (vget m i <<< 2) + 7 + j.toUInt64)) →
        m'.reg = m.reg ∧ ∃ M, (∀ x, Far C m x → M x.toNat = m.mem x.toNat) ∧
          m'.mem = writeN M (vget m o + (vget m i <<< 2) + 7) (vget m v) 8) := by
  have h13 : R16 13 := by decide
  have h0 : R16 0 := by decide
  have S := seg_wrap1 (x := i) h13 (by decide)
    (((seg_shImm .shl h13 (by decide : 2 < 256)).seq (seg_asetAdd (o := o))).seq
      ((seg_barrierR h13 (by decide)).seq
      (seg_stV (B := 13) (t := 0) (v := v) h13 (by decide) h0 (by decide) (by decide) (off := 7)
        (by decide) (by decide))))
  refine (S.cast (by simp only [List.append_assoc]; rfl)).mono ?_
  rintro m m' H C hc hcard hH
  have hso := hc.stackOk
  have hrd := Heapy.readable hH
  obtain ⟨mB, m3, rB, memB, -, ⟨m2, ⟨m1, ⟨r1, mem1⟩, hAdd⟩, m2b, hBar, hSt⟩, rD, memD, -⟩ :=
    H fun hp => (hso i (phys_none hi hp)).1
  have r1' : m1.reg = upd (upd m.reg 4 (m.reg 4 - 8)) 13 (vget m i <<< 2) := by
    rw [r1, rB, upd_eq, upd_upd, shl2]
  have m1_4 : m1.reg 4 = m.reg 4 - 8 := by rw [r1', upd_ne (by decide), upd_eq]
  have m1_5 : m1.reg 5 = m.reg 5 := by rw [r1', upd_ne (by decide), upd_ne (by decide)]
  have mem1' : m1.mem = write64 m.mem (m.reg 4 - 8) (m.reg 13) := by rw [mem1, memB]
  have j1 : Junk m m1.mem := by rw [mem1']; exact junk1 m _
  have t1 : read64 m1.mem (m.reg 4 - 8) = m.reg 13 := by rw [mem1']; exact read64_write64 _ _ _
  have vo : vget m1 o = vget m o := vget_junk hso m1_5 j1 ho fun p hp => by
    rw [r1', upd_ne (phys_ne hp).2.2, upd_ne (phys_ne hp).1]
  obtain ⟨r2, mem2⟩ := hAdd fun hp => by
    have e : vslot m1 o = vslot m o := by unfold vslot; rw [m1_5]
    rw [m1_4, sub8_8, e]; exact (hso o (phys_none ho hp)).2
  have r2' : m2.reg = upd (upd m.reg 4 (m.reg 4 - 8)) 13 ((vget m i <<< 2) + vget m o) := by
    rw [r2, vo, r1', upd_eq, upd_upd]
  have m2_4 : m2.reg 4 = m.reg 4 - 8 := by rw [r2', upd_ne (by decide), upd_eq]
  have m2_5 : m2.reg 5 = m.reg 5 := by rw [r2', upd_ne (by decide), upd_ne (by decide)]
  have j2 : Junk m m2.mem ∧ read64 m2.mem (m.reg 4 - 8) = m.reg 13 := by
    rcases mem2 with e | ⟨w, e⟩ <;> rw [e]
    · exact ⟨j1, t1⟩
    · rw [m1_4, sub8_8]; exact ⟨j1.push16 w, by rw [read64_write64_dj _ _ (dj_16_8 _)]; exact t1⟩
  have ea : m2.reg 13 + 7 = vget m o + (vget m i <<< (2 : UInt64)) + (7 : UInt64) := by
    rw [r2', upd_eq, UInt64.add_comm (vget m i <<< 2)]
  -- the barrier
  obtain ⟨rb, eb⟩ := hBar C m 8 (.inr rfl) hc m2_4
    (by rw [ea]; exact hcard.congr fun b hb => hc.cfgEq (fun x hx => j2.1 x hx.two) hb)
  rw [m2_4, sub8_8] at eb
  have f2 : ∀ x, Far C m x → m2b.mem x.toNat = m.mem x.toNat := fun x hx => by
    rw [eb x hx.2 (hx.low (.inr (.inl rfl))), j2.1 x hx.two]
  have s2 : read64 m2b.mem (m.reg 4 - 8) = m.reg 13 := by
    rw [← j2.2]
    refine read64_agree fun j hj => eb _ (hc.lowNot (.inl rfl) hj) ?_
    have := toU hj; have := toNat_lt64 (m.reg 4)
    simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow]; omega
  have vv : vget m2b v = vget m v := by
    cases hp : phys v with
    | some p => rw [vget_phys hp, vget_phys hp, rb, r2', upd_ne (phys_ne hp).2.2, upd_ne (phys_ne hp).1]
    | none => rw [vget_spill hp, vget_spill hp, vslot_regs (m := m) (m' := m2b) (by rw [rb, m2_5]),
        hc.slotEq f2 (phys_none hv hp)]
  obtain ⟨r3, M, hM, mem3⟩ := hSt
    (fun hp => by
      rw [vslot_regs (m := m) (m' := m2b) (by rw [rb, m2_5]), rb, m2_4, sub8_8]
      exact (hso v (phys_none hv hp)).2)
    (by rw [rb, show wOfInt 7 = 7 from by decide, ea, m2_4, sub8_8]; exact hrd.clear16)
  rw [rb, show wOfInt 7 = 7 from by decide, ea, vv] at mem3
  have jM : (∀ x, Far C m x → M x.toNat = m.mem x.toNat) ∧ read64 M (m.reg 4 - 8) = m.reg 13 := by
    rcases hM with e | ⟨w, e⟩ <;> rw [e]
    · exact ⟨f2, s2⟩
    · rw [rb, m2_4, sub8_8]
      exact ⟨fun x hx => by rw [write64_other _ _ _ _ (hx.low (.inr (.inl rfl)))]; exact f2 x hx,
        by rw [read64_write64_dj _ _ (dj_16_8 _)]; exact s2⟩
  have m3_4 : m3.reg 4 = m.reg 4 - 8 := by rw [r3, rb, m2_4]
  refine ⟨?_, M, jM.1, by rw [memD, mem3]⟩
  rw [rD, m3_4, mem3, read64_writeN _ _ hrd.clear8, jM.2, UInt64.sub_add_cancel, r3, rb, r2']
  funext q
  by_cases q13 : q = 13
  · subst q13; rw [upd_eq]
  · rw [upd_ne q13]
    by_cases q4 : q = 4
    · subst q4; rw [upd_eq]
    · rw [upd_ne q4, upd_ne q13, upd_ne q4]

/-- Neither in RAX: the address in RAX, which is lost. -/
theorem seg_asetOldG {o i v : Nat} (ho : okReg o) (hv : okReg v) (hno : phys o ≠ some 0)
    (hnv : phys v ≠ some 0) :
    Seg ((match phys i with
        | some q => eMovRR 0 q
        | none => loadV i 0) ++ eShImm Sh.shl.ext 0 2 ++
      (match phys o with
        | some po => eAlu Alu.add.opc 0 po
        | none => ePush 13 ++ loadV o 13 ++ eAlu Alu.add.opc 0 13 ++ ePop 13) ++
      barrierR 0 ++
      (match phys v with
        | some ps => eStoreM 0 ps 7
        | none => ePush 13 ++ loadV v 13 ++ eStoreM 0 13 7 ++ ePop 13))
      (fun m m4 => ∀ C, Coll C m → CardIn C m.mem (vget m o + (vget m i <<< 2) + 7) →
        (∀ j : Nat, j < 8 → Heapy C m (vget m o + (vget m i <<< 2) + 7 + j.toUInt64)) →
        (∀ q, q ≠ 0 → m4.reg q = m.reg q) ∧ ∃ M, (∀ x, Far C m x → M x.toNat = m.mem x.toNat) ∧
          m4.mem = writeN M (vget m o + (vget m i <<< 2) + 7) (vget m v) 8) := by
  have h0 : R16 0 := by decide
  have h13 : R16 13 := by decide
  have s1 : Seg (match phys i with
      | some q => eMovRR 0 q
      | none => loadV i 0) (fun m m1 => Upd 0 (vget m i) m m1) := by
    split
    · rename_i q hq
      refine (seg_movRR h0 (phys_lt hq)).mono fun m m1 h => ?_
      rw [vget_phys hq]
      exact ⟨by rw [h], by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩
    · exact seg_loadV h0
  have s3 := seg_s2 (op := .add) (by decide) (dd := 0) h0 (by decide) ho
  refine ((((s1.seq (seg_shImm .shl h0 (by decide))).seq s3).seq (seg_barrierR h0 (by decide))).seq
    (seg_stV (B := 0) (t := 13) (v := v) h0 (by decide) h13 (by decide) (by decide) (off := 7)
      (by decide) (by decide))).mono ?_
  rintro m m4 ⟨mb, ⟨m3, ⟨m2, ⟨m1, ⟨r1, mem1, -⟩, r2, mem2⟩, h3⟩, hBar⟩, h4⟩ C hc hcard hH
  have hst := hc.stackOk
  have hrd := Heapy.readable hH
  have r2' : m2.reg = upd m.reg 0 (vget m i <<< 2) := by rw [r2, r1, upd_eq, upd_upd, shl2]
  have hst2 : StackOk m2 := hst.of_regs (by rw [r2', upd_ne (by decide)]) (by rw [r2', upd_ne (by decide)])
  obtain ⟨r3, -, w3⟩ := h3 hst2
  have vo : vget m2 o = vget m o := by
    rw [vget_of_reg (by decide) r2' (mem2.trans mem1) o, if_neg hno]
  have r3' : m3.reg = upd m.reg 0 (vget m o + (vget m i <<< 2)) := by
    rw [r3, vo, r2', upd_eq, upd_upd]
    show upd _ _ ((vget m i <<< 2) + vget m o) = _
    rw [UInt64.add_comm]
  have w3' : StackW m m3 := w3.of (mem2.trans mem1) (by rw [r2', upd_ne (by decide)])
  have m3_4 : m3.reg 4 = m.reg 4 := by rw [r3', upd_ne (by decide)]
  have m3_5 : m3.reg 5 = m.reg 5 := by rw [r3', upd_ne (by decide)]
  have ea : m3.reg 0 + 7 = vget m o + (vget m i <<< (2 : UInt64)) + (7 : UInt64) := by rw [r3', upd_eq]
  obtain ⟨rb, eb⟩ := hBar C m 0 (.inl rfl) hc (by rw [m3_4, UInt64.sub_zero])
    (by rw [ea]; exact hcard.congr fun b hb => hc.cfgEq (fun x hx => w3'.junk x hx.two) hb)
  rw [m3_4] at eb
  have f3 : ∀ x, Far C m x → mb.mem x.toNat = m.mem x.toNat := fun x hx => by
    rw [eb x hx.2 (hx.low (.inl rfl)), w3'.junk x hx.two]
  have vv : vget mb v = vget m v := by
    cases hp : phys v with
    | some p => rw [vget_phys hp, vget_phys hp, rb, r3', upd_ne fun e => hnv (by rw [hp, e])]
    | none => rw [vget_spill hp, vget_spill hp, vslot_regs (m := m) (m' := mb) (by rw [rb, m3_5]),
        hc.slotEq f3 (phys_none hv hp)]
  obtain ⟨r4, M, hM, mem4⟩ := h4
    (fun hp => by
      rw [vslot_regs (m := m) (m' := mb) (by rw [rb, m3_5]), rb, m3_4]; exact (hst v (phys_none hv hp)).1)
    (by rw [rb, show wOfInt 7 = 7 from by decide, ea, m3_4]; exact hrd.clear8)
  rw [rb, show wOfInt 7 = 7 from by decide, ea, vv] at mem4
  refine ⟨fun q hq => by rw [r4, rb, r3', upd_ne hq], M, fun x hx => ?_, mem4⟩
  rcases hM with e | ⟨w, e⟩ <;> rw [e]
  · exact f3 x hx
  · rw [rb, m3_4, write64_other _ _ _ _ (hx.low (.inl rfl))]; exact f3 x hx

theorem asetG_impl {o i v : Nat} (g : Int) (ho : okReg o) (hi : okReg i) (hv : okReg v) :
    ImplG (kaset o v) (.aset o i v) (asetG o i v g) := by
  -- from either arm's result to the theorem's
  have fin : ∀ {m m1 m' : X}, m1.reg = m.reg → m1.mem = m.mem →
      ((∀ C, Coll C m1 → CardIn C m1.mem (vget m1 o + (vget m1 i <<< 2) + 7) →
        (∀ j : Nat, j < 8 → Heapy C m1 (vget m1 o + (vget m1 i <<< 2) + 7 + j.toUInt64)) →
        (∀ q, (q = 0 → kaset o v 16 = false) → m'.reg q = m1.reg q) ∧
        ∃ M, (∀ x, Far C m1 x → M x.toNat = m1.mem x.toNat) ∧
          m'.mem = writeN M (vget m1 o + (vget m1 i <<< 2) + 7) (vget m1 v) 8)) →
      ∀ C s s', step s (.aset o i v) = .next s' → GcPre C (.aset o i v) s m → GcPost C (kaset o v) s' m m' := by
    intro m m1 m' g1 e1 H C s s' hst hp
    simp only [step, Res.next.injEq] at hst; subst hst
    have hc := hp.coll
    have vg : ∀ v, okReg v → vget m1 v = s.reg v := fun v hv => by
      rw [hc.vgetEq g1 (fun x _ => by rw [e1]) hv]; exact hp.rep.1 v hv rfl
    have hH : ∀ j : Nat, j < 8 → Heapy C m (s.reg o + (s.reg i <<< 2) + 7 + j.toUInt64) :=
      hp.heap (s.reg o + (s.reg i <<< 2) + 7, 8) (List.mem_singleton.mpr rfl)
    rw [vg o ho, vg i hi, vg v hv] at H
    obtain ⟨r, M, hM, e⟩ := H C (hc.of_regs (by rw [g1]) (by rw [g1])) (by rw [e1]; exact hp.marks)
      (fun j hj => by
        have := hH j hj; unfold Heapy at this ⊢
        simp only [Far.regs (C := C) (m := m) (m' := m1) (by rw [g1]), vslot_regs (m := m) (m' := m1) (by rw [g1])]
        exact this)
    exact storeC_finish (W := 8) hp.rep hp.mem hc hH (fun q hq => by rw [r q hq, g1])
      (fun x hx => by rw [hM x (by rw [Far.regs (m := m) (by rw [g1])]; exact hx), e1]) e rfl rfl
  unfold asetG
  by_cases hcs : phys o = some 0 ∨ phys v = some 0
  · rw [if_pos hcs]
    refine (((segP_guard o v g).seq (Q := fun _ => True) (fun _ _ _ _ => trivial)
      ((seg_asetNewG ho hi hv).toP _)).pre fun m h => h.1).mono ?_
    rintro m m' - ⟨m1, ⟨g1, e1⟩, H⟩
    refine fin g1 e1 fun C a b c => ?_
    obtain ⟨r, M, hM, e⟩ := H C a b c
    exact ⟨fun q _ => by rw [r], M, hM, e⟩
  · rw [if_neg hcs]
    have hno : phys o ≠ some 0 := fun h => hcs (.inl h)
    have hnv : phys v ≠ some 0 := fun h => hcs (.inr h)
    have ho16 : o ≠ 16 := fun e => hno (by rw [e]; rfl)
    have hv16 : v ≠ 16 := fun e => hnv (by rw [e]; rfl)
    refine (((segP_guard o v g).seq (Q := fun _ => True) (fun _ _ _ _ => trivial)
      ((seg_asetOldG (i := i) ho hv hno hnv).toP _)).pre fun m h => h.1).mono ?_
    rintro m m' - ⟨m1, ⟨g1, e1⟩, H⟩
    refine fin g1 e1 fun C a b c => ?_
    obtain ⟨r, M, hM, e⟩ := H C a b c
    refine ⟨fun q hq => ?_, M, hM, e⟩
    by_cases q0 : q = 0
    · exact absurd (hq q0) (by simp [kaset, ho16, hv16])
    · exact r q q0

end Mvmproof
