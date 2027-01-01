import Mvmproof.Proofs.GcStore

/-!
# Allocation with the collector on

`:cons :alloc-cons :alloc-obj` and the vectors, each with the object-start bit set once the
object is written, and for a cons the call of the cons-kind routine.  That routine is code
somewhere else in the image, so the two cons theorems are about code that has it at the
call's target.
-/
namespace Mvmproof
variable [Gca]

/-! ## The templates -/

/-- `:cons` up to the call. -/
def consPreG (a b : Nat) : List UInt8 :=
  (if phys a = none ∧ phys b = some 0 then stAlloc b 8 ++ stAlloc a 0 else stAlloc a 0 ++ stAlloc b 8) ++ markT false 12

/-- `:alloc-cons` after the call. -/
def allocConsPost (d : Nat) : List UInt8 :=
  eMovRR (dest d) 12 ++ eAluImm 1 0x0D (dest d) 1 ++ (eAluImm 0 0x05 12 16 ++ storeScratch d)

def consG (d a b : Nat) (off : Int) : List UInt8 := consPreG a b ++ eCallTo off ++ allocTail d 1 16
def allocConsG (d : Nat) (off : Int) : List UInt8 := markT false 12 ++ eCallTo off ++ allocConsPost d

def allocObjG (d n st : Nat) : List UInt8 :=
  eMovImm 0 (objHeader n st) ++ eStoreM 12 0 0 ++ [0x31, 0xC0] ++ zerosT (objWords n) ++ markT false 12 ++
  allocTail d 9 (8 * objWords n + 8 : Nat)

def sapNewG (d a : Nat) : List UInt8 := sapBodyT a ++ markT false 12 ++ allocTail d 9 32

def vecHeadG (k : Vec) (n : Nat) : List UInt8 :=
  ePush 12 ++ movRax n ++ (if k.tagged then eShImm 7 0 1 else []) ++ ePush 0 ++
  eShImm 4 0 8 ++ eAluImm 1 0x0D 0 k.subtag ++ eStoreM 12 0 0 ++ markT false 12 ++ ePop 0 ++
  vecSizeT k ++ eAlu 0x01 12 0 ++ ePop 0

def allocVecG (k : Vec) (d n : Nat) : List UInt8 :=
  vecHeadG k n ++ (if k = .string then [] else vecZeroT) ++ eLea (dest d) 0 9 ++ storeScratch d

/-! ## Memory facts -/

theorem zeroW_other (a x : UInt64) : ∀ (k : Nat) (M : Nat → UInt8), 8 * k ≤ (x - a).toNat →
    zeroW M a k x.toNat = M x.toNat
  | 0, _, _ => rfl
  | k + 1, M, h => by
    show write64 (zeroW M a k) _ _ _ = _
    have := toNat_lt64 x; have := toNat_lt64 a; have := toNat_lt64 (x - a)
    rw [write64_other _ _ _ x ?_]
    · exact zeroW_other a x k M (by omega)
    · rw [show x - (a + UInt64.ofNat (8 * k)) = x - a - UInt64.ofNat (8 * k) by
        rw [UInt64.sub_eq_add_neg, UInt64.neg_add, UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg,
          UInt64.add_assoc]]
      rw [UInt64.toNat_sub, UInt64.toNat_ofNat']; omega

theorem far_add {x a : UInt64} {n : Nat} (h : 8 + n ≤ (x - a).toNat) : n ≤ (x - (a + 8)).toNat := by
  simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow] at *
  have := toNat_lt64 x; have := toNat_lt64 a
  omega

theorem Clear.dj {a b : UInt64} {W k : Nat} (h : Clear a W b) (hk : k + 8 ≤ W) (hW : W < 2 ^ 64) :
    Dj (a + UInt64.ofNat k) b := by
  have h0 := h k (by omega)
  have h7 := h (k + 7) (by omega)
  have e : k.toUInt64 = UInt64.ofNat k := rfl
  have e7 : (k + 7).toUInt64 = UInt64.ofNat (k + 7) := rfl
  rw [e] at h0; rw [e7] at h7
  have := toNat_lt64 a; have := toNat_lt64 b
  constructor <;>
    simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.reducePow] at * <;> omega

theorem Clear.dj0 {a b : UInt64} {W : Nat} (h : Clear a W b) (hk : 8 ≤ W) (hW : W < 2 ^ 64) : Dj a b := by
  have := h.dj (k := 0) (by omega) hW
  rwa [show a + UInt64.ofNat 0 = a from UInt64.add_zero _] at this

theorem Dj.byte {a b : UInt64} (h : Dj a b) {i : Nat} (hi : i < 8) : 8 ≤ (b + i.toUInt64 - a).toNat := by
  have := toU hi; have := toNat_lt64 a; have := toNat_lt64 b
  obtain ⟨h1, h2⟩ := h
  simp only [UInt64.toNat_sub, UInt64.toNat_add] at *; omega

theorem add8_mul (p : UInt64) (i : Nat) : p + 8 + UInt64.ofNat (8 * i) = p + UInt64.ofNat (8 * (i + 1)) := by
  rw [UInt64.add_assoc]; congr 1
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow]; omega

section
variable {C : UInt64 → Prop} {m : X}

/-- The spill slots and the config words: what an allocation must leave alone. -/
def Kept (m : X) (b : UInt64) : Prop := (∃ v, spilled v = true ∧ b = vslot m v) ∨ b ∈ cfgWords

theorem Coll.keptFar (hc : Coll C m) {b : UInt64} (hb : Kept m b) : ∀ i : Nat, i < 8 → Far C m (b + i.toUInt64) := by
  rcases hb with ⟨v, hv, rfl⟩ | hb
  · exact hc.slot v hv
  · exact hc.cfg b hb

theorem Heapy.clear {a : UInt64} {W : Nat} (h : ∀ i : Nat, i < W → Heapy C m (a + i.toUInt64)) {b : UInt64}
    (hb : Kept m b) : Clear a W b := by
  rcases hb with ⟨v, hv, rfl⟩ | hb
  · exact fun i hi => (h i hi).2.1 v hv
  · exact Heapy.clearCfg h hb

/-- The start-bit code, from a state with `m`'s RSP and R12. -/
theorem mark0 : Seg (markT false 12) (fun mA mB => ∀ (C : UInt64 → Prop) (m : X), Coll C m →
    mA.reg 4 = m.reg 4 → BitIn C false mA.mem (mA.reg 12) →
    mB.reg = mA.reg ∧ (∀ x, Far C m x → mB.mem x.toNat = mA.mem x.toNat) ∧
    ∀ x, C x → mB.mem x.toNat = setBit false mA.mem (mA.reg 12) x.toNat) := by
  refine (mark_far false).mono ?_
  intro mA mB H C m hc h4 hb
  obtain ⟨r, e, t⟩ := H C m 0 (.inl rfl) hc (by rw [h4, UInt64.sub_zero]) hb
  refine ⟨r, fun x hx => e x hx.2 ?_ ?_ ?_, t⟩ <;> rw [h4] <;> apply hx.low <;> simp [Low]

/-- The marks of an op, from memory that is the same on the tables and the words about them. -/
theorem markM_congr {o : Op} {s : S} {M M' : Nat → UInt8} (h : ∀ b ∈ cfgWords, read64 M' b = read64 M b) (hc : Coll C m)
    (hm : MarksIn C s M o) (hC : ∀ x, C x → M' x.toNat = M x.toNat) : ∀ x : UInt64, M' x.toNat = M x.toNat → markM o s M' x.toNat = markM o s M x.toNat := by
  intro x hx
  have two : BitIn C false M (s.reg 17) → BitIn C true M (s.reg 17) →
      setBit true (setBit false M' (s.reg 17)) (s.reg 17) x.toNat = setBit true (setBit false M (s.reg 17)) (s.reg 17) x.toNat := fun h1 h2 => by
    have h1' := h1.congr h
    have q : ∀ {N : Nat → UInt8}, BitIn C false N (s.reg 17) → ∀ b ∈ cfgWords, read64 (setBit false N (s.reg 17)) b = read64 N b := fun hN b hb =>
      read64_agree fun i hi => setBit_out hN (hc.cfg b hb i hi).2
    exact setBit_congr (fun b hb => by rw [q h1' b hb, q h1 b hb, h b hb]) (h2.congr (q h1)) (fun y hy => setBit_congr h h1 hC (hC y hy)) (setBit_congr h h1 hC hx)
  cases o with
  | cons | allocCons => exact two hm.1 hm.2
  | allocObj | sapNew | allocVec => exact setBit_congr h hm hC hx
  | _ => exact hx
end

/-- The called cons-kind routine, the same way. -/
theorem kind0 {code rest rest' : List UInt8} {base a T : Nat} {off : Int} (h1 : -2^31 ≤ off)
    (h2 : off < 2^31) (hb : base ≤ a) (hd : code.drop (a - base) = eCallTo off ++ rest)
    (hT : ((a + 5 : Nat) : Int) + off = T) (hnT : T ≠ gcA) (hbT : base ≤ T)
    (hdT : code.drop (T - base) = markT true 12 ++ ([0xC3] ++ rest')) (ha : a + 5 < 2 ^ 64)
    {C : UInt64 → Prop} {m mA : X} (hm : mA.rip = a) (hc : Coll C m) (h4 : mA.reg 4 = m.reg 4)
    (hbit : BitIn C true mA.mem (mA.reg 12)) :
    Reaches code base (fun m' => m'.rip = a + 5 ∧ m'.reg = mA.reg ∧
      (∀ x, Far C m x → m'.mem x.toNat = mA.mem x.toNat) ∧ ∀ x, C x → m'.mem x.toNat = setBit true mA.mem (mA.reg 12) x.toNat) mA := by
  have low : ∀ k : UInt64, k = 8 ∨ k = 16 ∨ k = 24 ∨ k = 32 → Low k := by
    rintro k (rfl | rfl | rfl | rfl) <;> simp [Low]
  have ok : CallOk (mA.reg 12) mA := fun k hk => by
    rw [h4]
    exact ⟨hc.djCfg (by simp [cfgWords]) (low k hk), hc.djCfg (by simp [cfgWords]) (low k hk),
      hc.djCfg (by simp [cfgWords]) (low k hk), dj_below (fun i hi => hc.deep _ (hbit i hi)) (low k hk)⟩
  refine (callKind h1 h2 hb hd hT hnT hbT hdT ha hm ok).mono ?_
  rintro m' ⟨r, g, e⟩
  have c4 : (called mA (a + 5)).reg 4 = m.reg 4 - 8 := by simp [called, upd, h4]
  have p3 : ∀ x, (∀ k, Low k → 8 ≤ (x - (m.reg 4 - k)).toNat) → push3 (called mA (a + 5)) x.toNat = mA.mem x.toNat := fun x hx => by
    unfold push3
    rw [c4, sub_sub', sub_sub', sub_sub', write64_other _ _ _ _ (hx (8 + 24) (by simp [Low])),
      write64_other _ _ _ _ (hx (8 + 16) (by simp [Low])), write64_other _ _ _ _ (hx (8 + 8) (by simp [Low]))]
    show write64 mA.mem (mA.reg 4 - 8) _ _ = _
    rw [h4, write64_other _ _ _ _ (hx 8 (by simp [Low]))]
  refine ⟨r, g, fun x hx => ?_, fun x hx => ?_⟩
  · rw [e, write64_other _ _ _ _ (far8 hbit hx.2), p3 x fun k hk => hx.low hk]
  · rw [e]; unfold setBit
    rw [write64_eq_writeN, write64_eq_writeN]
    refine writeN_congr _ _ _ _ (p3 x fun k hk => ?_)
    have h := hc.deep x hx
    have := toNat_lt64 x; have := toNat_lt64 (m.reg 4)
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow] at * <;> omega

/-! ## The end -/

/-- A byte far from `x`'s word, from one that is none of its bytes. -/
theorem outside8 {a x : UInt64} (h : ∀ i : Nat, i < 8 → a + i.toUInt64 ≠ x) : 8 ≤ (x - a).toNat := by
  refine Classical.byContradiction fun hc => h (x - a).toNat (by omega) ?_
  rw [show (x - a).toNat.toUInt64 = x - a from UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]

/-- `M` is the memory after the object and the marks; after it only the result was stored. -/
theorem gcPost_of {C : UInt64 → Prop} {k : Nat → Bool} {o : Op} {s s' : S} {m m' : X} {M : Nat → UInt8} (hc : Coll C m)
    (h : VRep k { s' with mem := M } m' ∧ Keeps m m' ∧ MemRep { s' with mem := M } m')
    (hM : ∀ x, Far C m x → (∀ v, spilled v = true → 8 ≤ (x - vslot m v).toNat) → M x.toNat = s'.mem x.toNat)
    (hcfg : ∀ a ∈ cfgWords, read64 M a = read64 m.mem a) (hX : ∀ x, C x → M x.toNat = markM o s m.mem x.toNat) :
    GcPost C k s' m m' ∧ Exact C o s m m' := by
  obtain ⟨A, B, D⟩ := h
  have e := Far.regs (C := C) B.1
  have sl := vslot_regs (m := m) (m' := m') B.2.1
  refine ⟨⟨A, B, fun x hx hs => ?_, hc.of_regs B.1 B.2.1, fun a ha => ?_⟩, fun _ x hx => ?_⟩
  · rw [D x ⟨hs, hx.two⟩]
    exact hM x (by rwa [e] at hx) fun v hv => by rw [← sl]; exact hs v hv
  · rw [← hcfg a ha]
    refine read64_agree fun i hi => D _ ⟨fun v hv => ?_, ?_⟩
    · rw [sl]; exact (hc.cfgSlot a ha v hv).byte hi
    · exact Far.two (C := C) (by rw [e]; exact hc.cfg a ha i hi)
  · refine (D x ⟨fun v hv => ?_, ?_⟩).trans (hX x hx)
    · rw [sl]; exact outside8 fun i hi q => (hc.slot v hv i hi).2 (q ▸ hx)
    · have h := hc.deep x hx
      rw [B.1]
      have := toNat_lt64 x; have := toNat_lt64 (m.reg 4)
      simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow] at *; omega

/-- An object's bytes are not the tables'. -/
theorem Heapy.off {C : UInt64 → Prop} {m : X} {a : UInt64} {W : Nat} (h : ∀ i : Nat, i < W → Heapy C m (a + i.toUInt64)) {x : UInt64} (hx : C x) : W ≤ (x - a).toNat := by
  refine Classical.byContradiction fun q => (h (x - a).toNat (by omega)).1.2 ?_
  rwa [show (x - a).toNat.toUInt64 = x - a from UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]

/-- `pre`, a call of the cons-kind routine, `post` implements `o`, in code that has the routine
at the call's target. -/
def ImplK (k : Nat → Bool) (o : Op) (pre post : List UInt8) : Prop :=
  ∀ (off : Int) (code rest rest' : List UInt8) (base a T : Nat), -2^31 ≤ off → off < 2^31 → base ≤ a →
    code.drop (a - base) = pre ++ eCallTo off ++ post ++ rest →
    ((a + pre.length + 5 : Nat) : Int) + off = T → T ≠ gcA → base ≤ T →
    code.drop (T - base) = markT true 12 ++ ([0xC3] ++ rest') → a + pre.length + 5 < 2 ^ 64 →
    ∀ (m : X) (C : UInt64 → Prop) (s s' : S), m.rip = a → step s o = .next s' → GcPre C o s m →
      Reaches code base (fun m' => m'.rip = a + (pre ++ eCallTo off ++ post).length ∧ GcPost C k s' m m' ∧ Exact C o s m m') m

/-- The three parts put together.  `N` is the memory the part before the start bit leaves. -/
theorem implK_of {k : Nat → Bool} {o : Op} {body post : List UInt8} {RB RP : X → X → Prop} (hB : Seg body RB)
    (hP : Seg post RP) (hmo : ∀ s M, markM o s M = setBit true (setBit false M (s.reg 17)) (s.reg 17))
    (h : ∀ C s s' m, step s o = .next s' → GcPre C o s m → ∀ m1, RB m m1 →
      m1.reg 12 = s.reg 17 ∧ m1.reg 4 = m.reg 4 ∧ BitIn C false m1.mem (m1.reg 12) ∧ BitIn C true m1.mem (m1.reg 12) ∧
      (∀ a ∈ cfgWords, read64 m1.mem a = read64 m.mem a) ∧
      ∀ m2, m2.reg = m1.reg → (∀ x, Far C m x → m2.mem x.toNat = m1.mem x.toNat) → (∀ x, C x → m2.mem x.toNat = markM o s m1.mem x.toNat) →
        ∀ m', RP m2 m' → GcPost C k s' m m' ∧ Exact C o s m m') :
    ImplK k o (body ++ markT false 12) post := by
  intro off code rest rest' base a T h1 h2 hb hd hT hnT hbT hdT ha m C s s' hm hst hp
  have hc := hp.coll
  simp only [List.append_assoc] at hd
  simp only [List.length_append] at hT ha
  refine (hB code _ base a hb hd m hm).trans ?_
  rintro m1 ⟨p1, hR⟩
  obtain ⟨g12, g4, b0, b1, cfg, H⟩ := h C s s' m hst hp m1 hR
  have d2 := drop_at hb hd
  refine (mark0 code _ base _ (by omega) d2 m1 p1).trans ?_
  rintro m2 ⟨p2, hM⟩
  obtain ⟨g2, e2, t2⟩ := hM C m hc g4 b0
  have d3 := drop_at (by omega) d2
  have cfg2 : ∀ a ∈ cfgWords, read64 m2.mem a = read64 m1.mem a := fun a ha =>
    read64_agree fun i hi => e2 _ (hc.cfg a ha i hi)
  refine (kind0 h1 h2 (by omega) d3 (by rw [← hT]; omega) hnT hbT hdT (by omega) p2 hc (by rw [g2, g4])
    (by rw [g2]; exact b1.congr cfg2)).trans ?_
  rintro m3 ⟨p3, g3, e3, t3⟩
  have d4 := drop_at (by omega) d3
  refine (hP code _ base _ (by omega) d4 m3 (by rw [p3]; rfl)).mono ?_
  rintro m' ⟨p4, hR'⟩
  refine ⟨by rw [p4]; simp only [List.length_append]; omega,
    H m3 (by rw [g3, g2]) (fun x hx => by rw [e3 x hx, e2 x hx]) (fun x hx => ?_) m' hR'⟩
  have q : ∀ b ∈ cfgWords, read64 (setBit false m1.mem (m1.reg 12)) b = read64 m1.mem b := fun b hb =>
    read64_agree fun i hi => setBit_out b0 (hc.cfg b hb i hi).2
  rw [t3 x hx, hmo, ← g12, g2]
  exact setBit_congr (fun b hb => by rw [cfg2 b hb, q b hb]) (b1.congr q) t2 (t2 x hx)

/-! ## `cons`, `alloc-cons` -/

theorem consG_impl {d a b : Nat} (hd : okReg d) (hd17 : d ≠ 17) (ha : okReg a) (hb : okReg b) :
    ImplK (kalloc (spilled a || spilled b) d) (.cons d a b) (consPreG a b) (allocTail d 1 16) := by
  refine implK_of (seg_consBody ha hb) (seg_allocTail hd (by decide) (by decide) (by decide) (by decide) (by decide)) (fun _ _ => rfl) ?_
  intro C s s' m hst hp m1 hB
  simp only [step, Res.next.injEq] at hst; subst hst
  have hc := hp.coll
  have h12 : m.reg 12 = s.reg 17 := hp.rep.1 17 (by decide) rfl
  have hH : ∀ i : Nat, i < 16 → Heapy C m (m.reg 12 + i.toUInt64) := by
    rw [h12]; exact hp.heap (s.reg 17, 16) (List.mem_singleton.mpr rfl)
  obtain ⟨e, r, r0⟩ := hB (Heapy.readable hH)
  rw [hp.rep.1 a ha rfl, hp.rep.1 b hb rfl] at e
  have kept : ∀ b, Kept m b → read64 m1.mem b = read64 m.mem b := fun b hb => by
    have cl := Heapy.clear hH hb
    rw [e, read64_write64_dj _ _ (show Dj (m.reg 12 + 8) b from cl.dj (k := 8) (by decide) (by decide)),
      read64_write64_dj _ _ (cl.dj0 (by decide) (by decide))]
  have r12 := r 12 (by decide)
  obtain ⟨M0, M1⟩ := hp.marks
  have eC : ∀ x, C x → m1.mem x.toNat = m.mem x.toNat := fun x hx => by
    have := Heapy.off hH hx
    rw [e, write64_other _ _ _ _ (far_add (by omega)), write64_other _ _ _ _ (by omega)]
  refine ⟨by rw [r12, h12], r 4 (by decide), ?_, ?_, fun a ha => kept a (.inr ha), ?_⟩
  · rw [r12, h12]; exact M0.congr fun a ha => kept a (.inr ha)
  · rw [r12, h12]; exact M1.congr fun a ha => kept a (.inr ha)
  rintro m2 g2 f2 t2 m' ⟨m3, r3, e3, r', e1', e2'⟩
  have kept2 : ∀ b, Kept m b → read64 m2.mem b = read64 m.mem b := fun b hb => by
    rw [← kept b hb]; exact read64_agree fun i hi => f2 _ (hc.keptFar hb i hi)
  refine gcPost_of (M := m2.mem) hc (alloc_finish (c := spilled a || spilled b) (d := d) (w := s.reg 17 + 1)
    (size := 16) (s := s) (m := m) (m1 := m2) (m2 := m3) hd hd17 hp.rep (fun _ _ => rfl)
    (fun q hq => by rw [g2, r q hq]) (fun h => by rw [g2, r0 h]) (fun v hv => kept2 _ (.inl ⟨v, hv, rfl⟩))
    (by rw [r3, g2, r12, h12]; rfl) e3 r' e1' e2' rfl) (fun x hx hs => ?_) (fun a ha => kept2 a (.inr ha))
    fun x hx => by rw [t2 x hx]; exact markM_congr (fun a ha => kept a (.inr ha)) hc hp.marks eC x (eC x hx)
  rw [f2 x hx, e, h12]
  show write64 _ _ _ _ = write64 _ _ _ _
  rw [write64_eq_writeN, write64_eq_writeN, write64_eq_writeN, write64_eq_writeN]
  exact writeN_congr _ _ _ _ (writeN_congr _ _ _ _ (hp.mem x hx hs))

theorem allocConsG_impl {d : Nat} (hd : okReg d) (hd17 : d ≠ 17) :
    ImplK (kalloc false d) (.allocCons d) (markT false 12) (allocConsPost d) := by
  have hP := ((seg_movRR (dest_lt d) (by decide : R16 12)).seq
    (seg_aluImm (op := .or) (by decide) (dest_lt d) (imm := 1) (by decide) (by decide))).seq
    (seg_allocFin hd (size := 16) (by decide) (by decide))
  refine implK_of (body := []) Seg.nil hP (fun _ _ => rfl) ?_
  intro C s s' m0 hst hp m hB
  subst hB
  simp only [step, Res.next.injEq] at hst; subst hst
  have hc := hp.coll
  have h12 : m.reg 12 = s.reg 17 := hp.rep.1 17 (by decide) rfl
  obtain ⟨M0, M1⟩ := hp.marks
  refine ⟨h12, rfl, by rw [h12]; exact M0, by rw [h12]; exact M1, fun _ _ => rfl, ?_⟩
  rintro m2 g2 f2 t2 m' ⟨m3, ⟨mA, hA, r3, e3⟩, r', e1', e2'⟩
  have rA : mA.reg = upd m2.reg (dest d) (m2.reg 12) := by rw [hA]
  have eA : mA.mem = m2.mem := by rw [hA]
  have kept2 : ∀ b, Kept m b → read64 m2.mem b = read64 m.mem b := fun b hb =>
    read64_agree fun i hi => f2 _ (hc.keptFar hb i hi)
  exact gcPost_of (M := m2.mem) hc (alloc_finish (c := false) (d := d) (w := s.reg 17 ||| 1)
    (size := wOfInt 16) (s := s) (m := m) (m1 := m2) (m2 := m3) hd hd17 hp.rep (fun _ _ => rfl)
    (fun q _ => by rw [g2]) (fun _ => by rw [g2]) (fun v hv => kept2 _ (.inl ⟨v, hv, rfl⟩))
    (by rw [r3, rA, upd_eq, upd_upd, g2, h12]; rfl) (by rw [e3, eA]) r' e1' e2' rfl)
    (fun x hx hs => by rw [f2 x hx]; exact hp.mem x hx hs) (fun a ha => kept2 a (.inr ha)) t2

/-! ## `alloc-obj` -/

theorem allocObjG_impl {d n st : Nat} (hd : okReg d) (hd17 : d ≠ 17) (hn : n < 65536) :
    ImplG (kalloc true d) (.allocObj d n st) (allocObjG d n st) := by
  unfold allocObjG
  have hk : objWords n < 2 ^ 17 := by unfold objWords; omega
  have hS := (((((seg_movImm (by decide : R16 0) (objHeader n st)).seq
    (seg_storeM (base := 12) (s := 0) (off := 0) (by decide) (by decide) (by decide) (by decide))).seq
    seg_xorEax).seq (seg_zeros (objWords n) (by omega))).seq mark0).seq
    (seg_allocTail hd (tag := 9) (size := (8 * objWords n + 8 : Nat)) (by decide) (by decide) (by decide)
      (by omega) (by omega))
  refine (hS.toP _).mono ?_
  rintro m m' - ⟨mK, ⟨m1, ⟨mC, ⟨mB, ⟨mA, hA, rB, -, eB⟩, rC, eC⟩, hZ⟩, hK⟩, m2, r2, e2, r', e1', e2'⟩ C s s' hst hp
  simp only [step, Res.next.injEq] at hst; subst hst
  have hc := hp.coll
  have h12 : m.reg 12 = s.reg 17 := hp.rep.1 17 (by decide) rfl
  have rA : mA.reg = upd m.reg 0 (objHeader n st) := by rw [hA]
  have eA : mA.mem = m.mem := by rw [hA]
  have rC' : mC.reg = upd m.reg 0 0 := by rw [rC, rB, rA, upd_upd]
  obtain ⟨r1, e1⟩ := hZ (by rw [rC', upd_eq])
  have r1' : m1.reg = upd m.reg 0 0 := by rw [r1, rC']
  have hH : ∀ i : Nat, i < 8 * objWords n + 8 → Heapy C m (m.reg 12 + i.toUInt64) := by
    rw [h12]; exact hp.heap (s.reg 17, 8 * objWords n + 8) (List.mem_singleton.mpr rfl)
  have e : m1.mem = zeroW (write64 m.mem (m.reg 12) (objHeader n st)) (m.reg 12 + 8) (objWords n) := by
    rw [e1, rC', upd_ne (by decide), eC, eB, eA, rA, upd_eq, upd_ne (by decide),
      show wOfInt 0 = 0 from by decide, UInt64.add_zero, write64_eq_writeN]
  have kept : ∀ b, Kept m b → read64 m1.mem b = read64 m.mem b := fun b hb => by
    have cl := Heapy.clear hH hb
    rw [e, read64_zeroW _ _ _ _ fun i hi => by rw [add8_mul]; exact cl.dj (by omega) (by omega),
      read64_write64_dj _ _ (cl.dj0 (by omega) (by omega))]
  have r12 : m1.reg 12 = m.reg 12 := by rw [r1', upd_ne (by decide)]
  have eC : ∀ x, C x → m1.mem x.toNat = m.mem x.toNat := fun x hx => by
    have := Heapy.off hH hx
    rw [e, zeroW_other _ _ _ _ (far_add (by omega)), write64_other _ _ _ _ (by omega)]
  obtain ⟨gK, fK, tK⟩ := hK C m hc (by rw [r1', upd_ne (by decide)])
    (by rw [r12, h12]; exact BitIn.congr (fun a ha => kept a (.inr ha)) hp.marks)
  have kept2 : ∀ b, Kept m b → read64 mK.mem b = read64 m.mem b := fun b hb => by
    rw [← kept b hb]; exact read64_agree fun i hi => fK _ (hc.keptFar hb i hi)
  refine gcPost_of (M := mK.mem) hc (alloc_finish (c := true) (d := d) (w := s.reg 17 + 9)
    (size := wOfInt (8 * objWords n + 8 : Nat)) (s := s) (m := m) (m1 := mK) (m2 := m2) hd hd17 hp.rep
    (fun _ _ => rfl) (fun q hq => by rw [gK, r1', upd_ne hq]) (fun h => by cases h)
    (fun v hv => kept2 _ (.inl ⟨v, hv, rfl⟩)) (by rw [r2, gK, r12, h12]; rfl) e2 r' e1' e2'
    (by show upd (upd s.reg d _) 17 _ = _; rw [wOfInt_natCast])) (fun x hx hs => ?_) (fun a ha => kept2 a (.inr ha))
    fun x hx => by rw [tK x hx, r12, h12]; exact markM_congr (o := .allocObj d n st) (fun a ha => kept a (.inr ha)) hc hp.marks eC x (eC x hx)
  rw [fK x hx, e, h12]
  refine zeroW_congr _ _ ?_ _
  rw [write64_eq_writeN, write64_eq_writeN]
  exact writeN_congr _ _ _ _ (hp.mem x hx hs)

/-! ## `sap-new` -/

theorem far_k {p x k : UInt64} (h : k.toNat + 8 ≤ (x - p).toNat) : 8 ≤ (x - (p + k)).toNat := by
  simp only [UInt64.toNat_sub, UInt64.toNat_add, Nat.reducePow] at *
  have := toNat_lt64 x; have := toNat_lt64 p; have := toNat_lt64 k
  omega

theorem sapNewG_impl {d a : Nat} (hd : okReg d) (hd17 : d ≠ 17) (ha : okReg a) :
    ImplG (kalloc true d) (.sapNew d a) (sapNewG d a) := by
  unfold sapNewG
  have hS := ((seg_sapBody ha).seq mark0).seq
    (seg_allocTail hd (tag := 9) (size := 32) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine (hS.toP _).mono ?_
  rintro m m' - ⟨mK, ⟨m1, hB, hK⟩, m2, r2, e2, r', e1', e2'⟩ C s s' hst hp
  simp only [step, Res.next.injEq] at hst; subst hst
  have hc := hp.coll
  have h12 : m.reg 12 = s.reg 17 := hp.rep.1 17 (by decide) rfl
  have hH : ∀ i : Nat, i < 32 → Heapy C m (m.reg 12 + i.toUInt64) := by
    rw [h12]; exact hp.heap (s.reg 17, 32) (List.mem_singleton.mpr rfl)
  obtain ⟨e, r⟩ := hB (Heapy.readable hH)
  rw [hp.rep.1 a ha rfl] at e
  have kept : ∀ b, Kept m b → read64 m1.mem b = read64 m.mem b := fun b hb => by
    have cl := Heapy.clear hH hb
    rw [e, read64_sapMem fun k hk => cl.dj (k := k) (by simp at hk; omega) (by decide)]
  have r12 := r 12 (by decide)
  have eC : ∀ x, C x → m1.mem x.toNat = m.mem x.toNat := fun x hx => by
    have := Heapy.off hH hx
    rw [e]; unfold sapMem
    rw [write64_other _ _ _ _ (far_k (k := 24) (by show 24 + 8 ≤ _; omega)), write64_other _ _ _ _ (far_k (k := 16) (by show 16 + 8 ≤ _; omega)), write64_other _ _ _ _ (far_add (by omega)), write64_other _ _ _ _ (by omega)]
  obtain ⟨gK, fK, tK⟩ := hK C m hc (r 4 (by decide))
    (by rw [r12, h12]; exact BitIn.congr (fun a ha => kept a (.inr ha)) hp.marks)
  have kept2 : ∀ b, Kept m b → read64 mK.mem b = read64 m.mem b := fun b hb => by
    rw [← kept b hb]; exact read64_agree fun i hi => fK _ (hc.keptFar hb i hi)
  refine gcPost_of (M := mK.mem) hc (alloc_finish (c := true) (d := d) (w := s.reg 17 + 9)
    (size := 32) (s := s) (m := m) (m1 := mK) (m2 := m2) hd hd17 hp.rep
    (fun _ _ => rfl) (fun q hq => by rw [gK, r q hq]) (fun h => by cases h)
    (fun v hv => kept2 _ (.inl ⟨v, hv, rfl⟩)) (by rw [r2, gK, r12, h12]; rfl) e2 r' e1' e2' rfl)
    (fun x hx hs => ?_) (fun a ha => kept2 a (.inr ha))
    fun x hx => by rw [tK x hx, r12, h12]; exact markM_congr (o := .sapNew d a) (fun a ha => kept a (.inr ha)) hc hp.marks eC x (eC x hx)
  rw [fK x hx, e, h12]
  exact sapMem_congr _ _ _ (hp.mem x hx hs)

/-! ## The vectors -/

/-- The words the pushes use, below RSP: what the marks keep (the marks' own are lower). -/
theorem low_clear {r : UInt64} {p k : UInt64} (hp : p = 8 ∨ p = 16) (hk : k = 24 ∨ k = 32 ∨ k = 40) {i : Nat}
    (hi : i < 8) : 8 ≤ (r - p + i.toUInt64 - (r - k)).toNat := by
  have := toU hi; have := toNat_lt64 r
  rcases hp with rfl | rfl <;> rcases hk with rfl | rfl | rfl <;>
    simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow] <;> omega

theorem seg_vecHeadG {k : Vec} {n : Nat} (hn : okReg n) :
    Seg (vecHeadG k n) (fun m m' => ∀ C, Coll C m → BitIn C false m.mem (m.reg 12) →
      (∀ i : Nat, i < 8 → Heapy C m (m.reg 12 + i.toUInt64)) →
      m'.reg = upd (upd m.reg 0 (m.reg 12)) 12 (m.reg 12 + vecSizeW k (vecCountW k (vget m n))) ∧
      (∀ x, Far C m x → m'.mem x.toNat = write64 m.mem (m.reg 12) (vecHdrW k (vecCountW k (vget m n))) x.toNat) ∧
      ∀ x, C x → m'.mem x.toNat = setBit false m.mem (m.reg 12) x.toNat) := by
  have hs : k.subtag < 2 ^ 8 := by cases k <;> decide
  unfold vecHeadG
  refine (((((((((((seg_push (r := 12) (by decide)).seq (seg_movRax (v := n))).seq (seg_vecUntag k)).seq
    (seg_push (r := 0) (by decide))).seq (seg_shImm .shl (d := 0) (by decide) (n := 8) (by decide))).seq
    (seg_aluImm (op := .or) (by decide) (r := 0) (by decide) (imm := k.subtag) (by omega) (by omega))).seq
    (seg_storeM (base := 12) (s := 0) (off := 0) (by decide) (by decide) (by decide) (by decide))).seq
    (mark_far false)).seq
    (seg_pop (r := 0) (by decide) (by decide))).seq (seg_vecSize k)).seq
    (seg_alu (op := .add) (by decide) (d := 12) (s := 0) (by decide) (by decide))).seq
    (seg_pop (r := 0) (by decide) (by decide)) |>.mono ?_
  rintro m m' ⟨ma, ⟨m9, ⟨m8, ⟨mK, ⟨m7, ⟨m6, ⟨m5, ⟨m4, ⟨m3, ⟨m2, ⟨m1, h1, r2, e2, -⟩, r3, e3⟩, h4⟩, r5, e5⟩, r6, e6⟩,
    r7, -, e7⟩, hK⟩, h8⟩, r9, e9⟩, ha⟩, hb⟩ C hcl hbit hH
  have hso := hcl.stackOk
  have hrd := Heapy.readable hH
  have r1 : m1.reg = upd m.reg 4 (m.reg 4 - 8) := by rw [h1]
  have e1 : m1.mem = write64 m.mem (m.reg 4 - 8) (m.reg 12) := by rw [h1]
  have hc : vget m1 n = vget m n := by
    refine vget_junk hso (by rw [r1, upd_ne (by decide)]) (by rw [e1]; exact junk1 m _) hn fun p hp => ?_
    rw [r1, upd_ne (phys_ne hp).1]
  rw [hc] at r2
  generalize vget m n = w at r2 ⊢
  have r3' : m3.reg = upd (upd m.reg 4 (m.reg 4 - 8)) 0 (vecCountW k w) := by
    rw [r3, r2, upd_eq, upd_upd, r1]
  generalize vecCountW k w = c at r3' ⊢
  have s16 : m.reg 4 - 8 - 8 = m.reg 4 - 16 := sub8_8 _
  have r34 : m3.reg 4 = m.reg 4 - 8 := by rw [r3', upd_ne (by decide), upd_eq]
  have r4 : m4.reg = upd m3.reg 4 (m.reg 4 - 16) := by rw [h4]; show upd _ _ _ = _; rw [r34, s16]
  have e4 : m4.mem = write64 (write64 m.mem (m.reg 4 - 8) (m.reg 12)) (m.reg 4 - 16) c := by
    rw [h4]; show write64 _ _ _ = _; rw [r34, s16, e3, e2, e1, r3', upd_eq]
  have r6' : m6.reg = upd m4.reg 0 (vecHdrW k c) := by
    rw [r6, r5, upd_eq, upd_upd, r4, upd_ne (by decide), r3', upd_eq]; rfl
  have r412 : m4.reg 12 = m.reg 12 := by
    rw [r4, upd_ne (by decide), r3', upd_ne (by decide), upd_ne (by decide)]
  have e7' : m7.mem = write64 (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 12)) (m.reg 4 - 16) c) (m.reg 12) (vecHdrW k c) := by
    rw [e7, e6, e5, e4, r6', upd_eq, upd_ne (by decide), r412, show wOfInt 0 = 0 from by decide,
      UInt64.add_zero, write64_eq_writeN _ (m.reg 12)]
  have r74 : m7.reg 4 = m.reg 4 - 16 := by rw [r7, r6', upd_ne (by decide), r4, upd_eq]
  have r712 : m7.reg 12 = m.reg 12 := by rw [r7, r6', upd_ne (by decide), r412]
  -- the mark
  have f7 : ∀ x, Far C m x → m7.mem x.toNat = write64 m.mem (m.reg 12) (vecHdrW k c) x.toNat := fun x hx => by
    rw [e7', write64_eq_writeN _ (m.reg 12), write64_eq_writeN _ (m.reg 12)]
    refine writeN_congr _ _ _ _ ?_
    rw [write64_other _ _ _ _ (hx.low (.inr (.inl rfl))), write64_other _ _ _ _ (hx.low (.inl rfl))]
  have cfg7 : ∀ b ∈ cfgWords, read64 m7.mem b = read64 m.mem b := fun b hb => by
    rw [read64_agree (m' := write64 m.mem (m.reg 12) (vecHdrW k c)) fun i hi => f7 _ (hcl.cfg b hb i hi)]
    exact read64_write64_dj _ _ ((Heapy.clearCfg hH hb).dj0 (by decide) (by decide))
  obtain ⟨gK, fK, tK⟩ := hK C m 16 (.inr rfl) hcl r74 (by rw [r712]; exact hbit.congr cfg7)
  rw [r74, sub_sub', sub_sub', sub_sub'] at fK
  have savd : ∀ p : UInt64, p = 8 ∨ p = 16 → read64 mK.mem (m.reg 4 - p) = read64 m7.mem (m.reg 4 - p) := fun p hp =>
    read64_agree fun i hi => fK _ (hcl.lowNot (by rcases hp with rfl | rfl <;> simp [Low]) hi)
      (low_clear hp (k := 16 + 8) (by decide) hi) (low_clear hp (k := 16 + 16) (by decide) hi)
      (low_clear hp (k := 16 + 24) (by decide) hi)
  have p1 : read64 mK.mem (m.reg 4 - 16) = c := by
    rw [savd 16 (.inr rfl), e7', write64_eq_writeN _ (m.reg 12), read64_writeN _ _ hrd.clear16, read64_write64]
  have p2 : read64 mK.mem (m.reg 4 - 8) = m.reg 12 := by
    rw [savd 8 (.inl rfl), e7', write64_eq_writeN _ (m.reg 12), read64_writeN _ _ hrd.clear8,
      read64_write64_dj _ _ (dj_16_8 _), read64_write64]
  have r8 : m8.reg = upd (upd m7.reg 4 (m.reg 4 - 8)) 0 c := by
    rw [h8]; show upd (upd _ _ _) _ _ = _; rw [gK, r74, p1, sub16_add8]
  have e8 : m8.mem = mK.mem := by rw [h8]
  have r9' : m9.reg = upd (upd m7.reg 4 (m.reg 4 - 8)) 0 (vecSizeW k c) := by
    rw [r9, r8, upd_eq, upd_upd]
  have ra : ma.reg = upd m9.reg 12 (m.reg 12 + vecSizeW k c) := by
    rw [ha]; show upd _ _ (Alu.val .add _ _) = _
    rw [r9', upd_ne (by decide : 12 ≠ 0), upd_ne (by decide : 12 ≠ 4), r712, upd_eq]; rfl
  have ema : ma.mem = mK.mem := by rw [ha]; show m9.mem = _; rw [e9, e8]
  have ra4 : ma.reg 4 = m.reg 4 - 8 := by rw [ra, upd_ne (by decide), r9', upd_ne (by decide), upd_eq]
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rw [hb]; show upd (upd _ _ _) _ _ = _
    rw [ra4, ema, p2, UInt64.sub_add_cancel]
    funext q
    by_cases q0 : q = 0
    · subst q0; rw [upd_eq, upd_ne (by decide), upd_eq]
    by_cases q4 : q = 4
    · subst q4; rw [upd_ne (by decide), upd_eq, upd_ne (by decide), upd_ne (by decide)]
    by_cases q12 : q = 12
    · subst q12; rw [upd_ne (by decide), upd_ne (by decide), ra, upd_eq, upd_eq]
    rw [upd_ne q0, upd_ne q4, ra, upd_ne q12, r9', upd_ne q0, upd_ne q4, r7, r6', upd_ne q0, r4, upd_ne q4,
      r3', upd_ne q0, upd_ne q4, upd_ne q12, upd_ne q0]
  · intro x hx
    rw [hb]; show ma.mem _ = _
    rw [ema, fK x hx.2 (hx.low (k := 16 + 8) (by simp [Low])) (hx.low (k := 16 + 16) (by simp [Low]))
      (hx.low (k := 16 + 24) (by simp [Low])), f7 x hx]
  · have e : ∀ y, C y → m7.mem y.toNat = m.mem y.toNat := fun y hy => by
      have h := hcl.deep y hy
      have := toNat_lt64 y; have := toNat_lt64 (m.reg 4)
      rw [e7', write64_other _ _ _ _ (Heapy.off hH hy)]
      rw [write64_other _ _ _ _ ?_, write64_other _ _ _ _ ?_] <;>
        simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow] at * <;> omega
    rw [hb]; show ma.mem _ = _
    rw [ema, tK x hx, r712]
    exact setBit_congr cfg7 hbit e (e x hx)

/-- The new vector over memory that is right outside the slots. -/
theorem Vec.mem_congr (k : Vec) {M M' : Nat → UInt8} (a : UInt64) (n : Nat) (x : UInt64) (h : M x.toNat = M' x.toNat) :
    k.mem M a n x.toNat = k.mem M' a n x.toNat := by
  have hd : write64 M a (objHeader n k.subtag) x.toNat = write64 M' a (objHeader n k.subtag) x.toNat := by
    rw [write64_eq_writeN, write64_eq_writeN]; exact writeN_congr _ _ _ _ h
  unfold Vec.mem; split
  · exact hd
  · exact zeroW_congr _ _ hd _

/-- A word clear of the vector reads the same. -/
theorem Vec.mem_read (k : Vec) {M : Nat → UInt8} {a b : UInt64} {n : Nat} (hn : n < 2 ^ 56)
    (h : Clear a (if k = .string then 8 else k.bytes n) b) : read64 (k.mem M a n) b = read64 M b := by
  obtain ⟨b1, b2, b3⟩ := k.bytes_bounds hn
  unfold Vec.mem
  split
  · rename_i hk; rw [if_pos hk] at h
    exact read64_write64_dj _ _ (h.dj0 (by decide) (by decide))
  · rename_i hk; rw [if_neg hk] at h
    simp only []
    rw [read64_zeroW _ _ _ _ fun i hi => by rw [add8_mul]; exact h.dj (by omega) (by omega)]
    exact read64_write64_dj _ _ (h.dj0 (by omega) (by omega))

theorem allocVecG_impl {k : Vec} {d n : Nat} (hd : okReg d) (hd17 : d ≠ 17) (hn : okReg n) :
    ImplG (kalloc true d) (.allocVec k d n) (allocVecG k d n) := by
  have inv : ∀ s s', step s (.allocVec k d n) = .next s' →
      k.count (s.reg n) < 2 ^ 56 ∧ (s.reg 17).toNat + k.bytes (k.count (s.reg n)) < 2 ^ 64 ∧
      s' = { s.alloc d (s.reg 17 + 9) (k.bytes (k.count (s.reg n))) with
        mem := k.mem s.mem (s.reg 17) (k.count (s.reg n)) } := by
    intro s s' h
    simp only [step] at h
    split at h
    · rename_i hc; cases h; exact ⟨hc.1, hc.2, rfl⟩
    · cases h
  have heap : ∀ {C : UInt64 → Prop} {s : S} {m : X}, GcPre C (.allocVec k d n) s m →
      ∀ i : Nat, i < (if k = .string then 8 else k.bytes (k.count (s.reg n))) → Heapy C m (s.reg 17 + i.toUInt64) :=
    fun {C s m} hp => hp.heap (s.reg 17, if k = .string then 8 else k.bytes (k.count (s.reg n))) (List.mem_singleton.mpr rfl)
  -- the head's result in the spec's terms
  have head : ∀ {C : UInt64 → Prop} {m m1 : X} {s s' : S}, step s (.allocVec k d n) = .next s' →
      GcPre C (.allocVec k d n) s m →
      (∀ C, Coll C m → BitIn C false m.mem (m.reg 12) → (∀ i : Nat, i < 8 → Heapy C m (m.reg 12 + i.toUInt64)) →
        m1.reg = upd (upd m.reg 0 (m.reg 12)) 12 (m.reg 12 + vecSizeW k (vecCountW k (vget m n))) ∧
        (∀ x, Far C m x → m1.mem x.toNat = write64 m.mem (m.reg 12) (vecHdrW k (vecCountW k (vget m n))) x.toNat) ∧
        ∀ x, C x → m1.mem x.toNat = setBit false m.mem (m.reg 12) x.toNat) →
      m1.reg = upd (upd m.reg 0 (s.reg 17)) 12 (s.reg 17 + UInt64.ofNat (k.bytes (k.count (s.reg n)))) ∧
      (∀ x, Far C m x → m1.mem x.toNat = write64 m.mem (s.reg 17) (objHeader (k.count (s.reg n)) k.subtag) x.toNat) ∧
      ∀ x, C x → m1.mem x.toNat = setBit false m.mem (s.reg 17) x.toNat := by
    intro C m m1 s s' hst hp h
    obtain ⟨hc, -, -⟩ := inv s s' hst
    obtain ⟨b1, -, -⟩ := k.bytes_bounds hc
    have h12 : m.reg 12 = s.reg 17 := hp.rep.1 17 (by decide) rfl
    obtain ⟨r, e, t⟩ := h C hp.coll (by rw [h12]; exact hp.marks)
      (by rw [h12]; exact fun i hi => heap hp i (by split <;> omega))
    rw [hp.rep.1 n hn rfl, h12] at r e
    rw [h12] at t
    have hc' : (vecCountW k (s.reg n)).toNat < 2 ^ 56 := by rw [vecCountW_toNat]; exact hc
    rw [vecSizeW_eq k hc', vecCountW_toNat] at r
    unfold vecHdrW at e
    rw [vecHeader_eq k hc', vecCountW_toNat] at e
    exact ⟨r, e, t⟩
  -- from the whole object written to the end
  have fin : ∀ {C : UInt64 → Prop} {m mL m' : X} {s s' : S}, step s (.allocVec k d n) = .next s' →
      GcPre C (.allocVec k d n) s m →
      mL.reg = upd (upd m.reg 0 (s.reg 17)) 12 (s.reg 17 + UInt64.ofNat (k.bytes (k.count (s.reg n)))) →
      (∀ x, Far C m x → mL.mem x.toNat = k.mem m.mem (s.reg 17) (k.count (s.reg n)) x.toNat) →
      (∀ x, C x → mL.mem x.toNat = setBit false m.mem (s.reg 17) x.toNat) →
      (∀ (s s' : S) (m : X) (size : UInt64), Rep s m →
        mL.reg = upd (upd m.reg 0 (s.reg 17)) 12 (s.reg 17 + size) →
        (∀ x, Out m x → mL.mem x.toNat = s'.mem x.toNat) →
        (∀ v, spilled v = true → read64 mL.mem (vslot m v) = read64 m.mem (vslot m v)) →
        s'.reg = upd (upd s.reg d (s.reg 17 + 9)) 17 (s.reg 17 + size) →
        VRep (kalloc true d) s' m' ∧ Keeps m m' ∧ MemRep s' m') → GcPost C (kalloc true d) s' m m' ∧ Exact C (.allocVec k d n) s m m' := by
    intro C m mL m' s s' hst hp hr hf ht hT
    obtain ⟨hc, -, rfl⟩ := inv s s' hst
    have kept : ∀ b, Kept m b → read64 mL.mem b = read64 m.mem b := fun b hb => by
      rw [read64_agree fun i hi => hf _ (hp.coll.keptFar hb i hi)]
      exact k.mem_read hc (Heapy.clear (heap hp) hb)
    refine gcPost_of (M := mL.mem) hp.coll (hT s _ m _ hp.rep hr (fun _ _ => rfl)
      (fun v hv => kept _ (.inl ⟨v, hv, rfl⟩)) rfl) (fun x hx hs => ?_) (fun a ha => kept a (.inr ha)) ht
    rw [hf x hx]
    exact k.mem_congr _ _ _ (hp.mem x hx hs)
  unfold ImplG allocVecG
  rw [List.append_assoc]
  by_cases hk : k = .string
  · rw [if_pos hk, List.append_nil]
    refine (((seg_vecHeadG (k := k) hn).seq (seg_vecTail hd hd17)).toP _).mono ?_
    rintro m m' - ⟨m1, hA, hT⟩ C s s' hst hp
    obtain ⟨r1, e1, t1⟩ := head hst hp hA
    exact fin hst hp r1 (fun x hx => by rw [e1 x hx]; unfold Vec.mem; rw [if_pos hk]) t1 hT
  · rw [if_neg hk]
    have count : ∀ {s s' : S}, step s (.allocVec k d n) = .next s' →
        (s.reg 17 + 8).toNat + 8 * (k.bytes (k.count (s.reg n)) / 8 - 1) =
          (s.reg 17 + UInt64.ofNat (k.bytes (k.count (s.reg n)))).toNat := by
      intro s s' hst
      obtain ⟨hc, hv, -⟩ := inv s s' hst
      obtain ⟨b1, b2, b3⟩ := k.bytes_bounds hc
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at *; omega
    refine ((((seg_vecHeadG (k := k) hn).toP _).seq ?_ segP_vecZero).seq (Q := fun _ => True)
      (fun _ _ _ _ => trivial) ((seg_vecTail hd hd17).toP _)).mono ?_
    · rintro m m1 ⟨C, s, s', hst, hp⟩ hA
      obtain ⟨r1, -⟩ := head hst hp hA
      refine ⟨k.bytes (k.count (s.reg n)) / 8 - 1, ?_⟩
      rw [r1, upd_ne (by decide : 0 ≠ 12), upd_eq, upd_eq]
      exact count hst
    rintro m m' - ⟨m2, ⟨m1, hA, hZ⟩, hT⟩ C s s' hst hp
    obtain ⟨r1, e1, t1⟩ := head hst hp hA
    obtain ⟨hc, hv, -⟩ := inv s s' hst
    obtain ⟨b1, b2, b3⟩ := k.bytes_bounds hc
    have a0 : m1.reg 0 = s.reg 17 := by rw [r1, upd_ne (by decide), upd_eq]
    have a12 : m1.reg 12 = s.reg 17 + UInt64.ofNat (k.bytes (k.count (s.reg n))) := by rw [r1, upd_eq]
    have a4 : m1.reg 4 = m.reg 4 := by rw [r1, upd_ne (by decide), upd_ne (by decide)]
    have hR' := Heapy.readable (heap hp)
    rw [if_neg hk] at hR'
    have dj : ∀ i, i < k.bytes (k.count (s.reg n)) / 8 - 1 →
        Dj (s.reg 17 + 8 + UInt64.ofNat (8 * i)) (m.reg 4 - 8) ∧
        Dj (s.reg 17 + 8 + UInt64.ofNat (8 * i)) (m.reg 4 - 16) := fun i hi => by
      rw [add8_mul]; exact hR'.dj_sp (by omega) (by omega)
    obtain ⟨r2, e2⟩ := hZ (k.bytes (k.count (s.reg n)) / 8 - 1) (by rw [a0, a12]; exact count hst)
      (by rw [a0, a4]; exact fun i hi => (dj i hi).1) (by rw [a0, a4]; exact fun i hi => (dj i hi).2)
    have hH := heap hp
    rw [if_neg hk] at hH
    refine fin hst hp (by rw [r2, r1]) (fun x hx => ?_) (fun x hx => ?_) hT
    rotate_left
    · have h := hp.coll.deep x hx
      have o := Heapy.off hH hx
      have := toNat_lt64 x; have := toNat_lt64 (m.reg 4)
      rw [e2, a0, a4, zeroW_other _ _ _ _ (far_add (by omega)), ← t1 x hx]
      rw [write64_other _ _ _ _ ?_, write64_other _ _ _ _ ?_] <;>
        simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow] at h ⊢ <;> omega
    rw [e2, a0, a4]
    unfold Vec.mem; rw [if_neg hk]
    refine zeroW_congr _ _ ?_ _
    rw [write64_other _ _ _ _ (hx.low (.inr (.inl rfl))), write64_other _ _ _ _ (hx.low (.inl rfl)), e1 x hx]

end Mvmproof
