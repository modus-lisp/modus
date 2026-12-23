import Mvmproof.Proofs.Store

/-!
# Allocation: `cons`, `alloc-cons`, `alloc-obj`
-/
namespace Mvmproof

/-! ## `lea`, `xor eax, eax` -/

theorem decode_lea (here : Nat) (rest : List UInt8) {d base : Nat} (hd : d < 16) (hb : base < 16)
    {off : Int} (h1 : -128 ≤ off) (h2 : off ≤ 127) (h0 : off ≠ 0) :
    decode here (eLea d base off ++ rest) =
      some (.lea d base (wOfInt off), 2 + (memEnc d base off).length) := by
  unfold eLea memEnc
  by_cases h4 : base % 8 = 4
  · simp only [h0, h1, h2, h4, ↓reduceIte, and_self]
    simp only [List.length_cons, List.length_append, List.length_nil, Nat.reduceAdd,
      List.cons_append, List.nil_append, List.append_assoc]
    simp (disch := omega) only [List.cons_append, List.nil_append, decode, decodeW,
      rexW_toNat, modrm_toNat, UInt8.reduceToNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff,
      Nat.reduceEqDiff, ↓reduceIte, if_pos, if_neg, false_and, and_false, aluOfRax, aluOfExt, aluOfOpc,
      Option.isSome_none, Option.isSome_some, Bool.false_eq_true, Option.map_some, Option.bind_some,
      Option.some.injEq, Prod.mk.injEq, Instr.lea.injEq, and_true, true_and,
      memOperand, UInt8.toNat_ofNat', Nat.mod_eq_of_lt, sx8_imm,
      List.append_nil, modrm_reg_field, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, or_true, true_or,
      or_false, false_or]
    <;> (repeat' apply And.intro) <;> first | omega | decide
  · simp only [h0, h1, h2, h4, ↓reduceIte, and_self]
    simp only [List.length_cons, List.length_append, List.length_nil, Nat.reduceAdd,
      List.cons_append, List.nil_append, List.append_assoc]
    simp (disch := omega) only [List.cons_append, List.nil_append, decode, decodeW,
      rexW_toNat, modrm_toNat, UInt8.reduceToNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff,
      Nat.reduceEqDiff, ↓reduceIte, if_pos, if_neg, false_and, and_false, aluOfRax, aluOfExt, aluOfOpc,
      Option.isSome_none, Option.isSome_some, Bool.false_eq_true, Option.map_some, Option.bind_some,
      Option.some.injEq, Prod.mk.injEq, Instr.lea.injEq, and_true, true_and,
      memOperand, UInt8.toNat_ofNat', Nat.mod_eq_of_lt, sx8_imm,
      List.append_nil, modrm_reg_field, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, or_true, true_or,
      or_false, false_or]
    <;> (repeat' apply And.intro) <;> first | omega | decide

theorem seg_lea {d base : Nat} (hd : d < 16) (hb : base < 16) {off : Int} (h1 : -128 ≤ off)
    (h2 : off ≤ 127) (h0 : off ≠ 0) :
    Seg (eLea d base off) (fun m m' => m'.reg = upd m.reg d (m.reg base + wOfInt off) ∧ m'.mem = m.mem) :=
  Seg.one (fun h r => by
      rw [show (eLea d base off).length = 2 + (memEnc d base off).length by
        simp only [eLea, List.length_append, List.length_cons, List.length_nil, Nat.add_comm]]
      exact decode_lea h r hd hb h1 h2 h0)
    (fun _ => ⟨_, .lea⟩) (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)

theorem seg_xorEax : Seg [0x31, 0xC0] (fun m m' => m'.reg = upd m.reg 0 0 ∧ m'.mem = m.mem) :=
  Seg.one (i := .xor32 0 0) (fun h r => by rfl)
    (fun _ => ⟨_, .xor32⟩) (fun _ _ hx => by cases hx; rfl)
    (fun m _ hx => by
      cases hx
      refine ⟨?_, rfl⟩
      show upd m.reg 0 ((m.reg 0 ^^^ m.reg 0) &&& 0xFFFFFFFF) = _
      rw [UInt64.xor_self, UInt64.zero_and])

/-! ## The end of an allocation -/

/-- `:cons` and friends lose VR when a spilled operand or result went through RAX. -/
def kalloc (c : Bool) (d : Nat) : Nat → Bool := fun x => x == 16 && d != 16 && (c || spilled d)

/-- R12 moves, and a spilled result goes from RAX to its slot. -/
theorem seg_allocFin {d : Nat} (hd : okReg d) {size : Int} (h1 : -2^31 ≤ size) (h2 : size < 2^31) :
    Seg (eAluImm 0 0x05 12 size ++ storeScratch d) (fun m1 m' =>
      m'.reg = upd m1.reg 12 (m1.reg 12 + wOfInt size) ∧
      (∀ p, phys d = some p → m'.mem = m1.mem) ∧
      (phys d = none → m'.mem = write64 m1.mem (vslot m1 d) (m1.reg 0))) := by
  have hS := seg_aluImm (op := .add) (by decide) (r := 12) (by decide) h1 h2
  cases hpd : phys d with
  | some p =>
    have hss : storeScratch d = [] := by simp [storeScratch, phys_some_not_spilled hpd]
    rw [hss, List.append_nil]
    refine hS.mono ?_
    rintro m m' ⟨r, e⟩
    exact ⟨r, fun _ _ => e, fun h => by cases h⟩
  | none =>
    have hss : storeScratch d = eStore (spillDisp d) 0 := by
      simp [storeScratch, storeV, phys_none hd hpd, hpd]
    rw [hss]
    refine (hS.seq (seg_store (by decide : R16 0) _)).mono ?_
    rintro m m' ⟨m1, ⟨r, e⟩, h⟩
    refine ⟨by rw [h]; exact r, (by rintro _ h; cases h), fun _ => ?_⟩
    rw [h]
    show write64 m1.mem (m1.reg 5 + _) (m1.reg 0) = _
    rw [r, e, upd_ne (by decide), upd_ne (by decide)]; rfl

/-- From the body's effect (RAX maybe lost, the heap written, the slots kept) to the spec's
state. `m1` is the state after the body, `m2` after the result is in its working register. -/
theorem alloc_finish {c : Bool} {d : Nat} {size w : UInt64} {s s' : S} {m m1 m2 m' : X}
    (hd : okReg d) (hd17 : d ≠ 17) (hrep : Rep s m) (hmem : ∀ x, Out m x → m1.mem x.toNat = s'.mem x.toNat)
    (hr : ∀ q, q ≠ 0 → m1.reg q = m.reg q) (h0 : c = false → m1.reg 0 = m.reg 0)
    (hsl : ∀ v, spilled v = true → read64 m1.mem (vslot m v) = read64 m.mem (vslot m v))
    (r2 : m2.reg = upd m1.reg (dest d) w) (e2 : m2.mem = m1.mem)
    (r' : m'.reg = upd m2.reg 12 (m2.reg 12 + size))
    (e'1 : ∀ p, phys d = some p → m'.mem = m2.mem)
    (e'2 : phys d = none → m'.mem = write64 m2.mem (vslot m2 d) (m2.reg 0))
    (hs' : s'.reg = upd (upd s.reg d w) 17 (s.reg 17 + size)) :
    VRep (kalloc c d) s' m' ∧ Keeps m m' ∧ MemRep s' m' := by
  have p17 : phys 17 = some 12 := rfl
  have d12 : dest d ≠ 12 := by
    unfold dest; cases hp : phys d with
    | some p => exact fun h => hd17 (phys_inj hp (by rw [p17]; exact congrArg some h.symm))
    | none => exact (by decide : (0 : Nat) ≠ 12)
  obtain ⟨n4, n5, n13⟩ := dest_ne d
  have keep : ∀ q, q ≠ 0 → q ≠ 12 → q ≠ dest d → m'.reg q = m.reg q := fun q a b c => by
    rw [r', upd_ne b, r2, upd_ne c, hr q a]
  have k4 := keep 4 (by decide) (by decide) (Ne.symm n4)
  have k5 := keep 5 (by decide) (by decide) (Ne.symm n5)
  have m12 : m2.reg 12 = s.reg 17 := by
    rw [r2, upd_ne (Ne.symm d12), hr 12 (by decide), ← hrep.1 17 (by decide) rfl, vget_phys p17]
  have sl : ∀ v, vslot m' v = vslot m v := fun v => by unfold vslot; rw [k5]
  have sl2 : vslot m2 d = vslot m d := by
    unfold vslot; rw [r2, upd_ne (Ne.symm n5), hr 5 (by decide)]
  refine ⟨fun v hv hk => ?_, ⟨k4, k5, keep 13 (by decide) (by decide) (Ne.symm n13)⟩, fun x ho => ?_⟩
  · rw [hs']
    by_cases v17 : v = 17
    · subst v17; rw [upd_eq, vget_phys p17, r', upd_eq, m12]
    rw [upd_ne v17]
    by_cases vd : v = d
    · subst vd
      rw [upd_eq]
      cases hp : phys v with
      | some p =>
        have e : dest v = p := by unfold dest; rw [hp]; rfl
        rw [vget_phys hp, r', upd_ne (e ▸ d12), r2, e, upd_eq]
      | none =>
        have e : dest v = 0 := by unfold dest; rw [hp]; rfl
        rw [vget_spill hp, e'2 hp, sl, sl2, read64_write64, r2, e, upd_eq]
    rw [upd_ne vd, ← hrep.1 v hv rfl]
    cases hp : phys v with
    | some p =>
      rw [vget_phys hp, vget_phys hp]
      have p12 : p ≠ 12 := fun h => v17 (phys_inj hp (by rw [p17, h]))
      have pd : p ≠ dest d := fun h => by
        cases hq : phys d with
        | some q =>
          have e : dest d = q := by unfold dest; rw [hq]; rfl
          exact vd (phys_inj hp (by rw [hq, h, e]))
        | none =>
          have e : dest d = 0 := by unfold dest; rw [hq]; rfl
          have v16 := phys_zero (by rw [hp, h, e] : phys v = some 0)
          subst v16
          have hs := phys_none hd hq
          have : d ≠ 16 := fun h => by rw [h] at hs; exact absurd hs (by decide)
          simp [kalloc, hs, this] at hk
      by_cases p0 : p = 0
      · subst p0
        have v16 := phys_zero hp
        subst v16
        rw [r', upd_ne p12, r2, upd_ne pd]
        have : c = false := by
          have : d ≠ 16 := Ne.symm vd
          simp [kalloc, this] at hk; exact hk.1
        exact h0 this
      · exact keep p p0 p12 pd
    | none =>
      have hs := phys_none hv hp
      rw [vget_spill hp, vget_spill hp, sl, ← hsl v hs]
      cases hq : phys d with
      | some q => rw [e'1 q hq, e2]
      | none =>
        rw [e'2 hq, sl2, e2]
        exact read64_write64_dj _ _ (slot_dj (phys_none hd hq) hs (Ne.symm vd))
  · have ho' : Out m x := by
      refine ⟨fun v hv => ?_, ?_⟩
      · have := ho.1 v hv; rwa [sl] at this
      · have := ho.2; rwa [k4] at this
    rw [← hmem x ho', ← e2]
    cases hq : phys d with
    | some q => rw [e'1 q hq]
    | none =>
      rw [e'2 hq, sl2]
      exact write64_other _ _ _ x (ho'.1 d (phys_none hd hq))

/-! ## `cons` -/

theorem seg_stAlloc {v : Nat} {off : Int} (h1 : -2^31 ≤ off) (h2 : off < 2^31) :
    Seg (stAlloc v off) (fun m m1 => m1.mem = write64 m.mem (m.reg 12 + wOfInt off) (vget m v) ∧
      (∀ q, q ≠ 0 → m1.reg q = m.reg q) ∧ (phys v ≠ none → m1.reg = m.reg)) := by
  unfold stAlloc
  split
  · rename_i p hp
    refine (seg_storeM (by decide) (phys_lt hp) h1 h2).mono ?_
    rintro m m1 ⟨r, -, e⟩
    exact ⟨by rw [e, vget_phys hp]; rfl, fun q _ => by rw [r], fun _ => r⟩
  · rename_i hp
    refine ((seg_loadV (by decide : 0 < 16)).seq (seg_storeM (by decide) (by decide) h1 h2)).mono ?_
    rintro m m1 ⟨mA, ⟨rA, eA, -⟩, ⟨r, -, e⟩⟩
    refine ⟨?_, fun q hq => by rw [r, rA, upd_ne hq], fun h => absurd hp h⟩
    rw [e, eA, rA, upd_eq, upd_ne (by decide)]; rfl

theorem add8_dj (p : UInt64) : Dj p (p + 8) := by
  have := toNat_lt64 p
  constructor <;> simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow] <;> omega

theorem write64_comm (m : Nat → UInt8) {a b : UInt64} (v w : UInt64) (h : Dj a b) :
    write64 (write64 m a v) b w = write64 (write64 m b w) a v := by
  funext x
  simp only [write64]
  by_cases h1 : (UInt64.ofNat x - b).toNat < 8 ∧ x < 2 ^ 64
  · by_cases h2 : (UInt64.ofNat x - a).toNat < 8 ∧ x < 2 ^ 64
    · exfalso
      obtain ⟨d1, d2⟩ := h
      have := toNat_lt64 a; have := toNat_lt64 b; have := toNat_lt64 (UInt64.ofNat x)
      simp only [UInt64.toNat_sub, Nat.reducePow] at *
      omega
    · rw [if_pos h1, if_neg h2, if_pos h1]
  · rw [if_neg h1, if_neg h1]

/-- A spill slot is clear of `W` readable bytes: any word inside them is disjoint from it. -/
theorem Readable.dj {m : X} {a : UInt64} {W k : Nat} (h : Readable m a W) (hk : k + 8 ≤ W) (hW : W < 2 ^ 64)
    {v : Nat} (hv : spilled v = true) : Dj (a + UInt64.ofNat k) (vslot m v) := by
  have h0 := (h k (by omega)).1 v hv
  have h7 := (h (k + 7) (by omega)).1 v hv
  have e : k.toUInt64 = UInt64.ofNat k := rfl
  have e7 : (k + 7).toUInt64 = UInt64.ofNat (k + 7) := rfl
  rw [e] at h0; rw [e7] at h7
  have := toNat_lt64 a; have := toNat_lt64 (vslot m v)
  constructor <;>
    simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.reducePow] at * <;> omega


theorem seg_allocTail {d : Nat} (hd : okReg d) {tag size : Int} (t1 : -128 ≤ tag) (t2 : tag ≤ 127)
    (t0 : tag ≠ 0) (h1 : -2^31 ≤ size) (h2 : size < 2^31) :
    Seg (allocTail d tag size) (fun m1 m' => ∃ m2,
      m2.reg = upd m1.reg (dest d) (m1.reg 12 + wOfInt tag) ∧ m2.mem = m1.mem ∧
      m'.reg = upd m2.reg 12 (m2.reg 12 + wOfInt size) ∧
      (∀ p, phys d = some p → m'.mem = m2.mem) ∧
      (phys d = none → m'.mem = write64 m2.mem (vslot m2 d) (m2.reg 0))) := by
  have hS := (seg_lea (dest_lt d) (by decide : 12 < 16) t1 t2 t0).seq (seg_allocFin hd h1 h2)
  refine (hS.cast (by unfold allocTail; simp only [List.append_assoc])).mono ?_
  rintro m m' ⟨m2, ⟨r, e⟩, a, b, c⟩
  exact ⟨m2, r, e, a, b, c⟩

/-- The body of `:cons`: both words written, in either order. -/
theorem seg_consBody {a b : Nat} (ha : okReg a) (hb : okReg b) :
    Seg (if phys a = none ∧ phys b = some 0 then stAlloc b 8 ++ stAlloc a 0 else stAlloc a 0 ++ stAlloc b 8)
      (fun m m1 => Readable m (m.reg 12) 16 →
        m1.mem = write64 (write64 m.mem (m.reg 12) (vget m a)) (m.reg 12 + 8) (vget m b) ∧
        (∀ q, q ≠ 0 → m1.reg q = m.reg q) ∧ ((spilled a || spilled b) = false → m1.reg 0 = m.reg 0)) := by
  have w0 : wOfInt 0 = 0 := by decide
  have w8 : wOfInt 8 = 8 := by decide
  -- a vreg read after one word of the cons was written
  have rdv : ∀ {m mA : X} {v k : Nat} {w : UInt64}, Readable m (m.reg 12) 16 → okReg v → k + 8 ≤ 16 →
      mA.mem = write64 m.mem (m.reg 12 + UInt64.ofNat k) w → (∀ q, q ≠ 0 → mA.reg q = m.reg q) →
      (∀ p, phys v = some p → mA.reg p = m.reg p) → vget mA v = vget m v := by
    intro m mA v k w hrd hv hk e r rp
    cases hp : phys v with
    | some p => rw [vget_phys hp, vget_phys hp, rp p hp]
    | none =>
      rw [vget_spill hp, vget_spill hp]; unfold vslot
      rw [e, r 5 (by decide)]
      exact read64_write64_dj _ _ (hrd.dj hk (by decide) (phys_none hv hp))
  split
  · rename_i hc
    refine ((seg_stAlloc (v := b) (off := 8) (by decide) (by decide)).seq
      (seg_stAlloc (v := a) (off := 0) (by decide) (by decide))).mono ?_
    rintro m m1 ⟨mA, ⟨eA, rA, rA'⟩, ⟨e, r, -⟩⟩ hrd
    have va : vget mA a = vget m a := rdv (k := 8) hrd ha (by decide) (by rw [eA, w8]; rfl) rA
      (fun p hp => by rw [hc.1] at hp; cases hp)
    refine ⟨?_, fun q hq => by rw [r q hq, rA q hq], fun h => ?_⟩
    · rw [e, eA, va, rA 12 (by decide), w0, w8, UInt64.add_zero]
      exact (write64_comm _ _ _ (add8_dj _)).symm
    · rw [phys_none ha hc.1] at h; cases h
  · rename_i hc
    refine ((seg_stAlloc (v := a) (off := 0) (by decide) (by decide)).seq
      (seg_stAlloc (v := b) (off := 8) (by decide) (by decide))).mono ?_
    rintro m m1 ⟨mA, ⟨eA, rA, rA'⟩, ⟨e, r, r'⟩⟩ hrd
    have vb : vget mA b = vget m b := rdv (k := 0) hrd hb (by decide) (by rw [eA, w0]; rfl) rA
      (fun p hp => by
        by_cases p0 : p = 0
        · subst p0; rw [rA' fun h => hc ⟨h, hp⟩]
        · exact rA p p0)
    refine ⟨?_, fun q hq => by rw [r q hq, rA q hq], fun h => ?_⟩
    · rw [e, eA, vb, rA 12 (by decide), w0, w8, UInt64.add_zero]
    · rw [Bool.or_eq_false_iff] at h
      have nb : phys b ≠ none := fun hn => by rw [phys_none hb hn] at h; exact absurd h.2 (by decide)
      have na : phys a ≠ none := fun hn => by rw [phys_none ha hn] at h; exact absurd h.1 (by decide)
      rw [r' nb, rA' na]

theorem cons_impl {d a b : Nat} (hd : okReg d) (hd17 : d ≠ 17) (ha : okReg a) (hb : okReg b) :
    ImplW (kalloc (spilled a || spilled b) d) (.cons d a b) := by
  unfold ImplW
  show Seg (consT d a b) _
  unfold consT
  refine ((seg_consBody ha hb).seq (seg_allocTail hd (by decide) (by decide) (by decide) (by decide)
    (by decide))).mono ?_
  rintro m m' ⟨m1, hB, m2, r2, e2, r', e1', e2'⟩ s s' hst hrep hmem hso hrd
  simp only [step, Res.next.injEq] at hst; subst hst
  have h12 : m.reg 12 = s.reg 17 := hrep.1 17 (by decide) rfl
  have hR : Readable m (m.reg 12) 16 := by
    rw [h12]; exact hrd (s.reg 17, 16) (List.mem_singleton.mpr rfl)
  obtain ⟨e, r, r0⟩ := hB hR
  rw [hrep.1 a ha rfl, hrep.1 b hb rfl] at e
  have d0 : ∀ v, spilled v = true → Dj (m.reg 12) (vslot m v) := fun v hv => by
    have := hR.dj (k := 0) (by decide) (by decide) hv
    rwa [show m.reg 12 + UInt64.ofNat 0 = m.reg 12 from UInt64.add_zero _] at this
  have d8 : ∀ v, spilled v = true → Dj (m.reg 12 + 8) (vslot m v) := fun v hv =>
    hR.dj (k := 8) (by decide) (by decide) hv
  obtain ⟨A, B, C⟩ := alloc_finish (s' := { s.alloc d (s.reg 17 + 1) 16 with
      mem := write64 (write64 s.mem (s.reg 17) (s.reg a)) (s.reg 17 + 8) (s.reg b) })
    (c := spilled a || spilled b) hd hd17 hrep
    (fun x ho => by
      rw [e, h12]
      show write64 _ _ _ _ = write64 _ _ _ _
      rw [write64_eq_writeN, write64_eq_writeN, write64_eq_writeN, write64_eq_writeN]
      exact writeN_congr _ _ _ _ (writeN_congr _ _ _ _ (hmem x ho)))
    r r0
    (fun v hv => by rw [e, read64_write64_dj _ _ (d8 v hv), read64_write64_dj _ _ (d0 v hv)])
    r2 e2 r' e1' e2' (by
      show upd (upd s.reg d _) 17 _ = _
      rw [r 12 (by decide), h12]; rfl)
  exact ⟨A, ⟨fun c hc => by simp [S.alloc, S.clobber] at hc, fun v hv' => by simp [S.alloc, S.clobber] at hv'⟩, B, C⟩

/-! ## `sap-new` -/

theorem seg_sapBody {a : Nat} (ha : okReg a) : Seg (sapBodyT a) (fun m m1 => Readable m (m.reg 12) 16 →
    m1.mem = write64 (write64 m.mem (m.reg 12) sapHeader) (m.reg 12 + 8) (vget m a) ∧ ∀ q, q ≠ 0 → m1.reg q = m.reg q) := by
  have w0 : wOfInt 0 = 0 := by decide
  have w8 : wOfInt 8 = 8 := by decide
  have hdr := ((seg_movImm (by decide : R16 0) sapHeader).seq
    (seg_storeM (base := 12) (s := 0) (off := 0) (by decide) (by decide) (by decide) (by decide))).mono
    (R' := fun m m1 => m1.mem = write64 m.mem (m.reg 12) sapHeader ∧ m1.reg = upd m.reg 0 sapHeader) (by
      rintro m m1 ⟨mA, hA, r, -, e⟩
      have rA : mA.reg = upd m.reg 0 sapHeader := by rw [hA]
      have eA : mA.mem = m.mem := by rw [hA]
      refine ⟨?_, by rw [r, rA]⟩
      rw [e, rA, eA, upd_eq, upd_ne (by decide), w0, UInt64.add_zero, write64_eq_writeN])
  have st := seg_stAlloc (v := a) (off := 8) (by decide) (by decide)
  unfold sapBodyT
  split
  · refine (st.seq hdr).mono ?_
    rintro m m1 ⟨mA, ⟨eA, rA, -⟩, e, r⟩ -
    refine ⟨?_, fun q hq => by rw [r, upd_ne hq, rA q hq]⟩
    rw [e, eA, rA 12 (by decide), w8]
    exact (write64_comm _ _ _ (add8_dj _)).symm
  · rename_i hp0
    refine (hdr.seq st).mono ?_
    rintro m m1 ⟨mA, ⟨eA, rA⟩, e, r, -⟩ hrd
    have va : vget mA a = vget m a := by
      cases hp : phys a with
      | some p => rw [vget_phys hp, vget_phys hp, rA, upd_ne fun h => hp0 (by rw [hp, h])]
      | none =>
        rw [vget_spill hp, vget_spill hp]; unfold vslot
        rw [eA, rA, upd_ne (by decide)]
        have := hrd.dj (k := 0) (by decide) (by decide) (phys_none ha hp)
        rw [show m.reg 12 + UInt64.ofNat 0 = m.reg 12 from UInt64.add_zero _] at this
        exact read64_write64_dj _ _ this
    exact ⟨by rw [e, va, eA, rA, upd_ne (by decide), w8], fun q hq => by rw [r q hq, rA, upd_ne hq]⟩

theorem sapNew_impl {d a : Nat} (hd : okReg d) (hd17 : d ≠ 17) (ha : okReg a) :
    ImplW (kalloc true d) (.sapNew d a) := by
  unfold ImplW
  show Seg (sapNewT d a) _
  refine ((seg_sapBody ha).seq (seg_allocTail hd (by decide) (by decide) (by decide) (by decide)
    (by decide))).mono ?_
  rintro m m' ⟨m1, hB, m2, r2, e2, r', e1', e2'⟩ s s' hst hrep hmem hso hrd
  simp only [step, Res.next.injEq] at hst; subst hst
  have h12 : m.reg 12 = s.reg 17 := hrep.1 17 (by decide) rfl
  have hR : Readable m (m.reg 12) 16 := by
    rw [h12]; exact hrd (s.reg 17, 16) (List.mem_singleton.mpr rfl)
  obtain ⟨e, r⟩ := hB hR
  rw [hrep.1 a ha rfl] at e
  have d0 : ∀ v, spilled v = true → Dj (m.reg 12) (vslot m v) := fun v hv => by
    have := hR.dj (k := 0) (by decide) (by decide) hv
    rwa [show m.reg 12 + UInt64.ofNat 0 = m.reg 12 from UInt64.add_zero _] at this
  have d8 : ∀ v, spilled v = true → Dj (m.reg 12 + 8) (vslot m v) := fun v hv =>
    hR.dj (k := 8) (by decide) (by decide) hv
  obtain ⟨A, B, C⟩ := alloc_finish (s' := { s.alloc d (s.reg 17 + 9) 16 with
      mem := write64 (write64 s.mem (s.reg 17) sapHeader) (s.reg 17 + 8) (s.reg a) })
    (c := true) hd hd17 hrep
    (fun x ho => by
      rw [e, h12]
      show write64 _ _ _ _ = write64 _ _ _ _
      rw [write64_eq_writeN, write64_eq_writeN, write64_eq_writeN, write64_eq_writeN]
      exact writeN_congr _ _ _ _ (writeN_congr _ _ _ _ (hmem x ho)))
    r (fun h => by cases h)
    (fun v hv => by rw [e, read64_write64_dj _ _ (d8 v hv), read64_write64_dj _ _ (d0 v hv)])
    r2 e2 r' e1' e2' (by
      show upd (upd s.reg d _) 17 _ = _
      rw [r 12 (by decide), h12]; rfl)
  exact ⟨A, ⟨fun c hc => by simp [S.alloc, S.clobber] at hc, fun v hv' => by simp [S.alloc, S.clobber] at hv'⟩, B, C⟩

/-! ## `alloc-cons` -/

theorem allocCons_impl {d : Nat} (hd : okReg d) (hd17 : d ≠ 17) :
    ImplW (kalloc false d) (.allocCons d) := by
  unfold ImplW
  have hS := ((seg_movRR (dest_lt d) (by decide : R16 12)).seq
    (seg_aluImm (op := .or) (by decide) (dest_lt d) (imm := 1) (by decide) (by decide))).seq
    (seg_allocFin hd (size := 16) (by decide) (by decide))
  refine (hS.cast (show _ = emit (.allocCons d) by simp only [emit, List.append_assoc]; rfl)).mono ?_
  rintro m m' ⟨m2, ⟨m1, hA, r2, e2⟩, r', e1', e2'⟩ s s' hst hrep hmem hso -
  simp only [step, Res.next.injEq] at hst; subst hst
  have h12 : m.reg 12 = s.reg 17 := hrep.1 17 (by decide) rfl
  have rA : m1.reg = upd m.reg (dest d) (m.reg 12) := by rw [hA]
  have eA : m1.mem = m.mem := by rw [hA]
  obtain ⟨A, B, C⟩ := alloc_finish (s' := s.alloc d (s.reg 17 ||| 1) 16) (c := false) (m1 := m)
    (w := s.reg 17 ||| 1) (size := wOfInt 16) hd hd17 hrep
    (fun x ho => hmem x ho) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (by rw [r2, rA, upd_eq, upd_upd, h12]; rfl) (by rw [e2, eA]) r' e1' e2' rfl
  exact ⟨A, ⟨fun c hc => by simp [S.alloc, S.clobber] at hc, fun v hv' => by simp [S.alloc, S.clobber] at hv'⟩, B, C⟩

/-! ## `alloc-obj` -/

theorem seg_zeros : ∀ k : Nat, k < 2 ^ 20 → Seg (zerosT k) (fun m m1 => m.reg 0 = 0 →
    m1.reg = m.reg ∧ m1.mem = zeroW m.mem (m.reg 12 + 8) k)
  | 0, _ => Seg.nil.mono fun m m1 h _ => by subst h; exact ⟨rfl, rfl⟩
  | k + 1, hk => by
    refine ((seg_zeros k (by omega)).seq (seg_storeM (base := 12) (s := 0) (off := 8 * (k + 1 : Nat))
      (by decide) (by decide) (by omega) (by omega))).mono ?_
    rintro m m1 ⟨mA, hA, r, -, e⟩ h0
    obtain ⟨rA, eA⟩ := hA h0
    refine ⟨by rw [r, rA], ?_⟩
    rw [e, rA, eA, h0]
    show writeN _ _ _ 8 = write64 _ _ 0
    rw [write64_eq_writeN]
    congr 1
    rw [UInt64.add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    have : wOfInt (8 * ((k + 1 : Nat) : Int)) = UInt64.ofNat (8 * (k + 1)) := by
      rw [show (8 * ((k + 1 : Nat) : Int)) = ((8 * (k + 1) : Nat) : Int) by omega, wOfInt_natCast]
    rw [this]
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow]; omega

theorem zeroW_congr {m1 m2 : Nat → UInt8} (a : UInt64) (x : UInt64) (h : m1 x.toNat = m2 x.toNat) :
    ∀ k, zeroW m1 a k x.toNat = zeroW m2 a k x.toNat
  | 0 => h
  | k + 1 => by
    show write64 _ _ _ _ = write64 _ _ _ _
    rw [write64_eq_writeN, write64_eq_writeN]
    exact writeN_congr _ _ _ _ (zeroW_congr a x h k)

theorem read64_zeroW (M : Nat → UInt8) (a b : UInt64) :
    ∀ k, (∀ i, i < k → Dj (a + UInt64.ofNat (8 * i)) b) → read64 (zeroW M a k) b = read64 M b
  | 0, _ => rfl
  | k + 1, h => by
    show read64 (write64 _ _ _) b = _
    rw [read64_write64_dj _ _ (h k (by omega))]
    exact read64_zeroW M a b k fun i hi => h i (by omega)

theorem allocObj_impl {d n st : Nat} (hd : okReg d) (hd17 : d ≠ 17) (hn : n < 65536) :
    ImplW (kalloc true d) (.allocObj d n st) := by
  unfold ImplW
  show Seg (allocObjT d n st) _
  unfold allocObjT
  have hk : objWords n < 2 ^ 17 := by unfold objWords; omega
  have hS := ((((seg_movImm (by decide : R16 0) (objHeader n st)).seq
    (seg_storeM (base := 12) (s := 0) (off := 0) (by decide) (by decide) (by decide) (by decide))).seq
    seg_xorEax).seq (seg_zeros (objWords n) (by omega))).seq
    (seg_allocTail hd (tag := 9) (size := (8 * objWords n + 8 : Nat)) (by decide) (by decide) (by decide)
      (by omega) (by omega))
  refine hS.mono ?_
  rintro m m' ⟨m1, ⟨mC, ⟨mB, ⟨mA, hA, rB, -, eB⟩, rC, eC⟩, hZ⟩, m2, r2, e2, r', e1', e2'⟩ s s' hst hrep hmem hso hrd
  simp only [step, Res.next.injEq] at hst; subst hst
  have h12 : m.reg 12 = s.reg 17 := hrep.1 17 (by decide) rfl
  have rA : mA.reg = upd m.reg 0 (objHeader n st) := by rw [hA]
  have eA : mA.mem = m.mem := by rw [hA]
  have rC' : mC.reg = upd m.reg 0 0 := by rw [rC, rB, rA, upd_upd]
  obtain ⟨r1, e1⟩ := hZ (by rw [rC', upd_eq])
  have r1' : m1.reg = upd m.reg 0 0 := by rw [r1, rC']
  have hR : Readable m (m.reg 12) (8 * objWords n + 8) := by
    rw [h12]; exact hrd (s.reg 17, 8 * objWords n + 8) (List.mem_singleton.mpr rfl)
  have e : m1.mem = zeroW (write64 m.mem (m.reg 12) (objHeader n st)) (m.reg 12 + 8) (objWords n) := by
    rw [e1, rC', upd_ne (by decide), eC, eB, eA, rA, upd_eq, upd_ne (by decide),
      show wOfInt 0 = 0 from by decide, UInt64.add_zero, write64_eq_writeN]
  have dk : ∀ v, spilled v = true → ∀ i, i < objWords n + 1 → Dj (m.reg 12 + UInt64.ofNat (8 * i)) (vslot m v) :=
    fun v hv i hi => hR.dj (by omega) (by omega) hv
  obtain ⟨A, B, C⟩ := alloc_finish (s' := { s.alloc d (s.reg 17 + 9) (8 * objWords n + 8) with
      mem := zeroW (write64 s.mem (s.reg 17) (objHeader n st)) (s.reg 17 + 8) (objWords n) })
    (c := true) (w := s.reg 17 + 9) (size := wOfInt (8 * objWords n + 8 : Nat)) hd hd17 hrep
    (fun x ho => by
      rw [e, h12]
      refine zeroW_congr _ _ ?_ _
      rw [write64_eq_writeN, write64_eq_writeN]
      exact writeN_congr _ _ _ _ (hmem x ho))
    (fun q hq => by rw [r1', upd_ne hq]) (fun h => by cases h)
    (fun v hv => by
      rw [e, read64_zeroW _ _ _ _ fun i hi => ?_, read64_write64_dj _ _ ?_]
      · have := dk v hv 0 (by omega)
        rwa [show m.reg 12 + UInt64.ofNat (8 * 0) = m.reg 12 from UInt64.add_zero _] at this
      · have := dk v hv (i + 1) (by omega)
        rw [UInt64.add_assoc]
        have q : 8 + UInt64.ofNat (8 * i) = UInt64.ofNat (8 * (i + 1)) := by
          apply UInt64.toNat_inj.mp
          simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow]; omega
        rwa [q])
    (by rw [r2, r1', upd_ne (by decide : (12 : Nat) ≠ 0), h12]; rfl) e2 r' e1' e2'
    (by show upd (upd s.reg d _) 17 _ = _; rw [wOfInt_natCast])
  exact ⟨A, ⟨fun c hc => by simp [S.alloc, S.clobber] at hc, fun v hv' => by simp [S.alloc, S.clobber] at hv'⟩, B, C⟩

end Mvmproof
