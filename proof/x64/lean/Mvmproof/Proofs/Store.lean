import Mvmproof.Proofs.Heap

/-!
# Heap stores: `setcar setcdr obj-set aset store`
-/
namespace Mvmproof
variable [Gca]

/-! ## Decoding the stores -/

macro "dec_stm" : tactic => `(tactic| (
  simp only [List.length_cons, List.length_append, List.length_nil, le32_length, Nat.reduceAdd,
    List.cons_append, List.nil_append, List.append_assoc]
  try simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  simp (disch := omega) only [List.cons_append, List.nil_append, List.append_assoc, decode, decodeW,
     rexW_toNat, modrm_toNat, UInt8.reduceToNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff,
    Nat.reduceEqDiff, ↓reduceIte, if_pos, if_neg, false_and, and_false, aluOfRax, aluOfExt, aluOfOpc,
    Option.isSome_none, Option.isSome_some, Bool.false_eq_true, Option.map_some, Option.bind_some,
    Option.some.injEq, Prod.mk.injEq, Instr.store.injEq, and_true, true_and,
    memOperand, UInt8.toNat_ofNat', Nat.mod_eq_of_lt, rd32_le32, sx8_imm,
    List.append_nil, modrm_reg_field, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, or_true, true_or,
    or_false, false_or]
  <;> (repeat' apply And.intro) <;> first | omega | decide))

macro "dec_stm32" : tactic => `(tactic| (
  simp only [List.length_cons, List.length_append, List.length_nil, le32_length, Nat.reduceAdd,
    List.cons_append, List.nil_append, List.append_assoc]
  try simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  simp (disch := omega) only [List.cons_append, List.nil_append, List.append_assoc, decode, decodeW,
     rexW_toNat, modrm_toNat, UInt8.reduceToNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff,
    Nat.reduceEqDiff, ↓reduceIte, if_pos, if_neg, false_and, and_false, aluOfRax, aluOfExt, aluOfOpc,
    Option.isSome_none, Option.isSome_some, Bool.false_eq_true, Option.map_some, Option.bind_some,
    Option.some.injEq, Prod.mk.injEq, Instr.store.injEq, and_true, true_and,
    memOperand, UInt8.toNat_ofNat', Nat.mod_eq_of_lt, rd32_le32, sx32_imm,
    List.append_nil, modrm_reg_field, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, or_true, true_or,
    or_false, false_or]
  <;> (repeat' apply And.intro) <;> first | omega | decide))

theorem decode_storeM (here : Nat) (rest : List UInt8) {base s : Nat} (hb : base < 16) (hs : s < 16)
    {off : Int} (h1 : -2^31 ≤ off) (h2 : off < 2^31) :
    decode here (eStoreM base s off ++ rest) =
      some (.store base (wOfInt off) s, 2 + (memEnc s base off).length) := by
  unfold eStoreM memEnc
  by_cases h0 : off = 0
  · subst h0
    by_cases h5 : base % 8 = 5
    · simp only [h5, ↓reduceIte]; dec_stm
    · by_cases h4 : base % 8 = 4
      · simp only [h4, ↓reduceIte, (by decide : ¬ (4 : Nat) = 5)]; dec_stm
      · simp only [h5, h4, ↓reduceIte]; dec_stm
  · by_cases h8 : -128 ≤ off ∧ off ≤ 127
    · by_cases h4 : base % 8 = 4
      · simp only [h0, h8, h4, ↓reduceIte, and_self]; dec_stm
      · simp only [h0, h8, h4, ↓reduceIte, and_self]; dec_stm
    · by_cases h4 : base % 8 = 4
      · simp only [h0, h8, h4, ↓reduceIte]; dec_stm32
      · simp only [h0, h8, h4, ↓reduceIte]; dec_stm32

theorem eStoreM_length (base s : Nat) (off : Int) :
    (eStoreM base s off).length = 2 + (memEnc s base off).length := by
  simp only [eStoreM, List.length_append, List.length_cons, List.length_nil, Nat.add_comm]

macro "dec_stn" : tactic => `(tactic| (
  simp only [List.length_cons, List.length_append, List.length_nil, Nat.reduceAdd,
    List.cons_append, List.nil_append, List.append_assoc]
  try simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  simp (disch := omega) only [decode, UInt8.reduceToNat, UInt8.toNat_ofNat', Nat.mod_eq_of_lt,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte, if_pos, if_neg,
    false_and, and_false, and_true, true_and, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub]
  simp (disch := omega) only [decodeSt, modrm_toNat, UInt8.reduceToNat, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte, if_pos, if_neg, false_and, and_false,
    Option.map_some, Option.some.injEq, Prod.mk.injEq, Instr.storeN.injEq, and_true, true_and,
    memOperand, Nat.mod_eq_of_lt, modrm_reg_field, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub]
  <;> (repeat' apply And.intro) <;> first | omega | decide))


theorem eStoreN_0 (base s : Nat) : eStoreN 0 base s = [UInt8.ofNat (0x40 + 4 * (s / 8) + base / 8), 0x88] ++ memEnc s base 0 := rfl
theorem eStoreN_1 (base s : Nat) : eStoreN 1 base s =
    [0x66] ++ (if s < 8 ∧ base < 8 then [] else [UInt8.ofNat (0x40 + 4 * (s / 8) + base / 8)]) ++ [0x89] ++ memEnc s base 0 := rfl
theorem eStoreN_2 (base s : Nat) : eStoreN 2 base s =
    (if s < 8 ∧ base < 8 then [] else [UInt8.ofNat (0x40 + 4 * (s / 8) + base / 8)]) ++ [0x89] ++ memEnc s base 0 := rfl

theorem decode_store8 (here : Nat) (rest : List UInt8) {base s : Nat} (hb : base < 16) (hs : s < 16) :
    decode here (eStoreN 0 base s ++ rest) = some (.storeN 1 base 0 s, (eStoreN 0 base s).length) := by
  rw [eStoreN_0]; unfold memEnc
  by_cases hs8 : s < 8 <;> by_cases hb8 : base < 8 <;>
    (first | have e1 : s / 8 = 0 := by omega | have e1 : s / 8 = 1 := by omega) <;>
    (first | have e2 : base / 8 = 0 := by omega | have e2 : base / 8 = 1 := by omega) <;>
    simp only [e1, e2, Nat.reduceMul, Nat.reduceAdd] <;>
    (by_cases h5 : base % 8 = 5
     · simp only [h5, ↓reduceIte]; dec_stn
     · by_cases h4 : base % 8 = 4
       · simp only [h4, ↓reduceIte, (by decide : ¬ (4 : Nat) = 5)]; dec_stn
       · simp only [h5, h4, ↓reduceIte]; dec_stn)

theorem decode_store16 (here : Nat) (rest : List UInt8) {base s : Nat} (hb : base < 16) (hs : s < 16) :
    decode here (eStoreN 1 base s ++ rest) = some (.storeN 2 base 0 s, (eStoreN 1 base s).length) := by
  rw [eStoreN_1]; unfold memEnc
  by_cases hs8 : s < 8 <;> by_cases hb8 : base < 8 <;>
    (first | have e1 : s / 8 = 0 := by omega | have e1 : s / 8 = 1 := by omega) <;>
    (first | have e2 : base / 8 = 0 := by omega | have e2 : base / 8 = 1 := by omega) <;>
    simp only [hs8, hb8, and_self, and_false, false_and, ↓reduceIte, e1, e2, Nat.reduceMul, Nat.reduceAdd] <;>
    (by_cases h5 : base % 8 = 5
     · simp only [h5, ↓reduceIte]; dec_stn
     · by_cases h4 : base % 8 = 4
       · simp only [h4, ↓reduceIte, (by decide : ¬ (4 : Nat) = 5)]; dec_stn
       · simp only [h5, h4, ↓reduceIte]; dec_stn)

theorem decode_store32 (here : Nat) (rest : List UInt8) {base s : Nat} (hb : base < 16) (hs : s < 16) :
    decode here (eStoreN 2 base s ++ rest) = some (.storeN 4 base 0 s, (eStoreN 2 base s).length) := by
  rw [eStoreN_2]; unfold memEnc
  by_cases hs8 : s < 8 <;> by_cases hb8 : base < 8 <;>
    (first | have e1 : s / 8 = 0 := by omega | have e1 : s / 8 = 1 := by omega) <;>
    (first | have e2 : base / 8 = 0 := by omega | have e2 : base / 8 = 1 := by omega) <;>
    simp only [hs8, hb8, and_self, and_false, false_and, ↓reduceIte, e1, e2, Nat.reduceMul, Nat.reduceAdd] <;>
    (by_cases h5 : base % 8 = 5
     · simp only [h5, ↓reduceIte]; dec_stn
     · by_cases h4 : base % 8 = 4
       · simp only [h4, ↓reduceIte, (by decide : ¬ (4 : Nat) = 5)]; dec_stn
       · simp only [h5, h4, ↓reduceIte]; dec_stn)

/-! ## Memory facts -/

/-- The four flags. -/
def Fl (m : X) : Bool × Bool × Bool × Bool := (m.zf, m.sf, m.cf, m.of)

theorem write64_eq_writeN (m : Nat → UInt8) (a v : UInt64) : write64 m a v = writeN m a v 8 := rfl

theorem writeN_other (m : Nat → UInt8) (a v : UInt64) (w : Nat) (x : UInt64) (h : w ≤ (x - a).toNat) :
    writeN m a v w x.toNat = m x.toNat := by
  simp only [writeN, UInt64.ofNat_toNat]
  rw [if_neg (by omega)]

/-- The `w` bytes at `a` miss the word at `b`. -/
def Clear (a : UInt64) (w : Nat) (b : UInt64) : Prop := ∀ i : Nat, i < w → 8 ≤ (a + i.toUInt64 - b).toNat

theorem read64_writeN (m : Nat → UInt8) {a b : UInt64} (v : UInt64) {w : Nat}
    (h : Clear a w b) : read64 (writeN m a v w) b = read64 m b := by
  refine read64_agree fun j hj => ?_
  refine writeN_other _ _ _ _ _ ?_
  refine Nat.le_of_not_lt fun hlt => ?_
  have := h (b + j.toUInt64 - a).toNat hlt
  have e : a + (b + j.toUInt64 - a).toNat.toUInt64 - b = j.toUInt64 := by
    show a + UInt64.ofNat (b + j.toUInt64 - a).toNat - b = _
    rw [UInt64.ofNat_toNat]
    apply UInt64.toNat_inj.mp
    have := toNat_lt64 a; have := toNat_lt64 b; have := toNat_lt64 j.toUInt64
    simp only [UInt64.toNat_sub, UInt64.toNat_add]
    omega
  rw [e] at this
  have : j.toUInt64.toNat = j := by
    show (UInt64.ofNat j).toNat = j
    rw [UInt64.toNat_ofNat']; omega
  omega


/-! ## The store instructions -/

/-- What a store instruction does: the low `W` bytes of register `Sx` to `[B + off]`. -/
def StR (B : Nat) (off : UInt64) (Sx W : Nat) (m m' : X) : Prop :=
  m'.reg = m.reg ∧ Fl m' = Fl m ∧ m'.mem = writeN m.mem (m.reg B + off) (m.reg Sx) W

theorem seg_storeM {base s : Nat} (hb : base < 16) (hs : s < 16) {off : Int} (h1 : -2^31 ≤ off)
    (h2 : off < 2^31) : Seg (eStoreM base s off) (StR base (wOfInt off) s 8) :=
  Seg.one (fun h r => by rw [eStoreM_length]; exact decode_storeM h r hb hs h1 h2) (fun _ => ⟨_, .store⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl, rfl⟩)

/-- The store of `:store`, by width code. -/
theorem seg_storeW {pa ps w : Nat} (hpa : pa < 16) (hps : ps < 16) (hw : w < 4) :
    Seg (eStoreN w pa ps) (StR pa 0 ps (2 ^ w)) := by
  match w, hw with
  | 0, _ =>
    exact Seg.one (fun h r => decode_store8 h r hpa hps) (fun _ => ⟨_, .storeN⟩)
      (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl, rfl⟩)
  | 1, _ =>
    exact Seg.one (fun h r => decode_store16 h r hpa hps) (fun _ => ⟨_, .storeN⟩)
      (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl, rfl⟩)
  | 2, _ =>
    exact Seg.one (fun h r => decode_store32 h r hpa hps) (fun _ => ⟨_, .storeN⟩)
      (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl, rfl⟩)
  | 3, _ =>
    exact seg_storeM hpa hps (off := 0) (by decide) (by decide)

/-! ## Push/pop around a body -/

theorem seg_wrap0 {t : Nat} (ht : t < 16) (ht4 : t ≠ 4) {cB : List UInt8} {RB : X → X → Prop}
    (hB : Seg cB RB) :
    Seg (ePush t ++ cB ++ ePop t) (fun m m' => ∃ mA mC,
      mA.reg = upd m.reg 4 (m.reg 4 - 8) ∧ mA.mem = write64 m.mem (m.reg 4 - 8) (m.reg t) ∧
      Fl mA = Fl m ∧ RB mA mC ∧
      m'.reg = upd (upd mC.reg 4 (mC.reg 4 + 8)) t (read64 mC.mem (mC.reg 4)) ∧ m'.mem = mC.mem ∧
      Fl m' = Fl mC) := by
  refine (((seg_push ht).seq hB).seq (seg_pop ht ht4)).mono ?_
  rintro m m' ⟨mC, ⟨mA, hA, hRB⟩, hD⟩
  exact ⟨mA, mC, by rw [hA], by rw [hA], by rw [hA]; rfl, hRB, by rw [hD], by rw [hD], by rw [hD]; rfl⟩


/-- `seg_wrap0`, and the body starts with the FS base. -/
theorem seg_wrap0F {t : Nat} (ht : t < 16) (ht4 : t ≠ 4) {cB : List UInt8} {RB : X → X → Prop}
    (hB : Seg cB RB) :
    Seg (ePush t ++ cB ++ ePop t) (fun m m' => ∃ mA mC,
      mA.reg = upd m.reg 4 (m.reg 4 - 8) ∧ mA.mem = write64 m.mem (m.reg 4 - 8) (m.reg t) ∧
      Fl mA = Fl m ∧ mA.fs = m.fs ∧ RB mA mC ∧
      m'.reg = upd (upd mC.reg 4 (mC.reg 4 + 8)) t (read64 mC.mem (mC.reg 4)) ∧ m'.mem = mC.mem ∧
      Fl m' = Fl mC) := by
  refine (((seg_push ht).seq hB).seq (seg_pop ht ht4)).mono ?_
  rintro m m' ⟨mC, ⟨mA, hA, hRB⟩, hD⟩
  exact ⟨mA, mC, by rw [hA], by rw [hA], by rw [hA]; rfl, by rw [hA], hRB, by rw [hD], by rw [hD], by rw [hD]; rfl⟩

theorem upd4 (f : Nat → UInt64) (a : UInt64) (t : Nat) (v : UInt64) {q : Nat} (hq : q ≠ 4) :
    upd (upd f 4 a) t v q = upd f t v q := by
  simp only [upd, if_neg hq]

/-- Push `t`, load vreg `x` into it, run a body (from the FS base), pop `t`. -/
theorem seg_wrap1F {t x : Nat} (ht : t < 16) (ht4 : t ≠ 4) {cB : List UInt8} {RB : X → X → Prop}
    (hB : Seg cB RB) :
    Seg (ePush t ++ (loadV x t ++ cB) ++ ePop t) (fun m m' =>
      (phys x = none → Dj (m.reg 4 - 8) (vslot m x)) → ∃ mB mC,
      mB.reg = upd (upd m.reg 4 (m.reg 4 - 8)) t (vget m x) ∧
      mB.mem = write64 m.mem (m.reg 4 - 8) (m.reg t) ∧ Fl mB = Fl m ∧ mB.fs = m.fs ∧ RB mB mC ∧
      m'.reg = upd (upd mC.reg 4 (mC.reg 4 + 8)) t (read64 mC.mem (mC.reg 4)) ∧ m'.mem = mC.mem ∧
      Fl m' = Fl mC) := by
  refine (seg_wrap0F ht ht4 ((seg_loadV ht).keepFs.seq hB)).mono ?_
  rintro m m' ⟨mA, mC, rA, memA, fA, sA, ⟨mB, ⟨⟨rB, memB, z, s, c, o⟩, sB⟩, hRB⟩, rD, memD, fD⟩ hdj
  have vx : vget mA x = vget m x := by
    cases hp : phys x with
    | some q => rw [vget_phys hp, vget_phys hp, rA, upd_ne (phys_ne hp).1]
    | none =>
      rw [vget_spill hp, vget_spill hp]; unfold vslot
      rw [memA, rA, upd_ne (by decide)]
      exact read64_write64_dj _ _ (hdj hp)
  refine ⟨mB, mC, by rw [rB, vx, rA], by rw [memB, memA], ?_, sB.trans sA, hRB, rD, memD, fD⟩
  rw [← fA]; simp only [Fl, z, s, c, o]

/-- Push `t`, load vreg `x` into it, run a body, pop `t`. -/
theorem seg_wrap1 {t x : Nat} (ht : t < 16) (ht4 : t ≠ 4) {cB : List UInt8} {RB : X → X → Prop}
    (hB : Seg cB RB) :
    Seg (ePush t ++ (loadV x t ++ cB) ++ ePop t) (fun m m' =>
      (phys x = none → Dj (m.reg 4 - 8) (vslot m x)) → ∃ mB mC,
      mB.reg = upd (upd m.reg 4 (m.reg 4 - 8)) t (vget m x) ∧
      mB.mem = write64 m.mem (m.reg 4 - 8) (m.reg t) ∧ Fl mB = Fl m ∧ RB mB mC ∧
      m'.reg = upd (upd mC.reg 4 (mC.reg 4 + 8)) t (read64 mC.mem (mC.reg 4)) ∧ m'.mem = mC.mem ∧
      Fl m' = Fl mC) :=
  (seg_wrap1F (x := x) ht ht4 hB).mono fun _ _ H hdj =>
    let ⟨mB, mC, a, b, c, _, d, e⟩ := H hdj; ⟨mB, mC, a, b, c, d, e⟩

/-- One operand through a pushed temporary `t`, then the store. -/
theorem seg_st1G {t x B Sx W : Nat} {g : UInt64 → UInt64} {c : List UInt8}
    (hc : Seg c (fun m m' => StR B (g m.fs) Sx W m m'))
    (ht : t < 16) (ht4 : t ≠ 4) (hB4 : B ≠ 4) (hS4 : Sx ≠ 4) :
    Seg (ePush t ++ (loadV x t ++ c) ++ ePop t) (fun m m' =>
      (phys x = none → Dj (m.reg 4 - 8) (vslot m x)) →
      Clear (upd m.reg t (vget m x) B + g m.fs) W (m.reg 4 - 8) →
      m'.reg = m.reg ∧ Fl m' = Fl m ∧
      m'.mem = writeN (write64 m.mem (m.reg 4 - 8) (m.reg t)) (upd m.reg t (vget m x) B + g m.fs)
        (upd m.reg t (vget m x) Sx) W) := by
  refine (seg_wrap1F ht ht4 hc).mono ?_
  rintro m m' H hdj hcl
  obtain ⟨mB, mC, rB, memB, fB, sB, ⟨rC, fC, memC⟩, rD, memD, fD⟩ := H hdj
  rw [sB] at memC
  have eB : mB.reg B = upd m.reg t (vget m x) B := by rw [rB]; exact upd4 _ _ _ _ hB4
  have eS : mB.reg Sx = upd m.reg t (vget m x) Sx := by rw [rB]; exact upd4 _ _ _ _ hS4
  have memC' : mC.mem = writeN (write64 m.mem (m.reg 4 - 8) (m.reg t))
      (upd m.reg t (vget m x) B + g m.fs) (upd m.reg t (vget m x) Sx) W := by rw [memC, eB, eS, memB]
  have c4 : mC.reg 4 = m.reg 4 - 8 := by rw [rC, rB, upd_ne (Ne.symm ht4), upd_eq]
  refine ⟨?_, by rw [fD, fC, fB], by rw [memD, memC']⟩
  rw [rD, c4, memC', read64_writeN _ _ hcl, read64_write64, UInt64.sub_add_cancel, rC, rB]
  funext q
  by_cases hq : q = t
  · subst hq; rw [upd_eq]
  · rw [upd_ne hq]
    by_cases h4 : q = 4
    · subst h4; rw [upd_eq]
    · rw [upd_ne h4, upd_ne hq, upd_ne h4]

theorem seg_st1 {t x B Sx W : Nat} {off : UInt64} {c : List UInt8} (hc : Seg c (StR B off Sx W))
    (ht : t < 16) (ht4 : t ≠ 4) (hB4 : B ≠ 4) (hS4 : Sx ≠ 4) :
    Seg (ePush t ++ (loadV x t ++ c) ++ ePop t) (fun m m' =>
      (phys x = none → Dj (m.reg 4 - 8) (vslot m x)) →
      Clear (upd m.reg t (vget m x) B + off) W (m.reg 4 - 8) →
      m'.reg = m.reg ∧ Fl m' = Fl m ∧
      m'.mem = writeN (write64 m.mem (m.reg 4 - 8) (m.reg t)) (upd m.reg t (vget m x) B + off)
        (upd m.reg t (vget m x) Sx) W) :=
  seg_st1G (g := fun _ => off) hc ht ht4 hB4 hS4

theorem dj_16_8 (r : UInt64) : Dj (r - 16) (r - 8) := by
  have := toNat_lt64 r
  constructor <;> simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow] <;> omega

theorem sub16_add8 (r : UInt64) : r - 16 + 8 = r - 8 := by
  apply UInt64.toNat_inj.mp; have := toNat_lt64 r
  simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow]; omega

/-- What a store template leaves: registers and flags as they were, the bytes written over a
memory that differs from the start only below RSP. -/
def StOut (a v : X → UInt64) (W : Nat) (m m' : X) : Prop :=
  m'.reg = m.reg ∧ Fl m' = Fl m ∧
  m'.mem = writeN (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 0)) (m.reg 4 - 16) (m.reg 13)) (a m) (v m) W

/-- Both operands spilled, `:setcar` order: push RAX, push R13, load both, store, pop, pop. -/
theorem seg_stD {d sv W : Nat} {off : UInt64} {c : List UInt8} (hc : Seg c (StR 0 off 13 W))
    (hd : phys d = none) (hs : phys sv = none) (hds : spilled d = true) (hss : spilled sv = true) :
    Seg (ePush 0 ++ (ePush 13 ++ (loadV d 0 ++ loadV sv 13 ++ c) ++ ePop 13) ++ ePop 0) (fun m m' =>
      StackOk m → Clear (vget m d + off) W (m.reg 4 - 8) → Clear (vget m d + off) W (m.reg 4 - 16) →
      StOut (fun m => vget m d + off) (fun m => vget m sv) W m m') := by
  have h0 : R16 0 := by decide
  have h13 : R16 13 := by decide
  refine (seg_wrap0 h0 (by decide) (seg_wrap0 h13 (by decide)
    (((seg_loadV h0).seq (seg_loadV h13)).seq hc))).mono ?_
  rintro m m' ⟨mA, mF, rA, memA, fA, ⟨mA2, mC, rA2, memA2, fA2,
    ⟨m2, ⟨m1, ⟨r1, mem1, z1, s1, c1, o1⟩, r2, mem2, z2, s2, c2, o2⟩, rC, fC, memC⟩, rE, memE, fE⟩,
    rD, memD, fD⟩ hso hc1 hc2
  have rA2' : mA2.reg = upd m.reg 4 (m.reg 4 - 16) := by rw [rA2, rA, upd_eq, upd_upd, sub8_8]
  have memA2' : mA2.mem = write64 (write64 m.mem (m.reg 4 - 8) (m.reg 0)) (m.reg 4 - 16) (m.reg 13) := by
    rw [memA2, rA, upd_eq, upd_ne (by decide), sub8_8, memA]
  have vd : vget mA2 d = vget m d := by
    rw [vget_spill hd, vget_spill hd]; unfold vslot
    rw [memA2', rA2', upd_ne (by decide)]
    exact (read64_write64_dj _ _ (hso d hds).2).trans (read64_write64_dj _ _ (hso d hds).1)
  have r1' : m1.reg = upd (upd m.reg 4 (m.reg 4 - 16)) 0 (vget m d) := by rw [r1, vd, rA2']
  have vs : vget m1 sv = vget m sv := by
    rw [vget_spill hs, vget_spill hs]; unfold vslot
    rw [mem1, memA2', r1', upd_ne (by decide), upd_ne (by decide)]
    exact (read64_write64_dj _ _ (hso sv hss).2).trans (read64_write64_dj _ _ (hso sv hss).1)
  have r2' : m2.reg = upd (upd (upd m.reg 4 (m.reg 4 - 16)) 0 (vget m d)) 13 (vget m sv) := by
    rw [r2, vs, r1']
  have memC' : mC.mem = writeN (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 0)) (m.reg 4 - 16) (m.reg 13))
      (vget m d + off) (vget m sv) W := by
    rw [memC, r2', upd_eq, upd_ne (by decide), upd_eq, mem2, mem1, memA2']
  have c4 : mC.reg 4 = m.reg 4 - 16 := by
    rw [rC, r2', upd_ne (by decide), upd_ne (by decide), upd_eq]
  have rE' : mF.reg = upd (upd mC.reg 4 (m.reg 4 - 8)) 13 (m.reg 13) := by
    rw [rE, c4, memC', read64_writeN _ _ hc2, read64_write64, sub16_add8]
  have f4 : mF.reg 4 = m.reg 4 - 8 := by rw [rE', upd_ne (by decide), upd_eq]
  have rdv : read64 mF.mem (m.reg 4 - 8) = m.reg 0 := by
    rw [memE, memC', read64_writeN _ _ hc1, read64_write64_dj _ _ (dj_16_8 _), read64_write64]
  refine ⟨?_, ?_, by rw [memD, memE, memC']⟩
  · rw [rD, f4, rdv, UInt64.sub_add_cancel, rE', rC, r2']
    funext q
    by_cases q0 : q = 0
    · subst q0; rw [upd_eq]
    · rw [upd_ne q0]
      by_cases q4 : q = 4
      · subst q4; rw [upd_eq]
      · rw [upd_ne q4]
        by_cases q13 : q = 13
        · subst q13; rw [upd_eq]
        · rw [upd_ne q13, upd_ne q4, upd_ne q13, upd_ne q0, upd_ne q4]
  · rw [fD, fE, fC, ← fA, ← fA2]; simp only [Fl, z2, s2, c2, o2, z1, s1, c1, o1]

/-- Both operands spilled, `:store` order: the address through RAX, then the value through R13. -/
theorem seg_stDG {a v W : Nat} {g : UInt64 → UInt64} {c : List UInt8}
    (hc : Seg c (fun m m' => StR 0 (g m.fs) 13 W m m'))
    (hv : phys v = none) (hvs : spilled v = true) (has : phys a = none → spilled a = true) :
    Seg (ePush 0 ++ (loadV a 0 ++ (ePush 13 ++ (loadV v 13 ++ c) ++ ePop 13)) ++ ePop 0) (fun m m' =>
      StackOk m → Clear (vget m a + g m.fs) W (m.reg 4 - 8) → Clear (vget m a + g m.fs) W (m.reg 4 - 16) →
      StOut (fun m => vget m a + g m.fs) (fun m => vget m v) W m m') := by
  have h0 : R16 0 := by decide
  have h13 : R16 13 := by decide
  refine (seg_wrap1F (x := a) h0 (by decide)
    (seg_st1G (x := v) hc h13 (by decide) (by decide) (by decide))).mono ?_
  rintro m m' H hso hc1 hc2
  obtain ⟨mB, mC, rB, memB, fB, sB, HB, rD, memD, fD⟩ := H fun hp => (hso a (has hp)).1
  rw [sB] at HB
  have b4 : mB.reg 4 = m.reg 4 - 8 := by rw [rB, upd_ne (by decide), upd_eq]
  have b0 : mB.reg 0 = vget m a := by rw [rB, upd_eq]
  have b13 : mB.reg 13 = m.reg 13 := by rw [rB, upd_ne (by decide), upd_ne (by decide)]
  have vv : vget mB v = vget m v := by
    rw [vget_spill hv, vget_spill hv]; unfold vslot
    rw [memB, rB, upd_ne (by decide), upd_ne (by decide)]
    exact read64_write64_dj _ _ (hso v hvs).1
  have slot : vslot mB v = vslot m v := by
    unfold vslot; rw [rB, upd_ne (by decide), upd_ne (by decide)]
  obtain ⟨rC, fC, memC⟩ := HB (fun _ => by rw [b4, sub8_8, slot]; exact (hso v hvs).2)
    (by rw [upd_ne (by decide), b0, b4, sub8_8]; exact hc2)
  rw [upd_ne (by decide), upd_eq, b0, vv, b4, sub8_8, b13, memB] at memC
  have c4 : mC.reg 4 = m.reg 4 - 8 := by rw [rC, b4]
  have rdv : read64 mC.mem (m.reg 4 - 8) = m.reg 0 := by
    rw [memC, read64_writeN _ _ hc1, read64_write64_dj _ _ (dj_16_8 _), read64_write64]
  refine ⟨?_, by rw [fD, fC, fB], by rw [memD, memC]⟩
  rw [rD, c4, rdv, UInt64.sub_add_cancel, rC, rB]
  funext q
  by_cases q0 : q = 0
  · subst q0; rw [upd_eq]
  · rw [upd_ne q0]
    by_cases q4 : q = 4
    · subst q4; rw [upd_eq]
    · rw [upd_ne q4, upd_ne q0, upd_ne q4]

theorem seg_stD' {a v W : Nat} {c : List UInt8} (hc : Seg c (StR 0 0 13 W))
    (hv : phys v = none) (hvs : spilled v = true) (has : phys a = none → spilled a = true) :
    Seg (ePush 0 ++ (loadV a 0 ++ (ePush 13 ++ (loadV v 13 ++ c) ++ ePop 13)) ++ ePop 0) (fun m m' =>
      StackOk m → Clear (vget m a + 0) W (m.reg 4 - 8) → Clear (vget m a + 0) W (m.reg 4 - 16) →
      StOut (fun m => vget m a + 0) (fun m => vget m v) W m m') :=
  seg_stDG (g := fun _ => 0) hc hv hvs has

/-! ## Against the spec -/

/-- What a store template may change among the fixed registers: nothing. -/
def Keeps (m m' : X) : Prop := m'.reg 4 = m.reg 4 ∧ m'.reg 5 = m.reg 5 ∧ m'.reg 13 = m.reg 13

/-- The addresses an instruction writes, with their widths in bytes. -/
def writes (s : S) : Op → List (UInt64 × Nat)
  | .setcar d _ => [(s.reg d - 1, 8)]
  | .setcdr d _ => [(s.reg d + 7, 8)]
  | .objSet o idx _ => [(s.reg o + UInt64.ofNat (8 * idx + 7), 8)]
  | .aset o i _ => [(s.reg o + (s.reg i <<< 2) + 7, 8)]
  | .store a _ w => [(s.reg a, 2 ^ w)]
  | .u8set o i _ => [(u8a s o i, 1)]
  | .cons .. => [(s.reg 17, 16)]
  | .allocObj _ n _ => [(s.reg 17, 8 * objWords n + 8)]
  | .sapNew .. => [(s.reg 17, 16)]
  | .allocVec k _ r => [(s.reg 17, if k = .string then 8 else k.bytes (k.count (s.reg r)))]
  | _ => []

/-- `ImplM` for the ops that write memory: the addresses written are outside the frame's scratch
too, and the conclusion drops `Frame`'s "memory unchanged" for the new `MemRep`. -/
def ImplW (k : Nat → Bool) (o : Op) : Prop :=
  Seg (emit o) (fun m m' => ∀ s s', step s o = .next s' → Rep s m → MemRep s m → StackOk m →
    (∀ p ∈ reads s o ++ writes s o, Readable m p.1 p.2) →
    VRep k s' m' ∧ FlagsOk s' m' ∧ Keeps m m' ∧ MemRep s' m')

theorem ImplM.toW {k : Nat → Bool} {o : Op} (h : ImplM k o) : ImplW k o :=
  h.mono fun _ _ H s s' hst hrep hmem hso hrd =>
    have ⟨a, b, c, d⟩ := H s s' hst hrep hmem hso fun p hp => hrd p (List.mem_append_left _ hp)
    ⟨a, b, ⟨c.1, c.2.1, c.2.2.1⟩, d⟩

theorem Readable.clear8 {m : X} {a : UInt64} {W : Nat} (h : Readable m a W) : Clear a W (m.reg 4 - 8) :=
  fun i hi => push_room _ _ (h i hi).2

theorem Readable.clear16 {m : X} {a : UInt64} {W : Nat} (h : Readable m a W) :
    Clear a W (m.reg 4 - 16) := fun i hi => by have := (h i hi).2; omega

/-- `M` is `m`'s memory but for the two words below RSP. -/
def Junk (m : X) (M : Nat → UInt8) : Prop :=
  ∀ x : UInt64, 16 ≤ (x - (m.reg 4 - 16)).toNat → M x.toNat = m.mem x.toNat

theorem junk0 (m : X) : Junk m m.mem := fun _ _ => rfl
theorem junk1 (m : X) (w : UInt64) : Junk m (write64 m.mem (m.reg 4 - 8) w) :=
  fun x h => write64_other _ _ _ x (push_room _ _ h)
theorem junk2 (m : X) (w1 w2 : UInt64) :
    Junk m (write64 (write64 m.mem (m.reg 4 - 8) w1) (m.reg 4 - 16) w2) :=
  fun x h => by rw [write64_other _ _ _ x (by omega)]; exact write64_other _ _ _ x (push_room _ _ h)

theorem writeN_congr {m1 m2 : Nat → UInt8} (a v : UInt64) (W : Nat) (x : UInt64)
    (h : m1 x.toNat = m2 x.toNat) : writeN m1 a v W x.toNat = writeN m2 a v W x.toNat := by
  simp only [writeN]; split
  · rfl
  · exact h

/-- A spill slot is clear of the two words below RSP. -/
theorem slot_far {r b : UInt64} (h1 : Dj (r - 8) b) (h2 : Dj (r - 16) b) (i : Nat) (hi : i < 8) :
    16 ≤ (b + i.toUInt64 - (r - 16)).toNat := by
  have e : i.toUInt64.toNat = i := by
    show (UInt64.ofNat i).toNat = i
    rw [UInt64.toNat_ofNat']; omega
  have := toNat_lt64 r; have := toNat_lt64 b
  obtain ⟨a1, a2⟩ := h1; obtain ⟨b1, b2⟩ := h2
  simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow, e] at *
  omega

/-- The end of every store proof: registers as before (RAX may differ when the clobber set has
VR), the bytes written over a memory that differs from the start only below RSP. -/
theorem store_finish {k : Nat → Bool} {m m' : X} {s s' : S} {a v : UInt64} {W : Nat} {M : Nat → UInt8}
    (hrep : Rep s m) (hmem : MemRep s m) (hso : StackOk m) (hrd : Readable m a W)
    (hr : ∀ q, (q = 0 → k 16 = false) → m'.reg q = m.reg q)
    (hj : Junk m M) (hm : m'.mem = writeN M a v W)
    (hreg : s'.reg = s.reg) (hsm : s'.mem = writeN s.mem a v W) :
    VRep k s' m' ∧ Keeps m m' ∧ MemRep s' m' := by
  have r4 : m'.reg 4 = m.reg 4 := hr 4 fun h => absurd h (by decide)
  have r5 : m'.reg 5 = m.reg 5 := hr 5 fun h => absurd h (by decide)
  refine ⟨fun v hv hk => ?_, ⟨r4, r5, hr 13 fun h => absurd h (by decide)⟩, fun x ho => ?_⟩
  · rw [hreg, ← hrep.1 v hv rfl]
    cases hp : phys v with
    | some q =>
      rw [vget_phys hp, vget_phys hp]
      exact hr q fun h0 => by rw [h0] at hp; rw [← phys_zero hp]; exact hk
    | none =>
      have hs := phys_none hv hp
      rw [vget_spill hp, vget_spill hp]
      have es : vslot m' v = vslot m v := by unfold vslot; rw [r5]
      rw [es, hm, read64_writeN _ _ fun i hi => (hrd i hi).1 v hs]
      exact read64_agree fun i hi => hj _ (slot_far (hso v hs).1 (hso v hs).2 i hi)
  · have ho' : Out m x := by
      refine ⟨fun v hv => ?_, ?_⟩
      · have := ho.1 v hv; unfold vslot at this ⊢; rwa [r5] at this
      · have := ho.2; rwa [r4] at this
    rw [hm, hsm]
    exact writeN_congr _ _ _ _ ((hj x ho'.2).trans (hmem x ho'))

theorem tmpFor_lt (p : Nat) : tmpFor p < 16 := by unfold tmpFor; split <;> decide
theorem tmpFor_ne4 (p : Nat) : tmpFor p ≠ 4 := by unfold tmpFor; split <;> decide
theorem tmpFor_ne (p : Nat) : tmpFor p ≠ p := by unfold tmpFor; split <;> omega

theorem FlagsOk.of_fl {s s' : S} {m m' : X} (h : FlagsOk s m) (hcc : s'.cc = s.cc) (hv : s'.v = s.v)
    (fl : Fl m' = Fl m) : FlagsOk s' m' := by
  simp only [Fl, Prod.mk.injEq] at fl
  obtain ⟨z, sf, -, of⟩ := fl
  exact ⟨fun c hc => by rw [z, sf, of]; exact h.1 c (hcc ▸ hc), fun b hb => by rw [of]; exact h.2 b (hv ▸ hb)⟩

/-- What a store template leaves. -/
def StoreOut (a v : UInt64) (W : Nat) (m m' : X) : Prop :=
  m'.reg = m.reg ∧ Fl m' = Fl m ∧ ∃ M, Junk m M ∧ m'.mem = writeN M a v W

/-! ## `setcar`, `setcdr`, `obj-set` -/

theorem seg_setAt {d r : Nat} (hd : okReg d) (hr : okReg r) {off : Int} (h1 : -2^31 ≤ off)
    (h2 : off < 2^31) :
    Seg (setAt d r off) (fun m m' => StackOk m → Readable m (vget m d + wOfInt off) 8 →
      StoreOut (vget m d + wOfInt off) (vget m r) 8 m m') := by
  cases hpd : phys d with
  | some pd =>
    cases hpr : phys r with
    | some ps =>
      simp only [setAt, hpd, hpr]
      refine (seg_storeM (phys_lt hpd) (phys_lt hpr) h1 h2).mono ?_
      rintro m m' ⟨rg, fl, mem⟩ _ _
      rw [vget_phys hpd, vget_phys hpr]
      exact ⟨rg, fl, _, junk0 m, mem⟩
    | none =>
      simp only [setAt, hpd, hpr]
      have ht := tmpFor_lt pd
      have S := seg_st1 (x := r) (seg_storeM (phys_lt hpd) ht (off := off) h1 h2) ht (tmpFor_ne4 pd)
        (phys_ne hpd).1 (tmpFor_ne4 pd)
      refine (S.cast (by simp only [List.append_assoc])).mono ?_
      rintro m m' H hso hrd
      rw [vget_phys hpd] at hrd ⊢
      have e1 : upd m.reg (tmpFor pd) (vget m r) pd = m.reg pd := by rw [upd_ne (Ne.symm (tmpFor_ne pd))]
      obtain ⟨rg, fl, mem⟩ := H (fun _ => (hso r (phys_none hr hpr)).1) (by rw [e1]; exact hrd.clear8)
      rw [e1, upd_eq] at mem
      exact ⟨rg, fl, _, junk1 m _, mem⟩
  | none =>
    cases hpr : phys r with
    | some ps =>
      simp only [setAt, hpd, hpr]
      have ht := tmpFor_lt ps
      have S := seg_st1 (x := d) (seg_storeM ht (phys_lt hpr) (off := off) h1 h2) ht (tmpFor_ne4 ps)
        (tmpFor_ne4 ps) (phys_ne hpr).1
      refine (S.cast (by simp only [List.append_assoc])).mono ?_
      rintro m m' H hso hrd
      rw [vget_phys hpr]
      have e1 : upd m.reg (tmpFor ps) (vget m d) ps = m.reg ps := by rw [upd_ne (Ne.symm (tmpFor_ne ps))]
      obtain ⟨rg, fl, mem⟩ := H (fun _ => (hso d (phys_none hd hpd)).1) (by rw [upd_eq]; exact hrd.clear8)
      rw [e1, upd_eq] at mem
      exact ⟨rg, fl, _, junk1 m _, mem⟩
    | none =>
      simp only [setAt, hpd, hpr]
      have S := seg_stD (seg_storeM (base := 0) (s := 13) (by decide) (by decide) (off := off) h1 h2) hpd hpr
        (phys_none hd hpd) (phys_none hr hpr)
      refine (S.cast (by simp only [List.append_assoc])).mono ?_
      rintro m m' H hso hrd
      obtain ⟨rg, fl, mem⟩ := H hso hrd.clear8 hrd.clear16
      exact ⟨rg, fl, _, junk2 m _ _, mem⟩

theorem setAt_impl {o : Op} {d r : Nat} {off : Int} (hd : okReg d) (hr : okReg r)
    (h1 : -2^31 ≤ off) (h2 : off < 2^31) (he : emit o = setAt d r off)
    (hs : ∀ s, step s o = .next { s with mem := write64 s.mem (s.reg d + wOfInt off) (s.reg r) })
    (hrw : ∀ s, reads s o ++ writes s o = [(s.reg d + wOfInt off, 8)]) : ImplW (fun _ => false) o := by
  unfold ImplW; rw [he]
  refine (seg_setAt hd hr h1 h2).mono ?_
  rintro m m' H s s' hst hrep hmem hso hrd
  rw [hs, Res.next.injEq] at hst; subst hst
  have vd : vget m d = s.reg d := hrep.1 d hd rfl
  have vr : vget m r = s.reg r := hrep.1 r hr rfl
  have hR : Readable m (s.reg d + wOfInt off) 8 :=
    hrd (s.reg d + wOfInt off, 8) (by rw [hrw]; exact List.mem_singleton.mpr rfl)
  rw [vd, vr] at H
  obtain ⟨rg, fl, M, hj, mem⟩ := H hso hR
  obtain ⟨a, b, c⟩ := store_finish (k := fun _ => false)
    (s' := { s with mem := write64 s.mem (s.reg d + wOfInt off) (s.reg r) }) hrep hmem hso hR
    (fun q _ => by rw [rg]) hj mem rfl rfl
  exact ⟨a, hrep.2.of_fl rfl rfl fl, b, c⟩

theorem setcar_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : ImplW (fun _ => false) (.setcar d r) := by
  have e : ∀ a : UInt64, a + wOfInt (-1) = a - 1 := fun a => by
    rw [show wOfInt (-1) = -1 from by decide, ← UInt64.sub_eq_add_neg]
  exact setAt_impl (off := -1) hd hr (by decide) (by decide) rfl
    (fun s => by rw [e]; rfl) (fun s => by rw [e]; rfl)

theorem setcdr_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : ImplW (fun _ => false) (.setcdr d r) :=
  setAt_impl (off := 7) hd hr (by decide) (by decide) rfl (fun _ => rfl) (fun _ => rfl)

theorem objSet_impl {o r idx : Nat} (ho : okReg o) (hr : okReg r) (hi : idx < 256) :
    ImplW (fun _ => false) (.objSet o idx r) := by
  have e : wOfInt ((8 * idx + 7 : Nat) : Int) = UInt64.ofNat (8 * idx + 7) := wOfInt_natCast _
  exact setAt_impl (off := ((8 * idx + 7 : Nat) : Int)) ho hr (by omega) (by omega) rfl
    (fun s => by rw [e]; rfl) (fun s => by rw [e]; rfl)

/-! ## `store` -/

theorem seg_storeT {a v w : Nat} (ha : okReg a) (hv : okReg v) (hw : w < 4) :
    Seg (storeT a v w) (fun m m' => StackOk m → Readable m (vget m a) (2 ^ w) →
      StoreOut (vget m a) (vget m v) (2 ^ w) m m') := by
  have h13 : R16 13 := by decide
  have h0 : R16 0 := by decide
  cases hpa : phys a with
  | some pa =>
    cases hpv : phys v with
    | some ps =>
      simp only [storeT, hpa, hpv, Option.getD_some, reduceCtorEq, ↓reduceIte, List.nil_append,
        List.append_nil]
      refine (seg_storeW (phys_lt hpa) (phys_lt hpv) hw).mono ?_
      rintro m m' ⟨rg, fl, mem⟩ _ _
      rw [vget_phys hpa, vget_phys hpv]
      rw [UInt64.add_zero] at mem
      exact ⟨rg, fl, _, junk0 m, mem⟩
    | none =>
      simp only [storeT, hpa, hpv, Option.getD_some, Option.getD_none, reduceCtorEq, ↓reduceIte,
        List.nil_append, List.append_nil]
      have S := seg_st1 (x := v) (seg_storeW (phys_lt hpa) h13 hw) h13 (by decide) (phys_ne hpa).1
        (by decide)
      refine (S.cast (by simp only [List.append_assoc])).mono ?_
      rintro m m' H hso hrd
      rw [vget_phys hpa] at hrd ⊢
      have e1 : upd m.reg 13 (vget m v) pa = m.reg pa := by rw [upd_ne (phys_ne hpa).2.2]
      obtain ⟨rg, fl, mem⟩ := H (fun _ => (hso v (phys_none hv hpv)).1)
        (by rw [e1, UInt64.add_zero]; exact hrd.clear8)
      rw [e1, upd_eq, UInt64.add_zero] at mem
      exact ⟨rg, fl, _, junk1 m _, mem⟩
  | none =>
    cases hpv : phys v with
    | some ps =>
      have key : ∀ t : Nat, t < 16 → t ≠ 4 → t ≠ ps →
          Seg (ePush t ++ loadV a t ++ eStoreN w t ps ++ ePop t) (fun m m' => StackOk m →
            Readable m (vget m a) (2 ^ w) → StoreOut (vget m a) (vget m v) (2 ^ w) m m') := by
        intro t ht ht4 htp
        have S := seg_st1 (x := a) (seg_storeW ht (phys_lt hpv) hw) ht ht4 ht4 (phys_ne hpv).1
        refine (S.cast (by simp only [List.append_assoc])).mono ?_
        rintro m m' H hso hrd
        rw [vget_phys hpv]
        have e1 : upd m.reg t (vget m a) ps = m.reg ps := by rw [upd_ne (Ne.symm htp)]
        obtain ⟨rg, fl, mem⟩ := H (fun _ => (hso a (phys_none ha hpa)).1)
          (by rw [upd_eq, UInt64.add_zero]; exact hrd.clear8)
        rw [e1, upd_eq, UInt64.add_zero] at mem
        exact ⟨rg, fl, _, junk1 m _, mem⟩
      by_cases hz : ps = 0
      · subst hz
        simp only [storeT, hpa, hpv, Option.getD_some, Option.getD_none, reduceCtorEq, ↓reduceIte,
          List.nil_append, List.append_nil]
        exact key 13 h13 (by decide) (by decide)
      · simp only [storeT, hpa, hpv, Option.getD_some, Option.getD_none, reduceCtorEq, ↓reduceIte,
          List.nil_append, List.append_nil, Option.some.injEq, hz]
        exact key 0 h0 (by decide) (Ne.symm hz)
    | none =>
      simp only [storeT, hpa, hpv, Option.getD_some, Option.getD_none, reduceCtorEq, ↓reduceIte,
        List.nil_append, List.append_nil]
      have S := seg_stD' (a := a) (seg_storeW h0 h13 hw) hpv (phys_none hv hpv) (phys_none ha)
      refine (S.cast (by simp only [List.append_assoc])).mono ?_
      rintro m m' H hso hrd
      have hrd' : Readable m (vget m a + 0) (2 ^ w) := by rw [UInt64.add_zero]; exact hrd
      obtain ⟨rg, fl, mem⟩ := H hso hrd'.clear8 hrd'.clear16
      simp only [UInt64.add_zero] at mem
      exact ⟨rg, fl, _, junk2 m _ _, mem⟩

theorem store_impl {a v w : Nat} (ha : okReg a) (hv : okReg v) (hw : w < 4) :
    ImplW (fun _ => false) (.store a v w) := by
  unfold ImplW
  show Seg (storeT a v w) _
  refine (seg_storeT ha hv hw).mono ?_
  rintro m m' H s s' hst hrep hmem hso hrd
  simp only [step, Res.next.injEq] at hst; subst hst
  have va : vget m a = s.reg a := hrep.1 a ha rfl
  have vv : vget m v = s.reg v := hrep.1 v hv rfl
  have hR : Readable m (s.reg a) (2 ^ w) := hrd (s.reg a, 2 ^ w) (List.mem_singleton.mpr rfl)
  rw [va, vv] at H
  obtain ⟨rg, fl, M, hj, mem⟩ := H hso hR
  obtain ⟨x, y, z⟩ := store_finish (k := fun _ => false)
    (s' := { s with mem := writeN s.mem (s.reg a) (s.reg v) (2 ^ w) }) hrep hmem hso hR
    (fun q _ => by rw [rg]) hj mem rfl rfl
  exact ⟨x, hrep.2.of_fl rfl rfl fl, y, z⟩

/-! ## `aset` -/

theorem Junk.push8 {m : X} {M : Nat → UInt8} (h : Junk m M) (w : UInt64) :
    Junk m (write64 M (m.reg 4 - 8) w) :=
  fun x hx => (write64_other _ _ _ x (push_room _ _ hx)).trans (h x hx)

theorem Junk.push16 {m : X} {M : Nat → UInt8} (h : Junk m M) (w : UInt64) :
    Junk m (write64 M (m.reg 4 - 16) w) :=
  fun x hx => (write64_other _ _ _ x (by omega)).trans (h x hx)

theorem StackW.junk {m m3 : X} (h : StackW m m3) : Junk m m3.mem := by
  rcases h with h | ⟨w, h⟩ | ⟨w1, w2, h⟩ <;> rw [h]
  · exact junk0 m
  · exact junk1 m w
  · exact junk2 m w1 w2

/-- A vreg reads the same when only the words below RSP changed and its register did not. -/
theorem vget_junk {m m2 : X} (hso : StackOk m) (h5 : m2.reg 5 = m.reg 5) (hj : Junk m m2.mem) {v : Nat}
    (hv : okReg v) (hr : ∀ p, phys v = some p → m2.reg p = m.reg p) : vget m2 v = vget m v := by
  cases h : phys v with
  | some p => rw [vget_phys h, vget_phys h]; exact hr p h
  | none =>
    rw [vget_spill h, vget_spill h]
    have e : vslot m2 v = vslot m v := by unfold vslot; rw [h5]
    rw [e]
    exact read64_agree fun i hi => hj _ (slot_far (hso v (phys_none hv h)).1 (hso v (phys_none hv h)).2 i hi)

/-- The store of a vreg to `[B + off]`; a spilled value through the pushed temporary `t`. -/
theorem seg_stV {B t v : Nat} (hB : B < 16) (hB4 : B ≠ 4) (ht : t < 16) (ht4 : t ≠ 4) (hBt : B ≠ t)
    {off : Int} (h1 : -2^31 ≤ off) (h2 : off < 2^31) :
    Seg (match phys v with
      | some ps => eStoreM B ps off
      | none => ePush t ++ loadV v t ++ eStoreM B t off ++ ePop t)
      (fun m2 m3 => (phys v = none → Dj (m2.reg 4 - 8) (vslot m2 v)) →
        Clear (m2.reg B + wOfInt off) 8 (m2.reg 4 - 8) →
        m3.reg = m2.reg ∧ ∃ M, (M = m2.mem ∨ ∃ w, M = write64 m2.mem (m2.reg 4 - 8) w) ∧
          m3.mem = writeN M (m2.reg B + wOfInt off) (vget m2 v) 8) := by
  split
  · rename_i ps hps
    refine (seg_storeM hB (phys_lt hps) h1 h2).mono ?_
    rintro m m' ⟨rg, -, mem⟩ _ _
    rw [vget_phys hps]; exact ⟨rg, _, .inl rfl, mem⟩
  · rename_i hps
    have S := seg_st1 (x := v) (seg_storeM hB ht (off := off) h1 h2) ht ht4 hB4 ht4
    refine (S.cast (by simp only [List.append_assoc])).mono ?_
    rintro m m' H hdj hcl
    have e1 : upd m.reg t (vget m v) B = m.reg B := by rw [upd_ne hBt]
    obtain ⟨rg, -, mem⟩ := H hdj (by rw [e1]; exact hcl)
    rw [e1, upd_eq] at mem
    exact ⟨rg, _, .inr ⟨_, rfl⟩, mem⟩

/-- `add r13, Vo`; a spilled object through a pushed RAX. -/
theorem seg_asetAdd {o : Nat} :
    Seg (match phys o with
      | some po => eAlu Alu.add.opc 13 po
      | none => ePush 0 ++ loadV o 0 ++ eAlu Alu.add.opc 13 0 ++ ePop 0)
      (fun m1 m2 => (phys o = none → Dj (m1.reg 4 - 8) (vslot m1 o)) →
        m2.reg = upd m1.reg 13 (m1.reg 13 + vget m1 o) ∧
        (m2.mem = m1.mem ∨ ∃ w, m2.mem = write64 m1.mem (m1.reg 4 - 8) w)) := by
  have h13 : R16 13 := by decide
  have h0 : R16 0 := by decide
  split
  · rename_i po hpo
    refine (seg_alu (op := .add) (by decide) h13 (phys_lt hpo)).mono ?_
    rintro m m' h _
    rw [vget_phys hpo]
    exact ⟨by rw [h]; rfl, .inl (by rw [h]; rfl)⟩
  · rename_i hpo
    have S := seg_wrap1 (x := o) h0 (by decide) (seg_alu (op := .add) (by decide) h13 h0)
    refine (S.cast (by simp only [List.append_assoc])).mono ?_
    rintro m m' H hdj
    obtain ⟨mB, mC, rB, memB, -, hC, rD, memD, -⟩ := H hdj
    have rC : mC.reg = upd mB.reg 13 (mB.reg 13 + mB.reg 0) := by rw [hC]; rfl
    have memC : mC.mem = mB.mem := by rw [hC]; rfl
    have c4 : mC.reg 4 = m.reg 4 - 8 := by rw [rC, upd_ne (by decide), rB, upd_ne (by decide), upd_eq]
    have b13 : mB.reg 13 = m.reg 13 := by rw [rB, upd_ne (by decide), upd_ne (by decide)]
    have b0 : mB.reg 0 = vget m o := by rw [rB, upd_eq]
    refine ⟨?_, .inr ⟨m.reg 0, by rw [memD, memC, memB]⟩⟩
    rw [rD, c4, memC, memB, read64_write64, UInt64.sub_add_cancel, rC, b13, b0, rB]
    funext q
    by_cases q0 : q = 0
    · subst q0; rw [upd_eq, upd_ne (by decide)]
    · rw [upd_ne q0]
      by_cases q4 : q = 4
      · subst q4; rw [upd_eq, upd_ne (by decide)]
      · rw [upd_ne q4]
        by_cases q13 : q = 13
        · subst q13; rw [upd_eq, upd_eq]
        · rw [upd_ne q13, upd_ne q13, upd_ne q0, upd_ne q4]

/-- The object or the value in RAX: the address in R13. -/
theorem seg_asetNew {o i v : Nat} (ho : okReg o) (hi : okReg i) (hv : okReg v) :
    Seg (ePush 13 ++ loadV i 13 ++ eShImm Sh.shl.ext 13 2 ++
        (match phys o with
         | some po => eAlu Alu.add.opc 13 po
         | none => ePush 0 ++ loadV o 0 ++ eAlu Alu.add.opc 13 0 ++ ePop 0) ++
        (match phys v with
         | some ps => eStoreM 13 ps 7
         | none => ePush 0 ++ loadV v 0 ++ eStoreM 13 0 7 ++ ePop 0) ++ ePop 13)
      (fun m m' => StackOk m → Readable m (vget m o + (vget m i <<< 2) + 7) 8 →
        m'.reg = m.reg ∧ ∃ M, Junk m M ∧
          m'.mem = writeN M (vget m o + (vget m i <<< 2) + 7) (vget m v) 8) := by
  have h13 : R16 13 := by decide
  have h0 : R16 0 := by decide
  have S := seg_wrap1 (x := i) h13 (by decide)
    (((seg_shImm .shl h13 (by decide : 2 < 256)).seq (seg_asetAdd (o := o))).seq
      (seg_stV (B := 13) (t := 0) (v := v) h13 (by decide) h0 (by decide) (by decide) (off := 7)
        (by decide) (by decide)))
  refine (S.cast (by simp only [List.append_assoc])).mono ?_
  rintro m m' H hso hrd
  obtain ⟨mB, m3, rB, memB, -, ⟨m2, ⟨m1, ⟨r1, mem1⟩, hAdd⟩, hSt⟩, rD, memD, -⟩ :=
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
  have vv : vget m2 v = vget m v := vget_junk hso m2_5 j2.1 hv fun p hp => by
    rw [r2', upd_ne (phys_ne hp).2.2, upd_ne (phys_ne hp).1]
  have ea : m2.reg 13 + wOfInt 7 = vget m o + (vget m i <<< 2) + 7 := by
    rw [r2', upd_eq, show wOfInt 7 = 7 from by decide, UInt64.add_comm (vget m i <<< 2)]
  obtain ⟨r3, M, hM, mem3⟩ := hSt
    (fun hp => by
      have e : vslot m2 v = vslot m v := by unfold vslot; rw [m2_5]
      rw [m2_4, sub8_8, e]; exact (hso v (phys_none hv hp)).2)
    (by rw [ea, m2_4, sub8_8]; exact hrd.clear16)
  rw [ea, vv] at mem3
  have jM : Junk m M ∧ read64 M (m.reg 4 - 8) = m.reg 13 := by
    rcases hM with e | ⟨w, e⟩ <;> rw [e]
    · exact j2
    · rw [m2_4, sub8_8]; exact ⟨j2.1.push16 w, by rw [read64_write64_dj _ _ (dj_16_8 _)]; exact j2.2⟩
  have m3_4 : m3.reg 4 = m.reg 4 - 8 := by rw [r3, m2_4]
  refine ⟨?_, M, jM.1, by rw [memD, mem3]⟩
  rw [rD, m3_4, mem3, read64_writeN _ _ hrd.clear8, jM.2, UInt64.sub_add_cancel, r3, r2']
  funext q
  by_cases q13 : q = 13
  · subst q13; rw [upd_eq]
  · rw [upd_ne q13]
    by_cases q4 : q = 4
    · subst q4; rw [upd_eq]
    · rw [upd_ne q4, upd_ne q13, upd_ne q4]

/-- Neither in RAX: the address in RAX (which is lost), as `:aref`. -/
theorem seg_asetOld {o i v : Nat} (ho : okReg o) (hv : okReg v) (hno : phys o ≠ some 0)
    (hnv : phys v ≠ some 0) :
    Seg ((match phys i with
        | some q => eMovRR 0 q
        | none => loadV i 0) ++ eShImm Sh.shl.ext 0 2 ++
      (match phys o with
        | some po => eAlu Alu.add.opc 0 po
        | none => ePush 13 ++ loadV o 13 ++ eAlu Alu.add.opc 0 13 ++ ePop 13) ++
      (match phys v with
        | some ps => eStoreM 0 ps 7
        | none => ePush 13 ++ loadV v 13 ++ eStoreM 0 13 7 ++ ePop 13))
      (fun m m4 => StackOk m → Readable m (vget m o + (vget m i <<< 2) + 7) 8 →
        (∀ q, q ≠ 0 → m4.reg q = m.reg q) ∧ ∃ M, Junk m M ∧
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
  refine (((s1.seq (seg_shImm .shl h0 (by decide))).seq s3).seq
    (seg_stV (B := 0) (t := 13) (v := v) h0 (by decide) h13 (by decide) (by decide) (off := 7)
      (by decide) (by decide))).mono ?_
  rintro m m4 ⟨m3, ⟨m2, ⟨m1, ⟨r1, mem1, -⟩, r2, mem2⟩, h3⟩, h4⟩ hst hrd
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
  have vv : vget m3 v = vget m v := vget_junk hst m3_5 w3'.junk hv fun p hp => by
    rw [r3', upd_ne fun e => hnv (by rw [hp, e])]
  have ea : m3.reg 0 + wOfInt 7 = vget m o + (vget m i <<< 2) + 7 := by
    rw [r3', upd_eq, show wOfInt 7 = 7 from by decide]
  obtain ⟨r4, M, hM, mem4⟩ := h4
    (fun hp => by
      have e : vslot m3 v = vslot m v := by unfold vslot; rw [m3_5]
      rw [m3_4, e]; exact (hst v (phys_none hv hp)).1)
    (by rw [ea, m3_4]; exact hrd.clear8)
  rw [ea, vv] at mem4
  have jM : Junk m M := by
    rcases hM with e | ⟨w, e⟩ <;> rw [e]
    · exact w3'.junk
    · rw [m3_4]; exact w3'.junk.push8 w
  exact ⟨fun q hq => by rw [r4, r3', upd_ne hq], M, jM, mem4⟩

/-- `:aset` loses VR, unless the object or the value is VR (the R13 arm). -/
def kaset (o v : Nat) : Nat → Bool := fun x => x == 16 && o != 16 && v != 16

theorem aset_impl {o i v : Nat} (ho : okReg o) (hi : okReg i) (hv : okReg v) :
    ImplW (kaset o v) (.aset o i v) := by
  unfold ImplW
  show Seg (asetT o i v) _
  unfold asetT
  by_cases hc : phys o = some 0 ∨ phys v = some 0
  · rw [if_pos hc]
    refine (seg_asetNew ho hi hv).mono ?_
    rintro m m' H s s' hst hrep hmem hso hrd
    simp only [step, Res.next.injEq] at hst; subst hst
    rw [hrep.1 o ho rfl, hrep.1 i hi rfl, hrep.1 v hv rfl] at H
    have hR : Readable m (s.reg o + (s.reg i <<< 2) + 7) 8 :=
      hrd (s.reg o + (s.reg i <<< 2) + 7, 8) (List.mem_singleton.mpr rfl)
    obtain ⟨rg, M, hj, mem⟩ := H hso hR
    obtain ⟨a, b, c⟩ := store_finish (k := kaset o v)
      (s' := ({ s with mem := write64 s.mem (s.reg o + (s.reg i <<< 2) + 7) (s.reg v) }).clobber)
      hrep hmem hso hR (fun q _ => by rw [rg]) hj mem rfl rfl
    exact ⟨a, ⟨fun c hc => by simp [S.clobber] at hc, fun v hv' => by simp [S.clobber] at hv'⟩, b, c⟩
  · rw [if_neg hc]
    have hno : phys o ≠ some 0 := fun h => hc (.inl h)
    have hnv : phys v ≠ some 0 := fun h => hc (.inr h)
    have ho16 : o ≠ 16 := fun e => hno (by rw [e]; rfl)
    have hv16 : v ≠ 16 := fun e => hnv (by rw [e]; rfl)
    refine (seg_asetOld (i := i) ho hv hno hnv).mono ?_
    rintro m m' H s s' hst hrep hmem hso hrd
    simp only [step, Res.next.injEq] at hst; subst hst
    rw [hrep.1 o ho rfl, hrep.1 i hi rfl, hrep.1 v hv rfl] at H
    have hR : Readable m (s.reg o + (s.reg i <<< 2) + 7) 8 :=
      hrd (s.reg o + (s.reg i <<< 2) + 7, 8) (List.mem_singleton.mpr rfl)
    obtain ⟨rg, M, hj, mem⟩ := H hso hR
    obtain ⟨a, b, c⟩ := store_finish (k := kaset o v)
      (s' := ({ s with mem := write64 s.mem (s.reg o + (s.reg i <<< 2) + 7) (s.reg v) }).clobber)
      hrep hmem hso hR
      (fun q hq => by
        by_cases q0 : q = 0
        · exact absurd (hq q0) (by simp [kaset, ho16, hv16])
        · exact rg q q0) hj mem rfl rfl
    exact ⟨a, ⟨fun c hc => by simp [S.clobber] at hc, fun v hv' => by simp [S.clobber] at hv'⟩, b, c⟩

end Mvmproof
