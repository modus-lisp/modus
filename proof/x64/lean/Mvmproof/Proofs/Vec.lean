import Mvmproof.Proofs.Alloc
import Mvmproof.Proofs.MulDiv
import Mvmproof.Proofs.Branch

/-!
# Vectors with a run-time count: `alloc-array alloc-string alloc-u8 alloc-f32`

The only slice template with a loop (`emit-zero-word-range`).  It ends because the count fits
the header and the object ends below 2^64, which is the spec's domain (`step`).
-/
namespace Mvmproof
variable [Gca]

/-! ## The size and header words -/

theorem and_m16 (x : UInt64) : (x &&& 0xFFFFFFFFFFFFFFF0).toNat = 16 * (x.toNat / 16) := by
  have hx := toNat_lt64 x
  rw [UInt64.toNat_and]
  have e : (0xFFFFFFFFFFFFFFF0 : UInt64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  have e2 : 16 * (x.toNat / 16) = (x.toNat >>> 4) <<< 4 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  rw [e, e2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight]
  by_cases h : 4 ≤ i
  · rw [show 4 + (i - 4) = i by omega]
    by_cases h' : i - 4 < 60
    · simp [h, h']
    · have : x.toNat.testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (show 2 ^ 64 ≤ 2 ^ i from Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]
  · simp [h]

theorem shl_val (x : UInt64) {k : Nat} (hk : k < 64) (h : x.toNat * 2 ^ k < 2 ^ 64) :
    (Sh.val .shl x (UInt8.ofNat k).toUInt64).toNat = x.toNat * 2 ^ k := by
  show (x <<< ((UInt8.ofNat k).toUInt64 &&& 63)).toNat = _
  rw [count_ok k hk, UInt64.toNat_shiftLeft]
  have : k.toUInt64.toNat = k := by show (UInt64.ofNat k).toNat = k; rw [UInt64.toNat_ofNat']; omega
  rw [this, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem add_val (x : UInt64) {k : Nat} (hk : k < 2 ^ 31) (h : x.toNat + k < 2 ^ 64) :
    (Alu.val .add x (wOfInt (k : Int))).toNat = x.toNat + k := by
  show (x + wOfInt (k : Int)).toNat = _
  rw [wOfInt_natCast, UInt64.toNat_add, UInt64.toNat_ofNat']; omega

/-- What `vecSizeT` leaves in RAX. -/
def vecSizeW : Vec → UInt64 → UInt64
  | .array, c | .string, c => Alu.val .and (Alu.val .add (Sh.val .shl (Alu.val .add c (wOfInt (2 : Nat))) (UInt8.ofNat 3).toUInt64) (wOfInt (15 : Nat))) (wOfInt (-16))
  | .u8, c => Alu.val .and (Alu.val .add (Alu.val .add c (wOfInt (16 : Nat))) (wOfInt (15 : Nat))) (wOfInt (-16))
  | .f32, c => Alu.val .and (Alu.val .add (Alu.val .add (Sh.val .shl c (UInt8.ofNat 2).toUInt64) (wOfInt (16 : Nat))) (wOfInt (15 : Nat))) (wOfInt (-16))

theorem vecSizeW_eq (k : Vec) {c : UInt64} (h : c.toNat < 2 ^ 56) :
    vecSizeW k c = UInt64.ofNat (k.bytes c.toNat) := by
  have m16 : wOfInt (-16) = 0xFFFFFFFFFFFFFFF0 := by decide
  apply UInt64.toNat_inj.mp
  have hb : (UInt64.ofNat (k.bytes c.toNat)).toNat = k.bytes c.toNat := by
    rw [UInt64.toNat_ofNat']
    unfold Vec.bytes Vec.esize; cases k <;> simp only [] <;> omega
  rw [hb]
  cases k <;> simp only [vecSizeW, m16, Vec.bytes, Vec.esize] <;>
    (show (_ &&& (0xFFFFFFFFFFFFFFF0 : UInt64)).toNat = _) <;> rw [and_m16]
  · have a := add_val c (k := 2) (by decide) (by omega)
    have b := shl_val (Alu.val .add c (wOfInt (2 : Nat))) (k := 3) (by decide) (by rw [a]; omega)
    rw [add_val _ (by decide) (by rw [b, a]; omega), b, a]; omega
  · have a := add_val c (k := 2) (by decide) (by omega)
    have b := shl_val (Alu.val .add c (wOfInt (2 : Nat))) (k := 3) (by decide) (by rw [a]; omega)
    rw [add_val _ (by decide) (by rw [b, a]; omega), b, a]; omega
  · have a := add_val c (k := 16) (by decide) (by omega)
    rw [add_val _ (by decide) (by rw [a]; omega), a]; omega
  · have b := shl_val c (k := 2) (by decide) (by omega)
    have a := add_val (Sh.val .shl c (UInt8.ofNat 2).toUInt64) (k := 16) (by decide) (by rw [b]; omega)
    rw [add_val _ (by decide) (by rw [a, b]; omega), a, b]; omega

theorem vecHeader_eq (k : Vec) {c : UInt64} (h : c.toNat < 2 ^ 56) :
    Alu.val .or (Sh.val .shl c (UInt8.ofNat 8).toUInt64) (wOfInt k.subtag) = objHeader c.toNat k.subtag := by
  apply UInt64.toNat_inj.mp
  have hs : k.subtag < 2 ^ 8 := by cases k <;> decide
  show ((_ : UInt64) ||| _).toNat = _
  rw [UInt64.toNat_or, shl_val c (by decide) (by omega), wOfInt_natCast, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hs, Nat.shiftLeft_eq,
    objHeader, UInt64.toNat_ofNat']
  omega

/-! ## Straight-line pieces -/
theorem seg_movRax {v : Nat} : Seg (movRax v) (fun m m1 => Upd 0 (vget m v) m m1) := by
  unfold movRax
  split
  · rename_i q hq
    refine (seg_movRR (by decide) (phys_lt hq)).mono fun m m1 h => ?_
    rw [vget_phys hq]
    exact ⟨by rw [h], by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩
  · rename_i hq
    refine (seg_load (by decide) _).mono fun m m1 h => ?_
    rw [vget_spill hq]
    exact ⟨by rw [h]; rfl, by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩

theorem seg_vecSize (k : Vec) :
    Seg (vecSizeT k) (fun m m' => m'.reg = upd m.reg 0 (vecSizeW k (m.reg 0)) ∧ m'.mem = m.mem) := by
  have A : ∀ i : Nat, i < 2 ^ 31 → Seg (eAluImm 0 0x05 0 i) (fun m m' =>
      m'.reg = upd m.reg 0 (Alu.val .add (m.reg 0) (wOfInt i)) ∧ m'.mem = m.mem) := fun i hi =>
    seg_aluImm (op := .add) (by decide) (by decide) (by omega) (by omega)
  have N := seg_aluImm (op := .and) (by decide) (r := 0) (by decide) (imm := -16) (by decide) (by decide)
  have H : ∀ i : Nat, i < 256 → Seg (eShImm 4 0 i) (fun m m' =>
      m'.reg = upd m.reg 0 (Sh.val .shl (m.reg 0) (UInt8.ofNat i).toUInt64) ∧ m'.mem = m.mem) := fun i hi =>
    seg_shImm .shl (by decide) hi
  cases k
  · refine ((((A 2 (by decide)).seq (H 3 (by decide))).seq (A 15 (by decide))).seq N).mono ?_
    rintro m m' ⟨m3, ⟨m2, ⟨m1, ⟨r1, e1⟩, r2, e2⟩, r3, e3⟩, r4, e4⟩
    exact ⟨by simp only [r4, r3, r2, r1, upd_eq, upd_upd]; rfl, by rw [e4, e3, e2, e1]⟩
  · refine ((((A 2 (by decide)).seq (H 3 (by decide))).seq (A 15 (by decide))).seq N).mono ?_
    rintro m m' ⟨m3, ⟨m2, ⟨m1, ⟨r1, e1⟩, r2, e2⟩, r3, e3⟩, r4, e4⟩
    exact ⟨by simp only [r4, r3, r2, r1, upd_eq, upd_upd]; rfl, by rw [e4, e3, e2, e1]⟩
  · refine (((A 16 (by decide)).seq (A 15 (by decide))).seq N).mono ?_
    rintro m m' ⟨m2, ⟨m1, ⟨r1, e1⟩, r2, e2⟩, r4, e4⟩
    exact ⟨by simp only [r4, r2, r1, upd_eq, upd_upd]; rfl, by rw [e4, e2, e1]⟩
  · refine ((((H 2 (by decide)).seq (A 16 (by decide))).seq (A 15 (by decide))).seq N).mono ?_
    rintro m m' ⟨m3, ⟨m2, ⟨m1, ⟨r1, e1⟩, r2, e2⟩, r3, e3⟩, r4, e4⟩
    exact ⟨by simp only [r4, r3, r2, r1, upd_eq, upd_upd]; rfl, by rw [e4, e3, e2, e1]⟩

/-! ## The loop -/

/-- The loop, from `i` zeros done to `k`. -/
theorem reach_zeroLoop {code rest : List UInt8} {base a : Nat} (hb : base ≤ a)
    (hd : code.drop (a - base) = zeroLoopT ++ rest) {p : UInt64} {k : Nat} {M : Nat → UInt8} {g : Nat → UInt64}
    (h2 : g 2 = 0) (hk : p.toNat + 8 * k = (g 12).toNat) :
    ∀ j i, i + j = k → ∀ m : X, m.rip = a → m.reg = upd g 1 (p + UInt64.ofNat (8 * i)) → m.mem = zeroW M p i →
      Reaches code base (fun m' => m'.rip = a + zeroLoopT.length ∧ m'.reg = upd g 1 (g 12) ∧ m'.mem = zeroW M p k) m := by
  have hlen : zeroLoopT.length = 21 := by decide
  have hg := toNat_lt64 (g 12)
  have l1 : (eAlu 0x39 1 12).length = 3 := by decide
  have l2 : (eJccTo 3 12).length = 6 := by decide
  have l3 : (eStoreM 1 2 0).length = 3 := by decide
  have l4 : (eAluImm 0 0x05 1 8).length = 4 := by decide
  simp only [zeroLoopT, List.append_assoc] at hd
  have d2 := drop_at hb hd
  have d3 := drop_at (by omega) d2
  have d4 := drop_at (by omega) d3
  have d5 := drop_at (by omega) d4
  rw [l1] at d2 d3 d4 d5; rw [l2] at d3 d4 d5; rw [l3] at d4 d5; rw [l4] at d5
  -- one compare: to the end, or into the body
  have cmp : ∀ i, i ≤ k → ∀ m : X, m.rip = a → m.reg = upd g 1 (p + UInt64.ofNat (8 * i)) →
      Reaches code base (fun m' => m'.rip = (if i < k then a + 9 else a + 21) ∧ m'.reg = m.reg ∧ m'.mem = m.mem) m := by
    intro i hi m hm hr
    refine (seg_cmp (d := 1) (s := 12) (by decide) (by decide) code _ base a hb hd m hm).trans ?_
    rintro m1 ⟨r1, e1⟩
    rw [show (eAlu Alu.cmp.opc 1 12).length = 3 from l1] at r1
    refine (reach_jcc .ae (off := 12) (by decide) (by decide) (by omega) d2 r1).mono ?_
    rintro m2 e2
    have hcf : m1.cf = decide (i < k) := by
      rw [e1]; show decide (m.reg 1 < m.reg 12) = _
      rw [hr, upd_eq, upd_ne (by decide)]
      refine decide_eq_decide.mpr ?_
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_ofNat']
      omega
    refine ⟨?_, by rw [e2, e1]; rfl, by rw [e2, e1]; rfl⟩
    rw [e2]; show jccTo _ _ _ _ = _
    unfold jccTo
    show (if (!m1.cf) = true then _ else _) = _
    rw [hcf]
    by_cases h : i < k
    · simp [h]
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]; omega
  intro j
  induction j with
  | zero =>
    intro i hi m hm hr he
    have : i = k := by omega
    subst this
    refine (cmp i (Nat.le_refl _) m hm hr).mono ?_
    rintro m1 ⟨r1, g1, e1⟩
    rw [if_neg (Nat.lt_irrefl _)] at r1
    refine ⟨by rw [r1, hlen], ?_, by rw [e1, he]⟩
    rw [g1, hr]; congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
  | succ j ih =>
    intro i hi m hm hr he
    refine (cmp i (by omega) m hm hr).trans ?_
    rintro m1 ⟨r1, g1, e1⟩
    rw [if_pos (by omega)] at r1
    refine (seg_storeM (base := 1) (s := 2) (off := 0) (by decide) (by decide) (by decide) (by decide)
      code _ base (a + 9) (by omega) d3 m1 r1).trans ?_
    rintro m2 ⟨r2, g2, -, e2⟩
    rw [l3] at r2
    refine (seg_aluImm (op := .add) (by decide) (r := 1) (by decide) (imm := 8) (by decide) (by decide)
      code _ base (a + 9 + 3) (by omega) d4 m2 r2).trans ?_
    rintro m3 ⟨r3, g3, e3⟩
    rw [show (eAluImm Alu.add.ext Alu.add.raxOpc 1 8).length = 4 from l4] at r3
    refine (reach_jmp (off := -21) (by decide) (by decide) (by omega) d5 r3).trans ?_
    rintro m4 e4
    refine ih (i + 1) (by omega) m4 (by rw [e4]; show (_ : Int).toNat = _; omega) ?_ ?_
    · rw [e4]; show m3.reg = _
      rw [g3, g2, g1, hr, upd_eq, upd_upd]; congr 1
      show p + _ + wOfInt 8 = _
      rw [show wOfInt 8 = UInt64.ofNat 8 from by decide]
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.reducePow]; omega
    · rw [e4]; show m3.mem = _
      rw [e3, e2, g1, e1, hr, he, upd_eq, upd_ne (by decide), h2, ← write64_eq_writeN,
        show wOfInt 0 = 0 from by decide, UInt64.add_zero]; rfl

theorem segP_zeroLoop : SegP (fun m => m.reg 2 = 0 ∧ ∃ k, (m.reg 1).toNat + 8 * k = (m.reg 12).toNat) zeroLoopT
    (fun m m' => ∀ k, (m.reg 1).toNat + 8 * k = (m.reg 12).toNat →
      m'.reg = upd m.reg 1 (m.reg 12) ∧ m'.mem = zeroW m.mem (m.reg 1) k) := by
  rintro code rest base a hb hd m hm ⟨h2, k, hk⟩
  refine (reach_zeroLoop hb hd h2 hk k 0 (by omega) m hm ?_ rfl).mono ?_
  · rw [show m.reg 1 + UInt64.ofNat (8 * 0) = m.reg 1 from UInt64.add_zero _, upd_self]
  · rintro m' ⟨r, g, e⟩
    refine ⟨r, fun k' hk' => ?_⟩
    have : k' = k := by omega
    subst this; exact ⟨g, e⟩
/-! ## The head: header written, R12 moved -/

/-- The untagged count. -/
def vecCountW (k : Vec) (w : UInt64) : UInt64 := if k.tagged then sarW w 1 else w

theorem vecCountW_toNat (k : Vec) (w : UInt64) : (vecCountW k w).toNat = k.count w := by
  unfold vecCountW Vec.count; split <;> rfl

def vecHdrW (k : Vec) (c : UInt64) : UInt64 :=
  Alu.val .or (Sh.val .shl c (UInt8.ofNat 8).toUInt64) (wOfInt k.subtag)

theorem seg_vecUntag (k : Vec) : Seg (if k.tagged then eShImm 7 0 1 else []) (fun m m' =>
    m'.reg = upd m.reg 0 (vecCountW k (m.reg 0)) ∧ m'.mem = m.mem) := by
  unfold vecCountW
  split
  · refine (seg_shImm .sar (d := 0) (by decide) (n := 1) (by decide)).mono ?_
    rintro m m' ⟨r, e⟩
    exact ⟨by rw [r, sar1], e⟩
  · refine Seg.nil.mono fun m m' h => ?_
    subst h; exact ⟨(upd_self _ _).symm, rfl⟩

theorem seg_vecHead {k : Vec} {n : Nat} (hn : okReg n) :
    Seg (vecHeadT k n) (fun m m' => StackOk m → Readable m (m.reg 12) 8 →
      m'.reg = upd (upd m.reg 0 (m.reg 12)) 12 (m.reg 12 + vecSizeW k (vecCountW k (vget m n))) ∧
      m'.mem = write64 (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 12)) (m.reg 4 - 16) (vecCountW k (vget m n)))
        (m.reg 12) (vecHdrW k (vecCountW k (vget m n)))) := by
  have hs : k.subtag < 2 ^ 8 := by cases k <;> decide
  unfold vecHeadT
  refine ((((((((((seg_push (r := 12) (by decide)).seq (seg_movRax (v := n))).seq (seg_vecUntag k)).seq
    (seg_push (r := 0) (by decide))).seq (seg_shImm .shl (d := 0) (by decide) (n := 8) (by decide))).seq
    (seg_aluImm (op := .or) (by decide) (r := 0) (by decide) (imm := k.subtag) (by omega) (by omega))).seq
    (seg_storeM (base := 12) (s := 0) (off := 0) (by decide) (by decide) (by decide) (by decide))).seq
    (seg_pop (r := 0) (by decide) (by decide))).seq (seg_vecSize k)).seq
    (seg_alu (op := .add) (by decide) (d := 12) (s := 0) (by decide) (by decide))).seq
    (seg_pop (r := 0) (by decide) (by decide)) |>.mono ?_
  rintro m m' ⟨ma, ⟨m9, ⟨m8, ⟨m7, ⟨m6, ⟨m5, ⟨m4, ⟨m3, ⟨m2, ⟨m1, h1, r2, e2, -⟩, r3, e3⟩, h4⟩, r5, e5⟩, r6, e6⟩,
    r7, -, e7⟩, h8⟩, r9, e9⟩, ha⟩, hb⟩ hso hrd
  have r1 : m1.reg = upd m.reg 4 (m.reg 4 - 8) := by rw [h1]
  have e1 : m1.mem = write64 m.mem (m.reg 4 - 8) (m.reg 12) := by rw [h1]
  -- the count, loaded after the push
  have hc : vget m1 n = vget m n := by
    refine vget_junk hso (by rw [r1, upd_ne (by decide)]) (by rw [e1]; exact junk1 m _) hn fun p hp => ?_
    rw [r1, upd_ne (phys_ne hp).1]
  rw [hc] at r2
  generalize vget m n = w at r2 ⊢
  have r3' : m3.reg = upd (upd m.reg 4 (m.reg 4 - 8)) 0 (vecCountW k w) := by
    rw [r3, r2, upd_eq, upd_upd, r1]
  generalize vecCountW k w = c at r3' ⊢
  have s16 : m.reg 4 - 8 - 8 = m.reg 4 - 16 := by
    apply UInt64.toNat_inj.mp; simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow]; omega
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
  have p1 : read64 m7.mem (m.reg 4 - 16) = c := by
    rw [e7', write64_eq_writeN _ (m.reg 12), read64_writeN _ _ hrd.clear16, read64_write64]
  have p2 : read64 m7.mem (m.reg 4 - 8) = m.reg 12 := by
    rw [e7', write64_eq_writeN _ (m.reg 12), read64_writeN _ _ hrd.clear8,
      read64_write64_dj _ _ (dj_16_8 _), read64_write64]
  have r8 : m8.reg = upd (upd m7.reg 4 (m.reg 4 - 8)) 0 c := by
    rw [h8]; show upd (upd _ _ _) _ _ = _; rw [r74, p1, sub16_add8]
  have e8 : m8.mem = m7.mem := by rw [h8]
  have r9' : m9.reg = upd (upd m7.reg 4 (m.reg 4 - 8)) 0 (vecSizeW k c) := by
    rw [r9, r8, upd_eq, upd_upd]
  have r712 : m7.reg 12 = m.reg 12 := by rw [r7, r6', upd_ne (by decide), r412]
  have ra : ma.reg = upd m9.reg 12 (m.reg 12 + vecSizeW k c) := by
    rw [ha]; show upd _ _ (Alu.val .add _ _) = _
    rw [r9', upd_ne (by decide : 12 ≠ 0), upd_ne (by decide : 12 ≠ 4), r712, upd_eq]; rfl
  have ema : ma.mem = m7.mem := by rw [ha]; show m9.mem = _; rw [e9, e8]
  have ra4 : ma.reg 4 = m.reg 4 - 8 := by rw [ra, upd_ne (by decide), r9', upd_ne (by decide), upd_eq]
  constructor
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
  · rw [hb]; show ma.mem = _; rw [ema, e7']

/-! ## The zeros -/

theorem segP_vecZero : SegP (fun m => ∃ k, (m.reg 0 + 8).toNat + 8 * k = (m.reg 12).toNat) vecZeroT
    (fun m m' => ∀ k, (m.reg 0 + 8).toNat + 8 * k = (m.reg 12).toNat →
      (∀ i, i < k → Dj (m.reg 0 + 8 + UInt64.ofNat (8 * i)) (m.reg 4 - 8)) →
      (∀ i, i < k → Dj (m.reg 0 + 8 + UInt64.ofNat (8 * i)) (m.reg 4 - 16)) →
      m'.reg = m.reg ∧
      m'.mem = zeroW (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 1)) (m.reg 4 - 16) (m.reg 2)) (m.reg 0 + 8) k) := by
  have s16 : ∀ r : UInt64, r - 8 - 8 = r - 16 := fun r => by
    apply UInt64.toNat_inj.mp; have := toNat_lt64 r
    simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow]; omega
  -- what the four set-up instructions do
  have pre : Seg (ePush 1 ++ ePush 2 ++ eLea 1 0 8 ++ eAlu 0x31 2 2) (fun m m1 =>
      m1.reg = upd (upd (upd m.reg 4 (m.reg 4 - 16)) 1 (m.reg 0 + 8)) 2 0 ∧
      m1.mem = write64 (write64 m.mem (m.reg 4 - 8) (m.reg 1)) (m.reg 4 - 16) (m.reg 2)) := by
    refine ((((seg_push (r := 1) (by decide)).seq (seg_push (r := 2) (by decide))).seq
      (seg_lea (d := 1) (base := 0) (by decide) (by decide) (off := 8) (by decide) (by decide) (by decide))).seq
      (seg_alu (op := .xor) (by decide) (d := 2) (s := 2) (by decide) (by decide))).mono ?_
    rintro m m4 ⟨m3, ⟨m2, ⟨m1, h1, h2⟩, r3, e3⟩, h4⟩
    have r1 : m1.reg = upd m.reg 4 (m.reg 4 - 8) := by rw [h1]
    have e1 : m1.mem = write64 m.mem (m.reg 4 - 8) (m.reg 1) := by rw [h1]
    have r2 : m2.reg = upd m.reg 4 (m.reg 4 - 16) := by
      rw [h2]; show upd _ _ _ = _; rw [r1, upd_eq, upd_upd, s16]
    have e2 : m2.mem = write64 (write64 m.mem (m.reg 4 - 8) (m.reg 1)) (m.reg 4 - 16) (m.reg 2) := by
      rw [h2]; show write64 _ _ _ = _; rw [r1, upd_eq, upd_ne (by decide), s16, e1]
    refine ⟨?_, by rw [h4]; show m3.mem = _; rw [e3, e2]⟩
    rw [h4]; show upd _ _ (m3.reg 2 ^^^ m3.reg 2) = _
    rw [UInt64.xor_self, r3, r2, upd_ne (by decide : 0 ≠ 4), show wOfInt 8 = 8 from by decide]
  have post := (seg_pop (r := 2) (by decide) (by decide)).seq (seg_pop (r := 1) (by decide) (by decide))
  have at0 : ∀ {m m1 : X}, m1.reg = upd (upd (upd m.reg 4 (m.reg 4 - 16)) 1 (m.reg 0 + 8)) 2 0 →
      m1.reg 2 = 0 ∧ m1.reg 1 = m.reg 0 + 8 ∧ m1.reg 12 = m.reg 12 ∧ m1.reg 4 = m.reg 4 - 16 := fun h => by
    rw [h]; exact ⟨upd_eq _ _ _, by rw [upd_ne (by decide), upd_eq],
      by rw [upd_ne (by decide), upd_ne (by decide), upd_ne (by decide)],
      by rw [upd_ne (by decide), upd_ne (by decide), upd_eq]⟩
  have H := ((pre.toP (fun m => ∃ k, (m.reg 0 + 8).toNat + 8 * k = (m.reg 12).toNat)).seq
    (fun m m1 ⟨k, hk⟩ ⟨r, _⟩ => by
      obtain ⟨a, b, c, _⟩ := at0 r
      exact ⟨a, k, by rw [b, c]; exact hk⟩) segP_zeroLoop).seq (Q := fun _ => True) (fun _ _ _ _ => trivial)
    (post.toP _)
  have hc : (ePush 1 ++ ePush 2 ++ eLea 1 0 8 ++ eAlu 0x31 2 2 ++ zeroLoopT) ++ (ePop 2 ++ ePop 1) = vecZeroT := by
    unfold vecZeroT; simp only [List.append_assoc]
  rw [hc] at H
  refine H.mono ?_
  rintro m m' - ⟨m2, ⟨m1, ⟨r1, e1⟩, hl⟩, m3, h3, h4⟩ k hk d8 d16
  obtain ⟨a2, a1, a12, a4⟩ := at0 r1
  obtain ⟨r2, e2⟩ := hl k (by rw [a1, a12]; exact hk)
  rw [a1, e1] at e2
  have r24 : m2.reg 4 = m.reg 4 - 16 := by rw [r2, upd_ne (by decide), a4]
  have p1 : read64 m2.mem (m.reg 4 - 16) = m.reg 2 := by
    rw [e2, read64_zeroW _ _ _ _ d16, read64_write64]
  have p2 : read64 m2.mem (m.reg 4 - 8) = m.reg 1 := by
    rw [e2, read64_zeroW _ _ _ _ d8, read64_write64_dj _ _ (dj_16_8 _), read64_write64]
  have r3 : m3.reg = upd (upd m2.reg 4 (m.reg 4 - 8)) 2 (m.reg 2) := by
    rw [h3]; show upd (upd _ _ _) _ _ = _; rw [r24, p1, sub16_add8]
  have e3 : m3.mem = m2.mem := by rw [h3]
  constructor
  · rw [h4]; show upd (upd _ _ _) _ _ = _
    rw [e3, r3, upd_ne (by decide : 4 ≠ 2), upd_eq, p2, UInt64.sub_add_cancel]
    funext q
    by_cases q1 : q = 1
    · subst q1; rw [upd_eq]
    by_cases q4 : q = 4
    · subst q4; rw [upd_ne (by decide), upd_eq]
    by_cases q2 : q = 2
    · subst q2; rw [upd_ne (by decide), upd_ne (by decide), upd_eq]
    rw [upd_ne q1, upd_ne q4, upd_ne q2, upd_ne q4, r2, upd_ne q1, r1, upd_ne q2, upd_ne q1, upd_ne q4]
  · rw [h4]; show m3.mem = _; rw [e3, e2]

/-! ## The whole -/

/-- `ImplW` for a template that may not terminate or fault outside the spec's domain. -/
def ImplWP (k : Nat → Bool) (o : Op) : Prop :=
  SegP (fun m => ∃ s s', step s o = .next s' ∧ Rep s m ∧ MemRep s m ∧ StackOk m ∧
      ∀ p ∈ reads s o ++ writes s o, Readable m p.1 p.2) (emit o)
    (fun m m' => ∀ s s', step s o = .next s' → Rep s m → MemRep s m → StackOk m →
      (∀ p ∈ reads s o ++ writes s o, Readable m p.1 p.2) →
      VRep k s' m' ∧ FlagsOk s' m' ∧ Keeps m m' ∧ MemRep s' m')

theorem ImplW.toP {k : Nat → Bool} {o : Op} (h : ImplW k o) : ImplWP k o :=
  (Seg.toP h _).mono fun _ _ _ h => h

theorem Readable.mono {m : X} {a : UInt64} {w w' : Nat} (h : Readable m a w) (hw : w' ≤ w) : Readable m a w' :=
  fun i hi => h i (by omega)

/-- The words below RSP are clear of `W` readable bytes. -/
theorem Readable.dj_sp {m : X} {a : UInt64} {W k : Nat} (h : Readable m a W) (hk : k + 8 ≤ W) (hW : W < 2 ^ 64) :
    Dj (a + UInt64.ofNat k) (m.reg 4 - 8) ∧ Dj (a + UInt64.ofNat k) (m.reg 4 - 16) := by
  have h0 := (h k (by omega)).2
  have h7 := (h (k + 7) (by omega)).2
  have e : k.toUInt64 = UInt64.ofNat k := rfl
  have e7 : (k + 7).toUInt64 = UInt64.ofNat (k + 7) := rfl
  rw [e] at h0; rw [e7] at h7
  have := toNat_lt64 a; have := toNat_lt64 (m.reg 4)
  refine ⟨?_, ?_⟩ <;> constructor <;>
    simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at * <;> omega

theorem seg_storeScratch {d : Nat} (hd : okReg d) : Seg (storeScratch d) (fun m m' => m'.reg = m.reg ∧
    (∀ p, phys d = some p → m'.mem = m.mem) ∧ (phys d = none → m'.mem = write64 m.mem (vslot m d) (m.reg 0))) := by
  cases hpd : phys d with
  | some p =>
    rw [show storeScratch d = [] by simp [storeScratch, phys_some_not_spilled hpd]]
    refine Seg.nil.mono fun m m' h => ?_
    subst h; exact ⟨rfl, fun _ _ => rfl, fun h => by cases h⟩
  | none =>
    rw [show storeScratch d = eStore (spillDisp d) 0 by simp [storeScratch, storeV, phys_none hd hpd, hpd]]
    refine (seg_store (by decide : R16 0) _).mono fun m m' h => ?_
    exact ⟨by rw [h], (by rintro _ h; cases h), fun _ => by rw [h]; rfl⟩

theorem Vec.bytes_bounds (k : Vec) {n : Nat} (hn : n < 2 ^ 56) :
    16 ≤ k.bytes n ∧ k.bytes n % 16 = 0 ∧ k.bytes n < 2 ^ 60 := by
  unfold Vec.bytes Vec.esize; cases k <;> simp only [] <;> omega

/-- Memory after the pushes, the header and (not for a string) the zeros, against the spec's. -/
theorem vec_mem {k : Vec} {s : S} {m : X} {n : Nat} {M : Nat → UInt8} (hn : n < 2 ^ 56) (hso : StackOk m)
    (hmem : MemRep s m) (hj : Junk m M)
    (hR : Readable m (s.reg 17) (if k = .string then 8 else k.bytes n)) :
    (∀ x, Out m x → k.mem M (s.reg 17) n x.toNat = k.mem s.mem (s.reg 17) n x.toNat) ∧
    (∀ v, spilled v = true → read64 (k.mem M (s.reg 17) n) (vslot m v) = read64 m.mem (vslot m v)) := by
  obtain ⟨b1, b2, b3⟩ := k.bytes_bounds hn
  have h0 : ∀ v, spilled v = true → Dj (s.reg 17) (vslot m v) := fun v hv => by
    have := hR.dj (k := 0) (by split <;> omega) (by split <;> omega) hv
    rwa [show s.reg 17 + UInt64.ofNat 0 = s.reg 17 from UInt64.add_zero _] at this
  have hdr : ∀ x, Out m x → write64 M (s.reg 17) (objHeader n k.subtag) x.toNat =
      write64 s.mem (s.reg 17) (objHeader n k.subtag) x.toNat := fun x ho => by
    rw [write64_eq_writeN, write64_eq_writeN]
    exact writeN_congr _ _ _ _ ((hj x ho.2).trans (hmem x ho))
  have hsl : ∀ v, spilled v = true → read64 (write64 M (s.reg 17) (objHeader n k.subtag)) (vslot m v) =
      read64 m.mem (vslot m v) := fun v hv => by
    rw [read64_write64_dj _ _ (h0 v hv)]
    exact read64_agree fun i hi => hj _ (slot_far (hso v hv).1 (hso v hv).2 i hi)
  unfold Vec.mem
  split
  · exact ⟨hdr, hsl⟩
  · rename_i hk
    rw [if_neg hk] at hR
    refine ⟨fun x ho => zeroW_congr _ _ (hdr x ho) _, fun v hv => ?_⟩
    simp only []
    rw [read64_zeroW _ _ _ _ fun i hi => ?_, hsl v hv]
    have := hR.dj (k := 8 * (i + 1)) (by omega) (by omega) hv
    rw [UInt64.add_assoc]
    have q : 8 + UInt64.ofNat (8 * i) = UInt64.ofNat (8 * (i + 1)) := by
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow]; omega
    rwa [q]

/-- The end: RAX holds the object's base, R12 is past it, the memory is the spec's outside
the scratch. -/
theorem seg_vecTail {d : Nat} (hd : okReg d) (hd17 : d ≠ 17) : Seg (eLea (dest d) 0 9 ++ storeScratch d)
    (fun mL m' => ∀ (s s' : S) (m : X) (size : UInt64), Rep s m →
      mL.reg = upd (upd m.reg 0 (s.reg 17)) 12 (s.reg 17 + size) →
      (∀ x, Out m x → mL.mem x.toNat = s'.mem x.toNat) →
      (∀ v, spilled v = true → read64 mL.mem (vslot m v) = read64 m.mem (vslot m v)) →
      s'.reg = upd (upd s.reg d (s.reg 17 + 9)) 17 (s.reg 17 + size) →
      VRep (kalloc true d) s' m' ∧ Keeps m m' ∧ MemRep s' m') := by
  refine ((seg_lea (d := dest d) (base := 0) (off := 9) (dest_lt d) (by decide) (by decide) (by decide)
    (by decide)).seq (seg_storeScratch hd)).mono ?_
  rintro mL m' ⟨mA, ⟨rA, eA⟩, r', e1, e2⟩ s s' m size hrep hL hmem hsl hs'
  have h12 : m.reg 12 = s.reg 17 := hrep.1 17 (by decide) rfl
  have p17 : phys 17 = some 12 := rfl
  have d12 : dest d ≠ 12 := by
    unfold dest; cases hp : phys d with
    | some p => exact fun h => hd17 (phys_inj hp (by rw [p17]; exact congrArg some h.symm))
    | none => exact (by decide : (0 : Nat) ≠ 12)
  have L0 : mL.reg 0 = s.reg 17 := by rw [hL, upd_ne (by decide), upd_eq]
  rw [L0, show wOfInt 9 = 9 from by decide] at rA
  -- the same run with R12 moved last, as `alloc_finish` has it
  refine alloc_finish (c := true) (d := d) (size := size) (w := s.reg 17 + 9) (m := m)
    (m1 := { mL with reg := upd mL.reg 12 (s.reg 17) })
    (m2 := { mL with reg := upd (upd mL.reg 12 (s.reg 17)) (dest d) (s.reg 17 + 9) })
    hd hd17 hrep hmem (fun q hq => ?_) (fun h => by cases h) hsl rfl rfl ?_ (fun p hp => by rw [e1 p hp, eA])
    (fun hp => ?_) hs'
  · show upd mL.reg 12 _ q = _
    rw [hL, upd_upd]
    by_cases q12 : q = 12
    · subst q12; rw [upd_eq, h12]
    · rw [upd_ne q12, upd_ne hq]
  · rw [r', rA]
    show _ = upd (upd (upd mL.reg 12 (s.reg 17)) (dest d) (s.reg 17 + 9)) 12
      (upd (upd mL.reg 12 (s.reg 17)) (dest d) (s.reg 17 + 9) 12 + size)
    funext q
    by_cases q12 : q = 12
    · subst q12
      rw [upd_eq, upd_ne (Ne.symm d12), upd_ne (Ne.symm d12), upd_eq, hL, upd_eq]
    · rw [upd_ne q12]
      by_cases qd : q = dest d
      · subst qd; rw [upd_eq, upd_eq]
      · rw [upd_ne qd, upd_ne qd, upd_ne q12]
  · have d0 : dest d = 0 := by unfold dest; rw [hp]; rfl
    rw [e2 hp, eA, rA]
    show write64 mL.mem (vslot mA d) _ = write64 mL.mem (vslot _ d)
      (upd (upd mL.reg 12 (s.reg 17)) (dest d) (s.reg 17 + 9) 0)
    have : ∀ a b : X, a.reg 5 = b.reg 5 → vslot a d = vslot b d := fun a b h => by unfold vslot; rw [h]
    rw [d0, upd_eq, upd_eq]
    congr 1
    refine this _ _ ?_
    show mA.reg 5 = upd (upd mL.reg 12 (s.reg 17)) 0 (s.reg 17 + 9) 5
    rw [rA, d0, upd_ne (by decide), upd_ne (by decide), upd_ne (by decide)]

theorem allocVec_impl {k : Vec} {d n : Nat} (hd : okReg d) (hd17 : d ≠ 17) (hn : okReg n) :
    ImplWP (kalloc true d) (.allocVec k d n) := by
  unfold ImplWP
  show SegP _ (allocVecT k d n) _
  -- what the spec's step says
  have inv : ∀ s s', step s (.allocVec k d n) = .next s' →
      k.count (s.reg n) < 2 ^ 56 ∧ (s.reg 17).toNat + k.bytes (k.count (s.reg n)) < 2 ^ 64 ∧
      s' = { s.alloc d (s.reg 17 + 9) (k.bytes (k.count (s.reg n))) with
        mem := k.mem s.mem (s.reg 17) (k.count (s.reg n)) } := by
    intro s s' h
    simp only [step] at h
    split at h
    · rename_i hc; cases h; exact ⟨hc.1, hc.2, rfl⟩
    · cases h
  -- the head's result in the spec's terms
  have head : ∀ {m m1 : X} {s s' : S}, step s (.allocVec k d n) = .next s' → Rep s m → StackOk m →
      (∀ p ∈ reads s (.allocVec k d n) ++ writes s (.allocVec k d n), Readable m p.1 p.2) →
      (StackOk m → Readable m (m.reg 12) 8 →
        m1.reg = upd (upd m.reg 0 (m.reg 12)) 12 (m.reg 12 + vecSizeW k (vecCountW k (vget m n))) ∧
        m1.mem = write64 (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 12)) (m.reg 4 - 16) (vecCountW k (vget m n)))
          (m.reg 12) (vecHdrW k (vecCountW k (vget m n)))) →
      Readable m (s.reg 17) (if k = .string then 8 else k.bytes (k.count (s.reg n))) ∧
      m1.reg = upd (upd m.reg 0 (s.reg 17)) 12 (s.reg 17 + UInt64.ofNat (k.bytes (k.count (s.reg n)))) ∧
      ∃ w1 w2, m1.mem = write64 (write64 (write64 m.mem (m.reg 4 - 8) w1) (m.reg 4 - 16) w2) (s.reg 17)
          (objHeader (k.count (s.reg n)) k.subtag) := by
    intro m m1 s s' hst hrep hso hrd h
    obtain ⟨hc, -, -⟩ := inv s s' hst
    have hR := hrd (s.reg 17, if k = .string then 8 else k.bytes (k.count (s.reg n))) (List.mem_singleton.mpr rfl)
    obtain ⟨b1, -, -⟩ := k.bytes_bounds hc
    have h12 : m.reg 12 = s.reg 17 := hrep.1 17 (by decide) rfl
    obtain ⟨r, e⟩ := h hso (by rw [h12]; exact hR.mono (by simp only []; split <;> omega))
    rw [hrep.1 n hn rfl, h12] at r e
    have hc' : (vecCountW k (s.reg n)).toNat < 2 ^ 56 := by rw [vecCountW_toNat]; exact hc
    rw [vecSizeW_eq k hc', vecCountW_toNat] at r
    unfold vecHdrW at e
    rw [vecHeader_eq k hc', vecCountW_toNat] at e
    exact ⟨hR, r, _, _, e⟩
  unfold allocVecT
  rw [List.append_assoc]
  by_cases hk : k = .string
  · rw [if_pos hk, List.append_nil]
    refine ((seg_vecHead (k := k) hn).seq (seg_vecTail hd hd17)).toP _ |>.mono ?_
    rintro m m' - ⟨m1, hA, hT⟩ s s' hst hrep hmem hso hrd
    obtain ⟨hR, r1, w1, w2, e1⟩ := head hst hrep hso hrd hA
    obtain ⟨hc, -, hs'⟩ := inv s s' hst
    obtain ⟨V1, V2⟩ := vec_mem hc hso hmem (junk2 m w1 w2) hR
    have em : m1.mem = k.mem (write64 (write64 m.mem (m.reg 4 - 8) w1) (m.reg 4 - 16) w2) (s.reg 17)
        (k.count (s.reg n)) := by rw [e1]; unfold Vec.mem; rw [if_pos hk]
    obtain ⟨A, B, C⟩ := hT s s' m _ hrep r1 (by rw [em, hs']; exact V1) (by rw [em]; exact V2) (by rw [hs']; rfl)
    exact ⟨A, ⟨fun c hc => by simp [hs', S.alloc, S.clobber] at hc,
      fun v hv' => by simp [hs', S.alloc, S.clobber] at hv'⟩, B, C⟩
  · rw [if_neg hk]
    have count : ∀ {s s' : S}, step s (.allocVec k d n) = .next s' →
        (s.reg 17 + 8).toNat + 8 * (k.bytes (k.count (s.reg n)) / 8 - 1) =
          (s.reg 17 + UInt64.ofNat (k.bytes (k.count (s.reg n)))).toNat := by
      intro s s' hst
      obtain ⟨hc, hv, -⟩ := inv s s' hst
      obtain ⟨b1, b2, b3⟩ := k.bytes_bounds hc
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at *; omega
    refine ((((seg_vecHead (k := k) hn).toP _).seq ?_ segP_vecZero).seq (Q := fun _ => True)
      (fun _ _ _ _ => trivial) ((seg_vecTail hd hd17).toP _)).mono ?_
    · rintro m m1 ⟨s, s', hst, hrep, -, hso, hrd⟩ hA
      obtain ⟨-, r1, -⟩ := head hst hrep hso hrd hA
      refine ⟨k.bytes (k.count (s.reg n)) / 8 - 1, ?_⟩
      rw [r1, upd_ne (by decide : 0 ≠ 12), upd_eq, upd_eq]
      exact count hst
    rintro m m' - ⟨m2, ⟨m1, hA, hZ⟩, hT⟩ s s' hst hrep hmem hso hrd
    obtain ⟨hR, r1, w1, w2, e1⟩ := head hst hrep hso hrd hA
    obtain ⟨hc, hv, hs'⟩ := inv s s' hst
    obtain ⟨b1, b2, b3⟩ := k.bytes_bounds hc
    have a0 : m1.reg 0 = s.reg 17 := by rw [r1, upd_ne (by decide), upd_eq]
    have a12 : m1.reg 12 = s.reg 17 + UInt64.ofNat (k.bytes (k.count (s.reg n))) := by rw [r1, upd_eq]
    have a4 : m1.reg 4 = m.reg 4 := by rw [r1, upd_ne (by decide), upd_ne (by decide)]
    have hR' := hR; rw [if_neg hk] at hR'
    have dj : ∀ i, i < k.bytes (k.count (s.reg n)) / 8 - 1 →
        Dj (s.reg 17 + 8 + UInt64.ofNat (8 * i)) (m.reg 4 - 8) ∧
        Dj (s.reg 17 + 8 + UInt64.ofNat (8 * i)) (m.reg 4 - 16) := fun i hi => by
      have := hR'.dj_sp (k := 8 * (i + 1)) (by omega) (by omega)
      rw [UInt64.add_assoc]
      have q : 8 + UInt64.ofNat (8 * i) = UInt64.ofNat (8 * (i + 1)) := by
        apply UInt64.toNat_inj.mp
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow]; omega
      rwa [q]
    obtain ⟨r2, e2⟩ := hZ (k.bytes (k.count (s.reg n)) / 8 - 1) (by rw [a0, a12]; exact count hst)
      (by rw [a0, a4]; exact fun i hi => (dj i hi).1) (by rw [a0, a4]; exact fun i hi => (dj i hi).2)
    -- the two later pushes, seen as written before the header
    have hd0 := hR'.dj_sp (k := 0) (by omega) (by omega)
    rw [show s.reg 17 + UInt64.ofNat 0 = s.reg 17 from UInt64.add_zero _] at hd0
    have em : m2.mem = k.mem (write64 (write64 (write64 (write64 m.mem (m.reg 4 - 8) w1) (m.reg 4 - 16) w2)
        (m.reg 4 - 8) (m1.reg 1)) (m.reg 4 - 16) (m1.reg 2)) (s.reg 17) (k.count (s.reg n)) := by
      rw [e2, a0, a4, e1, write64_comm _ _ _ hd0.1, write64_comm _ _ _ hd0.2]
      unfold Vec.mem; rw [if_neg hk]
    obtain ⟨V1, V2⟩ := vec_mem hc hso hmem (((junk2 m w1 w2).push8 (m1.reg 1)).push16 (m1.reg 2)) hR
    obtain ⟨A, B, C⟩ := hT s s' m _ hrep (by rw [r2, r1]) (by rw [em, hs']; exact V1) (by rw [em]; exact V2)
      (by rw [hs']; rfl)
    exact ⟨A, ⟨fun c hc => by simp [hs', S.alloc, S.clobber] at hc,
      fun v hv' => by simp [hs', S.alloc, S.clobber] at hv'⟩, B, C⟩

end Mvmproof
