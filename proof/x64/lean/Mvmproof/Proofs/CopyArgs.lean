import Mvmproof.Proofs.Yield
import Mvmproof.Proofs.Tls

/-!
# COPY-OVERFLOW-ARGS (`trap #x0530`)

An `&rest` function with more arguments than the four in registers copies the caller's pushed
words to its slots from 4 on: as many as the nargs dword says, capped at 121, none when it is
under 5.  The template is a loop (`copyArgsT`): RAX counts down, RDX walks the caller's words
and R8 the slots, RCX carries each word.  The run is an induction on the count left.
-/
namespace Mvmproof
variable [Gca]

/-! ## 32-bit flags -/

theorem sgn32_eq (x : UInt32) : sgn32 x = decide (2 ^ 31 ≤ x.toNat) := by
  unfold sgn32
  have h : (x >>> 31).toNat = x.toNat / 2 ^ 31 := by
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hx := x.toNat_lt
  by_cases e : 2 ^ 31 ≤ x.toNat
  · have : x >>> 31 = 1 := UInt32.toNat_inj.mp (by rw [h]; simp; omega)
    simp [this, e]
  · have : x >>> 31 ≠ 1 := fun h' => by have := congrArg UInt32.toNat h'; rw [h] at this; simp at this; omega
    simp [this, e]

theorem sub_toNat32 (a b : UInt32) : (a - b).toNat = (a.toNat + (2 ^ 32 - b.toNat)) % 2 ^ 32 := by
  rw [UInt32.toNat_sub]; have := b.toNat_lt; omega

/-- `cmp r32, k`, then `jl`: signed less. -/
theorem cmp32_lt (n : UInt32) (k : Nat) (hk : k < 2 ^ 31) (hk' : (UInt32.ofNat k).toNat = k) :
    ((Alu.flags32 .cmp n (UInt32.ofNat k)).2.1 != (Alu.flags32 .cmp n (UInt32.ofNat k)).2.2.2) =
    decide (n.toNat < k ∨ 2 ^ 31 ≤ n.toNat) := by
  simp only [Alu.flags32, sgn32_eq, sub_toNat32, hk']
  have := n.toNat_lt
  by_cases a : n.toNat < k
  · have e : (n.toNat + (2 ^ 32 - k)) % 2 ^ 32 = n.toNat + (2 ^ 32 - k) := Nat.mod_eq_of_lt (by omega)
    rw [e]
    by_cases b : 2 ^ 31 ≤ n.toNat
    · simp only [decide_eq_true b, decide_eq_true (show 2 ^ 31 ≤ n.toNat + (2 ^ 32 - k) by omega),
        decide_eq_false (show ¬ 2 ^ 31 ≤ k by omega), decide_eq_true (Or.inl a)]; decide
    · simp only [decide_eq_false b, decide_eq_true (show 2 ^ 31 ≤ n.toNat + (2 ^ 32 - k) by omega),
        decide_eq_false (show ¬ 2 ^ 31 ≤ k by omega), decide_eq_true (Or.inl a)]; decide
  · have e : (n.toNat + (2 ^ 32 - k)) % 2 ^ 32 = n.toNat - k := by
      rw [show n.toNat + (2 ^ 32 - k) = (n.toNat - k) + 2 ^ 32 by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e]
    by_cases b : 2 ^ 31 ≤ n.toNat
    · simp only [decide_eq_true b, decide_eq_false (show ¬ 2 ^ 31 ≤ k by omega),
        decide_eq_true (Or.inr b : n.toNat < k ∨ 2 ^ 31 ≤ n.toNat)]
      by_cases c : 2 ^ 31 ≤ n.toNat - k
      · simp only [decide_eq_true c]; decide
      · simp only [decide_eq_false c]; decide
    · have nb : ¬ (n.toNat < k ∨ 2 ^ 31 ≤ n.toNat) := by omega
      simp only [decide_eq_false b, decide_eq_false (show ¬ 2 ^ 31 ≤ n.toNat - k by omega),
        decide_eq_false (show ¬ 2 ^ 31 ≤ k by omega), decide_eq_false nb]; decide

theorem sub32_zero (n : UInt32) (k : Nat) (hk : k < 2 ^ 32) (hk' : (UInt32.ofNat k).toNat = k) :
    (n - UInt32.ofNat k == 0) = decide (n.toNat = k) := by
  have := n.toNat_lt
  by_cases e : n.toNat = k
  · have : n = UInt32.ofNat k := UInt32.toNat_inj.mp (by rw [e, hk'])
    subst this; simp only [UInt32.sub_self, beq_self_eq_true, e, decide_true]
  · have : n - UInt32.ofNat k ≠ 0 := fun h => by
      have := congrArg UInt32.toNat h
      rw [sub_toNat32, hk'] at this
      simp only [UInt32.toNat_zero] at this
      by_cases a : k ≤ n.toNat
      · rw [show n.toNat + (2 ^ 32 - k) = (n.toNat - k) + 2 ^ 32 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at this; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    simp [this, e]

/-! ## What the copy loses -/

/-- R8, RCX, RDX, RAX: V2, V5, V6, VR. -/
def kCopy (k : Nat → Bool) (v : Nat) : Bool := k v || v == 2 || v == 5 || v == 6 || v == 16

theorem phys_copy : ∀ v, v < 20 →
    (((phys v).all fun p => p != 0 && p != 1 && p != 2 && p != 8) || v == 2 || v == 5 || v == 6 || v == 16) = true := by
  decide

/-- RAX, RCX, RDX and R8 anything, the flags anything. -/
theorem ARep.junkC {c : Ctx} {k k' : Nat → Bool} {A : Act} {m m' : X} (h : ARep c k A m)
    (hk : ∀ v, okReg v → k' v = false → kCopy k v = false)
    (hr : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 8 → m'.reg p = m.reg p) (hm : m'.mem = m.mem) :
    ARep c k' { A with s := A.s.clobber } m' := by
  have r4 := hr 4 (by decide) (by decide) (by decide) (by decide)
  have r5 := hr 5 (by decide) (by decide) (by decide) (by decide)
  have r13 := hr 13 (by decide) (by decide) (by decide) (by decide)
  refine ⟨fun v hv hk' => ?_, clobbered _ _, r5 ▸ h.bp, r4 ▸ h.geo, r4 ▸ h.low, h.top, h.hi,
    by rw [hm]; exact h.heap, by rw [r4, hm]; exact h.stk, by rw [hm]; exact h.slots, by rw [hm]; exact h.rbx,
    by rw [hm]; exact h.up, h.args, fun w hw => by rw [r13]; exact h.cenv w hw, by rw [hm]; exact h.hw⟩
  have hc := hk v hv hk'
  simp only [kCopy, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
  obtain ⟨⟨⟨⟨hkv, h2⟩, h5⟩, h6⟩, h16⟩ := hc
  show vget m' v = A.s.reg v
  rw [← h.regs v hv hkv]
  have hp := phys_copy v hv
  unfold vget vslot
  cases e : phys v with
  | some p =>
    simp only [e, Option.all_some, beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h5,
      beq_eq_false_iff_ne.mpr h6, beq_eq_false_iff_ne.mpr h16, Bool.or_false, Bool.and_eq_true, bne_iff_ne,
      ne_eq] at hp
    obtain ⟨⟨⟨a0, a1⟩, a2⟩, a8⟩ := hp
    exact hr p a0 a1 a2 a8
  | none => simp only; rw [hm, r5]

/-! ## The run -/

/-- What follows the load of the count, the same in both builds. -/
def copyR : List UInt8 := copyArgsT.drop 10

theorem dropC {code rest : List UInt8} {base a : Nat} (hd : code.drop (a - base) = copyR ++ rest)
    (hb : base ≤ a) {o : Nat} (ho : o ≤ 72) : code.drop (a + o - base) = copyR.drop o ++ rest := by
  rw [show a + o - base = (a - base) + o by omega, ← List.drop_drop, hd,
    List.drop_append_of_le_length (by rw [show copyR.length = 72 from rfl]; exact ho)]

/-- The instruction at `a + o`. -/
theorem stepC {code rest : List UInt8} {base a : Nat} (hd : code.drop (a - base) = copyR ++ rest)
    (hb : base ≤ a) {o : Nat} (ho : o ≤ 72) {i : Instr} {len : Nat} {P : X → Prop} {m : X}
    (hf : fetch (a + o) (copyR.drop o ++ rest) = some (i, len)) (hm : m.rip = a + o)
    (hex : ∃ m', Exec (a + o + len) i m m') (h : ∀ m', Exec (a + o + len) i m m' → Reaches code base P m') :
    Reaches code base P m :=
  Reaches.atF hm (by omega) (by rw [dropC hd hb ho]; exact hf) hex h

theorem ofNat_add8 (x : UInt64) (j : Nat) :
    x + UInt64.ofNat (16 + 8 * j) + sx8 8 = x + UInt64.ofNat (16 + 8 * (j + 1)) := by
  rw [UInt64.add_assoc, show 16 + 8 * (j + 1) = (16 + 8 * j) + 8 by omega, UInt64.ofNat_add (16 + 8 * j) 8]
  rfl

theorem ofNat_sub8 (x : UInt64) (j : Nat) :
    x - UInt64.ofNat (128 + 8 * j) - sx8 8 = x - UInt64.ofNat (128 + 8 * (j + 1)) := by
  rw [sub_sub', show 128 + 8 * (j + 1) = (128 + 8 * j) + 8 by omega, UInt64.ofNat_add (128 + 8 * j) 8]
  rfl

section fetches
variable (h : Nat) (r : List UInt8)
theorem fC10 : fetch h (copyR.drop 0 ++ r) = some (.alu32Imm .cmp 0 5, 3) := rfl
theorem fC13 : fetch h (copyR.drop 3 ++ r) = some (.jcc .l (h + 6 + 63), 6) := rfl
theorem fC19 : fetch h (copyR.drop 9 ++ r) = some (.alu32Imm .cmp 0 121, 3) := rfl
theorem fC22 : fetch h (copyR.drop 12 ++ r) = some (.jcc .le (h + 6 + 5), 6) := rfl
theorem fC28 : fetch h (copyR.drop 18 ++ r) = some (.movImmZ 0 121, 5) := rfl
theorem fC33 : fetch h (copyR.drop 23 ++ r) = some (.alu32Imm .sub 0 4, 3) := rfl
theorem fC36 : fetch h (copyR.drop 26 ++ r) = some (.movRR 2 5, 3) := rfl
theorem fC39 : fetch h (copyR.drop 29 ++ r) = some (.aluImm .add 2 (sx8 16), 4) := rfl
theorem fC43 : fetch h (copyR.drop 33 ++ r) = some (.movRR 8 5, 3) := rfl
theorem fC46 : fetch h (copyR.drop 36 ++ r) = some (.aluImm .sub 8 (sx32 128), 7) := rfl
theorem fC53 : fetch h (copyR.drop 43 ++ r) = some (.test32 0 0, 2) := rfl
theorem fC55 : fetch h (copyR.drop 45 ++ r) = some (.jcc .e (h + 6 + 21), 6) := rfl
theorem fC61 : fetch h (copyR.drop 51 ++ r) = some (.load 1 2 0, 3) := rfl
theorem fC64 : fetch h (copyR.drop 54 ++ r) = some (.store 8 0 1, 3) := rfl
theorem fC67 : fetch h (copyR.drop 57 ++ r) = some (.aluImm .add 2 (sx8 8), 4) := rfl
theorem fC71 : fetch h (copyR.drop 61 ++ r) = some (.aluImm .sub 8 (sx8 8), 4) := rfl
theorem fC75 : fetch h (copyR.drop 65 ++ r) = some (.dec32 0, 2) := rfl
theorem fC77 : fetch h (copyR.drop 67 ++ r) = some (.jmp (h + 5 + -29), 5) := rfl
end fetches

theorem kCopy_kCopy {k : Nat → Bool} {v : Nat} (h : kCopy k v = false) : kCopy (kCopy k) v = false := by
  simp only [kCopy, Bool.or_eq_false_iff] at h ⊢; exact ⟨⟨⟨⟨h, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

set_option maxHeartbeats 1000000 in
/-- The loop, `i` words left and `j` done. -/
theorem copy_loop {code rest : List UInt8} {base a : Nat} (hd : code.drop (a - base) = copyR ++ rest)
    (hb : base ≤ a) {c : Ctx} {K : Nat → Bool} {A : Act} {k : Nat} (hk : k ≤ 117) (hn : k ≠ 0 → 4 + k ≤ c.n) :
    ∀ i j (m : X), i + j = k → m.rip = a + 43 → (m.reg 0).toNat = i →
      m.reg 2 = c.bp + UInt64.ofNat (16 + 8 * j) → m.reg 8 = c.bp - UInt64.ofNat (128 + 8 * j) →
      ARep c (kCopy K) { A with s := A.s.clobber, slot := enterSlots A.up A.slot j } m →
      Reaches code base (fun m' => m'.rip = a + 72 ∧
        ARep c (kCopy K) { A with s := A.s.clobber, slot := enterSlots A.up A.slot k } m') m := by
  intro i
  induction i with
  | zero =>
    intro j m hij hm h0 _ _ hA
    have hz : (m.reg 0).toUInt32 = 0 := UInt32.toNat_inj.mp (by rw [UInt64.toNat_toUInt32, h0]; rfl)
    refine stepC hd hb (by omega) (fC53 _ _) hm ⟨_, .test32⟩ fun m1 hx => ?_
    cases hx
    refine stepC hd hb (by omega) (fC55 _ _) rfl ⟨_, .jcc⟩ fun m2 hx => ?_
    cases hx
    simp only [Nat.zero_add] at hij; subst hij
    refine .done ⟨?_, ARep.clobF hA rfl rfl⟩
    show (if _ then _ else _) = _
    rw [if_pos (by simp [Cc.holds, X.setFlags, Alu.flags32, Alu.val32, hz])]; omega
  | succ i ih =>
    intro j m hij hm h0 h2 h8 hA
    have e0 : (m.reg 0).toUInt32.toNat = i + 1 := by rw [UInt64.toNat_toUInt32, h0]; omega
    have hz : (m.reg 0).toUInt32 ≠ 0 := fun h => by have := congrArg UInt32.toNat h; rw [e0] at this; simp at this
    refine stepC hd hb (by omega) (fC53 _ _) hm ⟨_, .test32⟩ fun m1 hx => ?_
    cases hx
    refine stepC hd hb (by omega) (fC55 _ _) rfl ⟨_, .jcc⟩ fun m2 hx => ?_
    cases hx
    have hj : j < k := by omega
    have hn := hn (by omega)
    refine stepC hd hb (by omega) (fC61 _ _) (by
      show (if _ then _ else _) = _
      rw [if_neg (by simp [Cc.holds, X.setFlags, Alu.flags32, Alu.val32, hz])]) ⟨_, .load⟩ fun m3 hx => ?_
    cases hx
    refine stepC hd hb (by omega) (fC64 _ _) rfl ⟨_, .store⟩ fun m4 hx => ?_
    cases hx
    refine stepC hd hb (by omega) (fC67 _ _) rfl ⟨_, .aluImm (by decide)⟩ fun m5 hx => ?_
    cases hx
    refine stepC hd hb (by omega) (fC71 _ _) rfl ⟨_, .aluImm (by decide)⟩ fun m6 hx => ?_
    cases hx
    refine stepC hd hb (by omega) (fC75 _ _) rfl ⟨_, .dec32⟩ fun m7 hx => ?_
    cases hx
    refine stepC hd hb (by omega) (fC77 _ _) rfl ⟨_, .jmp⟩ fun m8 hx => ?_
    cases hx
    -- the word, and where it goes
    have hbig := hA.bp_big; have hh := hA.hi
    have ht : c.bp.toNat + 16 + 8 * A.up.length ≤ c.hi := hA.top
    unfold frameBytes at hbig
    have ho : ∀ x, A.up[j]?.join = some x → x = read64 m.mem (m.reg 2 + 0) := fun x hx => by
      have hj' : A.up[j]? = some (some x) := by
        cases e : A.up[j]? with
        | none => rw [e] at hx; cases hx
        | some o => rw [e] at hx; cases o <;> simp_all
      have hl : j < A.up.length := (List.getElem?_eq_some_iff.mp hj').1
      have ea : (m.reg 2 + 0).toNat = c.bp.toNat + 16 + 8 * j := by
        rw [h2, UInt64.add_zero, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := 16 + 8 * j) (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
      rw [← hA.args j x hj' _ ea]
      exact (rd_congr (by rw [ea]; omega) fun y h1 h2 => hA.up y (by omega) (by omega)).symm
    have e8 : (m.reg 8 + 0).toNat + 96 + 8 * (4 + j) = c.bp.toNat := by
      rw [h8, UInt64.add_zero, UInt64.toNat_sub_of_le _ _ ?_, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      · omega
      · rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    have a1 := hA.setFrame (m' := { m with mem := write64 m.mem (m.reg 8 + 0) (read64 m.mem (m.reg 2 + 0)) })
      (i := 4 + j) ho (by omega) e8 rfl rfl rfl
    refine ih (j + 1) _ (by omega) (by simp; omega) ?_ ?_ ?_ ?_
    · show (((m.reg 0).toUInt32 - 1).toUInt64).toNat = i
      rw [UInt32.toNat_toUInt64, sub_toNat32, e0]
      show (i + 1 + (2 ^ 32 - 1)) % 2 ^ 32 = i
      rw [show i + 1 + (2 ^ 32 - 1) = i + 2 ^ 32 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · show m.reg 2 + sx8 8 = _
      rw [h2]; exact ofNat_add8 _ _
    · show m.reg 8 - sx8 8 = _
      rw [h8]; exact ofNat_sub8 _ _
    · have es : enterSlots A.up A.slot (j + 1) =
          fun i => if i = 4 + j then A.up[j]?.join else enterSlots A.up A.slot j i := rfl
      simp only [es]
      exact a1.junkC (fun v _ h => kCopy_kCopy h)
        (fun p p0 p1 p2 p8 => by simp only [X.setFlags, upd, p0, p1, p2, p8, if_false]) rfl

theorem exec_cmp32 {next d : Nat} {imm : UInt8} {m m' : X} (h : Exec next (.alu32Imm .cmp d imm) m m') :
    m' = { m with rip := next }.setFlags (Alu.flags32 .cmp (m.reg d).toUInt32 (sx8 imm).toUInt32) := by
  cases h with
  | alu32Imm h => exact absurd rfl h
  | cmp32Imm => rfl

theorem holds_l (m : X) (x : UInt32) :
    Cc.holds .l (m.setFlags (Alu.flags32 .cmp x (sx8 5).toUInt32)) = decide (x.toNat < 5 ∨ 2 ^ 31 ≤ x.toNat) := by
  have := cmp32_lt x 5 (by decide) rfl
  simp only [Cc.holds, X.setFlags]
  exact this

theorem holds_le (m : X) (x : UInt32) (h5 : 5 ≤ x.toNat) (h31 : x.toNat < 2 ^ 31) :
    Cc.holds .le (m.setFlags (Alu.flags32 .cmp x (sx8 121).toUInt32)) = decide (x.toNat ≤ 121) := by
  have h1 := cmp32_lt x 121 (by decide) rfl
  have h2 := sub32_zero x 121 (by decide) rfl
  simp only [Cc.holds, X.setFlags]
  simp only [Alu.flags32] at h1 h2 ⊢
  rw [show (sx8 121).toUInt32 = UInt32.ofNat 121 from rfl, h1, h2]
  by_cases e : x.toNat = 121
  · simp [e]
  · by_cases f : x.toNat < 121
    · simp [e, f, show x.toNat ≤ 121 by omega]
    · simp [e, f, show ¬ x.toNat ≤ 121 by omega, show ¬ 2 ^ 31 ≤ x.toNat by omega]

/-- From `nocap`, RAX the count plus 4. -/
theorem copy_tail {code rest : List UInt8} {base a : Nat} (hd : code.drop (a - base) = copyR ++ rest)
    (hb : base ≤ a) {c : Ctx} {K : Nat → Bool} {A : Act} {m : X} (hA : ARep c K A m) {k : Nat} (hk : k ≤ 117)
    (hn : k ≠ 0 → 4 + k ≤ c.n) (m' : X) (hm : m'.rip = a + 23) (h0 : (m'.reg 0).toUInt32.toNat = k + 4)
    (hr : ∀ p, p ≠ 0 → m'.reg p = m.reg p) (hmem : m'.mem = m.mem) :
    Reaches code base (fun m' => m'.rip = a + 72 ∧
      ARep c (kCopy K) { A with s := A.s.clobber, slot := enterSlots A.up A.slot k } m') m' := by
  refine stepC hd hb (by omega) (fC33 _ _) hm ⟨_, .alu32Imm (by decide)⟩ fun m1 hx => ?_
  cases hx
  refine stepC hd hb (by omega) (fC36 _ _) rfl ⟨_, .movRR⟩ fun m2 hx => ?_
  cases hx
  refine stepC hd hb (by omega) (fC39 _ _) rfl ⟨_, .aluImm (by decide)⟩ fun m3 hx => ?_
  cases hx
  refine stepC hd hb (by omega) (fC43 _ _) rfl ⟨_, .movRR⟩ fun m4 hx => ?_
  cases hx
  refine stepC hd hb (by omega) (fC46 _ _) rfl ⟨_, .aluImm (by decide)⟩ fun m5 hx => ?_
  cases hx
  have r5 : m'.reg 5 = c.bp := by rw [hr 5 (by decide)]; exact hA.bp
  refine copy_loop hd hb hk hn k 0 _ (by omega) rfl ?_ ?_ ?_ ?_
  · show (((m'.reg 0).toUInt32 - (sx8 4).toUInt32).toUInt64).toNat = k
    rw [UInt32.toNat_toUInt64, sub_toNat32, h0]
    show (k + 4 + (2 ^ 32 - 4)) % 2 ^ 32 = k
    rw [show k + 4 + (2 ^ 32 - 4) = k + 2 ^ 32 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · show m'.reg 5 + sx8 16 = _
    rw [r5]; rfl
  · show m'.reg 5 - sx32 128 = _
    rw [r5]; rfl
  · exact hA.junkC (fun v _ h => h)
      (fun p p0 p1 p2 p8 => by simp only [X.setFlags, upd, p0, p2, p8, if_false]; exact hr p p0) hmem

set_option maxHeartbeats 1000000 in
/-- COPY-OVERFLOW-ARGS from the template's start to its end. -/
theorem copy_reach {code : List UInt8} {base a b : Nat} (hh : HasAt code base a (if bareM then copyArgsB else copyArgsT) b)
    {c : Ctx} {K : Nat → Bool} {A : Act} {m : X} {fs : UInt64} (hA : ARep c K A m) (hm : m.rip = a) (hfs : m.fs = fs) (hB0 : bareM = true → fs = 0)
    (hO : ∀ i : Nat, i < 4 → c.O (fs + nargsA + i.toUInt64))
    (hn : copyN (readZ A.s.mem (fs + nargsA) 4) ≠ 0 → 4 + copyN (readZ A.s.mem (fs + nargsA) 4) ≤ c.n) :
    Reaches code base (fun m' => m'.rip = b ∧ ARep c (kCopy K)
      { A with s := A.s.clobber, slot := enterSlots A.up A.slot (copyN (readZ A.s.mem (fs + nargsA) 4)) } m') m := by
  have val : readZ m.mem (m.fs + nargsA) 4 = readZ A.s.mem (fs + nargsA) 4 := by
    rw [hfs]; exact readZ_congr fun i hi => hA.heap _ (hO i hi).1 (hO i hi).2
  generalize readZ A.s.mem (fs + nargsA) 4 = N at hn val ⊢
  have hk : copyN N ≤ 117 := by unfold copyN; dsimp only; split <;> omega
  have hn32 := N.toUInt32.toNat_lt
  -- after the load, `a'`
  have core : ∀ (a' : Nat) (rest : List UInt8), b = a' + 72 → base ≤ a' → code.drop (a' - base) = copyR ++ rest →
      Reaches code base (fun m' => m'.rip = b ∧ ARep c (kCopy K)
        { A with s := A.s.clobber, slot := enterSlots A.up A.slot (copyN N) } m')
        { m with rip := a', reg := upd m.reg 0 (readZ m.mem (m.fs + nargsA) 4) } := ?_
  · obtain ⟨hb, hc, rest, hd⟩ := hh
    cases hB : bareM with
    | false =>
      simp only [hB, Bool.false_eq_true, if_false] at hc hd
      refine Reaches.atF hm hb (by rw [hd]; exact (rfl : fetch a (copyArgsT ++ rest) = some (.loadEaxFs nargsA, 10))) ⟨_, .loadEaxFs⟩ fun m1 hx => ?_
      cases hx
      exact core (a + 10) rest (by rw [hc]; rfl) (by omega)
        (by rw [show a + 10 - base = (a - base) + 10 by omega, ← List.drop_drop, hd]; rfl)
    | true =>
      simp only [hB, if_true] at hc hd
      refine Reaches.atF hm hb (by rw [hd]; exact (rfl : fetch a (copyArgsB ++ rest) = some (.loadEaxA nargsA, 9))) ⟨_, .loadEaxA⟩ fun m1 hx => ?_
      cases hx
      have := core (a + 9) rest (by rw [hc]; rfl) (by omega)
        (by rw [show a + 9 - base = (a - base) + 9 by omega, ← List.drop_drop, hd]; rfl)
      have e : readZ m.mem (m.fs + nargsA) 4 = readZ m.mem nargsA 4 := by rw [hfs, hB0 hB, UInt64.zero_add]
      rwa [e] at this
  intro a rest hl hb hd
  subst hl
  refine stepC hd hb (by omega) (o := 0) (fC10 _ _) rfl ⟨_, .cmp32Imm⟩ fun m2 hx => ?_
  obtain rfl := exec_cmp32 hx
  refine stepC hd hb (by omega) (fC13 _ _) rfl ⟨_, .jcc⟩ fun m3 hx => ?_
  cases hx
  have e1 : (upd m.reg 0 (readZ m.mem (m.fs + nargsA) 4) 0).toUInt32 = N.toUInt32 := by rw [upd_eq, val]
  by_cases lo : N.toUInt32.toNat < 5 ∨ 2 ^ 31 ≤ N.toUInt32.toNat
  · -- nothing to copy
    have z : copyN N = 0 := by unfold copyN; simp only [lo, ite_true]
    rw [z]
    refine .done ⟨?_, ?_⟩
    · show (if _ then _ else _) = _
      rw [if_pos (by rw [holds_l]; dsimp only [X.setFlags]; rw [e1]; exact decide_eq_true lo)]; omega
    · exact hA.junkC (fun v _ h => h)
        (fun p p0 _ _ _ => by simp only [X.setFlags, upd, p0, if_false]) rfl
  · have hz : copyN N = min N.toUInt32.toNat 121 - 4 := by unfold copyN; simp only [lo, ite_false]
    refine stepC hd hb (by omega) (fC19 _ _) (by
      show (if _ then _ else _) = _
      rw [if_neg (by rw [holds_l]; dsimp only [X.setFlags]; rw [e1]; simp only [decide_eq_false lo]; decide)])
      ⟨_, .cmp32Imm⟩ fun m4 hx => ?_
    obtain rfl := exec_cmp32 hx
    refine stepC hd hb (by omega) (fC22 _ _) rfl ⟨_, .jcc⟩ fun m5 hx => ?_
    cases hx
    by_cases cap : N.toUInt32.toNat ≤ 121
    · refine copy_tail hd hb hA hk hn _ ?_ ?_ (fun p p0 => by simp only [X.setFlags, upd, p0, if_false]) rfl
      · show (if _ then _ else _) = _
        rw [if_pos ((holds_le _ _ (by dsimp only [X.setFlags]; rw [e1]; omega)
          (by dsimp only [X.setFlags]; rw [e1]; omega)).trans (by
            dsimp only [X.setFlags]; exact decide_eq_true (by rw [e1]; exact cap)))]
        omega
      · dsimp only [X.setFlags]
        rw [e1, hz]; omega
    · refine stepC hd hb (by omega) (fC28 _ _) (by
        show (if _ then _ else _) = _
        rw [if_neg (fun hc => by
          have := (holds_le _ _ (by dsimp only [X.setFlags]; rw [e1]; omega)
            (by dsimp only [X.setFlags]; rw [e1]; omega)).symm.trans hc
          revert this; dsimp only [X.setFlags]; intro h
          exact cap (by have := of_decide_eq_true h; rwa [e1] at this))])
        ⟨_, .movImmZ⟩ fun m6 hx => ?_
      cases hx
      refine copy_tail hd hb hA hk hn _ rfl ?_
        (fun p p0 => by simp only [X.setFlags, upd, p0, if_false]) rfl
      have e121 : (UInt32.toUInt64 121).toUInt32.toNat = 121 := rfl
      dsimp only [X.setFlags]
      rw [upd_eq, e121, hz]; omega

end Mvmproof
