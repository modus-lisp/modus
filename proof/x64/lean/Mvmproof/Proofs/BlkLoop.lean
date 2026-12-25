import Mvmproof.Proofs.BlkMove

/-!
# The loops of the block operations

Each is an induction on the count left in RCX (or R11).
-/
namespace Mvmproof
variable [Gca]

/-- Steps the machine over the instruction at offset `o`. -/
macro "stp " hdr:term:max hb:term:max o:num i:term:max c:term:max : tactic =>
  `(tactic| (refine stepAt $hdr $hb (o := $o) (by decide) (i := $i) rfl (by first | rfl | assumption) ⟨_, $c⟩ ?_; intro _ hx; cases hx))

theorem test_z {x : UInt64} : (Alu.flags .and x x).1 = decide (x.toNat = 0) := by
  show (x &&& x == 0) = _
  rw [UInt64.and_self]
  by_cases h : x.toNat = 0
  · have : x = 0 := u64_eq h
    rw [decide_eq_true h, this]; rfl
  · rw [decide_eq_false h]
    have : x ≠ 0 := fun c => h (by rw [c]; rfl)
    simp [this]

theorem dec_nat {x : UInt64} {n : Nat} (h : x.toNat = n + 1) : (x - 1).toNat = n := by
  have := down_toNat (sp := x) (n := 1) (by omega)
  rw [show UInt64.ofNat 1 = 1 from rfl] at this; omega

theorem dec_z {x : UInt64} {n : Nat} (h : x.toNat = n + 1) : (x - 1 == 0) = decide (n = 0) := by
  have e := dec_nat h
  by_cases h0 : n = 0
  · have : x - 1 = 0 := u64_eq (by rw [e, h0]; rfl)
    rw [this, decide_eq_true h0]; rfl
  · have : x - 1 ≠ 0 := fun c => h0 (by rw [← e, c]; rfl)
    rw [decide_eq_false h0]; simp [this]

theorem readZ4_lt (m : Nat → UInt8) (a : UInt64) : (readZ m a 4).toNat < 2 ^ 32 := by
  have b := fun i => (m (a + i).toNat).toNat_lt
  have b0 := b (0 : Nat).toUInt64; have b1 := b (1 : Nat).toUInt64; have b2 := b (2 : Nat).toUInt64; have b3 := b (3 : Nat).toUInt64
  simp only [readZ, List.range, List.range.loop, List.foldr, UInt64.toNat_ofNat', Nat.reducePow]
  omega

theorem and24 (x : UInt64) : (x.toUInt32 &&& 0xFFFFFF).toUInt64 = x &&& 0xFFFFFF := by
  apply u64_eq
  rw [UInt32.toNat_toUInt64, UInt32.toNat_and, UInt64.toNat_and, UInt64.toNat_toUInt32]
  rw [show (0xFFFFFF : UInt32).toNat = 2 ^ 24 - 1 from rfl, show (0xFFFFFF : UInt64).toNat = 2 ^ 24 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  omega

section
variable {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {st : List UInt64} {m m' : X}

theorem Span.tail {a : UInt64} {n w : Nat} (h : Span sp cap a (w + n)) : (a + UInt64.ofNat w).toNat = a.toNat + w ∧ Span sp cap (a + UInt64.ofNat w) n := by
  have e := add_nat (a := a) (n := w) (by have := h.top; omega)
  exact ⟨e, by rw [e]; have := h.top; omega, fun x h1 h2 => h.off x (by omega) (by omega)⟩

theorem Span.head {a : UInt64} {n w : Nat} (h : Span sp cap a (w + n)) : ∀ i : Nat, i < w → Off sp cap (a + i.toUInt64).toNat :=
  fun i hi => h.at i (by omega)

/-- What the loops leave of the registers. -/
def Kept4 (m m' : X) : Prop := ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 6 → p ≠ 7 → m'.reg p = m.reg p

/-! ## u32 lanes to raw memory -/

theorem Kept4.trans {m m1 m2 : X} (h : Kept4 m m1) (h' : Kept4 m1 m2) : Kept4 m m2 := fun p a b c d => (h' p a b c d).trans (h p a b c d)

/-- One turn of a loop over a source and a destination: back at `top` with one less to do, or out. -/
structure Turn (sp : UInt64) (cap : Nat) (st : List UInt64) (n top out : Nat) (d s : UInt64) (M' : Nat → UInt8) (m m' : X) : Prop where
  rip : m'.rip = if n = 0 then out else top
  cx : (m'.reg 1).toNat = n
  di : m'.reg 7 = m.reg 7 + d
  si : m'.reg 6 = m.reg 6 + s
  stk : Stk sp M' cap st m'
  kept : Kept4 m m'

theorem mul4 {a : UInt64} {n w : Nat} (h : Span sp cap a (w * (n + 1))) : Span sp cap a (w + w * n) := by
  rw [Nat.mul_succ, Nat.add_comm] at h; exact h

theorem lanes_turn {code rest : List UInt8} {base a : Nat} (hb : base ≤ a) (hdr : code.drop (a - base) = lanesT ++ rest) (hc : 8 * cap ≤ sp.toNat)
    {n : Nat} (hm : m.rip = a + 9) (h1 : (m.reg 1).toNat = n + 1) (hS : Stk sp M cap st m)
    (hd : ∀ i : Nat, i < 4 → Off sp cap (m.reg 7 + i.toUInt64).toNat) (hs : ∀ i : Nat, i < 4 → Off sp cap (m.reg 6 + i.toUInt64).toNat) :
    Reaches code base (Turn sp cap st n (a + 9) (a + 35) 4 4 (writeN M (m.reg 7) (readZ M (m.reg 6) 4 &&& 0xFFFFFF) 4) m) m := by
  have rd := Stk.readZ hS (w := 4) hs
  stp hdr hb 9 (.loadZ 4 0 6 0) .loadZ
  stp hdr hb 11 (.and32 0 0xFFFFFF) .and32
  stp hdr hb 16 (.storeN 4 7 0 0) .storeN
  stp hdr hb 18 (.aluImm .add 6 4) (.aluImm (by decide))
  stp hdr hb 22 (.aluImm .add 7 4) (.aluImm (by decide))
  stp hdr hb 26 (.dec 1) .dec
  stp hdr hb 29 (.jcc .ne (a + 29 + 6 - 26)) .jcc
  refine .done ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (if (!(m.reg 1 - 1 == 0)) = true then _ else _) = _
    rw [dec_z h1]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, decide_false, Bool.not_false, ↓reduceIte]; omega
  · exact dec_nat h1
  · rfl
  · rfl
  · refine hS.write (m' := { m with rip := _, reg := _, zf := _, sf := _, cf := _, of := _, mem := _ }) hc rfl hd ?_
    show writeN m.mem (m.reg 7 + 0) _ 4 = _
    rw [UInt64.add_zero, ← rd]
    show writeN m.mem (m.reg 7) ((readZ m.mem (m.reg 6 + 0) 4).toUInt32 &&& 0xFFFFFF).toUInt64 4 = _
    rw [UInt64.add_zero, and24]
  · intro p h0 h1 h6 h7
    simp [X.setFlags, upd, h0, h1, h6, h7]

theorem lanes_loop {code rest : List UInt8} {base a : Nat} (hb : base ≤ a) (hdr : code.drop (a - base) = lanesT ++ rest) (hc : 8 * cap ≤ sp.toNat) :
    ∀ (n : Nat) (M : Nat → UInt8) (m : X), m.rip = a + 9 → (m.reg 1).toNat = n + 1 → Stk sp M cap st m →
      Span sp cap (m.reg 7) (4 * (n + 1)) → Span sp cap (m.reg 6) (4 * (n + 1)) →
      Reaches code base (fun m' => m'.rip = a + 35 ∧ Stk sp (lanesUp M (m.reg 7) (m.reg 6) (n + 1)) cap st m' ∧ Kept4 m m') m := by
  intro n
  induction n with
  | zero =>
    intro M m hm h1 hS hd hs
    exact (lanes_turn hb hdr hc hm h1 hS (mul4 hd).head (mul4 hs).head).mono fun m' h => ⟨h.rip, h.stk, h.kept⟩
  | succ n ih =>
    intro M m hm h1 hS hd hs
    refine (lanes_turn hb hdr hc hm h1 hS (mul4 hd).head (mul4 hs).head).trans fun m1 h => ?_
    refine (ih _ m1 h.rip h.cx h.stk (by rw [h.di]; exact (mul4 hd).tail.2) (by rw [h.si]; exact (mul4 hs).tail.2)).mono fun m2 ⟨r2, s2, k2⟩ => ⟨r2, ?_, h.kept.trans k2⟩
    rw [h.di, h.si] at s2; exact s2

/-- A conditional jump at offset `o`: both ways on. -/
theorem jccAt {T code rest : List UInt8} {base a o n : Nat} {cc : Cc} {t : Int} {P : X → Prop} (hdr : code.drop (a - base) = T ++ rest) (hb : base ≤ a)
    (ho : o ≤ T.length) (hf : fetch (a + o) (T.drop o ++ rest) = some (.jcc cc t, n)) (hm : m.rip = a + o)
    (ht : cc.holds m = true → Reaches code base P { m with rip := t.toNat }) (hn : cc.holds m = false → Reaches code base P { m with rip := a + o + n }) :
    Reaches code base P m := by
  refine stepAt hdr hb ho hf hm ⟨_, .jcc⟩ ?_
  intro _ hx; cases hx
  cases h : cc.holds m with
  | true => exact ht h
  | false => exact hn h

/-- `test rcx, rcx ; jz done`, from `a`: at `a + 9` with something to do, or at `a + 9 + k`. -/
theorem entry {T code rest : List UInt8} {base a k : Nat} {P : X → Prop} (hb : base ≤ a) (hdr : code.drop (a - base) = T ++ rest) (hl : 9 ≤ T.length)
    (f0 : fetch (a + 0) (T.drop 0 ++ rest) = some (.test 1 1, 3)) (f3 : fetch (a + 3) (T.drop 3 ++ rest) = some (.jcc .e ((a + 3 : Nat) + 6 + k), 6))
    (hm : m.rip = a) (h : ∀ m1 : X, m1.rip = (if (m.reg 1).toNat = 0 then a + 9 + k else a + 9) → m1.reg = m.reg → m1.mem = m.mem → Reaches code base P m1) :
    Reaches code base P m := by
  refine stepAt hdr hb (o := 0) (by omega) f0 hm ⟨_, .test⟩ ?_
  intro _ hx; cases hx
  refine stepAt hdr hb (o := 3) (by omega) f3 rfl ⟨_, .jcc⟩ ?_
  intro _ hx; cases hx
  refine h _ ?_ rfl rfl
  show (if (Alu.flags .and (m.reg 1) (m.reg 1)).1 = true then _ else _) = _
  rw [test_z]
  by_cases h0 : (m.reg 1).toNat = 0
  · simp only [h0, decide_true, ↓reduceIte]; omega
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem lanes_h (hc : 8 * cap ≤ sp.toNat) {R : Nat → UInt64} (hd : Span sp cap (R 7) (4 * (R 1).toNat)) (hs : Span sp cap (R 6) (4 * (R 1).toNat)) :
    Hoare lanesT (fun m => m.reg = R ∧ Stk sp M cap st m) (fun m' => Stk sp (lanesUp M (R 7) (R 6) (R 1).toNat) cap st m' ∧
      ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 6 → p ≠ 7 → m'.reg p = R p) := by
  intro code rest base a hb hdr m hm ⟨hR, hS⟩
  subst hR
  refine entry hb hdr (k := 26) (by decide) rfl rfl hm fun m1 r1 g1 e1 => ?_
  have hS1 : Stk sp M cap st m1 := hS.reg (by rw [g1]) e1
  cases hn : (m.reg 1).toNat with
  | zero => rw [ite_eq_left hn] at r1; exact .done ⟨r1, hS1, fun p _ _ _ _ => by rw [g1]⟩
  | succ n =>
    rw [ite_eq_right (by omega)] at r1
    rw [hn] at hd hs
    refine (lanes_loop hb hdr hc n M m1 r1 (by rw [g1]; exact hn) hS1 (by rw [g1]; exact hd) (by rw [g1]; exact hs)).mono fun m' ⟨r, s, k⟩ => ?_
    unfold Kept4 at k; rw [g1] at s k; exact ⟨r, s, k⟩

end
end Mvmproof
