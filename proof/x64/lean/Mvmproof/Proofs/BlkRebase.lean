import Mvmproof.Proofs.BlkLoop

/-! # The rebase kernel -/
namespace Mvmproof
variable [Gca]

section
variable {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {st : List UInt64} {m m' : X}

/-! ## The rebase -/

theorem rebase_turn {code rest : List UInt8} {base a : Nat} (hb : base ≤ a) (hdr : code.drop (a - base) = rebaseT ++ rest) (hc : 8 * cap ≤ sp.toNat)
    {n : Nat} (hm : m.rip = a + 9) (h1 : (m.reg 1).toNat = n + 1) (hS : Stk sp M cap st m) (h8 : m.reg 8 = 0xFFFFFFFFFFFFFFFE)
    (hs : ∀ i : Nat, i < 8 → Off sp cap (m.reg 6 + i.toUInt64).toNat) :
    Reaches code base (fun m' => m'.rip = (if n = 0 then a + 41 else a + 9) ∧ (m'.reg 1).toNat = n ∧ m'.reg 6 = m.reg 6 + 8 ∧
      Stk sp (writeN M (m.reg 6) (if slt (readZ M (m.reg 6) 8) (m.reg 2) then 0xFFFFFFFFFFFFFFFE else readZ M (m.reg 6) 8 - m.reg 2) 8) cap st m' ∧
      ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 6 → p ≠ 9 → m'.reg p = m.reg p) m := by
  have rd := Stk.readZ hS (w := 8) hs
  stp hdr hb 9 (.load 0 6 0) .load
  stp hdr hb 12 (.movRR 9 0) .movRR
  stp hdr hb 15 (.alu .sub 9 2) (.alu (by decide))
  refine stepAt hdr hb (o := 18) (by decide) (i := .alu .cmp 0 2) rfl rfl ⟨_, .cmp⟩ ?_
  intro _ hx
  cases hx with
  | alu h => exact absurd rfl h
  | cmp =>
  stp hdr hb 21 (.cmovl 9 8) .cmovl
  stp hdr hb 25 (.store 6 0 9) .store
  stp hdr hb 28 (.aluImm .add 6 8) (.aluImm (by decide))
  stp hdr hb 32 (.dec 1) .dec
  stp hdr hb 35 (.jcc .ne (a + 35 + 6 - 32)) .jcc
  refine .done ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (if (!(m.reg 1 - 1 == 0)) = true then _ else _) = _
    rw [dec_z h1]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, decide_false, Bool.not_false, ↓reduceIte]; omega
  · exact dec_nat h1
  · rfl
  · refine hS.write hc rfl hs ?_
    simp only [X.setFlags, upd, UInt64.add_zero, Nat.reduceEqDiff, ↓reduceIte]
    rw [(cmp_flags _ _).2, h8, ← rd, readZ_8, write64_eq_writeN]
    rfl
  · intro p h0 h1 h6 h9
    simp [X.setFlags, upd, h0, h1, h6, h9]

theorem rebase_loop {code rest : List UInt8} {base a : Nat} (hb : base ≤ a) (hdr : code.drop (a - base) = rebaseT ++ rest) (hc : 8 * cap ≤ sp.toNat) :
    ∀ (n : Nat) (M : Nat → UInt8) (m : X), m.rip = a + 9 → (m.reg 1).toNat = n + 1 → Stk sp M cap st m → m.reg 8 = 0xFFFFFFFFFFFFFFFE →
      Span sp cap (m.reg 6) (8 * (n + 1)) →
      Reaches code base (fun m' => m'.rip = a + 41 ∧ Stk sp (rebase M (m.reg 2) (m.reg 6) (n + 1)) cap st m' ∧
        ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 6 → p ≠ 9 → m'.reg p = m.reg p) m := by
  intro n
  induction n with
  | zero =>
    intro M m hm h1 hS h8 hs
    exact (rebase_turn hb hdr hc hm h1 hS h8 (mul4 hs).head).mono fun m' ⟨r, _, _, s, k⟩ => ⟨r, s, k⟩
  | succ n ih =>
    intro M m hm h1 hS h8 hs
    refine (rebase_turn hb hdr hc hm h1 hS h8 (mul4 hs).head).trans fun m1 ⟨r, cx, si, s, k⟩ => ?_
    refine (ih _ m1 r cx s ((k 8 (by decide) (by decide) (by decide) (by decide)).trans h8) (by rw [si]; exact (mul4 hs).tail.2)).mono fun m2 ⟨r2, s2, k2⟩ =>
      ⟨r2, ?_, fun p a b c d => (k2 p a b c d).trans (k p a b c d)⟩
    rw [k 2 (by decide) (by decide) (by decide) (by decide), si] at s2; exact s2

theorem xor_self32 (x : UInt64) : (x ^^^ x) &&& 0xFFFFFFFF = 0 := by rw [UInt64.xor_self, UInt64.zero_and]

theorem rebase_h (hc : 8 * cap ≤ sp.toNat) {R : Nat → UInt64} (h8 : R 8 = 0xFFFFFFFFFFFFFFFE) (hs : Span sp cap (R 6) (8 * (R 1).toNat)) :
    Hoare rebaseT (fun m => m.reg = R ∧ Stk sp M cap st m) (fun m' => Stk sp (rebase M (R 2) (R 6) (R 1).toNat) cap st m' ∧
      m'.reg 0 = 0 ∧ ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 6 → p ≠ 9 → m'.reg p = R p) := by
  intro code rest base a hb hdr m hm ⟨hR, hS⟩
  subst hR
  have fin : ∀ (M' : Nat → UInt8) (m1 : X), m1.rip = a + 41 → Stk sp M' cap st m1 → (∀ p, p ≠ 0 → p ≠ 1 → p ≠ 6 → p ≠ 9 → m1.reg p = m.reg p) →
      Reaches code base (fun m' => m'.rip = a + rebaseT.length ∧ Stk sp M' cap st m' ∧ m'.reg 0 = 0 ∧
        ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 6 → p ≠ 9 → m'.reg p = m.reg p) m1 := fun M' m1 r1 s1 k1 => by
    stp hdr hb 41 (.xor32 0 0) .xor32
    refine .done ⟨rfl, s1.reg rfl rfl, xor_self32 _, fun p h0 h1 h6 h9 => ?_⟩
    show upd m1.reg 0 _ p = _
    rw [upd_ne h0]; exact k1 p h0 h1 h6 h9
  refine entry hb hdr (k := 32) (by decide) rfl rfl hm fun m1 r1 g1 e1 => ?_
  have hS1 : Stk sp M cap st m1 := hS.reg (by rw [g1]) e1
  cases hn : (m.reg 1).toNat with
  | zero => rw [ite_eq_left hn] at r1; exact fin M m1 r1 hS1 fun p _ _ _ _ => by rw [g1]
  | succ n =>
    rw [ite_eq_right (by omega)] at r1
    rw [hn] at hs
    refine (rebase_loop hb hdr hc n M m1 r1 (by rw [g1]; exact hn) hS1 (by rw [g1]; exact h8) (by rw [g1]; exact hs)).trans fun m' ⟨r, s, k⟩ => ?_
    rw [g1] at s k; exact fin _ m' r s k
end
end Mvmproof
