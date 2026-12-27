import Mvmproof.Proofs.BlkLoop

/-! # The equal-lane run -/
namespace Mvmproof
variable [Gca]

theorem cmp32_eq (a b : UInt32) : (Alu.flags32 .cmp a b).1 = decide (a = b) := by
  show (a - b == 0) = _
  by_cases h : a = b
  · subst h; rw [decide_eq_true rfl, UInt32.sub_self]; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro c; exact h (by have := congrArg (· + b) c; simpa [UInt32.sub_add_cancel] using this)

theorem lane_next (p x : UInt64) : p + ((x + 1) <<< UInt64.ofNat 2) = p + (x <<< UInt64.ofNat 2) + UInt64.ofNat 4 := by
  rw [UInt64.add_assoc]; congr 1
  apply u64_eq
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_shiftLeft]
  show ((x.toNat + 1) % 2 ^ 64) <<< 2 % 2 ^ 64 = ((x.toNat <<< 2) % 2 ^ 64 + 4) % 2 ^ 64
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega

section
variable {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {st : List UInt64} {m m' : X}

/-- One turn: on to the next lane, or out. -/
theorem run_turn {code rest : List UInt8} {base a n : Nat} (hb : base ≤ a) (hdr : code.drop (a - base) = runT ++ rest)
    (hm : m.rip = a + 9) (h1 : (m.reg 0).toNat + (n + 1) = (m.reg 1).toNat) (hS : Stk sp M cap st m)
    (hs : ∀ i : Nat, i < 4 → Off sp cap (m.reg 6 + (m.reg 0 <<< UInt64.ofNat 2) + i.toUInt64).toNat) :
    Reaches code base (fun m' => Stk sp M cap st m' ∧ (∀ p, p ≠ 0 → m'.reg p = m.reg p) ∧
      if (readZ M (m.reg 6 + (m.reg 0 <<< UInt64.ofNat 2)) 4).toUInt32 = (m.reg 2).toUInt32
      then m'.reg 0 = m.reg 0 + 1 ∧ m'.rip = (if n = 0 then a + 30 else a + 9)
      else m'.reg 0 = m.reg 0 ∧ m'.rip = a + 30) m := by
  have rd := Stk.readZ hS (w := 4) hs
  have e1 : (m.reg 0 + 1).toNat = (m.reg 0).toNat + 1 := add_nat (n := 1) (by have := toNat_lt64 (m.reg 1); omega)
  stp hdr hb 9 (.cmpMX 6 0 2 2) .cmpMX
  refine jccAt hdr hb (o := 12) (cc := .ne) (t := (a + 12 : Nat) + 6 + 12) (by decide) rfl rfl (fun h => ?_) (fun h => ?_)
  · have hne : ¬ (readZ M (m.reg 6 + (m.reg 0 <<< UInt64.ofNat 2)) 4).toUInt32 = (m.reg 2).toUInt32 := by
      have h' : (!(Alu.flags32 .cmp (readZ m.mem (m.reg 6 + (m.reg 0 <<< UInt64.ofNat 2)) 4).toUInt32 (m.reg 2).toUInt32).1) = true := h
      rw [cmp32_eq, rd] at h'; simpa using h'
    refine .done ⟨hS.reg rfl rfl, fun _ _ => rfl, ?_⟩
    rw [ite_eq_right hne]
    exact ⟨rfl, by show ((a + 12 : Nat) + 6 + 12 : Int).toNat = _; omega⟩
  · have heq : (readZ M (m.reg 6 + (m.reg 0 <<< UInt64.ofNat 2)) 4).toUInt32 = (m.reg 2).toUInt32 := by
      have h' : (!(Alu.flags32 .cmp (readZ m.mem (m.reg 6 + (m.reg 0 <<< UInt64.ofNat 2)) 4).toUInt32 (m.reg 2).toUInt32).1) = false := h
      rw [cmp32_eq, rd] at h'; simpa using h'
    stp hdr hb 18 (.inc 0) .inc
    refine stepAt hdr hb (o := 21) (by decide) (i := .alu .cmp 0 1) rfl rfl ⟨_, .cmp⟩ ?_
    intro _ hx
    cases hx with
    | alu h => exact absurd rfl h
    | cmp =>
    refine jccAt hdr hb (o := 24) (cc := .b) (t := (a + 24 : Nat) + 6 - 21) (by decide) rfl rfl (fun h => ?_) (fun h => ?_)
    all_goals
      rw [cmp_b] at h
      have h' : _ = _ := h
      simp only [X.setFlags, upd, ↓reduceIte, Nat.reduceEqDiff, e1, decide_eq_true_eq, decide_eq_false_iff_not] at h'
      refine .done ⟨hS.reg rfl rfl, fun p hp => upd_ne hp _, ?_⟩
      rw [ite_eq_left heq]
      refine ⟨rfl, ?_⟩
    · rw [ite_eq_right (by omega)]; show ((a + 24 : Nat) + 6 - 21 : Int).toNat = _; omega
    · rw [ite_eq_left (by omega)]

theorem run_loop {code rest : List UInt8} {base a : Nat} (hb : base ≤ a) (hdr : code.drop (a - base) = runT ++ rest) :
    ∀ (n : Nat) (m : X), m.rip = a + 9 → (m.reg 0).toNat + (n + 1) = (m.reg 1).toNat → Stk sp M cap st m →
      Span sp cap (m.reg 6 + (m.reg 0 <<< UInt64.ofNat 2)) (4 * (n + 1)) →
      Reaches code base (fun m' => m'.rip = a + 30 ∧ Stk sp M cap st m' ∧
        (m'.reg 0).toNat = (m.reg 0).toNat + runLen M (m.reg 2).toUInt32 (m.reg 6 + (m.reg 0 <<< UInt64.ofNat 2)) (n + 1) ∧
        ∀ p, p ≠ 0 → m'.reg p = m.reg p) m := by
  intro n
  induction n with
  | zero =>
    intro m hm h1 hS hs
    refine (run_turn hb hdr hm h1 hS (mul4 hs).head).mono fun m' ⟨s, k, h⟩ => ?_
    have e1 : (m.reg 0 + 1).toNat = (m.reg 0).toNat + 1 := add_nat (n := 1) (by have := toNat_lt64 (m.reg 1); omega)
    unfold runLen
    split at h
    · rename_i he; rw [ite_eq_left he, h.1, e1]; exact ⟨h.2, s, rfl, k⟩
    · rename_i he; rw [ite_eq_right he, h.1]; exact ⟨h.2, s, rfl, k⟩
  | succ n ih =>
    intro m hm h1 hS hs
    refine (run_turn hb hdr hm h1 hS (mul4 hs).head).trans fun m1 ⟨s, k, h⟩ => ?_
    have e1 : (m.reg 0 + 1).toNat = (m.reg 0).toNat + 1 := add_nat (n := 1) (by have := toNat_lt64 (m.reg 1); omega)
    unfold runLen
    split at h
    · rename_i he
      have ea : m1.reg 6 + (m1.reg 0 <<< UInt64.ofNat 2) = m.reg 6 + (m.reg 0 <<< UInt64.ofNat 2) + 4 := by
        rw [h.1, k 6 (by decide)]; exact lane_next _ _
      refine (ih m1 h.2 (by rw [h.1, e1, k 1 (by decide)]; omega) s (by rw [ea]; exact (mul4 hs).tail.2)).mono fun m2 ⟨r2, s2, v2, k2⟩ =>
        ⟨r2, s2, ?_, fun p hp => (k2 p hp).trans (k p hp)⟩
      rw [v2, ea, h.1, e1, k 2 (by decide), ite_eq_left he]; omega
    · rename_i he; rw [ite_eq_right he]; exact .done ⟨h.2, s, by rw [h.1]; rfl, k⟩

theorem run_h {R : Nat → UInt64} (h0 : R 0 = 0) (hs : Span sp cap (R 6) (4 * (R 1).toNat)) :
    Hoare runT (fun m => m.reg = R ∧ Stk sp M cap st m) (fun m' => Stk sp M cap st m' ∧
      m'.reg 0 = UInt64.ofNat (runLen M (R 2).toUInt32 (R 6) (R 1).toNat) ∧ ∀ p, p ≠ 0 → m'.reg p = R p) := by
  intro code rest base a hb hdr m hm ⟨hR, hS⟩
  subst hR
  refine entry hb hdr (k := 21) (by decide) rfl rfl hm fun m1 r1 g1 e1 => ?_
  have hS1 : Stk sp M cap st m1 := hS.reg (by rw [g1]) e1
  have ea : m.reg 6 + (m.reg 0 <<< UInt64.ofNat 2) = m.reg 6 := by
    rw [h0, show (0 : UInt64) <<< UInt64.ofNat 2 = 0 from rfl, UInt64.add_zero]
  cases hn : (m.reg 1).toNat with
  | zero => rw [ite_eq_left hn] at r1; exact .done ⟨r1, hS1, by rw [g1, h0]; rfl, fun p _ => by rw [g1]⟩
  | succ n =>
    rw [ite_eq_right (by omega)] at r1
    rw [hn] at hs
    refine (run_loop hb hdr n m1 r1 (by rw [g1, h0, hn]; exact Nat.zero_add _) hS1 (by rw [g1, ea]; exact hs)).mono fun m' ⟨r, s, v, k⟩ => ?_
    rw [g1] at v k
    rw [ea, h0] at v
    refine ⟨r, s, ?_, k⟩
    apply u64_eq
    rw [v, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    · exact Nat.zero_add _
    · have := toNat_lt64 (m'.reg 0); rw [v] at this
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.zero_add _).symm) this
end
end Mvmproof
