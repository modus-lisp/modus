import Mvmproof.Proofs.BlkStage

/-!
# `memmove` with the string instructions

Up when the destination is at or below the source or past its end, else down from the end:
either way what is moved is the source as it was (`moveB`).
-/
namespace Mvmproof
variable [Gca]

theorem add_nat {a : UInt64} {n : Nat} (h : a.toNat + n < 2 ^ 64) : (a + UInt64.ofNat n).toNat = a.toNat + n := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega

/-- A byte written. -/
theorem writeN1_at (m : Nat → UInt8) (a : UInt64) (v : UInt8) (x : Nat) : writeN m a v.toUInt64 1 x = if x = a.toNat then v else m x := by
  split
  · rename_i h; subst h
    unfold writeN
    rw [ite_eq_left ⟨by rw [UInt64.ofNat_toNat, UInt64.sub_self]; decide, toNat_lt64 _⟩, UInt64.ofNat_toNat, UInt64.sub_self]
    simp
  · rename_i h; exact writeN1_other _ _ _ h

/-- The bytes from `S` on, `n` of them, at `D`. -/
def movedN (m : Nat → UInt8) (D S n : Nat) (x : Nat) : UInt8 := if D ≤ x ∧ x < D + n then m (S + (x - D)) else m x

theorem moveB_nat (m : Nat → UInt8) {d s : UInt64} {n : Nat} (hd : d.toNat + n < 2 ^ 64) (hs : s.toNat + n < 2 ^ 64) (x : Nat) :
    moveB m d s n x = movedN m d.toNat s.toNat n x := by
  have := toNat_lt64 d
  unfold moveB movedN
  by_cases h : d.toNat ≤ x ∧ x < d.toNat + n
  · have e : (UInt64.ofNat x - d).toNat = x - d.toNat := by
      rw [UInt64.toNat_sub, UInt64.toNat_ofNat']; omega
    rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left h, UInt64.toNat_add, e, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨h1, h2⟩
    rw [UInt64.toNat_sub, UInt64.toNat_ofNat'] at h1; omega

theorem movsUp_nat : ∀ {n : Nat} {m : Nat → UInt8} {d s : UInt64}, d.toNat + n < 2 ^ 64 → s.toNat + n < 2 ^ 64 →
    (d.toNat ≤ s.toNat ∨ s.toNat + n ≤ d.toNat) → ∀ x, movsUp m d s n x = movedN m d.toNat s.toNat n x
  | 0, m, d, s, _, _, _, x => by unfold movedN; rw [ite_eq_right (by omega)]; rfl
  | n + 1, m, d, s, hd, hs, hj, x => by
    have d1 : (d + 1).toNat = d.toNat + 1 := add_nat (n := 1) (by omega)
    have s1 : (s + 1).toNat = s.toNat + 1 := add_nat (n := 1) (by omega)
    show movsUp (writeN m d (m s.toNat).toUInt64 1) (d + 1) (s + 1) n x = _
    rw [movsUp_nat (by omega) (by omega) (by omega)]
    unfold movedN
    rw [d1, s1]
    simp only [writeN1_at]
    by_cases h0 : x = d.toNat
    · subst h0
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self, Nat.add_zero]
    · by_cases h : d.toNat ≤ x ∧ x < d.toNat + (n + 1)
      · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right (by omega)]; congr 1; omega
      · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right h0]

theorem movsDown_nat {D S : Nat} (hj : S < D) : ∀ {n : Nat} {m : Nat → UInt8} {d s : UInt64}, D + n < 2 ^ 64 → S + n < 2 ^ 64 →
    (0 < n → d.toNat = D + n - 1 ∧ s.toNat = S + n - 1) → ∀ x, movsDown m d s n x = movedN m D S n x
  | 0, m, d, s, _, _, _, x => by unfold movedN; rw [ite_eq_right (by omega)]; rfl
  | n + 1, m, d, s, hd, hs, ha, x => by
    obtain ⟨hd', hs'⟩ := ha (by omega)
    show movsDown (writeN m d (m s.toNat).toUInt64 1) (d - 1) (s - 1) n x = _
    rw [movsDown_nat hj (by omega) (by omega) fun h => by
      have a1 : (d - 1).toNat = d.toNat - 1 := down_toNat (n := 1) (by omega)
      have a2 : (s - 1).toNat = s.toNat - 1 := down_toNat (n := 1) (by omega)
      omega]
    unfold movedN
    simp only [writeN1_at]
    by_cases h0 : x = d.toNat
    · rw [ite_eq_right (by omega), ite_eq_left h0, ite_eq_left (by omega)]; congr 1; omega
    · by_cases h : D ≤ x ∧ x < D + n
      · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right h0, ite_eq_right (by omega)]

/-! ## The code -/

theorem cmp_be (m : X) (a b : UInt64) : Cc.be.holds (m.setFlags (Alu.flags .cmp a b)) = decide (a.toNat ≤ b.toNat) := by
  show (decide (a < b) || a - b == 0) = _
  by_cases h : a.toNat ≤ b.toNat
  · rw [decide_eq_true h]
    rcases Nat.lt_or_eq_of_le h with h | h
    · rw [decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h)]; rfl
    · have := UInt64.toNat_inj.mp h; subst this; simp
  · rw [decide_eq_false h, decide_eq_false (fun c => h (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp c)))]
    have := toNat_lt64 a
    have : a - b ≠ 0 := fun c => by
      have := congrArg UInt64.toNat c
      rw [UInt64.toNat_sub] at this; simp only [UInt64.toNat_zero] at this; omega
    simp [this]

theorem cmp_b (m : X) (a b : UInt64) : Cc.b.holds (m.setFlags (Alu.flags .cmp a b)) = decide (a.toNat < b.toNat) := by
  show decide (a < b) = _
  by_cases h : a.toNat < b.toNat
  · rw [decide_eq_true h, decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h)]
  · rw [decide_eq_false h, decide_eq_false (fun c => h (UInt64.lt_iff_toNat_lt.mp c))]

theorem cmp_ae (m : X) (a b : UInt64) : Cc.ae.holds (m.setFlags (Alu.flags .cmp a b)) = decide (b.toNat ≤ a.toNat) := by
  have := cmp_b m a b
  show (!Cc.b.holds _) = _
  rw [this]
  by_cases h : a.toNat < b.toNat
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

theorem cmp_a (m : X) (a b : UInt64) : Cc.a.holds (m.setFlags (Alu.flags .cmp a b)) = decide (b.toNat < a.toNat) := by
  have := cmp_be m a b
  have e : ∀ m : X, Cc.a.holds m = !Cc.be.holds m := fun m => by show (!m.cf && !m.zf) = !(m.cf || m.zf); cases m.cf <;> cases m.zf <;> rfl
  rw [e, this]
  by_cases h : a.toNat ≤ b.toNat
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

section
variable {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {st : List UInt64} {m m' : X}

/-- The `n` bytes from `a` on are off the stack and do not wrap. -/
structure Span (sp : UInt64) (cap : Nat) (a : UInt64) (n : Nat) : Prop where
  top : a.toNat + n < 2 ^ 64
  off : ∀ x, a.toNat ≤ x → x < a.toNat + n → Off sp cap x

theorem Span.at {a : UInt64} {n : Nat} (h : Span sp cap a n) (i : Nat) (hi : i < n) : Off sp cap (a + i.toUInt64).toNat := by
  have e : (a + i.toUInt64).toNat = a.toNat + i := add_nat (by have := h.top; omega)
  rw [e]; exact h.off _ (by omega) (by omega)

/-- Memory after a move, the source having been as in `M`. -/
theorem Stk.moved {d s : UInt64} {n : Nat} (h : Stk sp M cap st m) (hc : 8 * cap ≤ sp.toNat) (hd : Span sp cap d n) (hs : Span sp cap s n)
    (h4 : m'.reg 4 = m.reg 4) (hm : ∀ x, m'.mem x = movedN m.mem d.toNat s.toNat n x) : Stk sp (moveB M d s n) cap st m' := by
  refine h.mem hc h4 (fun x hx => ?_) fun x hx => ?_
  · rw [hm]; unfold movedN; rw [ite_eq_right fun ⟨h1, h2⟩ => hx (hd.off x h1 h2)]
  · rw [hm, moveB_nat _ hd.top hs.top]; unfold movedN
    split
    · rename_i h1; exact h.oth _ (hs.off _ (by omega) (by omega))
    · exact h.oth x hx

theorem ofNat_toNat' (x : UInt64) : UInt64.ofNat x.toNat = x := UInt64.ofNat_toNat

theorem shl0 (x : UInt64) : x <<< UInt64.ofNat 0 = x := by
  apply u64_eq; rw [UInt64.toNat_shiftLeft]
  have := toNat_lt64 x
  show x.toNat <<< (0 % 64) % 2 ^ 64 = _
  rw [Nat.zero_mod, Nat.shiftLeft_zero]; omega

theorem ff_toNat {x : UInt64} (h : 0 < x.toNat) : (x + sx8 0xFF).toNat = x.toNat - 1 := by
  have := toNat_lt64 x
  have e : (sx8 0xFF).toNat = 2 ^ 64 - 1 := by decide
  rw [UInt64.toNat_add, e]; omega

theorem f_movsb (here : Nat) (r : List UInt8) : fetch here (0xF3 :: 0xA4 :: r) = some (.repMovsb, 2) := by cases r <;> rfl

/-- RDI the destination, RSI the source, RCX the count. -/
theorem memmove_h (hc : 8 * cap ≤ sp.toNat) {R : Nat → UInt64} (hd : Span sp cap (R 7) (R 1).toNat) (hs : Span sp cap (R 6) (R 1).toNat) :
    Hoare memmoveT (fun m => m.reg = R ∧ Stk sp M cap st m) (fun m' => Stk sp (moveB M (R 7) (R 6) (R 1).toNat) cap st m' ∧
      ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 6 → p ≠ 7 → m'.reg p = R p) := by
  intro code rest base a hb hdr m hm ⟨hR, hS⟩
  subst hR
  have ld := hd.top; have ls := hs.top
  -- up, from `a + 30`
  have up : ∀ m1 : X, m1.rip = a + 30 → m1.mem = m.mem → (∀ p, p ≠ 0 → m1.reg p = m.reg p) →
      ((m.reg 7).toNat ≤ (m.reg 6).toNat ∨ (m.reg 6).toNat + (m.reg 1).toNat ≤ (m.reg 7).toNat) →
      Reaches code base (fun m' => m'.rip = a + memmoveT.length ∧ Stk sp (moveB M (m.reg 7) (m.reg 6) (m.reg 1).toNat) cap st m' ∧
        ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 6 → p ≠ 7 → m'.reg p = m.reg p) m1 := by
    intro m1 r1 e1 g1 hj
    refine stepAt hdr hb (o := 30) (by decide) (i := .repMovsb) (len := 2) (f_movsb _ rest) r1 ⟨_, .repMovsb⟩ fun m2 h2 => ?_
    cases h2
    refine .done ⟨rfl, ?_, fun p h0 h1 h6 h7 => ?_⟩
    · refine hS.moved hc hd hs (by dsimp only; rw [upd_ne (by decide), upd_ne (by decide), upd_ne (by decide)]; exact g1 4 (by decide)) fun x => ?_
      dsimp only
      rw [e1, g1 7 (by decide), g1 6 (by decide), g1 1 (by decide)]
      exact movsUp_nat ld ls hj x
    · dsimp only; rw [upd_ne h1, upd_ne h7, upd_ne h6]; exact g1 p h0
  refine stepAt hdr hb (o := 0) (by decide) (i := .alu .cmp 7 6) (len := 3) rfl hm ⟨_, .cmp⟩ fun m1 h1 => ?_
  cases h1 with
  | alu h => exact absurd rfl h
  | cmp =>
  refine stepAt hdr hb (o := 3) (by decide) (i := .jcc .be (a + 3 + 2 + 25)) (len := 2) rfl rfl ⟨_, .jcc⟩ fun m2 h2 => ?_
  cases h2
  rw [cmp_be]
  by_cases c1 : (m.reg 7).toNat ≤ (m.reg 6).toNat
  · rw [decide_eq_true c1]
    exact up _ (by show ((a : Int) + 3 + 2 + 25).toNat = _; omega) rfl (fun _ _ => rfl) (.inl c1)
  rw [decide_eq_false c1]
  refine stepAt hdr hb (o := 5) (by decide) (i := .leaX 0 6 1 0 0) (len := 4) rfl rfl ⟨_, .leaX⟩ fun m3 h3 => ?_
  cases h3
  refine stepAt hdr hb (o := 9) (by decide) (i := .alu .cmp 7 0) (len := 3) rfl rfl ⟨_, .cmp⟩ fun m4 h4 => ?_
  cases h4 with
  | alu h => exact absurd rfl h
  | cmp =>
  refine stepAt hdr hb (o := 12) (by decide) (i := .jcc .ae (a + 12 + 2 + 16)) (len := 2) rfl rfl ⟨_, .jcc⟩ fun m5 h5 => ?_
  cases h5
  have e0 : (upd m.reg 0 (m.reg 6 + m.reg 1 <<< UInt64.ofNat 0 + 0) 0).toNat = (m.reg 6).toNat + (m.reg 1).toNat := by
    rw [upd_eq, shl0, UInt64.add_zero, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [cmp_ae]
  simp only [X.setFlags, e0, upd_ne (show (7 : Nat) ≠ 0 by decide)]
  by_cases c2 : (m.reg 6).toNat + (m.reg 1).toNat ≤ (m.reg 7).toNat
  · rw [decide_eq_true c2]
    exact up _ (by show ((a : Int) + 12 + 2 + 16).toNat = _; omega) rfl (fun p hp => by dsimp only; rw [upd_ne hp]) (.inr c2)
  rw [decide_eq_false c2]
  refine stepAt hdr hb (o := 14) (by decide) (i := .leaX 6 6 1 0 (sx8 0xFF)) (len := 5) rfl rfl ⟨_, .leaX⟩ fun m6 h6 => ?_
  cases h6
  refine stepAt hdr hb (o := 19) (by decide) (i := .leaX 7 7 1 0 (sx8 0xFF)) (len := 5) rfl rfl ⟨_, .leaX⟩ fun m7 h7 => ?_
  cases h7
  refine stepAt hdr hb (o := 24) (by decide) (i := .repMovsbD) (len := 4) rfl rfl ⟨_, .repMovsbD⟩ fun m8 h8 => ?_
  cases h8
  refine stepAt hdr hb (o := 28) (by decide) (i := .jmp (a + 28 + 2 + 2)) (len := 2) rfl rfl ⟨_, .jmp⟩ fun m9 h9 => ?_
  cases h9
  simp only [shl0, upd, Nat.reduceEqDiff, ↓reduceIte]
  refine .done ⟨by show ((a : Int) + 28 + 2 + 2).toNat = a + 32; omega, ?_, fun p h0 h1 h6 h7 => by dsimp only; rw [upd_ne h1, upd_ne h7, upd_ne h6, upd_ne h7, upd_ne h6, upd_ne h0]⟩
  refine hS.moved hc hd hs rfl fun x => ?_
  refine movsDown_nat (by omega) ld ls (fun hp => ?_) x
  constructor
  · rw [ff_toNat] <;> rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [ff_toNat] <;> rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
end

end Mvmproof
