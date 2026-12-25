import Mvmproof.Proofs.BlkLoop

/-! # The pixel loop of `bulk-move` -/
namespace Mvmproof
variable [Gca]

section
variable {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {st : List UInt64} {m m' : X}

/-! ## To 3-byte pixels -/

theorem write3 (N : Nat → UInt8) (a v : UInt64) (x : Nat) :
    writeN (writeN N a v 2) (a + 2) (v.toUInt32 >>> (0x10 &&& 31)).toUInt64 1 x = writeN N a v 3 x := by
  have ha := toNat_lt64 a
  have b2 : (v.toUInt32 >>> (0x10 &&& 31)).toUInt64.toUInt8 = (v >>> (8 * (a + 2 - a))).toUInt8 := by
    rw [add_sub_left']
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, UInt32.toNat_toUInt64, UInt32.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_toUInt32]
    show (v.toNat % 2 ^ 32) >>> 16 % 2 ^ 8 = v.toNat >>> 16 % 2 ^ 8
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega
  by_cases hx : x < 2 ^ 64
  · by_cases h2 : x = (a + 2).toNat
    · subst h2
      have e2 : (a + 2 - a).toNat = 2 := by rw [add_sub_left']; rfl
      unfold writeN
      simp only [UInt64.ofNat_toNat]
      rw [ite_eq_left ⟨by rw [UInt64.sub_self]; decide, toNat_lt64 _⟩, ite_eq_left ⟨by rw [e2]; decide, toNat_lt64 _⟩, ← b2, UInt64.sub_self]
      rfl
    · rw [writeN1_other _ _ _ h2]
      unfold writeN
      have k : (UInt64.ofNat x - a).toNat < 3 ↔ (UInt64.ofNat x - a).toNat < 2 := by
        constructor
        · intro h
          refine Classical.byContradiction fun c => h2 ?_
          have e : UInt64.ofNat x - a = 2 := u64_eq (by show _ = 2; omega)
          rw [← e, UInt64.add_comm, UInt64.sub_add_cancel, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hx]
        · omega
      simp only [k]
  · rw [writeN1_other _ _ _ (by have := toNat_lt64 (a + 2); omega)]
    unfold writeN; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem pix_turn {code rest : List UInt8} {base a : Nat} (hb : base ≤ a) (hdr : code.drop (a - base) = pixT ++ rest) (hc : 8 * cap ≤ sp.toNat)
    {n : Nat} (hm : m.rip = a + 9) (h1 : (m.reg 1).toNat = n + 1) (hS : Stk sp M cap st m)
    (hd : ∀ i : Nat, i < 3 → Off sp cap (m.reg 7 + i.toUInt64).toNat) (hs : ∀ i : Nat, i < 4 → Off sp cap (m.reg 6 + i.toUInt64).toNat) :
    Reaches code base (Turn sp cap st n (a + 9) (a + 37) 3 4 (writeN M (m.reg 7) (readZ M (m.reg 6) 4) 3) m) m := by
  have rd := Stk.readZ hS (w := 4) hs
  stp hdr hb 9 (.loadZ 4 0 6 0) .loadZ
  stp hdr hb 11 (.storeN 2 7 0 0) .storeN
  stp hdr hb 14 (.shr32 0 0x10) (.shr32 (zf := false) (sf := false) (cf := false) (of := false))
  stp hdr hb 17 (.storeN 1 7 2 0) .storeN
  stp hdr hb 20 (.aluImm .add 6 4) (.aluImm (by decide))
  stp hdr hb 24 (.aluImm .add 7 3) (.aluImm (by decide))
  stp hdr hb 28 (.dec 1) .dec
  stp hdr hb 31 (.jcc .ne (a + 31 + 6 - 28)) .jcc
  refine .done ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (if (!(m.reg 1 - 1 == 0)) = true then _ else _) = _
    rw [dec_z h1]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, decide_false, Bool.not_false, ↓reduceIte]; omega
  · exact dec_nat h1
  · rfl
  · rfl
  · refine hS.write hc rfl hd ?_
    simp only [X.setFlags, upd, UInt64.add_zero, Nat.reduceEqDiff, ↓reduceIte]
    rw [← rd]; exact funext (write3 _ _ _)
  · intro p h0 h1 h6 h7
    simp [X.setFlags, upd, h0, h1, h6, h7]

theorem pix_loop {code rest : List UInt8} {base a : Nat} (hb : base ≤ a) (hdr : code.drop (a - base) = pixT ++ rest) (hc : 8 * cap ≤ sp.toNat) :
    ∀ (n : Nat) (M : Nat → UInt8) (m : X), m.rip = a + 9 → (m.reg 1).toNat = n + 1 → Stk sp M cap st m →
      Span sp cap (m.reg 7) (3 * (n + 1)) → Span sp cap (m.reg 6) (4 * (n + 1)) →
      Reaches code base (fun m' => m'.rip = a + 37 ∧ Stk sp (pixUp M (m.reg 7) (m.reg 6) (n + 1)) cap st m' ∧ Kept4 m m') m := by
  intro n
  induction n with
  | zero =>
    intro M m hm h1 hS hd hs
    exact (pix_turn hb hdr hc hm h1 hS (mul4 hd).head (mul4 hs).head).mono fun m' h => ⟨h.rip, h.stk, h.kept⟩
  | succ n ih =>
    intro M m hm h1 hS hd hs
    refine (pix_turn hb hdr hc hm h1 hS (mul4 hd).head (mul4 hs).head).trans fun m1 h => ?_
    refine (ih _ m1 h.rip h.cx h.stk (by rw [h.di]; exact (mul4 hd).tail.2) (by rw [h.si]; exact (mul4 hs).tail.2)).mono fun m2 ⟨r2, s2, k2⟩ => ⟨r2, ?_, h.kept.trans k2⟩
    rw [h.di, h.si] at s2; exact s2

theorem pix_h (hc : 8 * cap ≤ sp.toNat) {R : Nat → UInt64} (hd : Span sp cap (R 7) (3 * (R 1).toNat)) (hs : Span sp cap (R 6) (4 * (R 1).toNat)) :
    Hoare pixT (fun m => m.reg = R ∧ Stk sp M cap st m) (fun m' => Stk sp (pixUp M (R 7) (R 6) (R 1).toNat) cap st m' ∧
      ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 6 → p ≠ 7 → m'.reg p = R p) := by
  intro code rest base a hb hdr m hm ⟨hR, hS⟩
  subst hR
  refine entry hb hdr (k := 28) (by decide) rfl rfl hm fun m1 r1 g1 e1 => ?_
  have hS1 : Stk sp M cap st m1 := hS.reg (by rw [g1]) e1
  cases hn : (m.reg 1).toNat with
  | zero => rw [ite_eq_left hn] at r1; exact .done ⟨r1, hS1, fun p _ _ _ _ => by rw [g1]⟩
  | succ n =>
    rw [ite_eq_right (by omega)] at r1
    rw [hn] at hd hs
    refine (pix_loop hb hdr hc n M m1 r1 (by rw [g1]; exact hn) hS1 (by rw [g1]; exact hd) (by rw [g1]; exact hs)).mono fun m' ⟨r, s, k⟩ => ?_
    unfold Kept4 at k; rw [g1] at s k; exact ⟨r, s, k⟩

end
end Mvmproof
