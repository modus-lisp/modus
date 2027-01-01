import Mvmproof.Proofs.BlkLoop

/-! # The string fills -/
namespace Mvmproof
variable [Gca]

section
variable {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {st : List UInt64} {m m' : X}

theorem Stk.stos (hc : 8 * cap ≤ sp.toNat) {a v : UInt64} {w n : Nat} (h : Stk sp M cap st m) (hd : Span sp cap a (w * n))
    (h4 : m'.reg 4 = m.reg 4) (hm : m'.mem = stosUp m.mem a v w n) : Stk sp (stosUp M a v w n) cap st m' := by
  obtain ⟨h1, h2⟩ := stosUp_two (N := m.mem) (N' := M) (a := a) (v := v) (w := w) (n := n) h.oth fun i hi => hd.at i hi
  exact h.mem hc h4 (fun x hx => by rw [hm]; exact h2 x hx) fun x hx => by rw [hm]; exact h1 x hx

theorem f_stosb (here : Nat) (r : List UInt8) : fetch here (0xF3 :: 0xAA :: r) = some (.repStos 1, 2) := by cases r <;> rfl

theorem stos8_h (hc : 8 * cap ≤ sp.toNat) {R : Nat → UInt64} (hd : Span sp cap (R 7) (8 * (R 1).toNat)) :
    Hoare [0xF3, 0x48, 0xAB] (fun m => m.reg = R ∧ Stk sp M cap st m) (fun m' => Stk sp (stosUp M (R 7) (R 0) 8 (R 1).toNat) cap st m' ∧
      ∀ p, p ≠ 1 → p ≠ 7 → m'.reg p = R p) := by
  intro code rest base a hb hdr m hm ⟨hR, hS⟩
  subst hR
  refine stepAt hdr hb (o := 0) (by decide) (i := .repStos 8) (len := 3) rfl hm ⟨_, .repStos⟩ ?_
  intro _ hx; cases hx
  exact .done ⟨rfl, hS.stos hc hd rfl rfl, fun p p1 p7 => by simp [upd, p1, p7]⟩

theorem stos1_h (hc : 8 * cap ≤ sp.toNat) {R : Nat → UInt64} (hd : Span sp cap (R 7) (R 1).toNat) :
    Hoare [0xF3, 0xAA] (fun m => m.reg = R ∧ Stk sp M cap st m) (fun m' => Stk sp (stosUp M (R 7) (R 0) 1 (R 1).toNat) cap st m' ∧
      ∀ p, p ≠ 1 → p ≠ 7 → m'.reg p = R p) := by
  intro code rest base a hb hdr m hm ⟨hR, hS⟩
  subst hR
  refine stepAt hdr hb (o := 0) (by decide) (i := .repStos 1) (len := 2) (f_stosb _ _) hm ⟨_, .repStos⟩ ?_
  intro _ hx; cases hx
  exact .done ⟨rfl, hS.stos hc (by rw [Nat.one_mul]; exact hd) rfl rfl, fun p p1 p7 => by simp [upd, p1, p7]⟩

/-- `rep movsb` alone: the raw copy, which only goes up. -/
theorem movs_h (hc : 8 * cap ≤ sp.toNat) {R : Nat → UInt64} (hd : Span sp cap (R 7) (R 1).toNat) (hs : Span sp cap (R 6) (R 1).toNat)
    (hj : (R 7).toNat ≤ (R 6).toNat ∨ (R 6).toNat + (R 1).toNat ≤ (R 7).toNat) :
    Hoare [0xF3, 0xA4] (fun m => m.reg = R ∧ Stk sp M cap st m) (fun m' => Stk sp (moveB M (R 7) (R 6) (R 1).toNat) cap st m' ∧
      ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 6 → p ≠ 7 → m'.reg p = R p) := by
  intro code rest base a hb hdr m hm ⟨hR, hS⟩
  subst hR
  refine stepAt hdr hb (o := 0) (by decide) (i := .repMovsb) (len := 2) (f_movsb _ rest) hm ⟨_, .repMovsb⟩ ?_
  intro _ hx; cases hx
  refine .done ⟨rfl, ?_, fun p h0 h1 h6 h7 => ?_⟩
  · exact hS.moved hc hd hs (by dsimp only; rw [upd_ne (by decide), upd_ne (by decide), upd_ne (by decide)]) fun x => movsUp_nat hd.top hs.top hj x
  · dsimp only; rw [upd_ne h1, upd_ne h7, upd_ne h6]
end
end Mvmproof
