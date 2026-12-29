import Keyproof.Proof.Aes2

/-! # GCM-DOT, GCM-WIPE, GCM-KEY -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false

/-- GCM-DOT's result: `a * b * x^-128`, the fold by the polynomial in `p` (XMM13). -/
def dotR (o : Ops) (a b p : V) : V :=
  let t1 := o.pclmul a b 0x00
  let t3 := o.pclmul a b 0x10 ^^^ o.pclmul a b 0x01
  let f1 := (pshufd t1 0x4E ^^^ o.pclmul t1 p 0x10) ^^^ t3
  o.pclmul a b 0x11 ^^^ (pshufd f1 0x4E ^^^ o.pclmul f1 p 0x10)

def DotPost (H : Hw) (c c' : C) : Prop :=
  ∃ x : Nat → V, c' = retM c c.mem x ∧ x 0 = dotR H.ops (c.xmm 0) (c.xmm 10) (c.xmm 13) ∧ ∀ q, 4 ≤ q → x q = c.xmm q

theorem dot_spec (H : Hw) {P : C → Prop} (c : C) (d : Nat) (hr : c.rip = 0x21518) (hcall : Call c d)
    (k : ∀ c', DotPost H c c' → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c', Reach H c c' ∧ P c' := by
  obtain ⟨hc, hok, hst, hz⟩ := hcall
  obtain ⟨rip, reg, x, fl, mem, ok⟩ := c
  simp only at hr
  subst hr
  xstep at_518
  xstep at_51C
  xstep at_523
  xstep at_527
  xstep at_52E
  xstep at_532
  xstep at_539
  xstep at_540
  xstep at_544
  xstep at_548
  xstep at_54F
  xstep at_554
  xstep at_558
  xstep at_55C
  xstep at_560
  xstep at_567
  xstep at_56C
  xstep at_570
  refine reach_ret (at_574 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok hst hz ?_
  apply k
  refine ⟨_, retM_eq _ _ _ rfl rfl rfl rfl rfl, ?_, ?_⟩
  · simp [dotR]
  · intro q hq
    have : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 ∧ q ≠ 3 := by omega
    simp [this]

def WipePost (c c' : C) : Prop := ∃ x : Nat → V, c' = retM c c.mem x ∧ ∀ q < 16, x q = 0

theorem bv_xor_self (x : V) : (x ^^^ x) = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp

theorem wipe_spec (H : Hw) {P : C → Prop} (c : C) (d : Nat) (hr : c.rip = 0x21289) (hcall : Call c d)
    (k : ∀ c', WipePost c c' → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c', Reach H c c' ∧ P c' := by
  obtain ⟨hc, hok, hst, hz⟩ := hcall
  obtain ⟨rip, reg, x, fl, mem, ok⟩ := c
  simp only at hr
  subst hr
  xstep at_289
  xstep at_28D
  xstep at_291
  xstep at_295
  xstep at_299
  xstep at_29D
  xstep at_2A1
  xstep at_2A5
  xstep at_2A9
  xstep at_2AE
  xstep at_2B3
  xstep at_2B8
  xstep at_2BD
  xstep at_2C2
  xstep at_2C7
  xstep at_2CC
  refine reach_ret (at_2D1 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok hst hz ?_
  apply k
  refine ⟨_, retM_eq _ _ _ rfl rfl rfl rfl rfl, ?_⟩
  intro q hq
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨
      q = 13 ∨ q = 14 ∨ q = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [bv_xor_self]

end Keyproof.Proof
