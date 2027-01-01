import Keyproof.Proof.Count2

/-! # COUNT: the rows, and the whole -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false
set_option maxRecDepth 20000

theorem rd_code8 {c : C} (hc : CodeOK c) (off : Nat) (h : off + 8 ≤ 1472) :
    rd c.mem (0x21000 + UInt64.ofNat off) 8 = (List.range 8).foldr (fun i acc => (Block.bytes.getD (off + i) 0).toNat + 256 * acc) 0 := by
  simp only [rd]
  apply foldr_congr_mem
  intro i hi b
  have hi' := List.mem_range.mp hi
  rw [show (0x21000 : UInt64) + UInt64.ofNat off + UInt64.ofNat i = 0x21000 + UInt64.ofNat (off + i) by
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add]; omega]
  rw [hc (off + i) (by omega)]

/-- The scan's table, as the block holds it: row `r` at `0x21160 + 24 r`, and after the fifth a row of zeros. -/
theorem table_row {c : C} (hc : CodeOK c) (r : Nat) (hr : r ≤ 5) (k : Nat) (hk : k < 3) :
    rd c.mem (UInt64.ofNat (0x21160 + 24 * r + 8 * k)) 8 =
      if k = 0 then (row r).1 else if k = 1 then (row r).2.1 else (row r).2.2 := by
  rw [show UInt64.ofNat (0x21160 + 24 * r + 8 * k) = 0x21000 + UInt64.ofNat (0x160 + 24 * r + 8 * k) by
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add]; omega]
  rw [rd_code8 hc _ (by omega)]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> decide

theorem tbl_ea (t : C) (next dsp : UInt64) (r kk : Nat) (hr : r ≤ 5) (hk : kk < 3) (hd : dsp.toNat = 8 * kk)
    (h6 : t.reg 6 = UInt64.ofNat (0x21160 + 24 * r)) :
    C.ea t next ⟨some 6, none, dsp, false⟩ = UInt64.ofNat (0x21160 + 24 * r + 8 * kk) := by
  simp only [C.ea, h6, Bool.false_eq_true, ite_false, UInt64.zero_add, UInt64.add_zero]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, hd]
  simp <;> omega

/-- The range loop's head, to the JZ: the row's three words loaded, RSI past them, RCX tested. -/
theorem range_head (H : Hw) {Q : C → Prop} (c : C) (hram : RamOK c) (r : Nat) (s : C) (hi : RInv c r s)
    (k : ∀ s' : C, s'.rip = 0x210D6 → s'.reg 7 = UInt64.ofNat (row r).1 → s'.reg 1 = UInt64.ofNat (row r).2.1 →
      s'.reg 2 = UInt64.ofNat (row r).2.2 → s'.reg 6 = UInt64.ofNat (0x21160 + 24 * (r + 1)) →
      (∀ q, q ≠ 1 → q ≠ 2 → q ≠ 6 → q ≠ 7 → s'.reg q = s.reg q) → cond s'.fl 4 = decide ((row r).2.1 = 0) →
      s'.mem = s.mem → s'.ok = s.ok → s'.xmm = s.xmm → CodeOK s' → ∃ c', Reach H s' c' ∧ Q c') :
    ∃ c', Reach H s c' ∧ Q c' := by
  have hc := hi.code
  have hok : RamOK s := by intro a ha; rw [hi.ok]; exact hram a ha
  have hr := hi.rip
  have hrle := hi.rle
  have htab : ∀ kk < 3, ∀ i < 8, InRam (UInt64.ofNat (0x21160 + 24 * r + 8 * kk) + UInt64.ofNat i).toNat ∧
      ¬ Sec (UInt64.ofNat (0x21160 + 24 * r + 8 * kk) + UInt64.ofNat i).toNat := by
    intro kk hk i hi'
    have : (UInt64.ofNat (0x21160 + 24 * r + 8 * kk) + UInt64.ofNat i).toNat = 0x21160 + 24 * r + 8 * kk + i := by
      simp [UInt64.toNat_add]; omega
    rw [this]; unfold InRam Sec KeyByte keysLo msgPage; omega
  have hv : ∀ kk < 3, rd s.mem (UInt64.ofNat (0x21160 + 24 * r + 8 * kk)) 8 =
      if kk = 0 then (row r).1 else if kk = 1 then (row r).2.1 else (row r).2.2 := by
    intro kk hk; exact table_row hc r hrle kk hk
  have h6 : s.reg 6 = UInt64.ofNat (0x21160 + 24 * r) := hi.rsi
  refine reach_load (at_0C4 hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) hok (by decide)
    (fun i hi' => by rw [tbl_ea s _ _ r 0 hrle (by decide) rfl h6]; exact htab 0 (by decide) i hi') (by simp [zr]) ?_
  try dsimp only
  rw [tbl_ea s _ _ r 0 hrle (by decide) rfl h6]
  simp only [W.bits, Nat.reduceDiv]
  rw [hv 0 (by decide)]
  simp only [ite_true, mask, W.bits]
  refine reach_load (at_0C7 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (by decide)
    (fun i hi' => by rw [tbl_ea _ _ _ r 1 hrle (by decide) rfl (by simp [h6])]; exact htab 1 (by decide) i hi') (by simp [zr]) ?_
  try dsimp only
  rw [tbl_ea _ _ _ r 1 hrle (by decide) rfl (by simp [h6])]
  simp only [W.bits, Nat.reduceDiv]
  rw [hv 1 (by decide)]
  simp only [ite_true, ite_false, mask, W.bits, Nat.reduceEqDiff]
  refine reach_load (at_0CB hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok (by decide)
    (fun i hi' => by rw [tbl_ea _ _ _ r 2 hrle (by decide) rfl (by simp [h6])]; exact htab 2 (by decide) i hi') (by simp [zr]) ?_
  try dsimp only
  rw [tbl_ea _ _ _ r 2 hrle (by decide) rfl (by simp [h6])]
  simp only [W.bits, Nat.reduceDiv]
  rw [hv 2 (by decide)]
  simp only [ite_true, ite_false, mask, W.bits, Nat.reduceEqDiff]
  gstep at_0CF
  gstep at_0D3
  have hlt : ∀ x : Nat, x < 2 ^ 32 → x % 2 ^ 64 = x := fun x hx => Nat.mod_eq_of_lt (by omega)
  have hb : (row r).1 < 2 ^ 32 ∧ (row r).2.1 < 2 ^ 32 ∧ (row r).2.2 < 2 ^ 32 := by
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl rfl hc
  · simp [hlt _ hb.1]
  · simp [hlt _ hb.2.1]
  · simp [hlt _ hb.2.2]
  · apply UInt64.toNat_inj.mp; simp [h6, UInt64.toNat_add, mask, W.bits]; omega
  · intro q h1 h2 h6' h7; simp [h1, h2, h6', h7]
  · simp [Keyproof.cond, szp, hlt _ hb.2.1, Nat.and_self, mask, W.bits]

end Keyproof.Proof
