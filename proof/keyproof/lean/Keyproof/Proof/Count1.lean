import Keyproof.Proof.Ptest

/-! # COUNT: one comparison of a place with a pattern -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false
set_option maxRecDepth 20000

theorem sete_val (b0 : UInt64) (hb : b0 = 0 ∨ b0 = 1) (t : Bool) :
    ((b0 &&& 0xFFFFFFFFFFFFFF00) ||| UInt64.ofNat ((if t = true then 1 else 0) % 256)) = if t = true then 1 else 0 := by
  rcases hb with rfl | rfl <;> cases t <;> decide

theorem sete_eq (b0 : UInt64) (hb : b0 = 0 ∨ b0 = 1) (p w : V) :
    (b0 &&& 18446744073709551360 ||| UInt64.ofNat ((if cond ⟨decide True, false, false, decide (p ^^^ w = 0), false, false⟩ 4 = true then 1 else 0) % 256))
      = if w = p then 1 else 0 := by
  have : cond ⟨decide True, false, false, decide (p ^^^ w = 0), false, false⟩ 4 = decide (w = p) := by
    show decide (p ^^^ w = 0) = decide (w = p)
    exact decide_eq_decide.mpr (xor_zero_iff p w)
  rw [this]
  by_cases h : w = p <;> simp only [h, decide_true, decide_false, ite_true, ite_false] <;> rcases hb with rfl | rfl <;> decide

theorem add_bit (v : Nat) (hv : v < 2 ^ 32) (t : Prop) [Decidable t] :
    UInt64.ofNat (((UInt64.ofNat v).toNat % mask .d + (if t then (1 : UInt64) else 0).toNat % mask .d) % mask .d % mask .d)
      = UInt64.ofNat ((v + if t then 1 else 0) % 2 ^ 32) := by
  have hv' : (UInt64.ofNat v).toNat = v := by simp; omega
  rw [hv']
  by_cases h : t <;> simp [h, mask, W.bits] <;> omega

theorem blk_E0 (H : Hw) {Q : C → Prop} (S : C) (W : V) (v : Nat) (hv : v < 2 ^ 32)
    (hc : CodeOK S) (hok : RamOK S) (hr : S.rip = 0x210E0) (hx0 : S.xmm 0 = W) (hrax : S.reg 0 = 0 ∨ S.reg 0 = 1)
    (hR : S.reg 8 = UInt64.ofNat v)
    (k : ∀ S' : C, S'.rip = 0x210F4 → S'.reg 0 = (if W = S.xmm 8 then 1 else 0) →
      S'.reg 8 = UInt64.ofNat ((v + if W = S.xmm 8 then 1 else 0) % 2 ^ 32) →
      (∀ q, q ≠ 0 → q ≠ 8 → S'.reg q = S.reg q) → (∀ q, q ≠ 1 → S'.xmm q = S.xmm q) → S'.mem = S.mem → S'.ok = S.ok →
      CodeOK S' → ∃ c', Reach H S' c' ∧ Q c') : ∃ c', Reach H S c' ∧ Q c' := by
  xstep at_0E0
  xstep at_0E5
  pstep at_0E9 0xE9
  gstep at_0EE
  gstep at_0F1
  refine k _ rfl ?_ ?_ ?_ ?_ rfl rfl hc
  · simp only [ite_true, ite_false, Nat.reduceEqDiff]; rw [sete_eq _ hrax, hx0]
  · simp only [ite_true]; rw [sete_eq _ hrax, hR, hx0, add_bit v hv]
  · intro q h0 h8; simp [h0, h8]
  · intro q h1; simp [h1]
theorem blk_0F4 (H : Hw) {Q : C → Prop} (S : C) (W : V) (v : Nat) (hv : v < 2 ^ 32)
    (hc : CodeOK S) (hok : RamOK S) (hr : S.rip = 0x210F4) (hx0 : S.xmm 0 = W) (hrax : S.reg 0 = 0 ∨ S.reg 0 = 1)
    (hR : S.reg 9 = UInt64.ofNat v)
    (k : ∀ S' : C, S'.rip = 0x21108 → S'.reg 0 = (if W = S.xmm 9 then 1 else 0) →
      S'.reg 9 = UInt64.ofNat ((v + if W = S.xmm 9 then 1 else 0) % 2 ^ 32) →
      (∀ q, q ≠ 0 → q ≠ 9 → S'.reg q = S.reg q) → (∀ q, q ≠ 1 → S'.xmm q = S.xmm q) → S'.mem = S.mem → S'.ok = S.ok →
      CodeOK S' → ∃ c', Reach H S' c' ∧ Q c') : ∃ c', Reach H S c' ∧ Q c' := by
  xstep at_0F4
  xstep at_0F9
  pstep at_0FD 0x0FD
  gstep at_102
  gstep at_105
  refine k _ rfl ?_ ?_ ?_ ?_ rfl rfl hc
  · simp only [ite_true, ite_false, Nat.reduceEqDiff]; rw [sete_eq _ hrax, hx0]
  · simp only [ite_true]; rw [sete_eq _ hrax, hR, hx0, add_bit v hv]
  · intro q h0 hR8; simp [h0, hR8]
  · intro q h1; simp [h1]
theorem blk_108 (H : Hw) {Q : C → Prop} (S : C) (W : V) (v : Nat) (hv : v < 2 ^ 32)
    (hc : CodeOK S) (hok : RamOK S) (hr : S.rip = 0x21108) (hx0 : S.xmm 0 = W) (hrax : S.reg 0 = 0 ∨ S.reg 0 = 1)
    (hR : S.reg 10 = UInt64.ofNat v)
    (k : ∀ S' : C, S'.rip = 0x2111B → S'.reg 0 = (if W = S.xmm 7 then 1 else 0) →
      S'.reg 10 = UInt64.ofNat ((v + if W = S.xmm 7 then 1 else 0) % 2 ^ 32) →
      (∀ q, q ≠ 0 → q ≠ 10 → S'.reg q = S.reg q) → (∀ q, q ≠ 1 → S'.xmm q = S.xmm q) → S'.mem = S.mem → S'.ok = S.ok →
      CodeOK S' → ∃ c', Reach H S' c' ∧ Q c') : ∃ c', Reach H S c' ∧ Q c' := by
  xstep at_108
  xstep at_10C
  pstep at_110 0x110
  gstep at_115
  gstep at_118
  refine k _ rfl ?_ ?_ ?_ ?_ rfl rfl hc
  · simp only [ite_true, ite_false, Nat.reduceEqDiff]; rw [sete_eq _ hrax, hx0]
  · simp only [ite_true]; rw [sete_eq _ hrax, hR, hx0, add_bit v hv]
  · intro q h0 hR8; simp [h0, hR8]
  · intro q h1; simp [h1]
theorem blk_11B (H : Hw) {Q : C → Prop} (S : C) (W : V) (v : Nat) (hv : v < 2 ^ 32)
    (hc : CodeOK S) (hok : RamOK S) (hr : S.rip = 0x2111B) (hx0 : S.xmm 0 = W) (hrax : S.reg 0 = 0 ∨ S.reg 0 = 1)
    (hR : S.reg 10 = UInt64.ofNat v)
    (k : ∀ S' : C, S'.rip = 0x2112E → S'.reg 0 = (if W = S.xmm 6 then 1 else 0) →
      S'.reg 10 = UInt64.ofNat ((v + if W = S.xmm 6 then 1 else 0) % 2 ^ 32) →
      (∀ q, q ≠ 0 → q ≠ 10 → S'.reg q = S.reg q) → (∀ q, q ≠ 1 → S'.xmm q = S.xmm q) → S'.mem = S.mem → S'.ok = S.ok →
      CodeOK S' → ∃ c', Reach H S' c' ∧ Q c') : ∃ c', Reach H S c' ∧ Q c' := by
  xstep at_11B
  xstep at_11F
  pstep at_123 0x123
  gstep at_128
  gstep at_12B
  refine k _ rfl ?_ ?_ ?_ ?_ rfl rfl hc
  · simp only [ite_true, ite_false, Nat.reduceEqDiff]; rw [sete_eq _ hrax, hx0]
  · simp only [ite_true]; rw [sete_eq _ hrax, hR, hx0, add_bit v hv]
  · intro q h0 hR8; simp [h0, hR8]
  · intro q h1; simp [h1]
theorem blk_12E (H : Hw) {Q : C → Prop} (S : C) (W : V) (v : Nat) (hv : v < 2 ^ 32)
    (hc : CodeOK S) (hok : RamOK S) (hr : S.rip = 0x2112E) (hx0 : S.xmm 0 = W) (hrax : S.reg 0 = 0 ∨ S.reg 0 = 1)
    (hR : S.reg 10 = UInt64.ofNat v)
    (k : ∀ S' : C, S'.rip = 0x21142 → S'.reg 0 = (if W = S.xmm 10 then 1 else 0) →
      S'.reg 10 = UInt64.ofNat ((v + if W = S.xmm 10 then 1 else 0) % 2 ^ 32) →
      (∀ q, q ≠ 0 → q ≠ 10 → S'.reg q = S.reg q) → (∀ q, q ≠ 1 → S'.xmm q = S.xmm q) → S'.mem = S.mem → S'.ok = S.ok →
      CodeOK S' → ∃ c', Reach H S' c' ∧ Q c') : ∃ c', Reach H S c' ∧ Q c' := by
  xstep at_12E
  xstep at_133
  pstep at_137 0x137
  gstep at_13C
  gstep at_13F
  refine k _ rfl ?_ ?_ ?_ ?_ rfl rfl hc
  · simp only [ite_true, ite_false, Nat.reduceEqDiff]; rw [sete_eq _ hrax, hx0]
  · simp only [ite_true]; rw [sete_eq _ hrax, hR, hx0, add_bit v hv]
  · intro q h0 hR8; simp [h0, hR8]
  · intro q h1; simp [h1]
end Keyproof.Proof
