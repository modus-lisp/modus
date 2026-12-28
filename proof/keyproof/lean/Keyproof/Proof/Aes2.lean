import Keyproof.Proof.Aes

/-! # GCM-AES: XMM0 encrypted under the key in XMM8, XMM9 -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false

/-- Two rounds of GCM-AES: the next two round keys, from AESKEYGENASSIST, and the state through two AESENCs. -/
def aesR (o : Ops) (st : V × V × V) (rc : UInt8) : V × V × V :=
  let x1 := even1 st.2.1 (o.keygen st.2.2 rc)
  let x3 := even1 st.2.2 (pshufd (o.keygen x1 0) 0xB4)
  (o.aesenc (o.aesenc st.1 x1) x3, x1, x3)

/-- GCM-AES's result. -/
def aesF (o : Ops) (x0 k0 k1 : V) : V :=
  let st := [1, 2, 4, 8, 0x10, 0x20].foldl (aesR o) (o.aesenc (x0 ^^^ k0) k1, k0, k1)
  o.aesenclast st.1 (even1 st.2.1 (o.keygen st.2.2 0x40))

/-- A routine's return: RIP the return address, RSP above it, memory `m`, XMM registers `x`. -/
def retM (c : C) (m : UInt64 → UInt8) (x : Nat → V) : C :=
  { c with rip := UInt64.ofNat (rd c.mem (c.reg 4) 8), reg := (fun q => if q = 4 then c.reg 4 + 8 else c.reg q), mem := m, xmm := x }

theorem retM_eq (c c' : C) (m : UInt64 → UInt8) (h1 : c'.rip = UInt64.ofNat (rd c.mem (c.reg 4) 8))
    (h2 : c'.reg = fun q => if q = 4 then c.reg 4 + 8 else c.reg q) (h3 : c'.mem = m) (h4 : c'.fl = c.fl) (h5 : c'.ok = c.ok) :
    c' = retM c m c'.xmm := by
  obtain ⟨_, _, _, _, _, _⟩ := c'
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

theorem rd_wr_below (m : UInt64 → UInt8) (r : UInt64) (v : Nat) (hr : 8 ≤ r.toNat) (hb : r.toNat + 8 < 2 ^ 64) :
    rd (wr m (r - 8) 8 v) r 8 = rd m r 8 := by
  simp only [rd]
  apply foldr_congr_mem
  intro i hi b
  have hi' := List.mem_range.mp hi
  rw [wr_other]
  have h1 : (r + UInt64.ofNat i).toNat = r.toNat + i := toNat_add_small _ _ (by omega)
  have h2 : (r - 8).toNat = r.toNat - 8 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact hr)]; rfl
  have e : (r + UInt64.ofNat i - (r - 8)).toNat = 8 + i := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1, h2]; omega), h1, h2]; omega
  rw [e]; omega

/-- What GCM-AES leaves. -/
def AesPost (H : Hw) (c c' : C) : Prop :=
  ∃ x : Nat → V, c' = retM c (wr c.mem (c.reg 4 - 8) 8 0x214B3) x ∧ x 0 = aesF H.ops (c.xmm 0) (c.xmm 8) (c.xmm 9) ∧
    ∀ q, 5 ≤ q → x q = c.xmm q

syntax "ecall " ident : tactic
syntax "ocall " ident : tactic
set_option hygiene false in
macro_rules
  | `(tactic| ecall $a) => `(tactic| (
      refine reach_even ($a hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hc hok hst hd (by simp [zr]) (fun hc => ?_)))
set_option hygiene false in
macro_rules
  | `(tactic| ocall $a) => `(tactic| (
      refine reach_odd ($a hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hc hok hst hd (by simp [zr]) (fun hc => ?_)))

theorem aes_spec (H : Hw) {P : C → Prop} (c : C) (d : Nat) (hr : c.rip = 0x213D5) (hcall : Call c d) (hd : 8 ≤ d)
    (k : ∀ c', AesPost H c c' → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c', Reach H c c' ∧ P c' := by
  obtain ⟨hc, hok, hst, hz⟩ := hcall
  obtain ⟨rip, reg, x, fl, mem, ok⟩ := c
  simp only at hr
  subst hr
  xstep at_3D5
  xstep at_3DA
  xstep at_3DF
  xstep at_3E3
  xstep at_3E8
  ecall at_3EE
  xstep at_3F3
  xstep at_3F8
  ocall at_3FE
  xstep at_403
  xstep at_408
  ecall at_40E
  xstep at_413
  xstep at_418
  ocall at_41E
  xstep at_423
  xstep at_428
  ecall at_42E
  xstep at_433
  xstep at_438
  ocall at_43E
  xstep at_443
  xstep at_448
  ecall at_44E
  xstep at_453
  xstep at_458
  ocall at_45E
  xstep at_463
  xstep at_468
  ecall at_46E
  xstep at_473
  xstep at_478
  ocall at_47E
  xstep at_483
  xstep at_488
  ecall at_48E
  xstep at_493
  xstep at_498
  ocall at_49E
  xstep at_4A3
  xstep at_4A8
  ecall at_4AE
  xstep at_4B3
  have hb : 8 ≤ (reg 4).toNat := by have := hst.1; simp only at this; omega
  have hb2 : (reg 4).toNat + 8 < 2 ^ 64 := by have := hst.2.1; simp only at this; omega
  refine reach_ret (at_4B8 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok hst ?_ ?_
  · simpa [wr_wr, rd_wr_below _ _ _ hb hb2] using hz
  apply k
  refine ⟨_, retM_eq _ _ _ ?_ ?_ ?_ rfl rfl, ?_, ?_⟩
  · simp [wr_wr, rd_wr_below _ _ _ hb hb2]
  · rfl
  · simp [wr_wr]
  · simp [aesF, aesR]
  · intro q hq
    have : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 4 := by omega
    simp [this]

end Keyproof.Proof
