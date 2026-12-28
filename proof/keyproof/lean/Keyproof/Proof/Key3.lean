import Keyproof.Proof.Key2

/-! # GCM-KEY -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false
set_option maxRecDepth 20000

theorem sub_lt (x a : UInt64) (n : Nat) (hn : a.toNat + n ≤ 2^64) :
    (x - a).toNat < n ↔ a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  rw [UInt64.toNat_sub]
  have := x.toNat_lt; have := a.toNat_lt
  constructor
  · intro h
    by_cases hxa : a.toNat ≤ x.toNat
    · rw [show 2 ^ 64 - a.toNat + x.toNat = (x.toNat - a.toNat) + 2^64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · intro ⟨h1, h2⟩
    rw [show 2 ^ 64 - a.toNat + x.toNat = (x.toNat - a.toNat) + 2^64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- A byte in the `n` bytes below RSP. -/
def Below (c : C) (n : Nat) (a : UInt64) : Prop := (c.reg 4).toNat - n ≤ a.toNat ∧ a.toNat < (c.reg 4).toNat

theorem wr_out (m : UInt64 → UInt8) (a : UInt64) (n v : Nat) (x : UInt64) (hn : a.toNat + n ≤ 2 ^ 64)
    (h : ¬ (a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n)) : wr m a n v x = m x :=
  wr_other _ _ _ _ _ (fun hl => h ((sub_lt x a n hn).mp hl))

theorem rd_wr_disj (m : UInt64 → UInt8) (a r : UInt64) (v : Nat) (h : a.toNat + 8 ≤ r.toNat) (hb : r.toNat + 8 < 2 ^ 64) :
    rd (wr m a 8 v) r 8 = rd m r 8 := by
  simp only [rd]
  apply foldr_congr_mem
  intro i hi b
  have hi' := List.mem_range.mp hi
  rw [wr_out _ _ _ _ _ (by omega)]
  rw [toNat_add_small _ _ (by omega)]; omega

theorem toNat_sub8 (r : UInt64) (h : 8 ≤ r.toNat) : (r - 8).toNat = r.toNat - 8 := by
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact h)]; rfl

theorem code_not_stack {c : C} {d : Nat} (hst : StackOK c d) (x : Nat) (hx : 0x21000 ≤ x ∧ x < 0x22000)
    (hlo : (c.reg 4).toNat - d ≤ x) (hhi : x < (c.reg 4).toNat + 8) : False := by
  have := (hst.2.2 (x - ((c.reg 4).toNat - d)) (by have := hst.1; omega)).2.2
  rw [show (c.reg 4).toNat - d + (x - ((c.reg 4).toNat - d)) = x by omega] at this
  unfold codePage at this; omega

/-- A 16-byte load from the code page is not changed by stores to the stack's two slots below RSP. -/
theorem rd_code_wr2 {c : C} {d : Nat} (hst : StackOK c d) (hd : 16 ≤ d) (m : UInt64 → UInt8) (v1 v2 : Nat) (off : Nat)
    (hoff : off + 16 ≤ 0x1000) :
    rd (wr (wr m (c.reg 4 - 8) 8 v1) (c.reg 4 - 8 - 8) 8 v2) (0x21000 + UInt64.ofNat off) 16 = rd m (0x21000 + UInt64.ofNat off) 16 := by
  have hb : 16 ≤ (c.reg 4).toNat := by have := hst.1; omega
  have hb2 : (c.reg 4).toNat + 8 < 2 ^ 32 := hst.2.1
  have e8 := toNat_sub8 (c.reg 4) (by omega)
  have e16 := toNat_sub8 (c.reg 4 - 8) (by omega)
  simp only [rd]
  apply foldr_congr_mem
  intro i hi b
  have hi' := List.mem_range.mp hi
  have ex : ((0x21000 : UInt64) + UInt64.ofNat off + UInt64.ofNat i).toNat = 0x21000 + off + i := by
    simp [UInt64.toNat_add]; omega
  rw [wr_out _ _ _ _ _ (by omega) (fun h => by
      rw [ex, e16, e8] at h; exact code_not_stack hst (0x21000 + off + i) (by omega) (by omega) (by omega)),
    wr_out _ _ _ _ _ (by omega) (fun h => by
      rw [ex, e8] at h; exact code_not_stack hst (0x21000 + off + i) (by omega) (by omega) (by omega))]

def revMask : V := V.ofQwords 0x08090A0B0C0D0E0F 0x0001020304050607
def oneV : V := V.ofQwords 1 0

/-- What GCM-KEY leaves, of the key at RDX. -/
def KeyPost (H : Hw) (c c' : C) : Prop :=
  ∃ (m : UInt64 → UInt8) (x : Nat → V), c' = retM c m x ∧ (∀ a, ¬ Below c 16 a → m a = c.mem a) ∧
    x 8 = BitVec.ofNat 128 (rd c.mem (c.reg 2) 16) ∧ x 9 = BitVec.ofNat 128 (rd c.mem (c.reg 2 + 16) 16) ∧
    x 12 = revMask ∧ x 13 = Spec.poly ∧ x 15 = oneV ∧
    x 7 = aesF H.ops 0 (x 8) (x 9) ∧ x 6 = pshufb (x 7) revMask ∧ x 10 = dotR H.ops (x 6) Spec.x129 Spec.poly ∧
    x 11 = c.xmm 11 ∧ x 14 = c.xmm 14

theorem key_spec (H : Hw) {P : C → Prop} (c : C) (d : Nat) (hr : c.rip = 0x212D2) (hcall : Call c d) (hd : 16 ≤ d)
    (hkey : ∀ i < 32, InRam (c.reg 2 + .ofNat i).toNat)
    (k : ∀ c', KeyPost H c c' → ∃ c'', Reach H c' c'' ∧ P c'') : ∃ c', Reach H c c' ∧ P c' := by
  obtain ⟨hc, hok, hst, hz⟩ := hcall
  obtain ⟨rip, reg, x, fl, mem, ok⟩ := c
  simp only at hr hkey
  subst hr
  have hrev : BitVec.ofNat 128 (rd mem 0x21580 16) = revMask := by
    have := rd_code hc 0x580 16 (by omega); simp only at this
    rw [show (0x21580 : UInt64) = 0x21000 + UInt64.ofNat 0x580 from rfl, this]; decide
  have hpoly : BitVec.ofNat 128 (rd mem 0x21590 16) = Spec.poly := by
    have := rd_code hc 0x590 16 (by omega); simp only at this
    rw [show (0x21590 : UInt64) = 0x21000 + UInt64.ofNat 0x590 from rfl, this]; decide
  have hx129 : BitVec.ofNat 128 (rd mem 0x215A0 16) = Spec.x129 := by
    have := rd_code hc 0x5A0 16 (by omega); simp only at this
    rw [show (0x215A0 : UInt64) = 0x21000 + UInt64.ofNat 0x5A0 from rfl, this]; decide
  have hone : BitVec.ofNat 128 (rd mem 0x215B0 16) = oneV := by
    have := rd_code hc 0x5B0 16 (by omega); simp only at this
    rw [show (0x215B0 : UInt64) = 0x21000 + UInt64.ofNat 0x5B0 from rfl, this]; decide
  have hcode : ∀ off, off + 16 ≤ 1472 → ∀ i < 16, InRam ((0x21000 : UInt64) + UInt64.ofNat off + UInt64.ofNat i).toNat := by
    intro off ho i hi
    rw [show ((0x21000 : UInt64) + UInt64.ofNat off + UInt64.ofNat i).toNat = 0x21000 + off + i by simp [UInt64.toNat_add]; omega]
    unfold InRam; omega
  refine reach_movdqu (at_2D2 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok
    (fun i hi => by simpa [C.ea] using hkey i (by omega)) (by simp [zr]) ?_
  refine reach_movdqu (at_2D7 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok
    (fun i hi => by
      have := hkey (16 + i) (by omega)
      rw [show reg 2 + UInt64.ofNat (16 + i) = reg 2 + 16 + UInt64.ofNat i by
        apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add]; omega] at this
      simpa [C.ea] using this) (by simp [zr]) ?_
  refine reach_movdqu (at_2DD hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok
    (fun i hi => by simpa [C.ea] using hcode 0x580 (by omega) i hi) (by simp [zr]) ?_
  refine reach_movdqu (at_2E6 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok
    (fun i hi => by simpa [C.ea] using hcode 0x590 (by omega) i hi) (by simp [zr]) ?_
  refine reach_movdqu (at_2EF hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok
    (fun i hi => by simpa [C.ea] using hcode 0x5B0 (by omega) i hi) (by simp [zr]) ?_
  xstep at_2F8
  refine reach_aes (at_2FC hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hc hok hst hd (by simp [zr])
    (fun xa ha0 ha5 hc => ?_)
  xstep at_301
  xstep at_305
  xstep at_30B
  refine reach_movdqu (at_30F hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok
    (fun i hi => by simpa [C.ea] using hcode 0x5A0 (by omega) i hi) (by simp [zr]) ?_
  refine reach_dot (at_318 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hc hok hst (by omega) (by simp [zr])
    (fun xd hd0 hd4 hc => ?_)
  xstep at_31D
  have hb : 16 ≤ (reg 4).toNat := by have := hst.1; simp only at this; omega
  have hb2 : (reg 4).toNat + 8 < 2 ^ 64 := by have := hst.2.1; simp only at this; omega
  have e8 := toNat_sub8 (reg 4) (by omega)
  have e16 := toNat_sub8 (reg 4 - 8) (by omega)
  refine reach_ret (at_322 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok hst ?_ ?_
  · simp only at hz ⊢
    rwa [rd_wr_disj _ _ _ _ (by omega) hb2, rd_wr_disj _ _ _ _ (by omega) hb2, rd_wr_disj _ _ _ _ (by omega) hb2]
  apply k
  refine ⟨_, _, retM_eq _ _ _ ?_ rfl rfl rfl rfl, ?_, ?_⟩
  · simp only
    rw [rd_wr_disj _ _ _ _ (by omega) hb2, rd_wr_disj _ _ _ _ (by omega) hb2, rd_wr_disj _ _ _ _ (by omega) hb2]
  · intro a ha
    simp only [Below] at ha
    simp only
    rw [wr_out _ _ _ _ _ (by omega) (by omega), wr_out _ _ _ _ _ (by omega) (by omega), wr_out _ _ _ _ _ (by omega) (by omega)]
  · have hx129' : ∀ v1 v2 : Nat, BitVec.ofNat 128 (rd (wr (wr mem (reg 4 - 8) 8 v1) (reg 4 - 8 - 8) 8 v2) 0x215A0 16) = Spec.x129 := by
      intro v1 v2
      rw [show (0x215A0 : UInt64) = 0x21000 + UInt64.ofNat 0x5A0 from rfl,
        rd_code_wr2 (c := ⟨0x212D2, reg, x, fl, mem, ok⟩) hst hd mem v1 v2 0x5A0 (by omega)]
      exact hx129
    simp [C.ea, hd4, ha5, hd0, ha0, hrev, hpoly, hx129', hone, bv_xor_self]

end Keyproof.Proof
