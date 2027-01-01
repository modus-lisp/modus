import Keyproof.Proof.Erase2
import Keyproof.Proof.Ptest

/-! # LISP-ERASE: the loop's invariants, and the zero tests at its head -/

namespace Keyproof.Proof
open Keyproof Keyproof.Spec

set_option autoImplicit false
set_option maxRecDepth 100000

/-- The registers LISP-ERASE keeps throughout (RBX and R12 it pushes and pops). -/
def KeepE (q : Nat) : Prop := q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 4 ∧ q ≠ 6 ∧ q ≠ 7 ∧ q ≠ 8 ∧ q ≠ 9 ∧ q ≠ 10 ∧ q ≠ 12

/-- `Record`, of a memory `M` that is to be the last.  (As two implications, not an `if`: the elaborator would try to decide
the `if`'s condition.) -/
def RecM (H : Hw) (c : C) (M : UInt64 → UInt8) (k : Nat) : Prop :=
  (keyOf c.mem k = (0, 0) → ∀ i < 32, M (.ofNat (msgPage + 32 * k + i)) = c.mem (.ofNat (msgPage + 32 * k + i))) ∧
  (keyOf c.mem k ≠ (0, 0) →
    word32 M k 0 = 1 ∧
    ∃ mB mA : UInt64 → UInt8, (∀ a : UInt64, ¬ Scratch c a.toNat → mB a = c.mem a ∧ mA a = c.mem a) ∧
      keyOf mB k = keyOf c.mem k ∧ keyOf mA k = (0, 0) ∧
      word32 M k 1 = count mB (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).lo ∧
      word32 M k 2 = count mB (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hi ∧
      word32 M k 3 = (count mB (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).h +
        count mB (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hrev + count mB (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hx) % 2 ^ 32 ∧
      word32 M k 4 = count mA (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).lo ∧
      word32 M k 5 = count mA (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hi ∧
      word32 M k 6 = (count mA (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).h +
        count mA (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hrev + count mA (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hx) % 2 ^ 32)

/-- What holds at every state of iteration `k`. -/
structure ESt (c : C) (m0 : UInt64 → UInt8) (k : Nat) (s : C) : Prop where
  r12 : s.reg 12 = UInt64.ofNat (0x1C020 + 32 * k)
  rbx : s.reg 3 = UInt64.ofNat (0x22000 + 32 * k)
  rsp : s.reg 4 = c.reg 4 - 8 - 8
  reg : ∀ q, KeepE q → s.reg q = c.reg q
  ok : s.ok = c.ok
  slots : ∀ a : UInt64, (c.reg 4).toNat - 16 ≤ a.toNat → a.toNat < (c.reg 4).toNat + 8 → s.mem a = m0 a
  frame : ∀ a : UInt64, ¬ Scratch c a.toNat → s.mem a = c.mem a
  code : CodeOK s
  lt : k < 4

/-- Memory before key `k`: the keys before it zero, it and the ones after as they were, with their records; the records before
it written. -/
structure EMem (H : Hw) (c : C) (k : Nat) (M : UInt64 → UInt8) : Prop where
  later : ∀ a : UInt64, (keysLo + 32 * k ≤ a.toNat ∧ a.toNat < keysLo + 128) ∨ (msgPage + 32 * k ≤ a.toNat ∧ a.toNat < msgPage + 128) →
    M a = c.mem a
  zero : ∀ a : UInt64, keysLo ≤ a.toNat → a.toNat < keysLo + 32 * k → M a = 0
  recs : ∀ j < k, RecM H c M j

theorem rd_key {c s : C} {m0 : UInt64 → UInt8} {H : Hw} {k : Nat} (he : ESt c m0 k s) (hm : EMem H c k s.mem) (o : Nat)
    (ho : o = 0 ∨ o = 16) : BitVec.ofNat 128 (rd s.mem (s.reg 12 + UInt64.ofNat o) 16) = window c.mem (keysLo + 32 * k + o) := by
  have hk := he.lt
  have e : (s.reg 12 + UInt64.ofNat o).toNat = keysLo + 32 * k + o := by
    rw [he.r12]; simp [UInt64.toNat_add, keysLo]; omega
  rw [rd_window, e]
  apply window_congr
  intro i hi
  apply hm.later
  left
  simp only [UInt64.toNat_ofNat']
  unfold keysLo at *
  omega

theorem est_of {c s s' : C} {m0 : UInt64 → UInt8} {k : Nat} (he : ESt c m0 k s) (hreg : s'.reg = s.reg) (hok : s'.ok = s.ok)
    (hmem : s'.mem = s.mem) (hc : CodeOK s') : ESt c m0 k s' :=
  ⟨by rw [hreg, he.r12], by rw [hreg, he.rbx], by rw [hreg, he.rsp], fun q hq => by rw [hreg, he.reg q hq], by rw [hok, he.ok],
    fun a h1 h2 => by rw [hmem, he.slots a h1 h2], fun a ha => by rw [hmem, he.frame a ha], hc, he.lt⟩

theorem emem_skip {H : Hw} {c : C} {k : Nat} {M : UInt64 → UInt8} (hk : k < 4) (hm : EMem H c k M) (hz : keyOf c.mem k = (0, 0)) :
    EMem H c (k + 1) M := by
  have e1 : window c.mem (keysLo + 32 * k) = 0 := by
    have := congrArg Prod.fst hz; simp only [keyOf] at this; exact this
  have e2 : window c.mem (keysLo + 32 * k + 16) = 0 := by
    have := congrArg Prod.snd hz; simp only [keyOf] at this; exact this
  have hz1 := window_zero e1
  have hz2 := window_zero e2
  constructor
  · intro a ha
    apply hm.later a
    rcases ha with h | h
    · left; constructor <;> omega
    · right; constructor <;> omega
  · intro a h1 h2
    by_cases hlt : a.toNat < keysLo + 32 * k
    · exact hm.zero a h1 hlt
    · rw [hm.later a (by left; unfold keysLo at h1 h2 hlt ⊢; omega)]
      have ea : a = UInt64.ofNat a.toNat := by simp
      by_cases h16 : a.toNat < keysLo + 32 * k + 16
      · have := hz1 (a.toNat - (keysLo + 32 * k)) (by omega)
        rwa [show keysLo + 32 * k + (a.toNat - (keysLo + 32 * k)) = a.toNat by omega, ← ea] at this
      · have := hz2 (a.toNat - (keysLo + 32 * k + 16)) (by unfold keysLo at h1 h2 hlt h16 ⊢; omega)
        rwa [show keysLo + 32 * k + 16 + (a.toNat - (keysLo + 32 * k + 16)) = a.toNat by omega, ← ea] at this
  · intro j hj
    by_cases hj' : j < k
    · exact hm.recs j hj'
    · have : j = k := by omega
      subst this
      refine ⟨fun _ i hi => ?_, fun h => absurd hz h⟩
      apply hm.later
      right
      have : (UInt64.ofNat (msgPage + 32 * j + i)).toNat = msgPage + 32 * j + i := by simp [msgPage]; omega
      rw [this]; unfold msgPage; omega

/-- The head of the loop: the key's halves, and the two zero tests. -/
theorem erase_head (H : Hw) {P : C → Prop} (c : C) (m0 : UInt64 → UInt8) (k : Nat) (hcall : Call c 64) (s : C)
    (hr : s.rip = 0x2102E) (he : ESt c m0 k s) (hm : EMem H c k s.mem)
    (kp : ∀ s', s'.rip = 0x21051 → ESt c m0 k s' → s'.mem = s.mem → keyOf c.mem k ≠ (0, 0) → ∃ c'', Reach H s' c'' ∧ P c'')
    (ks : ∀ s', s'.rip = 0x21092 → ESt c m0 k s' → EMem H c (k + 1) s'.mem → ∃ c'', Reach H s' c'' ∧ P c'') :
    ∃ c'', Reach H s c'' ∧ P c'' := by
  have hc := he.code
  have hok : RamOK s := by intro a ha; rw [he.ok]; exact hcall.ram a ha
  have hk := he.lt
  have h0 := rd_key he hm 0 (Or.inl rfl)
  have h1 := rd_key he hm 16 (Or.inr rfl)
  refine reach_movdqu (at_02E hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) hok
    (fun i hi' => by simp [C.ea, he.r12, UInt64.toNat_add, InRam, keysLo]; omega) (by simp [zr]) ?_
  refine reach_movdqu (at_034 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok
    (fun i hi' => by simp [C.ea, he.r12, UInt64.toNat_add, InRam, keysLo]; omega) (by simp [zr]) ?_
  refine reach_named _ (fun S hS => ?_)
  have hrS : S.rip = 0x2103B := by rw [hS]
  have hcS : CodeOK S := by rw [hS]; exact hc
  have hokS : RamOK S := by rw [hS]; exact hok
  have hx0 : S.xmm 0 = (keyOf c.mem k).1 := by
    rw [hS]; simp only [↓reduceIte, Nat.reduceEqDiff, ite_false]
    rw [← show s.reg 12 + UInt64.ofNat 0 = C.ea s 0x21034 ⟨some 12, none, 0, false⟩ by simp [C.ea], h0]; simp [keyOf]
  have hx1 : S.xmm 1 = (keyOf c.mem k).2 := by
    rw [hS]; simp only [↓reduceIte, Nat.reduceEqDiff, ite_false]
    rw [show C.ea _ 0x2103B ⟨some 12, none, 16, false⟩ = s.reg 12 + UInt64.ofNat 16 by simp [C.ea], h1]; simp [keyOf]
  have hSr : S.reg = s.reg := by rw [hS]
  have hSm : S.mem = s.mem := by rw [hS]
  have hSo : S.ok = s.ok := by rw [hS]
  have heS : ESt c m0 k S := est_of he hSr hSo hSm hcS
  clear hS hc hok hr
  have hc := hcS
  have hok := hokS
  have hr := hrS
  pstep at_03B 0x03B
  refine reach_jcc (at_040 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) (by simp [zr]) (by simp [zr]) ?_
  rw [cond_jnz]
  try dsimp only
  by_cases hx : S.xmm 0 = 0
  · rw [if_neg (by simp [hx])]
    refine reach_named _ (fun S2 hS2 => ?_)
    have hc2 : CodeOK S2 := by rw [hS2]; exact hcS
    have hok2 : RamOK S2 := by rw [hS2]; exact hokS
    have hr2 : S2.rip = 0x21046 := by rw [hS2]
    have hx2 : S2.xmm = S.xmm := by rw [hS2]
    have hm2 : S2.mem = S.mem := by rw [hS2]
    have hg2 : S2.reg = S.reg := by rw [hS2]
    have ho2 : S2.ok = S.ok := by rw [hS2]
    have heS2 : ESt c m0 k S2 := est_of heS hg2 ho2 hm2 hc2
    clear hS2 hc hok hr
    have hc := hc2
    have hok := hok2
    have hr := hr2
    pstep at_046 0x046
    refine reach_jcc (at_04B hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) (by simp [zr]) (by simp [zr]) ?_
    rw [show ∀ f : Flags, cond f 4 = f.zf from fun f => rfl]
    try dsimp only
    by_cases hy : S2.xmm 1 = 0
    · rw [if_pos (by simp [hy])]
      have hz : keyOf c.mem k = (0, 0) := by
        apply Prod.ext
        · rw [← hx0, hx]
        · rw [← hx1, ← hx2, hy]
      exact ks _ rfl (est_of heS2 rfl rfl rfl hc) (by rw [hm2, hSm]; exact emem_skip hk hm hz)
    · rw [if_neg (by simpa using hy)]
      exact kp _ rfl (est_of heS2 rfl rfl rfl hc) (by rw [hm2, hSm]) (fun h => hy (by rw [hx2, hx1, h]))
  · rw [if_pos (by simpa using hx)]
    exact kp _ rfl (est_of heS rfl rfl rfl hc) hSm (fun h => hx (by rw [hx0, h]))

end Keyproof.Proof
