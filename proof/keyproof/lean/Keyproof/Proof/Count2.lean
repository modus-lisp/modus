import Keyproof.Proof.Count1

/-! # COUNT: a place, its five comparisons, and the next -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false
set_option maxRecDepth 20000

/-- The three sums COUNT keeps, over the places in `l`, of memory `m` and the patterns of `c`. -/
def sum8 (c : C) (l : List Nat) : Nat := cntL c.mem l (c.xmm 8)
def sum9 (c : C) (l : List Nat) : Nat := cntL c.mem l (c.xmm 9)
def sum10 (c : C) (l : List Nat) : Nat := cntL c.mem l (c.xmm 7) + cntL c.mem l (c.xmm 6) + cntL c.mem l (c.xmm 10)

/-- The registers COUNT keeps, against its entry `c`. -/
def Other (q : Nat) : Prop := q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 ∧ q ≠ 6 ∧ q ≠ 7 ∧ q ≠ 8 ∧ q ≠ 9 ∧ q ≠ 10

/-- The place loop's head: row `r`, place `i`. -/
structure PInv (c : C) (r i : Nat) (s : C) : Prop where
  rip : s.rip = 0x210DC
  rsi : s.reg 6 = UInt64.ofNat (0x21160 + 24 * (r + 1))
  rdi : s.reg 7 = UInt64.ofNat ((row r).1 + (row r).2.2 * i)
  rcx : s.reg 1 = UInt64.ofNat (row r).2.1
  rdx : s.reg 2 = UInt64.ofNat (row r).2.2
  r8 : s.reg 8 = UInt64.ofNat (sum8 c (pre r i) % 2 ^ 32)
  r9 : s.reg 9 = UInt64.ofNat (sum9 c (pre r i) % 2 ^ 32)
  r10 : s.reg 10 = UInt64.ofNat (sum10 c (pre r i) % 2 ^ 32)
  rax : s.reg 0 = 0 ∨ s.reg 0 = 1
  reg : ∀ q, Other q → s.reg q = c.reg q
  mem : s.mem = c.mem
  ok : s.ok = c.ok
  xmm : ∀ q, q ≠ 0 → q ≠ 1 → s.xmm q = c.xmm q
  code : CodeOK s
  rlt : r < 5
  ilt : i < rlen r

/-- The range loop's head, before row `r`. -/
structure RInv (c : C) (r : Nat) (s : C) : Prop where
  rip : s.rip = 0x210C4
  rsi : s.reg 6 = UInt64.ofNat (0x21160 + 24 * r)
  r8 : s.reg 8 = UInt64.ofNat (sum8 c (pre r 0) % 2 ^ 32)
  r9 : s.reg 9 = UInt64.ofNat (sum9 c (pre r 0) % 2 ^ 32)
  r10 : s.reg 10 = UInt64.ofNat (sum10 c (pre r 0) % 2 ^ 32)
  rax : s.reg 0 = 0 ∨ s.reg 0 = 1
  reg : ∀ q, Other q → s.reg q = c.reg q
  mem : s.mem = c.mem
  ok : s.ok = c.ok
  xmm : ∀ q, q ≠ 0 → q ≠ 1 → s.xmm q = c.xmm q
  code : CodeOK s
  rle : r ≤ 5

theorem mod_add_bit (x b : Nat) : (x % 2 ^ 32 + b) % 2 ^ 32 = (x + b) % 2 ^ 32 := by omega

theorem place_body (H : Hw) {Q : C → Prop} (c : C) (hram : RamOK c) (r i : Nat) (s : C) (hi : PInv c r i s)
    (knext : ∀ s', PInv c r (i + 1) s' → ∃ c', Reach H s' c' ∧ Q c')
    (kdone : ∀ s', RInv c (r + 1) s' → ∃ c', Reach H s' c' ∧ Q c') : ∃ c', Reach H s c' ∧ Q c' := by
  obtain ⟨hplace, hst0, hst16, hhi32, hlt, hnext⟩ := row_facts r i hi.rlt hi.ilt
  have hc := hi.code
  have hok : RamOK s := by intro a ha; rw [hi.ok]; exact hram a ha
  have hr := hi.rip
  have hrdi : (s.reg 7).toNat = (row r).1 + (row r).2.2 * i := by rw [hi.rdi]; simp; omega
  refine reach_movdqu (at_0DC hc hr hok) (by rw [hr]; rfl) (by simp [Inside, blockLo, blockHi, hr]) hok (fun k hk => by
    simp only [C.ea]; simp [hrdi]; have := hplace k hk; unfold InRam at this ⊢; omega) (by simp [zr]) ?_
  try dsimp only
  refine reach_named _ (fun S1 hS1 => ?_)
  have hW : S1.xmm 0 = window c.mem ((row r).1 + (row r).2.2 * i) := by
    rw [hS1]; simp only [ite_true, C.ea]; rw [rd_window, hi.mem]; simp [hrdi]
  have hokS1 : RamOK S1 := by rw [hS1]; exact hok
  refine blk_E0 H S1 (window c.mem ((row r).1 + (row r).2.2 * i)) (sum8 c (pre r i) % 2 ^ 32) (by omega) (by rw [hS1]; exact hc) (by rw [hS1]; exact hok) (by rw [hS1])
    hW (by rw [hS1]; exact hi.rax) (by rw [hS1]; exact hi.r8) (fun S2 r2 a2 b2 o2 x2 m2 k2 c2 => ?_)
  refine blk_0F4 H S2 (window c.mem ((row r).1 + (row r).2.2 * i)) (sum9 c (pre r i) % 2 ^ 32) (by omega) c2 (by intro a ha; rw [k2]; exact hokS1 a ha) r2
    (by rw [x2 0 (by decide)]; exact hW) (by rw [a2]; split <;> simp)
    (by rw [o2 9 (by decide) (by decide), hS1]; exact hi.r9) (fun S3 r3 a3 b3 o3 x3 m3 k3 c3 => ?_)
  refine blk_108 H S3 (window c.mem ((row r).1 + (row r).2.2 * i)) (sum10 c (pre r i) % 2 ^ 32) (by omega) c3 (by intro a ha; rw [k3, k2]; exact hokS1 a ha) r3
    (by rw [x3 0 (by decide), x2 0 (by decide)]; exact hW) (by rw [a3]; split <;> simp)
    (by rw [o3 10 (by decide) (by decide), o2 10 (by decide) (by decide), hS1]; exact hi.r10) (fun S4 r4 a4 b4 o4 x4 m4 k4 c4 => ?_)
  have hok4 : RamOK S4 := by intro a ha; rw [k4, k3, k2]; exact hokS1 a ha
  refine blk_11B H S4 (window c.mem ((row r).1 + (row r).2.2 * i)) _ (Nat.mod_lt _ (by decide)) c4 hok4 r4
    (by rw [x4 0 (by decide), x3 0 (by decide), x2 0 (by decide)]; exact hW) (by rw [a4]; split <;> simp) b4
    (fun S5 r5 a5 b5 o5 x5 m5 k5 c5 => ?_)
  have hok5 : RamOK S5 := by intro a ha; rw [k5]; exact hok4 a ha
  refine blk_12E H S5 (window c.mem ((row r).1 + (row r).2.2 * i)) _ (Nat.mod_lt _ (by decide)) c5 hok5 r5
    (by rw [x5 0 (by decide), x4 0 (by decide), x3 0 (by decide), x2 0 (by decide)]; exact hW) (by rw [a5]; split <;> simp) b5
    (fun S6 r6 a6 b6 o6 x6 m6 k6 c6 => ?_)
  clear hc hok hr
  have hc := c6
  have hok : RamOK S6 := by intro a ha; rw [k6]; exact hok5 a ha
  have hr := r6
  -- the five patterns, and the registers kept, against the entry
  have hP : ∀ q, q ≠ 0 → q ≠ 1 → S6.xmm q = c.xmm q := by
    intro q h0 h1
    rw [x6 q h1, x5 q h1, x4 q h1, x3 q h1, x2 q h1, hS1]; simp [h0]; exact hi.xmm q h0 h1
  have hO : ∀ q, Other q → S6.reg q = c.reg q := by
    intro q hq
    obtain ⟨h0, h1, h2, h6, h7, h8, h9, h10⟩ := hq
    rw [o6 q h0 h10, o5 q h0 h10, o4 q h0 h10, o3 q h0 h9, o2 q h0 h8, hS1]
    exact hi.reg q ⟨h0, h1, h2, h6, h7, h8, h9, h10⟩
  have hreg2 : S6.reg 2 = s.reg 2 := by
    rw [o6 2 (by decide) (by decide), o5 2 (by decide) (by decide), o4 2 (by decide) (by decide), o3 2 (by decide) (by decide),
      o2 2 (by decide) (by decide), hS1]
  have hreg1 : S6.reg 1 = s.reg 1 := by
    rw [o6 1 (by decide) (by decide), o5 1 (by decide) (by decide), o4 1 (by decide) (by decide), o3 1 (by decide) (by decide),
      o2 1 (by decide) (by decide), hS1]
  have hreg6 : S6.reg 6 = s.reg 6 := by
    rw [o6 6 (by decide) (by decide), o5 6 (by decide) (by decide), o4 6 (by decide) (by decide), o3 6 (by decide) (by decide),
      o2 6 (by decide) (by decide), hS1]
  have hreg7 : S6.reg 7 = s.reg 7 := by
    rw [o6 7 (by decide) (by decide), o5 7 (by decide) (by decide), o4 7 (by decide) (by decide), o3 7 (by decide) (by decide),
      o2 7 (by decide) (by decide), hS1]
  have hreg8 : S6.reg 8 = UInt64.ofNat (sum8 c (pre r (i + 1)) % 2 ^ 32) := by
    rw [o6 8 (by decide) (by decide), o5 8 (by decide) (by decide), o4 8 (by decide) (by decide), o3 8 (by decide) (by decide), b2]
    simp only [pre_succ, sum8, cntL_append, cntL_single, mod_add_bit]
    rw [hS1]
    simp only [show (8 : Nat) ≠ 0 from by decide, ite_false]
    rw [hi.xmm 8 (by decide) (by decide)]
  have hreg9 : S6.reg 9 = UInt64.ofNat (sum9 c (pre r (i + 1)) % 2 ^ 32) := by
    rw [o6 9 (by decide) (by decide), o5 9 (by decide) (by decide), o4 9 (by decide) (by decide), b3]
    simp only [pre_succ, sum9, cntL_append, cntL_single, mod_add_bit]
    rw [x2 9 (by decide), hS1]
    simp only [show (9 : Nat) ≠ 0 from by decide, ite_false]
    rw [hi.xmm 9 (by decide) (by decide)]
  have hreg10 : S6.reg 10 = UInt64.ofNat (sum10 c (pre r (i + 1)) % 2 ^ 32) := by
    rw [b6]
    simp only [pre_succ, sum10, cntL_append, cntL_single, mod_add_bit]
    rw [x5 10 (by decide), x4 10 (by decide), x3 10 (by decide), x2 10 (by decide), x4 6 (by decide), x3 6 (by decide),
      x2 6 (by decide), x3 7 (by decide), x2 7 (by decide), hS1]
    simp only [show (10 : Nat) ≠ 0 from by decide, show (6 : Nat) ≠ 0 from by decide, show (7 : Nat) ≠ 0 from by decide, ite_false]
    rw [hi.xmm 10 (by decide) (by decide), hi.xmm 6 (by decide) (by decide), hi.xmm 7 (by decide) (by decide)]
    apply congrArg UInt64.ofNat
    omega
  have hmem6 : S6.mem = c.mem := by rw [m6, m5, m4, m3, m2, hS1]; exact hi.mem
  have hok6 : S6.ok = c.ok := by rw [k6, k5, k4, k3, k2, hS1]; exact hi.ok
  have hrax6 : S6.reg 0 = 0 ∨ S6.reg 0 = 1 := by rw [a6]; split <;> simp
  have h7 : (S6.reg 7).toNat = (row r).1 + (row r).2.2 * i := by rw [hreg7]; exact hrdi
  have h2 : (S6.reg 2).toNat = (row r).2.2 := by rw [hreg2, hi.rdx]; simp; omega
  have h1 : (S6.reg 1).toNat = (row r).2.1 := by rw [hreg1, hi.rcx]; simp; omega
  gstep at_142
  gstep at_145
  refine reach_jcc (at_148 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) (by simp [zr]) (by simp [zr]) ?_
  try dsimp only
  simp only [h7, h2, h1, mask, W.bits, Keyproof.cond, szp, Nat.reduceDiv, Nat.reduceMod]
  have hv : (UInt64.ofNat ((((row r).1 + (row r).2.2 * i) % 2 ^ 64 + (row r).2.2 % 2 ^ 64) % 2 ^ 64 % 2 ^ 64)).toNat % 2 ^ 64
      = (row r).1 + (row r).2.2 * (i + 1) := by simp; rw [Nat.mul_succ]; omega
  have hhi : (row r).2.1 % 2 ^ 64 = (row r).2.1 := by omega
  simp only [hv, hhi]
  by_cases hlast : i + 1 < rlen r
  · have hd : decide ((row r).1 + (row r).2.2 * (i + 1) < (row r).2.1) = true := by simpa using hnext.mpr hlast
    simp only [hd, ite_true]
    refine knext _ ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc, hi.rlt, hlast⟩
    · simp [hreg6, hi.rsi]
    · apply UInt64.toNat_inj.mp; simp [UInt64.toNat_ofNat']; rw [Nat.mul_succ]; omega
    · simp [hreg1, hi.rcx]
    · simp [hreg2, hi.rdx]
    · simp [hreg8]
    · simp [hreg9]
    · simp [hreg10]
    · simpa using hrax6
    · intro q hq; have := hO q hq; obtain ⟨_, _, _, _, h7', _⟩ := hq; simp [h7', this]
    · simpa using hmem6
    · simpa using hok6
    · intro q h0 h1'; simpa using hP q h0 h1'
  · have hd : decide ((row r).1 + (row r).2.2 * (i + 1) < (row r).2.1) = false := by simpa using (not_congr hnext).mpr hlast
    simp only [hd, Bool.false_eq_true, ite_false]
    refine reach_jmp (at_14E hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) (by simp [zr]) ?_
    have hend : i + 1 = rlen r := by have := hi.ilt; omega
    have hpre : pre r (i + 1) = pre (r + 1) 0 := by rw [hend]; exact pre_next r hi.rlt
    refine kdone _ ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc, by have := hi.rlt; omega⟩
    · simp [hreg6, hi.rsi]
    · simp [hreg8, hpre]
    · simp [hreg9, hpre]
    · simp [hreg10, hpre]
    · simpa using hrax6
    · intro q hq; have := hO q hq; obtain ⟨_, _, _, _, h7', _⟩ := hq; simp [h7', this]
    · simpa using hmem6
    · simpa using hok6
    · intro q h0 h1'; simpa using hP q h0 h1'

end Keyproof.Proof
