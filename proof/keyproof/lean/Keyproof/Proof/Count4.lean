import Keyproof.Proof.Count3

/-! # COUNT, whole: what it leaves -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false
set_option maxRecDepth 20000

/-- What COUNT leaves: the three counts of the patterns in XMM8, XMM9 and XMM7/6/10 over all the scan's places. -/
structure CountPost (c c' : C) : Prop where
  rip : c'.rip = UInt64.ofNat (rd c.mem (c.reg 4) 8)
  rsp : c'.reg 4 = c.reg 4 + 8
  r8 : c'.reg 8 = UInt64.ofNat (count c.mem (c.xmm 8))
  r9 : c'.reg 9 = UInt64.ofNat (count c.mem (c.xmm 9))
  r10 : c'.reg 10 = UInt64.ofNat ((count c.mem (c.xmm 7) + count c.mem (c.xmm 6) + count c.mem (c.xmm 10)) % 2 ^ 32)
  reg : ∀ q, Other q → q ≠ 4 → c'.reg q = c.reg q
  mem : c'.mem = c.mem
  ok : c'.ok = c.ok
  xmm : ∀ q, q ≠ 0 → q ≠ 1 → c'.xmm q = c.xmm q
  code : CodeOK c'

theorem place_loop (H : Hw) {Q : C → Prop} (c : C) (hram : RamOK c) (r : Nat)
    (kdone : ∀ s', RInv c (r + 1) s' → ∃ c', Reach H s' c' ∧ Q c') :
    ∀ m i s, rlen r - i = m → PInv c r i s → ∃ c', Reach H s c' ∧ Q c' := by
  intro m
  induction m with
  | zero => intro i s hm hi; have := hi.ilt; omega
  | succ m ih =>
    intro i s hm hi
    exact place_body H c hram r i s hi (fun s' h' => ih (i + 1) s' (by omega) h') kdone

theorem count_sum (c : C) : sum8 c (pre 5 0) % 2 ^ 32 = count c.mem (c.xmm 8) ∧ sum9 c (pre 5 0) % 2 ^ 32 = count c.mem (c.xmm 9) ∧
    sum10 c (pre 5 0) % 2 ^ 32 = (count c.mem (c.xmm 7) + count c.mem (c.xmm 6) + count c.mem (c.xmm 10)) % 2 ^ 32 := by
  have e : ∀ v, cntL c.mem (pre 5 0) v = cntL c.mem places v := fun v => by rw [pre_all]
  have f : ∀ v, count c.mem v = cntL c.mem places v % 2 ^ 32 := fun v => rfl
  simp only [sum8, sum9, sum10, e, f]
  refine ⟨trivial, trivial, ?_⟩
  omega

theorem rows_loop (H : Hw) {Q : C → Prop} (c : C) (hram : RamOK c) (d : Nat) (hst : StackOK c d)
    (hz : UInt64.ofNat (rd c.mem (c.reg 4) 8) ∉ zr)
    (kfin : ∀ c', CountPost c c' → ∃ c'', Reach H c' c'' ∧ Q c'') :
    ∀ m r s, 5 - r = m → RInv c r s → ∃ c', Reach H s c' ∧ Q c' := by
  intro m
  induction m with
  | zero =>
    intro r s hm hi
    have h5 : r = 5 := by have := hi.rle; omega
    subst h5
    refine range_head H c hram 5 s hi (fun s' r' h7 h1 h2 h6 hreg hcf hm' hok' hx' hc' => ?_)
    have hc := hc'
    have hok : RamOK s' := by intro a ha; rw [hok', hi.ok]; exact hram a ha
    refine reach_jcc (at_0D6 hc r' hok) (by rw [r']; rfl) (by simp [Inside, blockLo, blockHi, r']) (by simp [zr]) (by simp [zr]) ?_
    have hrow : row 5 = (0, 0, 0) := rfl
    simp only [hcf, hrow, decide_true, ite_true]
    have h4 : s'.reg 4 = c.reg 4 := by rw [hreg 4 (by decide) (by decide) (by decide) (by decide)]; exact hi.reg 4 (by unfold Other; omega)
    have hst' : StackOK s' d := stack_of_reg h4 hst
    refine reach_ret (at_153 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok hst' (by simpa [h4, hm', hi.mem] using hz) ?_
    obtain ⟨hs8, hs9, hs10⟩ := count_sum c
    refine kfin _ ⟨by simp [h4, hm', hi.mem], by simp [h4], ?_, ?_, ?_, fun q hq h4' => ?_, by simp [hm', hi.mem], by simp [hok', hi.ok],
      fun q h0 h1 => by simp [hx', hi.xmm q h0 h1], fun i hi' => hc i hi'⟩
    · simp [hreg 8 (by decide) (by decide) (by decide) (by decide), hi.r8, hs8]
    · simp [hreg 9 (by decide) (by decide) (by decide) (by decide), hi.r9, hs9]
    · simp [hreg 10 (by decide) (by decide) (by decide) (by decide), hi.r10, hs10]
    · obtain ⟨h0, h1, h2, h6', h7', h8, h9, h10⟩ := hq
      simp [h4', hreg q h1 h2 h6' h7', hi.reg q ⟨h0, h1, h2, h6', h7', h8, h9, h10⟩]
  | succ m ih =>
    intro r s hm hi
    have hr5 : r < 5 := by omega
    refine range_head H c hram r s hi (fun s' r' h7 h1 h2 h6 hreg hcf hm' hok' hx' hc' => ?_)
    have hc := hc'
    have hok : RamOK s' := by intro a ha; rw [hok', hi.ok]; exact hram a ha
    refine reach_jcc (at_0D6 hc r' hok) (by rw [r']; rfl) (by simp [Inside, blockLo, blockHi, r']) (by simp [zr]) (by simp [zr]) ?_
    have hne : (row r).2.1 ≠ 0 := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [hcf, hne, decide_false, Bool.false_eq_true, ite_false]
    refine place_loop H c hram r (fun s'' h'' => ih (r + 1) s'' (by omega) h'') (rlen r) 0 _ (by omega)
      ⟨rfl, by simpa using h6, by simpa using h7, by simpa using h1, by simpa using h2, ?_, ?_, ?_, ?_, ?_, by simpa [hm'] using hi.mem,
        by simpa [hok'] using hi.ok, fun q h0 h1' => by simp [hx', hi.xmm q h0 h1'], fun i hi' => hc i hi', hr5, rlen_pos r hr5⟩
    · simp [hreg 8 (by decide) (by decide) (by decide) (by decide), hi.r8]
    · simp [hreg 9 (by decide) (by decide) (by decide) (by decide), hi.r9]
    · simp [hreg 10 (by decide) (by decide) (by decide) (by decide), hi.r10]
    · simpa [hreg 0 (by decide) (by decide) (by decide) (by decide)] using hi.rax
    · intro q hq
      obtain ⟨h0, h1', h2', h6', h7', h8, h9, h10⟩ := hq
      simp [hreg q h1' h2' h6' h7', hi.reg q ⟨h0, h1', h2', h6', h7', h8, h9, h10⟩]

/-- **COUNT.** -/
theorem count_spec (H : Hw) {Q : C → Prop} (c : C) (d : Nat) (hr : c.rip = 0x210B2) (hcall : Call c d)
    (k : ∀ c', CountPost c c' → ∃ c'', Reach H c' c'' ∧ Q c'') : ∃ c', Reach H c c' ∧ Q c' := by
  obtain ⟨hc, hok, hst, hz⟩ := hcall
  have hram := hok
  gstep at_0B2
  gstep at_0B5
  gstep at_0B8
  gstep at_0BB
  gstep at_0BD
  refine rows_loop H c hram d hst hz k 5 0 _ (by omega) ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, fun q h0 h1 => rfl, hc, by omega⟩
  · simp [C.ea]; done
  · simp [sum8, pre, cntL]
  · simp [sum9, pre, cntL]
  · simp [sum10, pre, cntL]
  · simp
  · intro q hq
    obtain ⟨h0, h1, h2, h6, h7, h8, h9, h10⟩ := hq
    simp [h0, h6, h8, h9, h10]

end Keyproof.Proof
