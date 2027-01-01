import Keyproof.Proof.Mem

/-! # GCM-EVEN and GCM-ODD: the next round key, from XMM2 -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false

/-- GCM-EVEN's XMM1, XMM2 and XMM4, from XMM1 and XMM2. -/
def evenA (x1 x2 : V) : V := (x1 ^^^ pshufd x2 0x93) ^^^ pslldq x2 4
def evenB (x1 x2 : V) : V := evenA x1 x2 ^^^ pslldq (evenA x1 x2) 4
def even1 (x1 x2 : V) : V := evenB x1 x2 ^^^ pslldq (evenB x1 x2) 8
def even4 (x1 x2 : V) : V := pslldq (evenB x1 x2) 8

/-- The state after a routine that changed XMM registers only, and returned. -/
def retX (c : C) (x : Nat → V) : C :=
  { c with rip := UInt64.ofNat (rd c.mem (c.reg 4) 8), reg := (fun q => if q = 4 then c.reg 4 + 8 else c.reg q), xmm := x }

def evenPost (c : C) : C :=
  retX c fun q => if q = 1 then even1 (c.xmm 1) (c.xmm 2) else if q = 2 then pslldq (c.xmm 2) 4
    else if q = 4 then even4 (c.xmm 1) (c.xmm 2) else c.xmm q

def oddPost (c : C) : C :=
  retX c fun q => if q = 3 then even1 (c.xmm 3) (pshufd (c.xmm 2) 0xB4) else if q = 2 then pslldq (pshufd (c.xmm 2) 0xB4) 4
    else if q = 4 then even4 (c.xmm 3) (pshufd (c.xmm 2) 0xB4) else c.xmm q

/-- What a routine is called with: the block in place, RAM, RSP's stack for `d` bytes below it, and the return address not a
zero store. -/
structure Call (c : C) (d : Nat) : Prop where
  code : CodeOK c
  ram : RamOK c
  stack : StackOK c d
  ret : UInt64.ofNat (rd c.mem (c.reg 4) 8) ∉ zr

theorem code_addr (i : Nat) (hi : i < 1472) : ¬ NotCode (0x21000 + UInt64.ofNat i) := by
  unfold NotCode codePage
  have : (0x21000 + UInt64.ofNat i).toNat = 0x21000 + i := by simp [UInt64.toNat_add]; omega
  rw [this]; omega

theorem call_call {s : C} {d : Nat} (t next : UInt64) (hc : CodeOK s) (hok : RamOK s) (hst : StackOK s d) (hd : 8 ≤ d)
    (hz : next ∉ zr) : Call (afterCall s t next) (d - 8) where
  code := fun i hi => by
    simp only [afterCall]
    rw [wr_stack_code hst hd _ _ (code_addr i hi)]
    exact hc i hi
  ram := hok
  stack := by
    obtain ⟨h1, h2, h3⟩ := hst
    have e : (s.reg 4 - 8).toNat = (s.reg 4).toNat - 8 := toNat_sub_small _ 8 (by omega)
    simp only [afterCall, StackOK, ite_true, e]
    refine ⟨by omega, by omega, fun k hk => ?_⟩
    have := h3 k (by omega)
    rw [show (s.reg 4).toNat - 8 - (d - 8) + k = (s.reg 4).toNat - d + k by omega]
    exact this
  ret := by simpa [afterCall] using hz

theorem reach_eq {H : Hw} {S T c' : C} (h : S = T) (r : Reach H T c') : Reach H S c' := h ▸ r

theorem even_spec (H : Hw) {P : C → Prop} (c : C) (d : Nat) (hr : c.rip = 0x214B9) (hcall : Call c d)
    (k : ∃ c', Reach H (evenPost c) c' ∧ P c') : ∃ c', Reach H c c' ∧ P c' := by
  obtain ⟨hc, hok, hst, hz⟩ := hcall
  obtain ⟨rip, reg, x, fl, mem, ok⟩ := c
  simp only at hr
  subst hr
  xstep at_4B9
  xstep at_4BE
  xstep at_4C3
  xstep at_4C7
  xstep at_4CB
  xstep at_4CF
  xstep at_4D4
  xstep at_4D8
  xstep at_4DC
  xstep at_4E1
  refine reach_ret (at_4E5 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi, C.setX]) hok hst hz ?_
  obtain ⟨c', hr', hp⟩ := k
  refine ⟨c', reach_eq ?_ hr', hp⟩
  simp only [evenPost, retX, C.mk.injEq, true_and, and_true]
  funext q
  by_cases h1 : q = 1
  · subst h1; simp [even1, evenB, evenA]
  by_cases h2 : q = 2
  · subst h2; simp
  by_cases h4 : q = 4
  · subst h4; simp [even4, evenB, evenA]
  · simp [h1, h2, h4]

theorem odd_spec (H : Hw) {P : C → Prop} (c : C) (d : Nat) (hr : c.rip = 0x214E6) (hcall : Call c d)
    (k : ∃ c', Reach H (oddPost c) c' ∧ P c') : ∃ c', Reach H c c' ∧ P c' := by
  obtain ⟨hc, hok, hst, hz⟩ := hcall
  obtain ⟨rip, reg, x, fl, mem, ok⟩ := c
  simp only at hr
  subst hr
  xstep at_4E6
  xstep at_4EB
  xstep at_4F0
  xstep at_4F5
  xstep at_4F9
  xstep at_4FD
  xstep at_501
  xstep at_506
  xstep at_50A
  xstep at_50E
  xstep at_513
  refine reach_ret (at_517 hc rfl hok) rfl (by simp [Inside, blockLo, blockHi]) hok hst hz ?_
  obtain ⟨c', hr', hp⟩ := k
  refine ⟨c', reach_eq ?_ hr', hp⟩
  simp only [oddPost, retX, C.mk.injEq, true_and, and_true]
  funext q
  by_cases h1 : q = 3
  · subst h1; simp [even1, evenB, evenA]
  by_cases h2 : q = 2
  · subst h2; simp
  by_cases h4 : q = 4
  · subst h4; simp [even4, evenB, evenA]
  · simp [h1, h2, h4]

theorem sub_add_8 (x : UInt64) : x - 8 + 8 = x := UInt64.sub_add_cancel x 8

/-- GCM-EVEN called and returned: in its caller's terms. -/
theorem even_call (s : C) (t next : UInt64) : evenPost (afterCall s t next) = { s with rip := next, mem := wr s.mem (s.reg 4 - 8) 8 next.toNat, xmm := fun q => if q = 1 then even1 (s.xmm 1) (s.xmm 2) else if q = 2 then pslldq (s.xmm 2) 4 else if q = 4 then even4 (s.xmm 1) (s.xmm 2) else s.xmm q } := by
  simp only [evenPost, retX, afterCall, ite_true, rd_wr8', C.mk.injEq, true_and, and_true]
  funext q
  by_cases h : q = 4
  · subst h; simp [sub_add_8]
  · simp [h]

theorem odd_call (s : C) (t next : UInt64) : oddPost (afterCall s t next) = { s with rip := next, mem := wr s.mem (s.reg 4 - 8) 8 next.toNat, xmm := fun q => if q = 3 then even1 (s.xmm 3) (pshufd (s.xmm 2) 0xB4) else if q = 2 then pslldq (pshufd (s.xmm 2) 0xB4) 4 else if q = 4 then even4 (s.xmm 3) (pshufd (s.xmm 2) 0xB4) else s.xmm q } := by
  simp only [oddPost, retX, afterCall, ite_true, rd_wr8', C.mk.injEq, true_and, and_true]
  funext q
  by_cases h : q = 4
  · subst h; simp [sub_add_8]
  · simp [h]

theorem code_wr {s : C} {d : Nat} (hc : CodeOK s) (hst : StackOK s d) (hd : 8 ≤ d) (v : Nat) :
    CodeOK { s with mem := wr s.mem (s.reg 4 - 8) 8 v } := by
  intro i hi; simp only; rw [wr_stack_code hst hd _ _ (code_addr i hi)]; exact hc i hi

/-- A call of GCM-EVEN, and its return. -/
theorem reach_even {H : Hw} {P : C → Prop} {s : C} {d : Nat} {next : UInt64}
    (hs : step1 H s = exec H next s (.call 0x214B9) ∧ GDec s (.call 0x214B9) 5) (hnext : next = s.rip + .ofNat 5) (hin : Inside s)
    (hc : CodeOK s) (hok : RamOK s) (hst : StackOK s d) (hd : 8 ≤ d) (hz : next ∉ zr)
    (k : CodeOK { s with mem := wr s.mem (s.reg 4 - 8) 8 next.toNat } →
      ∃ c'', Reach H ({ s with rip := next, mem := wr s.mem (s.reg 4 - 8) 8 next.toNat, xmm := fun q => if q = 1 then even1 (s.xmm 1) (s.xmm 2) else if q = 2 then pslldq (s.xmm 2) 4 else if q = 4 then even4 (s.xmm 1) (s.xmm 2) else s.xmm q } : C) c'' ∧ P c'') :
    ∃ c'', Reach H s c'' ∧ P c'' := by
  refine reach_call hs hnext hin hok hst hd (by simp [zr]) ?_
  refine even_spec H (afterCall s 0x214B9 next) (d - 8) rfl (call_call _ _ hc hok hst hd hz) ?_
  rw [even_call]
  exact k (code_wr hc hst hd _)

theorem reach_odd {H : Hw} {P : C → Prop} {s : C} {d : Nat} {next : UInt64}
    (hs : step1 H s = exec H next s (.call 0x214E6) ∧ GDec s (.call 0x214E6) 5) (hnext : next = s.rip + .ofNat 5) (hin : Inside s)
    (hc : CodeOK s) (hok : RamOK s) (hst : StackOK s d) (hd : 8 ≤ d) (hz : next ∉ zr)
    (k : CodeOK { s with mem := wr s.mem (s.reg 4 - 8) 8 next.toNat } →
      ∃ c'', Reach H ({ s with rip := next, mem := wr s.mem (s.reg 4 - 8) 8 next.toNat, xmm := fun q => if q = 3 then even1 (s.xmm 3) (pshufd (s.xmm 2) 0xB4) else if q = 2 then pslldq (pshufd (s.xmm 2) 0xB4) 4 else if q = 4 then even4 (s.xmm 3) (pshufd (s.xmm 2) 0xB4) else s.xmm q } : C) c'' ∧ P c'') :
    ∃ c'', Reach H s c'' ∧ P c'' := by
  refine reach_call hs hnext hin hok hst hd (by simp [zr]) ?_
  refine odd_spec H (afterCall s 0x214E6 next) (d - 8) rfl (call_call _ _ hc hok hst hd hz) ?_
  rw [odd_call]
  exact k (code_wr hc hst hd _)

end Keyproof.Proof
