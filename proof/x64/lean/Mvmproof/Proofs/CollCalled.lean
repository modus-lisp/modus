import Mvmproof.Proofs.CollSwept

/-!
# The call of the collector

`CalledU`: what is asked of a call, `Call` without what the entry does; `U` are the bytes the entry leaves alone.  `EntryDone`: what the entry has done when the first root is looked at, be it the hosted build's or the kernel's.
`CalledU.call`: so the first root is looked at as `Call` says.
-/
namespace Mvmproof.Gcp
open Mvmproof
open Mvmproof.Co (Rts PtrC PtrO boxed Live Slot Moved)
variable [Gca]

/-- The word at `c` is no root, but it points to no object, and the collector leaves it alone. -/
def Rcx.NulU (C : Rcx) (U : Nat → Prop) (H : UInt64 → Prop) (m0 : X) (c : Nat) : Prop := c + 8 < 2 ^ 64 ∧ (¬ PtrC (C.ob H m0.mem) (read64 m0.mem (UInt64.ofNat c)) ∧ ¬ PtrO (C.ob H m0.mem) (read64 m0.mem (UInt64.ofNat c))) ∧
  ∀ b, c ≤ b → b < c + 8 → C.Quiet b ∧ ¬ C.G.H b ∧ U b

/-- Stack `i` calls the collector at `m0`, whose entry leaves the bytes `U` alone (the frame apart). -/
structure CalledU (U : Nat → Prop) {ι : Type} (C : Rcx) (Y : _root_.Mvmproof.Lay ι) (i : ι) (H Ch : UInt64 → Prop) (m0 : X) : Prop where
  ok : Y.Ok
  h : ∀ y : UInt64, C.G.H y.toNat → H y
  /-- objects live in the program's bytes; so are the fixed roots and the space's bounds -/
  ho : ∀ y, H y → Y.O y
  lo : ∀ b ∈ Rts ++ [268435520, 268435536], ∀ k : Nat, k < 8 → Y.O (b + k.toUInt64)
  /-- where the return address and 12 registers go is not the program's, and on no other stack -/
  fr : C.bp.toNat + 104 ≤ Y.hi i ∧ ∀ c, C.bp.toNat ≤ c → c < C.bp.toNat + 104 → ¬ Y.O (UInt64.ofNat c) ∧ ∀ j, j ≠ i → ¬ Y.stk j (UInt64.ofNat c)
  /-- the registers that are not saved point to no object -/
  np : ∀ p, p = 4 ∨ p = 12 ∨ p = 14 ∨ p = 15 → ¬ PtrC (C.ob H m0.mem) (m0.reg p) ∧ ¬ PtrO (C.ob H m0.mem) (m0.reg p)
  /-- nor do code addresses; no object is on a stack -/
  ra : ∀ w, Y.ra w ∨ w = UInt64.ofNat (m0.rip + 5) → ¬ PtrC (C.ob H m0.mem) w ∧ ¬ PtrO (C.ob H m0.mem) w
  st : ∀ j w, Y.stk j w → ¬ H w
  /-- the stacks' words are roots, or point to nothing; and the fixed ones are -/
  own : ∀ c, c % 8 = 0 → C.bp.toNat + 104 ≤ c → c < Y.hi i → C.D c ∨ C.NulU U H m0 c
  par : ∀ j, j ≠ i → ∀ s, Y.par j m0.mem = some s → ∀ c, c % 8 = 0 → s ≤ c → c < Y.hi j → C.D c ∨ C.NulU U H m0 c
  /-- the words above the others' outermost frames, if they are as they should be, it leaves alone -/
  tw : ∀ j, j ≠ i → ∀ q, Y.tw j q → Y.ra (read64 m0.mem q) → C.NulU U H m0 q.toNat
  rts : ∀ b ∈ Rts, C.D b.toNat ∧ (b.toNat + 8 ≤ C.bp.toNat ∨ C.bp.toNat + 104 ≤ b.toNat)
  /-- the windows and the handler frames, and the rest of what the program knows, the collector leaves alone; the word that stops the threads it sets, and clears; and so the kernel's one of the handler frames' words -/
  win : ∀ y : UInt64, (Y.win i y ∨ ∃ j, Y.hk j y) → ¬ H y ∧ ((C.Quiet y.toNat ∧ U y.toNat) ∨ (bareM = true ∧ Trn y.toNat))
  rest : ∀ y : UInt64, Y.O y → (∀ k, ¬ CcW (Y.fs k) y) → ¬ H y → ¬ Ch y → (C.Quiet y.toNat ∧ U y.toNat) ∨ Flag y.toNat
  /-- the bitmaps and the words that say where they are are the program's -/
  bo : ∀ y : UInt64, C.G.In y.toNat → Y.O y
  co : ∀ b ∈ cfgWords, ∀ k : Nat, k < 8 → Y.O (b + k.toUInt64)
  /-- the marks are right, and are those of objects in the space being left or in the lock arena -/
  mks : Obs C.G.toBm (Mo C.G.toBm m0.mem) m0.mem
  src : ∀ x k, Mo C.G.toBm m0.mem x k → C.G.F x
  hd : ∀ x k, Mo C.G.toBm m0.mem x k → Hd C.G.toBm k (read64 m0.mem (UInt64.ofNat x))
  big : 65536 ≤ C.G.hi - C.G.lo ∧ C.G.te < 2 ^ 61

/-- What the collector's entry has done when the first root is looked at: the frame is as said, and the other bytes that are not `U` are ones that stay. -/
structure EntryDone [Oth] (C : Rcx) (m0 : X) (U : Nat → Prop) : Prop where
  rsp : m0.reg 4 = C.bp + 104
  sg : Sgs m0 = C.z
  rip : m0.rip + 5 < 2 ^ 64
  reg : ∀ q ∈ frR, read64 C.M0 (C.fp q.2) = m0.reg q.1
  ret : read64 C.M0 (C.fp 12) = UInt64.ofNat (m0.rip + 5)
  kept : ∀ y, Off C.sp 15 y → (y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y) → U y → C.M0 y = m0.mem y
  stay : ∀ y, ¬ U y → C.K y
  fl : bareM = false → ∀ y, Flag y → m0.mem y = 0
  fb : bareM = true → ∀ y, Flag y → U y
  tr : bareM = true → ∀ y, Trn y → m0.mem y = 0

section
variable [o : Oth] {ι : Type} {C : Rcx} {Y : _root_.Mvmproof.Lay ι} {i : ι} {H Ch : UInt64 → Prop} {m0 : X} {s0 : UInt64} {U : Nat → Prop}

theorem EntryDone.kpt (E : EntryDone C m0 U) (hC : C.All s0) (hf : C.Fin) {c : Nat} (d : C.D c) (f : c + 8 ≤ C.bp.toNat ∨ C.bp.toNat + 104 ≤ c) : C.Kpt m0 c :=
  ⟨d, fun b h1 h2 => by
    have := (hC.ok.rt c d).2.2 (b - c) (by omega)
    rw [show c + (b - c) = b by omega] at this
    exact E.kept _ this.2.2.2.2 (by omega) (Classical.byContradiction fun q => this.2.2.1 (E.stay _ q))⟩

theorem frame_out (hf : C.Fin) (h : ∀ c, C.D c → ¬ (c ≤ y ∧ y < c + 8)) : y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y := by
  refine Classical.byContradiction fun q => h _ (hf.fr ((y - C.bp.toNat) / 8) (by omega)) (by omega)

/-- The bitmaps are as at the call when the first root is looked at. -/
theorem EntryDone.marks (E : EntryDone C m0 U) (hC : C.All s0) (hf : C.Fin) (hstk : C.G.Stk C.M0 C.sp 15) {y : Nat} (hy : C.G.In y) : C.M0 y = m0.mem y := by
  refine E.kept _ (hstk.bm y hy) ?_ (Classical.byContradiction fun b => (hC.ok.kp y (E.stay _ b)).2.2.1 hy)
  by_cases c : C.bp.toNat ≤ y ∧ y < C.bp.toNat + 104
  · have := ((hC.ok.rt _ (hf.fr ((y - C.bp.toNat) / 8) (by omega))).2.2 ((y - C.bp.toNat) % 8) (by omega)).2.1
    rw [show C.bp.toNat + 8 * ((y - C.bp.toNat) / 8) + (y - C.bp.toNat) % 8 = y by omega] at this
    exact absurd hy this
  · omega

theorem EntryDone.nul (E : EntryDone C m0 U) (hC : C.All s0) (hf : C.Fin) {c : Nat} (n : C.NulU U H m0 c) : C.Stl H m0 c :=
  ⟨n.1, n.2.1, fun b h1 h2 => have ⟨q, h, u⟩ := n.2.2 b h1 h2; ⟨q, h, E.kept _ q.st (frame_out hf q.d) u⟩⟩

theorem CalledU.call (T : CalledU U C Y i H Ch m0) (E : EntryDone C m0 U) (hC : C.All s0) (hf : C.Fin) (hstk : C.G.Stk C.M0 C.sp 15) : Call C Y i H Ch m0 where
  ok := T.ok
  h := T.h
  ho := T.ho
  lo := T.lo
  sp := E.rsp
  fr := T.fr
  reg := E.reg
  ret := ⟨E.ret, E.rip⟩
  sg := E.sg
  np := T.np
  ra := T.ra
  st := T.st
  hm a h1 h2 := by
    refine E.kept _ (hstk.heap a h2) ?_ (Classical.byContradiction fun q => (hC.ok.kp a (E.stay _ q)).2.1 h2)
    refine frame_out hf fun c d q => ?_
    have := (hC.ok.rt c d).2.2 (a - c) (by omega)
    rw [show c + (a - c) = a by omega] at this
    exact this.1 h2
  own c h1 h2 h3 := (T.own c h1 h2 h3).imp (fun d => E.kpt hC hf d (.inr h2)) (E.nul hC hf)
  par j hj s h c h1 h2 h3 := by
    refine (T.par j hj s h c h1 h2 h3).imp (fun d => ?_) (E.nul hC hf)
    have l := (hC.ok.rt c d).2.1
    have al := (T.ok.pal h)
    refine E.kpt hC hf d ?_
    have b8 := (hC.ok.rt _ (hf.fr 0 (by decide))).1
    by_cases q : C.bp.toNat ≤ c ∧ c < C.bp.toNat + 104
    · have := T.fr.1
      exact absurd (show Y.stk j (UInt64.ofNat c) from by unfold _root_.Mvmproof.Lay.stk; rw [on (by omega)]; omega) ((T.fr.2 c q.1 q.2).2 j hj)
    · omega
  tw j hj q hq h := E.nul hC hf (T.tw j hj q hq h)
  rts b hb := ⟨E.kpt hC hf (T.rts b hb).1 (T.rts b hb).2, (T.rts b hb).2⟩
  win y h := by
    obtain ⟨h1, h⟩ := T.win y h
    exact ⟨h1, h.imp (fun ⟨q, u⟩ => ⟨q, E.kept _ q.st (frame_out hf q.d) u⟩) fun ⟨hb, f⟩ => ⟨hb, f, E.tr hb _ f⟩⟩
  rest y h1 h2 h3 h4 := by
    rcases T.rest y h1 h2 h3 h4 with ⟨q, u⟩ | f
    · exact .inl ⟨q, E.kept _ q.st (frame_out hf q.d) u⟩
    · cases hb : bareM with
      | false => exact .inr ⟨rfl, f, E.fl hb _ f⟩
      | true =>
        -- in the kernel it is a word like others that stay
        have k : C.K y.toNat := hC.ok.own _ (.inl ⟨(0x10000FC8, 8), by decide, f⟩)
        have p := hC.ok.kp _ k
        have q : C.Quiet y.toNat := ⟨p.2.2.2.2, p.2.2.1, p.2.2.2.1, fun c d q => by
          have := ((hC.ok.rt c d).2.2 (y.toNat - c) (by omega)).2.2.1
          rw [show c + (y.toNat - c) = y.toNat by omega] at this; exact this k, fun i hi b => by
          rw [nW_b hb] at hi
          unfold Bw at b; unfold Flag at f
          have : (C.wd i).toNat + 8 ≤ 0x10000FC8 := by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
            · exact (by decide : (0x10000040 : UInt64).toNat + 8 ≤ 0x10000FC8)
            · exact (by decide : (0x10000048 : UInt64).toNat + 8 ≤ 0x10000FC8)
            · rw [Rcx.wd2b hb]; decide
            · exact (by decide : (0x10000060 : UInt64).toNat + 8 ≤ 0x10000FC8)
          omega⟩
        exact .inl ⟨q, E.kept _ q.st (frame_out hf q.d) (E.fb hb _ f)⟩
  bo := T.bo
  co := T.co
  bm y hy := E.marks hC hf hstk hy
  mks := T.mks
  src := T.src
  hd := T.hd
  big := T.big

end
end Mvmproof.Gcp
