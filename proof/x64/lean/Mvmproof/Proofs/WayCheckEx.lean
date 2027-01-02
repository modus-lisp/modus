import Mvmproof.Proofs.WayCheck
import Mvmproof.Proofs.WayEx

/-!
# A check that collects among threads that run, tried

`Ex18.more`: the two threads of `WayEx.lean`.  The first asks for 576 MB with a `gc-check-n`, while the second runs and stores what it likes in its frames and its heap; it collects when the second is in a safe region; the budget leaves 512 MB, there are 880.  It asks again, the limit is moved to the end of the space,
and it is after the check, whatever the second has done.
-/
namespace Mvmproof.Thr
open Mvmproof Mvmproof.Gcp

namespace Ex18
attribute [local instance] Ex.gca Ex.hosted
open Mvmproof.Gcp.Ex3 Mvmproof.Gcp.Ex3.Am
variable {κ : Nat → Ans}

section
variable {G : Om κ L} {Pr : Oth → Rcx → Prop} {x : Cf}
theorem Sec.call (I : Sec Pr G x) : ∃ s, s.count = 0 ∧ CallT Pr κ L G 6 s x C2 2 Ex18.m0 (Gcp.Ex3.C.A + 1675) := by
  obtain ⟨s, A, p, c, -⟩ := I.start
  exact ⟨s, c, {
    ok := ok
    hκ := I.hκ
    one := one I.toIs
    en := up entT
    ent := entA I.toIs
    sit := A
    run := p
    cn := I.cn
    at_ := I.m0
    hp := fun y s1 Wa f B k e h => I.clds c f B k e h
    np := by
      intro o C pr x k q
      rw [(I.lk pr).G] at q
      have := q.tag; cases k <;> exact absurd this (by decide)
    ra := (site hk).ra
    nB := (site hk).nB }⟩

/-- **576 MB**, while the second thread runs, and does what `G` says: the first goes on after the check, its limit is the end of the space, and one collection more is counted. -/
theorem Sec.more (I : Sec Pr G x) : ∃ s, Sit L 6 s x.w (x.as .prog) ∧ Wk κ L G (fun y => ∃ s' p, Sit L 6 s' y.w (y.as .prog) ∧ (s'.th 0).pc = .run ∧ s'.count = 1 ∧
    C3.lm p < p + 0x24000000 ∧ (y.w.m 0).rip = 0x1F00016 ∧ (y.w.m 0).reg 12 = UInt64.ofNat p ∧ (y.w.m 0).reg 14 = 0x206EFFFC00 ∧ p + 0x24000000 < 0x206EFFFC00) x := by
  obtain ⟨s, c, T⟩ := I.call
  have t := T.n (a := a0) (g0 := eCallTo 0xE3D50) (g := g1) (rest := List.replicate 0xE3D3A 0 ++ (code ++ raB)) (k := kb) (by decide) (by decide) (Nat.le_refl _) rfl (by
    show (cx kb).drop (a0 - a0) = _; rw [Nat.sub_self]; show cx kb = _; unfold cx; rw [List.append_assoc]; rfl)
  rw [hk, show (gcCheckNT kb (eCallTo 0xE3D50) (some (0xE8 :: g1))).length = 44 from lck hk] at t
  refine ⟨s, T.sit, (t rfl calls (by decide)).mono fun y r => ?_⟩
  have lE : C3.lim = 0x206EFFFC00 := by decide +kernel
  have tE : C3.G.ts = 0x2038000000 := rfl
  cases r with
  | full h _ e le => obtain ⟨-, -, -, -, -, -, -, -, -, pr, -⟩ := h; exact absurd ⟨_, _, e.inv.cps, le⟩ (I.lk pr).fits
  | @on o C s' p m1 m2 b B q k h e6 =>
    have lk : Lk C := by obtain ⟨-, -, -, -, -, -, -, -, -, pr, -⟩ := b.hp; exact I.lk pr
    obtain ⟨f, L1, S, M1, N, E, -⟩ := b.ret
    have b1 : 0x2038000000 ≤ p := by have := E.inv.lay.le.1; rw [lk.G] at this; exact this
    have b2 : p < 0x2038200000 := Nat.lt_of_le_of_lt (wf0.live (lk.cps _ _ E.inv.cps)) (by decide +kernel)
    have r12 := b.r12
    have e : (m1.reg 12 + UInt64.ofNat kb).toNat = p + 0x24000000 := by rw [r12, ← UInt64.ofNat_add, on (by unfold kb; omega)]; rfl
    have ll : C3.lm p < p + 0x24000000 := by unfold Rcx.lm; rw [lE, tE]; omega
    have lm : C.lm p = C3.lm p := by unfold Rcx.lm; rw [lk.lim, lk.G]
    rcases h with h | ⟨h, -⟩
    · refine ⟨s', p, B, q, by rw [k, c], ll, by rw [e6]; exact h.rip, by rw [e6]; show m2.reg 12 = _; rw [h.reg]; exact r12, ?_, by omega⟩
      rw [e6]; show m2.reg 14 = _
      rw [h.reg, upd_eq, e]
      have : lim2 (C.lm p) C.G.ts (C.G.hi - C.G.lo) (p + 0x24000000) = 0x206EFFFC00 := by
        rw [lm, lk.G]
        show (if p + 0x24000000 < C3.lm p then C3.lm p else min (p + 0x24000000 + 0x20000000) (gEnd C3.G.ts (C3.G.hi - C3.G.lo))) = _
        rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt ll)), Rcx.gEnd, lE]; omega
      exact congrArg UInt64.ofNat this
    · rw [e, lk.lim] at h; omega
end

/-- So it is when the second goes in and out of safe regions, and stores. -/
theorem more (hκ : ∀ j M, (κ j).put M = M) : ∃ s, Sit L 6 s x0.w (x0.as .prog) ∧ Wk κ L (G hκ) (fun y => ∃ s' p, Sit L 6 s' y.w (y.as .prog) ∧ (s'.th 0).pc = .run ∧ s'.count = 1 ∧
    C3.lm p < p + 0x24000000 ∧ (y.w.m 0).rip = 0x1F00016 ∧ (y.w.m 0).reg 12 = UInt64.ofNat p ∧ (y.w.m 0).reg 14 = 0x206EFFFC00 ∧ p + 0x24000000 < 0x206EFFFC00) x0 := (sec hκ).more
end Ex18
end Mvmproof.Thr
