import Mvmproof.Program
import Mvmproof.Proofs.Stack

/-!
# `yield`

The hosted stop-the-world poll: `cmp qword [stopFlag], 0`, then `je` over the clamp; in the bare build the deadline's
word and the call of its routine.  With the flag
word 0 (no thread wants the world stopped) the branch is taken, so the clamp's bytes never run:
the registers and the memory are as they were, and the compare has changed the flags.
-/
namespace Mvmproof
variable [Gca]

/-- The compare of each build. -/
def pollT : List UInt8 :=
  if bareM then [0x48, 0x83, 0x3C, 0x25, 0x30, 0x0D, 0x00, 0x10, 0x00] else [0x48, 0x83, 0x3C, 0x25, 0xC8, 0x0F, 0x00, 0x10, 0x00]
theorem pollT_len : pollT.length = 9 := by unfold pollT; cases bareM <;> rfl

theorem fetch_cmpStop (here : Nat) (rest : List UInt8) :
    fetch here (pollT ++ rest) = some (.cmpAbs64 pollW 0, 9) := by unfold pollT pollW; cases bareM <;> rfl

theorem yield_reach {code : List UInt8} {base a c : Nat} {k : Int} (hk : rel32 k)
    (h : HasAt code base a (yieldT k) c) {m : X} (hm : m.rip = a) (h0 : read64 m.mem pollW = 0) :
    Reaches code base (fun m' => m'.reg = m.reg ∧ m'.mem = m.mem ∧ m'.fs = m.fs ∧
      m'.rip = ((c : Int) + k).toNat) m := by
  obtain ⟨hb, hc, rest, hd⟩ := h
  have hl : (yieldT k).length = 15 := by
    show (pollT ++ eJccTo 4 k).length = 15
    rw [List.length_append, pollT_len]; rfl
  have hd' : code.drop (a - base) = pollT ++
      (eJccTo Cc.e.nibble k ++ rest) := by rw [hd]; show (pollT ++ eJccTo 4 k) ++ rest = _; rw [List.append_assoc]; rfl
  refine Reaches.atF hm hb (by rw [hd']; exact fetch_cmpStop a _) ⟨_, .cmpAbs64⟩ fun m1 hx => ?_
  cases hx
  have hd9 : code.drop (a + 9 - base) = eJccTo Cc.e.nibble k ++ rest := by
    rw [show a + 9 - base = (a - base) + 9 by omega, ← List.drop_drop, hd', List.drop_left' pollT_len]
  refine (reach_jcc .e hk.1 hk.2 (by omega) hd9 rfl).mono fun m2 e => ?_
  subst e
  have hz : Cc.holds .e ({ m with rip := a + 9 }.setFlags
      (Alu.flags .cmp (read64 m.mem pollW) (sx8 0))) = true := by
    simp only [Cc.holds, X.setFlags, Alu.flags, h0]; decide
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [jccTo, hz, ite_true]
  rw [hc, hl]

/-- The registers and the memory are the same, the flags anything: the spec forgets them. -/
theorem ARep.clobF {c : Ctx} {k : Nat → Bool} {A : Act} {m m' : X} (h : ARep c k A m)
    (hr : m'.reg = m.reg) (hm : m'.mem = m.mem) : ARep c k { A with s := A.s.clobber } m' := by
  refine ⟨fun v hv hk => ?_, clobbered _ _, by rw [hr]; exact h.bp, by rw [hr]; exact h.geo,
    by rw [hr]; exact h.low, h.top, h.hi, by rw [hm]; exact h.heap, by rw [hr, hm]; exact h.stk,
    by rw [hm]; exact h.slots, by rw [hm]; exact h.rbx, by rw [hm]; exact h.up, h.args,
    fun w hw => by rw [hr]; exact h.cenv w hw, by rw [hm]; exact h.hw⟩
  show _ = A.s.reg v
  rw [← h.regs v hv hk]; unfold vget vslot; rw [hr, hm]

end Mvmproof
