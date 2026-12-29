import Keyproof.Proof.At

/-! # The stepping tactic -/

namespace Keyproof.Proof
open Keyproof

/-- One step at an instruction with no memory operand and no jump: `xstep at_XXX`.  Needs `hc : CodeOK c`, `hok : RamOK c`
for the state `c` of the goal `∃ c', Reach H c c' ∧ P c'` (and `hr : c.rip = ...` if the state is not written out); leaves the
same goal for the next state, written out. -/
syntax "xstep " ident : tactic
set_option hygiene false in
macro_rules
  | `(tactic| xstep $a) => `(tactic| (
      refine reach_step ($a hc (by first | rfl | assumption | simp [C.setX, C.set, C.flags]) hok)
        (by first | rfl | (rw [hr]; rfl) | simp [C.setX, C.set, C.flags])
        (by first | simp [Inside, blockLo, blockHi, hr] | simp [Inside, blockLo, blockHi, C.setX, C.set, C.flags])
        (by simp [PubIns]) ?_ (by simp [exec])
      intro c1 e hx
      have hc1 := code_of_exec hx hc
      have hok1 := ram_of_exec hx hok
      simp only [exec, C.setX, C.set, C.flags, Option.some.injEq, Prod.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false, UInt8.toNat_ofNat, Nat.reduceMod] at hx
      obtain ⟨rfl, rfl⟩ := hx
      refine ⟨by simp [zr], ?_⟩
      clear hc hok
      have hc := hc1
      have hok := hok1
      clear hc1 hok1))

/-- `xstep` for an instruction on general registers (MOV, LEA, ALU, shifts, INC/DEC, SETcc with register operands). -/
syntax "gstep " ident : tactic
set_option hygiene false in
macro_rules
  | `(tactic| gstep $a) => `(tactic| (
      refine reach_step ($a hc (by first | rfl | assumption | simp [C.setX, C.set, C.flags]) hok)
        (by first | rfl | (rw [hr]; rfl) | simp [C.setX, C.set, C.flags])
        (by first | simp [Inside, blockLo, blockHi, hr] | simp [Inside, blockLo, blockHi, C.setX, C.set, C.flags])
        (by simp [PubIns, PubOpd]) ?_ (by simp only [exec, C.get, C.put, aluVal, pure, Option.bind_eq_bind, Option.bind_some,
          Bool.false_eq_true, ite_false, ite_true, reduceCtorEq] <;> rfl)
      intro c1 e hx
      have hc1 := code_of_exec hx hc
      have hok1 := ram_of_exec hx hok
      simp only [exec, C.setX, C.set, C.flags, C.get, C.put, aluVal, Option.bind_eq_bind, Option.bind_some, pure,
        Option.some.injEq, Prod.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false, UInt8.toNat_ofNat, Nat.reduceMod,
        reduceCtorEq, Bool.false_eq_true, Bool.true_eq_false] at hx
      obtain ⟨rfl, rfl⟩ := hx
      refine ⟨by simp [zr], ?_⟩
      clear hc hok
      have hc := hc1
      have hok := hok1
      clear hc1 hok1))

end Keyproof.Proof
