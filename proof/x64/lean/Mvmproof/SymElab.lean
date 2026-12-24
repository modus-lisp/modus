import Mvmproof.Sym
import Lean.Elab.Tactic

/-!
# A computed run, written out

`sym_lit% e` is the value of the closed term `e` (an `Option`), as a literal.  The evaluation is outside the kernel; that
the literal is what `e` computes to is a theorem, by `kernel_rfl`, which the kernel checks.
-/
namespace Mvmproof
open Lean Elab Term Meta Tactic

unsafe def evalSummU (e : Expr) : MetaM (Option Summ) := evalExpr (Option Summ) (mkApp (.const ``Option [0]) (.const ``Summ [])) e
@[implemented_by evalSummU] opaque evalSumm (e : Expr) : MetaM (Option Summ)

elab "sym_lit% " t:term : term => do
  let e ← elabTerm t (mkApp (.const ``Option [0]) (.const ``Summ []))
  synthesizeSyntheticMVarsNoPostponing
  match ← evalSumm (← instantiateMVars e) with
  | some S => return toExpr S
  | none => throwError "the run does not end in a summary"

elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl a)

end Mvmproof
