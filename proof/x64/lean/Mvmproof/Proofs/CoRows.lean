import Mvmproof.Proofs.CoStk
import Mvmproof.Proofs.CoStart
import Mvmproof.CoRowsIns

/-!
# The bindings of `%co-entry`

68 specials saved, bound and unbound, a row of `CoRowsBody` each: three stretches of instructions (`saveP`, `bindP`).  The kernel runs every row on symbols (`rowS`, `rowB`, `rowU`), and
one lemma for each kind says what a row does.
-/
namespace Mvmproof.Co.Entry
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind

/-- What is known at a row: VA, VL and NIL, the first `k` slots (variables 100 on), `m` pushed words (variables 400 on). -/
def syF (k m : Nat) : Sy where
  r := (List.range 20).map fun v => if v = 17 ∨ v = 18 then some (.x v) else if v = 19 then some (.k nilWord) else none
  sl := (List.range coEntryN).map fun i => if i < k then some (.x (100 + i)) else none
  st := (List.range m).map fun i => some (.x (400 + i))
  cc := none
  na := none
  m := .mem 0
def runS (r : Row) := Sy.runP (sumOf [(gvSaveFill, saveFillS)]) coEntryN (partAt (saveP r)) 18 r.p0 (syF r.val 0) [true, false, true]
def runB (r : Row) := Sy.runP (sumOf [(dynbindC, dynbindCS)]) coEntryN (partAt (bindP dynbindC r)) 19 r.p0 (syF 208 0) [false, true, true]
def runU (r : Row) := Sy.runP (sumOf [(dynunbindC, dynunbindCS)]) coEntryN (partAt (bindP dynunbindC r)) 19 r.p0 (syF 208 1) [false, true, true]

def csS (r : Row) : List C := [.nl (.x (100 + r.cell)) (.k nilWord) true, .rd (.k 268438968) 4, .jc .beq true (.ld (.mem 0) (.k 268438968) 4) (.k 0) false,
  .rd (.add (.x 51) (.k 268438576)) 8, .jc .bne true (.ld (.mem 0) (.add (.x 51) (.k 268438576)) 8) (.k 0) true,
  .eq (.k r.key) (.x 29), .inv 0 (.mem 0) (.k 0), .inv 4 (.mem 0) (.k 0), .inv 5 (.mem 0) (.k r.key), .inv 6 (.mem 0) (.k 0)]
/-- The conditions of a binding or an unbinding; `l` the callee's own, after the key's. -/
def csB (r : Row) (l : List C) : List C := [.rd (.k 268438880) 1, .jc .bne true (.shl (.ld (.mem 0) (.k 268438880) 1) 1) (.k 0) false, .nl (.x (100 + r.cell)) (.k nilWord) true,
  .rd (.k 268438968) 4, .jc .bne true (.shl (.ld (.mem 0) (.k 268438968) 4) 1) (.k 0) true, .eq (.k r.key) (.x 29)] ++ l

deriving instance DecidableEq for C
/-- What a run on symbols says: where it ends, the slots, the memory; the pushed words, VA, VL and NIL as they were. -/
def Says (t : Nat × Sy × List C × Nat) (m : Nat) (pc : Nat) (sl : List (Option T)) (M : T) (cs : List C) : Prop :=
  t.1 = pc ∧ t.2.1.sl = sl ∧ t.2.1.st = (syF 0 m).st ∧ t.2.1.m = M ∧ t.2.2.1 = cs ∧ t.2.2.2 ≤ 8000 ∧ gr t.2.1.r 17 = some (.x 17) ∧ gr t.2.1.r 18 = some (.x 18) ∧ gr t.2.1.r 19 = some (.k nilWord)
instance : Decidable (Says t m pc sl M cs) := by unfold Says; infer_instance

theorem rowS : ∀ r ∈ saves, Says (runS r) 0 (r.p2 + 6) ((syF r.val 0).sl.set r.val (some (.x 38))) (.mem 0) (csS r) ∧ r.val < 208 ∧ r.cell < r.val := by decide +kernel
theorem rowB : ∀ r ∈ binds, Says (runB r) 0 (r.p2 + 5) (syF 208 0).sl (dynbindS.m.sub1 [.k r.key, .x (100 + r.val)] (.mem 0)) (csB r [st0 (.mem 0), .inv 1 (.mem 0) (.k 0), .inv 2 (.mem 0) (.k 0)]) ∧
  r.val < 208 ∧ r.cell < 208 := by decide +kernel
theorem rowU : ∀ r ∈ unbinds, Says (runU r) 1 (r.p2 + 5) (syF 208 0).sl dynunbindS.m (csB r [st0 (.mem 0), st4 (.mem 0), st5 (.mem 0)]) ∧ r.val < 208 ∧ r.cell < 208 := by decide +kernel
end Mvmproof.Co.Entry
