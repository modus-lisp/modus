import A64proof.SymTblSub
import A64proof.SymAdd

/-!
# The runs of `GENERIC-SUBTRACT`

By evaluation in the kernel, most of a minute; hence a file of their own.
-/
namespace A64proof
open Mvmproof
namespace Sym

/-- The low limb. -/
def subLo (least : Bool) : E := if least then lowE (lowE (.x 0)) else lowE difE

/-- `!!`: to decide `x = true` the kernel would evaluate `x` twice, here it does once. -/
theorem sub_runs' : (!!subCases.all fun p => bigB (if p.2.1 then 96 else 64) 8 subZ (subLo p.2.1) (.k (if p.1 then 0 - 4 else 2))
    (run subT (subFacts p.1 p.2.1 p.2.2.1 p.2.2.2) none 2000 2976 0 two)) = true := by decide +kernel

/-- The runs, all of them. -/
theorem sub_runs : ∀ p ∈ subCases, bigB (if p.2.1 then 96 else 64) 8 subZ (subLo p.2.1) (.k (if p.1 then 0 - 4 else 2))
    (run subT (subFacts p.1 p.2.1 p.2.2.1 p.2.2.2) none 2000 2976 0 two) = true :=
  List.all_eq_true.mp ((Bool.not_not _).symm.trans sub_runs')

end Sym
end A64proof
