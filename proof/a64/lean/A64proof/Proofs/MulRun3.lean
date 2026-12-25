import A64proof.SymMul
import A64proof.SymTblMul

/-! Runs of `GENERIC-MULTIPLY`, by evaluation: part 3 of 4 (`Proofs/GenMul.lean`). -/
namespace A64proof
namespace Sym

theorem mul_runs3 : (!!((mulCases.drop 18).take 9).all fun c => bigB c.n 32 mulZ c.lo' c.hi' (run mulT c.facts none 3000 2974 0 two)) = true := by decide +kernel

end Sym
end A64proof
