import A64proof.SymLeast
import A64proof.SymTblLeast

/-! Runs of `GENERIC-MULTIPLY` with the least fixnum, by evaluation: part 3 of 5 (`Proofs/GenLeast.lean`). -/
namespace A64proof
namespace Sym

theorem least_runs3 : (!!((leastCases.drop 4).take 2).all fun c => bigB c.n 32 leastZ (.k 0) c.hi (run leastT c.facts (some 2976) 4000 2974 0 c.s0)) = true := by decide +kernel

end Sym
end A64proof
