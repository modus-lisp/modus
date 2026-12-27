import A64proof.SymLeast
import A64proof.SymTblLeast

/-! Runs of `GENERIC-MULTIPLY` with the least fixnum, by evaluation: part 5 of 5 (`Proofs/GenLeast.lean`). -/
namespace A64proof
namespace Sym

theorem sq_run : (!!sqB 576 32 leastZ (run leastT sqF (some 2976) 4000 2974 0 sqS)) = true := by decide +kernel

end Sym
end A64proof
