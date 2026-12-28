import A64proof.Box
import A64proof.Proofs.Lift

/-!
# A new box and its mark

`stepB` for a program that counts the collector's bitmaps among its own bytes.
-/

namespace A64proof
open Mvmproof

/-- `stepB` with the start mark, `g` being what the config words hold. -/
def stepBM (g : Nat → UInt8) (A : Act) (o : BOp) : Option Act :=
  (o.val A).map fun w => { A with s := { A.s.alloc o.dst (A.s.reg 17 + 9) o.size with mem := o.put (markG g 0xE18 A.s.mem (A.s.reg 17)) (A.s.reg 17) w } }

end A64proof
