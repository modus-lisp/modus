import A64proof.A64
import Mvmproof.Kernel

namespace A64proof
open Mvmproof

/-- An answer from outside: a system call's; and, when the machine left this stack by a context switch, all of the machine as
the switch back to it finds it. -/
structure Ans extends Mvmproof.Ans where
  pc : UInt64 := 0
  sp : UInt64 := 0
  reg : Nat → UInt64 := fun _ => 0
  tp : UInt64 := 0
  q : Nat → XV := fun _ => ⟨0, 0⟩
  fl : Bool × Bool × Bool × Bool := (false, false, false, false)

end A64proof
