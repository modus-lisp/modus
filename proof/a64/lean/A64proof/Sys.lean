import A64proof.Handler
import A64proof.Kernel
import Mvmproof.Program

/-!
# The words of the system-call traps

`trap #x0502` (three arguments), `#x050B` (six), `#x0300` (a byte to standard output) and `#x0500` (exit), as a hosted
build has them.  All four keep x4, x5 and x8 (V11, V12, V13) in two pushed pairs around their own words.
-/
namespace A64proof
open Mvmproof

/-- `stp x4,x5,[sp,#-32]!; stp x8,xzr,[sp,#16]` -/
def saveT : List UInt32 := [enc 0xA9BE17E4, enc 0xA9017FE8]
/-- `ldr x8,[sp,#16]; ldp x4,x5,[sp],#32` -/
def restT : List UInt32 := [enc 0xF9400BE8, enc 0xA8C217E4]

/-- x8 through the table: every compare is of the number it had, in x17. -/
def mapT (l : List (Nat × Nat)) : List UInt32 := l.flatMap fun p => [eSubsImm 31 17 p.1, eMovz 11 p.2 0, eCsel 8 11 8 0]
def remapT : List UInt32 := eMovReg 17 8 :: mapT sysMap

/-- The arguments, untagged. -/
def sysPreT : SysK → List UInt32
  | .six => [eAsr 9 1 1, eAsr 10 2 1, eAsr 12 3 1, eAsr 13 19 1, eAsr 14 20 1, eAsr 15 21 1, eAsr 8 0 1]
  | _ => [eAsr 10 3 1, eAsr 9 2 1, eAsr 8 0 1, eAsr 0 1 1, eMovReg 1 9, eMovReg 2 10, eMovReg 3 31, eMovReg 4 31, eMovReg 5 31]

/-- And to where the kernel wants them. -/
def sysPostT : SysK → List UInt32
  | .six => [eMovReg 0 9, eMovReg 1 10, eMovReg 2 12, eMovReg 3 13, eMovReg 4 14, eMovReg 5 15]
  | _ => []

def sysFrontT (k : SysK) : List UInt32 := saveT ++ (sysPreT k ++ (remapT ++ sysPostT k))
def sysT (k : SysK) : List UInt32 := sysFrontT k ++ wSvc :: (eLsl 0 0 1 :: restT)

/-- The byte goes in the spare word of the pushed pairs. -/
def serialFrontT : List UInt32 :=
  saveT ++ [eAsr 16 0 1, eStrbI 16 31 24, eMovz 0 1 0, eAddImm 1 31 24, eMovz 2 1 0, eMovz 8 64 0]
def serialT : List UInt32 := serialFrontT ++ wSvc :: restT

def exitFrontT : List UInt32 := saveT ++ [eAsr 0 0 1, eMovz 8 94 0]
def exitT : List UInt32 := exitFrontT ++ wSvc :: restT

/-- The two kinds here: the others are for other traps. -/
def sysOk : SysK → Bool
  | .three | .six => true
  | _ => false

end A64proof
