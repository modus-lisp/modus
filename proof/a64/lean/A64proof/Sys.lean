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

/-! ## The calls with their number in the trap -/

/-- `trap #x0504` (a shared `mmap`), `#x0506` to `#x050A` (`openat`, `unlinkat`, `newfstatat`, `mkdirat`, `renameat`, from the current
directory), `#x0534` (`munmap`), `#x0503` (number and three arguments as they are, the result too) -/
inductive SysA where
  | map | openat | unlinkat | fstatat | mkdirat | renameat | unmap | raw
  deriving Repr, Inhabited, DecidableEq

/-- `AT_FDCWD`, -100 -/
def cwd : UInt64 := 0xFFFFFFFFFFFFFF9C

/-- What it asks, `r` being the vregs.  The numbers are x86-64's; but `mkdirat`'s and `renameat`'s are AArch64's, which the table
does not have and so keeps. -/
def SysA.call (r : Nat → UInt64) : SysA → KCall
  | .map => ⟨9, 0, sarW (r 0) 1, 3, 0x21, 0xFFFFFFFFFFFFFFFF, 0⟩
  | .openat => ⟨257, cwd, sarW (r 1) 1, sarW (r 2) 1, sarW (r 3) 1, 0, 0⟩
  | .unlinkat => ⟨263, cwd, sarW (r 1) 1, 0, 0, 0, 0⟩
  | .fstatat => ⟨262, cwd, sarW (r 1) 1, sarW (r 2) 1, 0, 0, 0⟩
  | .mkdirat => ⟨34, cwd, sarW (r 1) 1, sarW (r 2) 1, 0, 0, 0⟩
  | .renameat => ⟨38, cwd, sarW (r 1) 1, cwd, sarW (r 2) 1, 0, 0⟩
  | .unmap => ⟨11, sarW (r 0) 1, sarW (r 1) 1, 0, 0, 0, 0⟩
  | .raw => ⟨sarW (r 0) 1, r 1, r 2, r 3, 0, 0, 0⟩

def SysA.uses : SysA → List Nat
  | .map => [0]
  | .openat => [1, 2, 3]
  | .unlinkat => [1]
  | .fstatat | .mkdirat | .renameat => [1, 2]
  | .unmap => [0, 1]
  | .raw => [0, 1, 2, 3]

/-- `raw` does not go through the table: its number has to be one that the table keeps, of a call with three arguments or fewer. -/
def SysA.pre (r : Nat → UInt64) : SysA → Prop
  | .raw => remap (sarW (r 0) 1) = sarW (r 0) 1 ∧ arity (sarW (r 0) 1) ≤ 3
  | _ => True

/-- V0 afterwards. -/
def SysA.res (k : SysA) (x : UInt64) : UInt64 := if k = .raw then x else x + x

/-- A move: `d` gets `n` untagged, `n`, a number, or a number's complement. -/
inductive Mv where
  | asr (d n : Nat) | mov (d n : Nat) | z (d i : Nat) | cpl (d i : Nat)
  deriving DecidableEq

def Mv.w : Mv → UInt32
  | .asr d n => eAsr d n 1
  | .mov d n => eMovReg d n
  | .z d i => eMovz d i 0
  | .cpl d i => eMovn d i 0

def SysA.mvs : SysA → List Mv
  | .map => [.asr 1 0, .z 0 0, .z 2 3, .z 3 0x21, .cpl 4 0, .z 5 0, .z 8 222]
  | .openat => [.asr 10 3, .asr 9 2, .asr 1 1, .cpl 0 99, .mov 2 9, .mov 3 10, .z 8 56]
  | .unlinkat => [.asr 1 1, .cpl 0 99, .z 2 0, .z 8 35]
  | .fstatat => [.asr 9 2, .asr 1 1, .cpl 0 99, .mov 2 9, .z 3 0, .z 8 79]
  | .mkdirat => [.asr 9 2, .asr 1 1, .cpl 0 99, .mov 2 9, .z 8 34]
  | .renameat => [.asr 9 2, .asr 1 1, .cpl 0 99, .cpl 2 99, .mov 3 9, .z 8 38]
  | .unmap => [.asr 0 0, .asr 1 1, .z 8 215]
  | .raw => [.asr 8 0, .mov 0 1, .mov 1 2, .mov 2 3]

def sysATagT (k : SysA) : List UInt32 := if k = .raw then [] else [eLsl 0 0 1]
def sysAFrontT (k : SysA) : List UInt32 := saveT ++ k.mvs.map Mv.w
def sysAT (k : SysA) : List UInt32 := sysAFrontT k ++ wSvc :: (sysATagT k ++ restT)

/-! ## The clock, a page for new code, and a call into it -/

/-- `trap #x0310` (the time) and `#x0311` (ticks a second) -/
def clockT (freq : Bool) : List UInt32 := [clkW freq, eLsl 0 0 1]

/-- `trap #x0531`, `%MMAP-EXEC-PAGE`: V0 bytes, rounded up to 16.  From the arena that the boot stub mapped, when the word at
`bumpA` says where its free part starts; else from the kernel. -/
def bumpA : UInt64 := 0x1000FF38
def pageSz (x : UInt64) : UInt64 := ((sarW x 1 + 15) >>> 4) <<< 4
def pageCall (x : UInt64) : KCall := ⟨9, 0, sarW x 1, 7, 0x22, 0xFFFFFFFFFFFFFFFF, 0⟩
def pageMvs : List Mv := [.asr 1 0, .z 0 0, .z 2 7, .z 3 0x22, .cpl 4 0, .z 5 0, .z 8 222]
def pageHeadT : List UInt32 := [0x9341FC01, 0x91003C21, 0xD344FC21, 0xD37CEC21, 0xD29FE709, 0xF2A20009, 0xF940012A]
def pageBumpT : List UInt32 := [0x8B01014C, 0xF900012C, 0xD37FF940]
def pageT : List UInt32 :=
  (saveT ++ pageHeadT) ++ (0xB40000AA :: (pageBumpT ++ (0x1400000A :: (pageMvs.map Mv.w ++ (wSvc :: ([eLsl 0 0 1] ++ restT))))))

/-- `trap #x0532`, `%JIT-CALL`: x30 pushed around a call of the address in V0, untagged. -/
def eStr30 : UInt32 := 0xF81F0FFE
def eLdr30 : UInt32 := 0xF84107FE
def jitT : List UInt32 := [eAsr 0 0 1, eStr30, eBlr 0, eLdr30]

/-- The two kinds here: the others are for other traps. -/
def sysOk : SysK → Bool
  | .three | .six => true
  | _ => false

end A64proof
