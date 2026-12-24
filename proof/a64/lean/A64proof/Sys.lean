import A64proof.Handler
import A64proof.Kernel
import A64proof.SigWords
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

/-! ## Threads -/

/-- `trap #x0541`: TPIDR_EL0 gets V0, untagged -/
def setTpFrontT : List UInt32 := saveT ++ [eAsr 0 0 1]
def setTpT : List UInt32 := setTpFrontT ++ wTp :: ([eMovz 0 0 0] ++ restT)

/-- `trap #x0540`, `%SPAWN-THREAD`: a thread that runs the code at V0 on the stack at V1, its number to go to V2.  The flags are
`CLONE_VM | FS | FILES | SIGHAND | THREAD | SYSVSEM | SETTLS | PARENT_SETTID | CHILD_CLEARTID`; `docs/divergence.md` has more on `SETTLS`. -/
def cloneFl : UInt64 := 0x3D0F00
def cloneCall (r : Nat → UInt64) : KCall := ⟨56, cloneFl, sarW (r 1) 1, sarW (r 2) 1, 0, sarW (r 2) 1, 0⟩
/-- `stp x1,x2,[sp,#-32]!; stp x3,x9,[sp,#16]` -/
def save2T : List UInt32 := [0xA9BE0BE1, 0xA90127E3]
def cloneMvs : List Mv := [.asr 9 0, .asr 1 1, .asr 2 2, .mov 4 2, .z 3 0]
/-- The flags and the number. -/
def cloneNrT : List UInt32 := [0xD281E000, 0xF2A007A0, 0xD2801B88]
/-- The parent: `lsl x0,x0,#1`, and the second pushed pairs back. -/
def cloneBackT : List UInt32 := [0xD37FF800, 0xA94127E3, 0xA8C20BE1]
/-- The child: its own window's word, a call of the code, `exit(0)` -/
def cloneChildT : List UInt32 := [0xD280001D, 0xD280001E, 0xD28A0411, 0xF2A20011, 0xF9400220, 0xF100001F, 0x54000040, 0xD51BD040, 0xD63F0120,
  0xD2800000, 0xD2800BA8, 0xD4000001, 0xD4200000]
def cloneFrontT : List UInt32 := saveT ++ (save2T ++ (cloneMvs.map Mv.w ++ cloneNrT))
def cloneT : List UInt32 := cloneFrontT ++ (wSvc :: (0xF100001F :: (0x540000A0 :: (cloneBackT ++ (0x1400000E :: (cloneChildT ++ restT))))))

/-! ## The signals -/

/-- `trap #x0520`: the handler's words, jumped over, and the calls that install it. -/
def sigNrs : List Nat := [11, 7, 8, 4]
/-- `sub sp,sp,#32`; `adr x16` the handler; the four words of what `rt_sigaction` is given -/
def sigSetT : List UInt32 := [0xD10083FF, 0x10FF9250, 0xF90003F0, 0xD2800090, 0xF2A90010, 0xF90007F0, 0xF9000BFF, 0xF9000FFF]
def sigAskT (n : Nat) : List UInt32 := [eMovz 0 n 0, eAddImm 1 31 0, eMovz 2 0 0, eMovz 3 8 0, eMovz 8 134 0]
def altMapT : List UInt32 := [eMovz 0 0 0, eMovz 1 1 1, eMovz 2 3 0, eMovz 3 0x22 0, eMovn 4 0 0, eMovz 5 0 0, eMovz 8 222 0]
/-- `cmn x0,#4095` -/
def altTestT : UInt32 := 0xB13FFC1F
def altSetT : List UInt32 := [0xF90003E0, 0xF90007FF, 0xD2A00030, 0xF9000BF0, 0x910003E0, 0xD2800001, 0xD2801088]
/-- `add sp,sp,#32; mov x0,x26` -/
def sigEndT : List UInt32 := [0x910083FF, 0xAA1A03E0]
def sigAsksT (l : List Nat) (rest : List UInt32) : List UInt32 := l.foldr (fun n t => sigAskT n ++ (wSvc :: t)) rest
def sigTailT : List UInt32 := sigSetT ++ sigAsksT sigNrs (altMapT ++ (wSvc :: (altTestT :: (0x54000122 :: (altSetT ++ (wSvc :: (sigEndT ++ restT)))))))
def sigT : List UInt32 := saveT ++ (0x1400036E :: (sigStub ++ sigTailT))
/-- Where the handler starts in it. -/
def sigEntry : Nat := 3

/-- What a `rt_sigaction` is given: the handler, the flags (`SA_SIGINFO | SA_ONSTACK | SA_NODEFER`), no restorer, an empty mask; and a `sigaltstack`:
64 KiB at `p`. -/
def sigMem (M : Nat → UInt8) (sp h : UInt64) : Nat → UInt8 :=
  write64 (write64 (write64 (write64 M sp h) (sp + 8) 0x48000004) (sp + 16) 0) (sp + 24) 0
def altMem (M : Nat → UInt8) (sp p : UInt64) : Nat → UInt8 := write64 (write64 (write64 M sp p) (sp + 8) 0) (sp + 16) 0x10000

/-! ## Context switches -/

/-- `save-ctx Vq` in a hosted build, Vq in a register: SP, x29, x27, x19 and where to go on to the area at Vq; x0 is 0, and 2 on the way back. -/
def okCtx (q : Nat) : Prop := okReg q ∧ (phys q).isSome
instance (q : Nat) : Decidable (okCtx q) := by unfold okCtx; infer_instance
def ctxHeadT (p : Nat) : List UInt32 := [eAddImm 17 31 0, eStr 17 p 0, eStr 29 p 8, eStr 27 p 0x10, eStr 19 p 0x18, eAdr 17 4, eStr 17 p 0x28, eMovz 0 0 0]
def ctxDstT (q : Nat) : List UInt32 := if dreg q = 0 then [] else [eMovReg (dreg q) 0]
def saveCtxT (q : Nat) : List UInt32 := ctxHeadT (dreg q) ++ (eB26 2 :: (eMovz 0 2 0 :: ctxDstT q))
/-- Where the way back starts in it. -/
def ctxBack : Nat := 9

/-- The scheduler's lock. -/
def lockA : UInt64 := 0x10000FC0
def leaveLdT (p : Nat) : List UInt32 := [eMovReg 16 p, eLdr 17 16 0x28, eLdr 19 16 0x18, eLdr 29 16 8, eLdr 27 16 0x10, eLdr 0 16 0, eAddImm 31 0 0]
def unlockT : List UInt32 := [0xD5033BBF, 0xD281F800, 0xF2A20000, 0xF900001F, 0xD5033BBF]
def restoreCtxT (q : Nat) : List UInt32 := (leaveLdT (dreg q) ++ unlockT) ++ [wAway]

/-! ## Where a run ends -/

/-- What a hosted program's CPU refuses (`wfi`, `msr daifset`, `msr daifclr`, and `trap #x0400`, which reads the bare machine's per-CPU words), and
`trap #x0544`, the call of the collector.  A run ends there. -/
inductive Stop where
  | hlt | cli | sti | idle | collect
  deriving Repr, Inhabited, DecidableEq
def Stop.hd : Stop → UInt32
  | .hlt => 0xD503207F | .cli => 0xD50343DF | .sti => 0xD50343FF | .idle => 0xD29FFD10 | .collect => 0xAA1803F0
def Stop.tl : Stop → List UInt32
  | .idle => [0xF2A20010, 0xD53BD051, 0x8B110210, 0xF9400210, 0xF9401E10, 0x9100021F]
  | .collect => [0xD63F0380, 0xAA1A03E0]
  | _ => []
def stopT (o : Stop) : List UInt32 := o.hd :: o.tl

/-- The two kinds here: the others are for other traps. -/
def sysOk : SysK → Bool
  | .three | .six => true
  | _ => false

end A64proof
