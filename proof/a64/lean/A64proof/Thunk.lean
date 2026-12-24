import A64proof.Ext

/-!
# The thunks that the JIT writes by hand

`#'NAME` of an image function that has only a bridge, and the `&rest` functions of the kernel, are 19 (16) words that the JIT writes itself
(`%jit-fnaddr-thunk-fill-aarch64`, `%kernel-rest-thunk-aarch64` in `mvm/mvm-eval.lisp`), not the translator.  The first kind has a cache word 88 bytes on: not 0,
it is the address to go to.  Else the name's index goes to the thread's window, and one function of the image, the same for every name, finds which
function was called.  Nothing is pushed and x30 stays, so that function returns to the thunk's caller.
-/

namespace A64proof
open Mvmproof

/-- LDR Xt from `k` words on. -/
def eLdrLit (t k : Nat) : UInt32 := enc (0x58000000 + k * 32 + t)
def eStrw0 (t n : Nat) : UInt32 := enc (0xB9000000 + n * 32 + t)

/-- `movz`, three `movk`s: always four words. -/
def loadQ (rd v : Nat) : List UInt32 := [eMovz rd (v % 65536) 0] ++ ((chunks v).drop 1).map fun c => eMovk rd c.2 c.1

/-- The word of the window for the name's index. -/
def idxA : UInt64 := 0x10000178

/-- Its words after the cache's three. -/
def missT (idx target : Nat) : List UInt32 :=
  loadQ 17 idx ++ (loadQ 16 idxA.toNat ++ ([eMrsTp 9, eAddReg 16 16 9, eStrw0 17 16] ++ (loadQ 16 target ++ [eBr 16])))

def thunkT (cache : Bool) (idx target : Nat) : List UInt32 :=
  (if cache then [eLdrLit 16 22, eCbzTo 16 2, eBr 16] else []) ++ missT idx target

/-- A call pad whose function was defined again: a jump to the address in its last two words, which are data. -/
def patchT : List UInt32 := [wLit17, wBr17]

end A64proof
