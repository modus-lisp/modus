import A64proof.Emit
import Mvmproof.Frame

/-!
# The templates around a call: the frame, the pushed words, the frame slots

A function's frame, down from the SP it was entered with (hosted Modus: a pushed word takes 16
bytes, so SP stays 16-byte aligned):

    e + 16j       the caller's pushed word j (arguments past the fourth, last one first)
    e - 112       x29 x30 x19 x20 x21 x22 x23 x27 x6 x7 x4 x5 x8, and 8 bytes of zero
    x29 + L       = e - 112
    x29 + L-48    V14; V15 is below it
    x29 + L-64-8i frame slot i
    x29           the frame record: the caller's x29 and the return address
    SP            the pushed words, the top one at SP

`L = 80 + 8n` for `n` slots.  Slot reads and writes are the ones with nothing known: inside a
basic block the translator also remembers which register holds a slot, and then emits a `MOV` or
nothing for the read (`*a64-slot-cache*`); that is not here.
-/
namespace A64proof
open Mvmproof

/-- `a64-locals-bytes` -/
def localsOf (n : Nat) : Nat := 80 + 8 * n

/-- The frame of a function with `n` slots. -/
def Loc.of (n : Nat) (h : n ≤ 256) : Loc :=
  ⟨localsOf n, by unfold localsOf; omega, by unfold localsOf; omega, by unfold localsOf; omega⟩

/-! ## Encoders -/

/-- LDP/STP with a signed offset of `k` words. -/
def eLdpO (t t2 n k : Nat) : UInt32 := enc (0xA9400000 + k * 32768 + t2 * 1024 + n * 32 + t)
def eStpO (t t2 n k : Nat) : UInt32 := enc (0xA9000000 + k * 32768 + t2 * 1024 + n * 32 + t)
/-- `STP Xt, Xt2, [SP, #-112]!`, `LDP Xt, Xt2, [SP], #112` -/
def eStpPre (t t2 : Nat) : UInt32 := enc (0xA9800000 + 114 * 32768 + t2 * 1024 + 31 * 32 + t)
def eLdpPost (t t2 : Nat) : UInt32 := enc (0xA8C00000 + 14 * 32768 + t2 * 1024 + 31 * 32 + t)
def eSvc (i : Nat) : UInt32 := enc (0xD4000001 + i * 32)

variable [Loc]

/-! ## Frame instructions -/

/-- `a64-frame-slot-offset` -/
def fslot (i : Nat) : Nat := Loc.L - 64 - 8 * i

/-- `ldr x16,[x29+L+112+16k]`, `str x16,[slot 4+k]` for each argument past the fourth -/
def enterT : Nat → List UInt32
  | 0 => []
  | k + 1 => enterT k ++ [eLdr 16 29 (Loc.L + 112 + 16 * k), eStr 16 29 (fslot (4 + k))]

def emitF : FOp → List UInt32
  | .push r => (ensureSrc r 16).1 ++ [eSubImm 31 31 16, eStr (ensureSrc r 16).2 31 0]
  | .pop d => [eLdr (dreg d) 31 0, eAddImm 31 31 16] ++ storeIfSpilled d
  | .slotRef d i => eLdr (dregS 17 d) 29 (fslot i) :: (if (phys d).isNone then storeDst 17 d else [])
  | .slotSet i r => (ensureSrc r 17).1 ++ [eStr (ensureSrc r 17).2 29 (fslot i)]
  | .slotAref d i => (ensureSrc i 17).1 ++ [eLsl 16 (ensureSrc i 17).2 2, eAddImm 17 29 (fslot 0),
      eSubReg (dreg d) 17 16, eLdur 3 (dreg d) (dreg d) 0] ++ storeIfSpilled d
  | .enter np => enterT (np - 4)

/-- `a64-emit-prologue` -/
def prologueT : List UInt32 :=
  [eMovReg 16 29, eStpPre 29 30, eStpO 19 20 31 2, eStpO 21 22 31 4, eStpO 23 27 31 6, eStpO 6 7 31 8,
   eStpO 4 5 31 10, eStpO 8 31 31 12, eSubImm 31 31 Loc.L, eAddImm 29 31 0, eStpO 16 30 29 0]

/-- `a64-emit-epilogue` without its RET. -/
def teardownT : List UInt32 :=
  [eAddImm 31 29 Loc.L, eLdpO 6 7 31 8, eLdpO 4 5 31 10, eLdr 8 31 96, eLdpO 23 27 31 6, eLdpO 21 22 31 4,
   eLdpO 19 20 31 2, eLdpPost 29 30]

def retT : List UInt32 := teardownT ++ [eRet]

/-- `:tailcall`, before its `B`.  From SP, and x27 is not loaded back. -/
def tailT : List UInt32 :=
  [eAddImm 31 31 Loc.L, eLdpO 6 7 31 8, eLdpO 4 5 31 10, eLdr 8 31 96, eLdpO 23 31 31 6, eLdpO 21 22 31 4,
   eLdpO 19 20 31 2, eLdpPost 29 30]

/-- `:call-ind`: the low four bits must be 3 (a function), else a trap. -/
def callIndT (r : Nat) : List UInt32 :=
  (ensureSrc r 16).1 ++ [eMovz 17 15 0, eAndReg 17 (ensureSrc r 16).2 17, eSubsImm 31 17 3, eBcondTo 1 3,
    eSubImm 16 (ensureSrc r 16).2 3, eBTo 2, eSvc 0x511, eBlr 16]

/-- `ADRP Xd` over `off` pages -/
def eAdrp (d : Nat) (off : Int) : UInt32 := enc (0x90000000 + (off % 2 ^ 21).toNat % 4 * 0x20000000 + (off % 2 ^ 21).toNat / 4 * 32 + d)

/-- A call through the linkage cell at `a`, `off` pages from the call's own. -/
def callCT (off : Int) (a : Nat) : List UInt32 := [eAdrp 16 off, eLdr 16 16 (a % 4096), eBlr 16]

end A64proof
