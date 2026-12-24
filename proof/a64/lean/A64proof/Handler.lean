import A64proof.Ext
import A64proof.Guard

/-!
# The words of the handler traps, and of the argument copy

`setjmp` (trap #x0510), `longjmp` (#x0511) and `clear-handler` (#x0512) keep a stack of handler frames in the
thread's window.  `hPushT` and `hPopT` are the two routines behind the program (`emit-aarch64-handler-push-pop`), up to
the first `ret` that the spec reaches: a depth under 170, and a pop of a frame that is there.
-/
namespace A64proof
open Mvmproof

/-- `cbnz` over `k` words -/
def eCbnzTo (t k : Nat) : UInt32 := enc (0xB5000000 + k * 32 + t)
/-- `ADR Xd` over `off` words -/
def eAdr (d : Nat) (off : Int) : UInt32 := enc (0x10000000 + (off % 2 ^ 19).toNat * 32 + d)

/-- Xd = this thread's word `lo + 65536 * hi`; the scratch register holds the thread's base -/
def tlsT (d sc lo hi : Nat) : List UInt32 := [eMovz d lo 0, eMovk d hi 1, eMrsTp sc, eAddReg d d sc]
/-- The same from x18. -/
def tls18T (d sc off : Nat) : List UInt32 := [eAddImm d 18 off, eMrsTp sc, eAddReg d d sc]

/-- Three words from `[Xs]` to `[Xd]`, through `Xt`. -/
def copy3T (s d t : Nat) : List UInt32 := [eLdr t s 0, eStr t d 0, eLdr t s 8, eStr t d 8, eLdr t s 16, eStr t d 16]

/-- x9 = the depth's address, x10 = the depth -/
def depT : List UInt32 := [eMovz 9 0x1001 1, eMrsTp 10, eAddReg 9 9 10, eLdr 10 9 0]
/-- x11 = the address of frame x10, x12 the armed frame's -/
def frmT : List UInt32 := [eAddImm 11 9 8, eAddLsl 11 11 10 4, eAddLsl 11 11 10 3] ++ tlsT 12 13 0x180 0x1000

def hPushT : List UInt32 := depT ++ [eSubsImm 31 10 170, eBcondTo 10 17] ++ (frmT ++ copy3T 12 11 13 ++ [eAddImm 10 10 1, eStr 10 9 0]) ++ [eRet]

def hPopT : List UInt32 :=
  depT ++ [eCbnzTo 10 9] ++ (tlsT 12 13 0x180 0x1000 ++ [eStr 31 12 0, eStr 31 12 8, eStr 31 12 16, eRet]) ++
  [eSubImm 10 10 1, eStr 10 9 0, eSubsImm 31 10 170, eBcondTo 10 15] ++ (frmT ++ copy3T 11 12 13) ++ [eRet]

/-- The words that hold the two routines' addresses, for code made at run time: the image's start writes them there. -/
def pushV : UInt64 := 0x10000F90
def popV : UInt64 := 0x10000F98
/-- A call through the word at `#x10000000 + off`. -/
def viaT (off : Nat) : List UInt32 := [eAddImm 16 18 off, eLdr 16 16 0, eBlr 16]
/-- `H`, at word `i`, calls the routine `T`: with a `bl`, or through the word at `off`, which is to hold the address `w`. -/
def CallH (code : List UInt32) (base i off : Nat) (T : List UInt32) : Option UInt64 → List UInt32 → Prop
  | none, H => ∃ k, H = [eBl k] ∧ CallTo code base i k T
  | some w, H => H = viaT off ∧ ∃ s : Nat, w.toNat = base + 4 * s ∧ T <+: code.drop s ∧ base + 4 * (s + T.length) < 2 ^ 64

/-- The call `H` of a routine, x30 kept in the thread's word 0x1000FFF0. -/
def keepT (H : List UInt32) : List UInt32 := (tlsT 16 9 0xFFF0 0x1000 ++ [eStr 30 16 0]) ++ H ++ (tlsT 16 9 0xFFF0 0x1000 ++ [eLdr 30 16 0])

variable [Loc]

/-- V9-V13's words of the frame, and their registers. -/
def parks : List (Nat × Nat) := [(9, 6), (10, 7), (11, 4), (12, 5), (13, 8)]
def parkT : List UInt32 := parks.map fun p => eStr p.2 29 (slotOff p.1)
/-- The landing. -/
def landT : List UInt32 := eMovz 18 0x1000 1 :: parks.map fun p => eLdr p.2 29 (slotOff p.1)

/-- The armed frame: SP, x29, and the landing's address. -/
def armT : List UInt32 := tls18T 16 17 0x180 ++ [eAddImm 17 31 0, eStr 17 16 0, eStr 29 16 8, eAdr 17 3, eStr 17 16 16, eMovReg 0 26]

def setjmpT (H : List UInt32) : List UInt32 := keepT H ++ (parkT ++ (armT ++ landT))

omit [Loc]
def longjmpT (H : List UInt32) : List UInt32 :=
  (tls18T 16 17 0x180 ++ tls18T 17 15 0xC10 ++ copy3T 16 17 15) ++ H ++
  (tls18T 17 16 0xC10 ++ [eLdr 16 17 0, eAddImm 31 16 0, eLdr 29 17 8, eLdr 16 17 16, eMovz 0 0x1009 0, eMovk 0 0xDEAD 1]) ++ [eBr 16]

def clearT (H : List UInt32) : List UInt32 := keepT H

/-! ## `trap #x0530` -/

/-- `cbz Wt` over `k` words -/
def eCbzwTo (t k : Nat) : UInt32 := enc (0x34000000 + k * 32 + t)

/-- `COPY-OVERFLOW-ARGS`: x9 = the nargs dword; under 5, done; at most 121.  Then x9 counts down from 4 less, x10 goes up
the caller's pushed words, x11 down the slots from 4. -/
def copyT [Loc] : List UInt32 :=
  tls18T 17 9 0x150 ++ ([eLdur 2 9 17 0, eSubsImm 31 9 5] ++ (eBcondTo 11 14 :: (eSubsImm 31 9 121 :: (eBcondTo 13 2 :: (eMovz 9 121 0 ::
    ([eSubImm 9 9 4, eAddImm 10 29 (Loc.L + 112), eAddImm 11 29 (fslot 4)] ++
      (eCbzwTo 9 7 :: ([eLdr 16 10 0, eStr 16 11 0, eAddImm 10 10 16, eSubImm 11 11 8, eSubImm 9 9 1] ++ [eB26 (-6)]))))))))

end A64proof
