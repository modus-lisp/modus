import A64proof.Ext
import A64proof.Frame
import A64proof.Handler
import A64proof.Sys

/-!
# The slow ways of `add-checked`, `sub-checked`, `mul-checked` and `yield`

Each leaves by a `b.cond` for a tail behind its function (`a64-flush-slow-tails`), which comes back to the word after that branch.

* An overflow (`genT`): x0-x3 are pushed, Va and Vb go to x0 and x1, the argument count is 2, and one function of the program, the same for
  every place, is called (`GENERIC-ADD`, `GENERIC-SUBTRACT`, `GENERIC-MULTIPLY`).  Its result goes to x16, from where the word after the
  branch stores it in Vd, as it does the sum that fits.
* A stop asked for (`clampT`): the allocation limit, VL, goes to the word for it in the active region's block, and becomes 0, so the next
  allocation calls the collector.  A `safepoint` calls it at once (`waitT`), and there a run ends.
-/

namespace A64proof
open Mvmproof

/-- The three functions behind the checked arithmetic. -/
inductive Gen | add | sub | mul
  deriving DecidableEq, Repr, Inhabited

/-- Which of them, Vd, Va and Vb. -/
def XOp.gen : XOp → Option (Gen × Nat × Nat × Nat)
  | .chk sub d a b _ => some (if sub then .sub else .add, d, a, b)
  | .mulc d a b _ => some (.mul, d, a, b)
  | _ => none

/-- How far its branch goes. -/
def XOp.far : XOp → Int
  | .chk _ _ _ _ off | .mulc _ _ _ off | .poll off _ => off
  | _ => 0

/-! ## What a clamp does -/

/-- The word that says whether each CPU has its own active region; where the word is that has the region's block; the block. -/
def modeA : UInt64 := 0x10000FF8
def cellA (fs : UInt64) (M : Nat → UInt8) : UInt64 :=
  if readZ M modeA 4 = 0 then 0x10000F08 else (0x10000F08 : UInt64) + (readZ M (readZ M (fs + cpuA) 8 + 16) 8 <<< (2 : UInt64))
def rgnA (fs : UInt64) (M : Nat → UInt8) : UInt64 := let r := readZ M (cellA fs M) 8; if r = 0 then 0x10000040 else r
/-- Where it keeps the limit. -/
def limA (fs : UInt64) (M : Nat → UInt8) : UInt64 := rgnA fs M + 0x38

/-- The bytes read on the way. -/
def clampRds (fs : UInt64) (M : Nat → UInt8) : List (UInt64 × Nat) :=
  (modeA, 4) :: (cellA fs M, 8) :: if readZ M modeA 4 = 0 then [] else [(fs + cpuA, 8), (readZ M (fs + cpuA) 8 + 16, 8)]

def clampS (fs : UInt64) (s : S) : S :=
  if s.reg 18 = 0 then s.clobber else ⟨upd s.reg 18 0, none, none, writeN s.mem (limA fs s.mem) (s.reg 18 <<< (1 : UInt64)) 8⟩

/-! ## What an overflow does -/

/-- At the call: the arguments in V0 and V1, their count in the window, `st` pushed. -/
def genB (fs : UInt64) (B : Act) (a b : Nat) (st : List (Option UInt64)) : Act :=
  { B with s := ⟨fun v => if v = 0 then B.s.reg a else if v = 1 then B.s.reg b else B.s.reg v, none, none, writeN B.s.mem (fs + nargsA) 2 4⟩, stack := st }
def kGen (K : Nat → Bool) : Nat → Bool := fun v => if v = 0 ∨ v = 1 then false else if v = 16 then true else K v

/-- After it, `s1` being the callee's last state: its result in Vd.  V0-V3 and VR are there again. -/
def gotA (B : Act) (d : Nat) (s1 : S) (w : List Ev) : Act :=
  { B with s := ⟨upd (fun v => if v ≤ 16 then B.s.reg v else s1.reg v) d (s1.reg 16), none, none, s1.mem⟩, w := w, fp := fun _ => none }
def kGot (K K1 : Nat → Bool) (d : Nat) : Nat → Bool := kill (fun v => if v ≤ 16 then K v else K1 v) d

/-! ## The words -/

variable [Loc]

/-- `a64-emit-load-vreg` -/
def toT (sc v : Nat) : List UInt32 := match phys v with
  | some p => [eMovReg sc p]
  | none => [eLdr sc 29 (slotOff v)]

/-- `stp x0,x1,[sp,#-32]!; stp x2,x3,[sp,#16]` -/
def genPushT : List UInt32 := [0xA9BE07E0, 0xA9010FE2]
/-- `ldp x2,x3,[sp,#16]; ldp x0,x1,[sp],#32` -/
def genPopT : List UInt32 := [0xA9410FE2, 0xA8C207E0]
/-- The arguments, their count. -/
def genArgT : List UInt32 := [eMovReg 0 9, eMovReg 1 10, eAddImm 17 18 0x150, eMrsTp 16, eAddReg 17 17 16, eMovz 16 2 0, eStur 2 16 17 0]
/-- `w`: the function's tagged address -/
def genAdrT (w : Nat) : List UInt32 := [eMovz 16 (w % 65536) 0, eMovk 16 (w / 65536) 1, eSubImm 16 16 3]

/-- The words that load the function's own address `e`: in an image from its tagged address; in code made at run time with a plain load, one to four words. -/
def GenAdr (T : List UInt32) (e : Nat) : Prop := T = genAdrT (e + 3) ∧ e + 3 < 2 ^ 32 ∨ T = loadImm 16 e ∧ e < 2 ^ 64

/-- `T`: the words that load the address -/
def genT (a b : Nat) (T : List UInt32) (k : Int) : List UInt32 :=
  genPushT ++ ((toT 9 a ++ toT 10 b) ++ (genArgT ++ (T ++ ([eBlr 16] ++ (([eMovReg 16 0] ++ genPopT) ++ [eB26 k])))))

/-- To the block's address in x15. -/
def rgnT : List UInt32 := [eMovz 16 0xFF8 0, eMovk 16 0x1000 1, eLdur 2 15 16 0, eSubsImm 31 15 0, eBcondTo 0 12,
  eMovz 15 0xFFE8 0, eMovk 15 0x1000 1, eMrsTp 16, eAddReg 15 15 16, eLdr 15 15 0, eLdr 15 15 16, eLsl 15 15 2,
  eMovz 16 0xF08 0, eMovk 16 0x1000 1, eAddReg 16 16 15, eBTo 3,
  eMovz 16 0xF08 0, eMovk 16 0x1000 1,
  eLdr 15 16 0, eSubsImm 31 15 0, eBcondTo 1 3, eMovz 15 0x40 0, eMovk 15 0x1000 1]

def clampT (k : Int) : List UInt32 :=
  [eSubsImm 31 25 0, eBcondTo 0 27] ++ (rgnT ++ ([eLsl 16 25 1, eStr 16 15 0x38, eMovz 25 0 0] ++ [eB26 k]))

/-- `emit-aarch64-safepoint-park`: the same, then `mov x16,x24; blr x28`, a check for no bytes: the collector's trap, in which the thread waits -/
def waitT (k : Int) : List UInt32 :=
  [eSubsImm 31 25 0, eBcondTo 0 27] ++ (rgnT ++ ([eLsl 16 25 1, eStr 16 15 0x38, eMovz 25 0 0] ++ (Stop.collect.hd :: 0xD63F0380 :: [eB26 k])))

/-- A poll's tail, and where its last word is. -/
def pollT (park : Bool) : Int → List UInt32 := if park then waitT else clampT
def pollN (park : Bool) : Nat := if park then 30 else 28

/-- The words before the branch. -/
def XOp.site : XOp → Nat
  | .chk _ _ a b _ => ((ensureSrc a 16).1 ++ (ensureSrc b 17).1).length + 1
  | .mulc _ a b _ => ((ensureSrc a 16).1 ++ (ensureSrc b 17).1).length + 5
  | .poll _ _ => 3
  | _ => 0

/-- The tail `T`, but for its way back: the branch of the `o` at word `i` goes to it, and its last word goes behind that branch. -/
def Tail (code : List UInt32) (base i : Nat) (o : XOp) (T : Int → List UInt32) (n : Nat) : Prop :=
  ∃ (s : Nat) (k : Int), (-2 ^ 25 ≤ k ∧ k < 2 ^ 25) ∧ ((i + o.site : Nat) : Int) + o.far = s ∧ ((s + n : Nat) : Int) + k = (i + o.site + 1 : Nat) ∧
    T k <+: code.drop s ∧ base + 4 * (s + n + 1) < 2 ^ 64

end A64proof
