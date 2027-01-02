import Mvmproof.Emit
import Mvmproof.Kernel

/-!
# One activation of a function: the operand stack and the frame slots

`Act` is the part of an activation the instructions see: the registers and the heap (`S`), the
words pushed and not yet popped (`stack`, top first), the frame slots (`obj-ref` / `obj-set` /
`aref` on VFP), and the words the caller had pushed (`up`, top first), where the arguments past
the fourth are.  A frame slot holds nothing (`none`) until it is written: the native code does
not clear a frame, so a program that reads a slot first gets whatever the stack held, and this
spec gives it no meaning.  (The interpreter's frames start as zeros.)

Compiled code pushes registers nothing put a value in (saves around a call on a cold path), and an
`&rest` function stores all four argument registers whatever it was passed.  So a pushed word may
be unknown (`none`) too: `K` says which vregs are, and a word pushed, stored to a slot or popped
from one of those is unknown in its turn.

`stepF n K` is the meaning of the frame instructions in a frame of `n` slots; `none` is undefined.
The calls themselves are not here: they need a program.
-/
namespace Mvmproof

/-- What is known of an FP register: a double (its 64 bits), or a single (the low 32; the rest is
what some instruction left there). -/
inductive FV where
  | d (w : UInt64)
  | s (w : UInt32)

structure Act where
  s : S
  stack : List (Option UInt64)
  slot : Nat → Option UInt64
  up : List (Option UInt64)
  /-- the closure environment (R13), when known: `set-cenv` sets it, a call forgets it -/
  cenv : Option UInt64
  /-- the handlers armed: the depth of the thread's handler stack (`setjmp` pushes, `clear-handler`
  and `longjmp` pop) -/
  hd : Nat
  /-- the depth at the activation's entry: it pops no handler of its callers', and returns with it -/
  hd0 : Nat
  /-- what the program has asked of the kernel, the last first -/
  w : List Ev
  /-- what is known of the FP vregs (`Fp.lean`) -/
  fp : Nat → Option FV
  /-- the FS and GS bases: a system call can move them, and a switch back may be on another thread -/
  sb : Bases

/-- The words from RSP up that the program knows, in a frame of `n` slots: the pushed words, the slots, what it knew of its caller's. -/
def Act.ups (A : Act) (n : Nat) : List (Option UInt64) :=
  (List.range (A.stack.length + n + 14)).map (fun j => if j < A.stack.length then A.stack[j]?.join else
    if j = A.stack.length ∨ A.stack.length + n < j then none else A.slot (A.stack.length + n - j)) ++ A.up

inductive FOp where
  | push (r : Nat)
  | pop (d : Nat)
  /-- `obj-ref Vd VFP i`, `obj-set VFP i Vs` -/
  | slotRef (d i : Nat)
  | slotSet (i r : Nat)
  /-- `aref Vd VFP Vi`: the index a fixnum word -/
  | slotAref (d i : Nat)
  /-- the FRAME-ENTER trap: arguments 4 ... np-1 from the caller's pushed words to their slots -/
  | enter (np : Nat)
  /-- `mov Vd VFP`: the frame's address, which the spec does not say -/
  | frameAddr (d : Nat)
  deriving DecidableEq, Repr

def Act.set (A : Act) (d : Nat) (w : UInt64) : Act := { A with s := A.s.set d w }

/-- Arguments 4 ... 3+k copied. -/
def enterSlots (up : List (Option UInt64)) (slot : Nat → Option UInt64) : Nat → Nat → Option UInt64
  | 0 => slot
  | k + 1 => fun i => if i = 4 + k then up[k]?.join else enterSlots up slot k i

/-- What the program knows of vreg `r`. -/
def known (K : Nat → Bool) (s : S) (r : Nat) : Option UInt64 := if K r then none else some (s.reg r)

def stepF (n : Nat) (K : Nat → Bool) (A : Act) : FOp → Option Act
  | .push r => some { A with stack := known K A.s r :: A.stack }
  | .pop d => match A.stack with
    | some w :: st => some { A.set d w with stack := st }
    | none :: st => some { A with stack := st }   -- and `d` is unknown after it (`kF`)
    | [] => none
  | .slotRef d i => if i < n then (A.slot i).map (A.set d) else none
  | .slotSet i r =>
    if i < n then some { A with slot := fun j => if j = i then known K A.s r else A.slot j } else none
  | .slotAref d r =>
    let i := (A.s.reg r).toNat / 2
    if (A.s.reg r).toNat % 2 = 0 ∧ i < n then
      (A.slot i).map fun w => { A.set d w with s := (A.s.set d w).clobber } else none
  | .enter np =>
    if np - 4 ≤ A.up.length ∧ np ≤ n then some { A with slot := enterSlots A.up A.slot (np - 4) } else none
  | .frameAddr _ => some A   -- `d` is unknown after it (`kF`)

def FOp.ok : FOp → Prop
  | .push r | .pop r | .slotRef r _ | .slotSet _ r => okReg r
  | .slotAref d i => okReg d ∧ okReg i
  | .enter _ => True
  | .frameAddr d => okReg d ∧ spilled d = false

/-! ## The templates -/

/-- Frame slot `i`'s displacement from RBP. -/
def slotDisp (i : Nat) : Int := -96 - 8 * i

/-- `x64-frame-bytes` -/
def frameBytes (n : Nat) : Nat := 96 + 8 * n

/-- `mov rax,[rbp+16+8k]`, `mov [rbp-96-8(4+k)],rax` for each argument past the fourth -/
def enterT : Nat → List UInt8
  | 0 => []
  | k + 1 => enterT k ++ (eLoadM 0 5 (16 + 8 * k) ++ eStoreM 5 0 (slotDisp (4 + k)))

def emitF : FOp → List UInt8
  | .push r => match phys r with
    | some p => ePush p
    | none => loadV r 0 ++ ePush 0
  | .pop d => match phys d with
    | some p => ePop p
    | none => ePop 0 ++ storeV d 0
  | .slotRef d i => eLoadM (dest d) 5 (slotDisp i) ++ storeScratch d
  | .slotSet i r => match phys r with
    | some p => eStoreM 5 p (slotDisp i)
    | none => ePush 0 ++ loadV r 0 ++ eStoreM 5 0 (slotDisp i) ++ ePop 0
  | .slotAref d i =>
    (match phys i with | some p => eMovRR 0 p | none => loadV i 0) ++ eShImm 4 0 2 ++ eNeg 0 ++
      eAlu 0x01 0 5 ++ eLoadM (dest d) 0 (-96) ++ storeScratch d
  | .enter np => enterT (np - 4)
  | .frameAddr d => eMovRR (dest d) 5

/-- `emit-function-prologue` for `n` frame slots: RBX saved at `[rbp - 8]` -/
def prologueT (n : Nat) : List UInt8 :=
  ePush 5 ++ eMovRR 5 4 ++ eAluImm 5 0x2D 4 (frameBytes n) ++ eStore 0xF8 3

/-- What a function with many slots that may collect does next on bare metal: the words of the frame, from RSP to the saved
RBX, set to 0, with the registers it uses kept on the stack meanwhile.  (A collection reads the whole frame; what an
earlier call left there would be taken for live.) -/
def zeroT (n : Nat) : List UInt8 :=
  ePush 0 ++ ePush 7 ++ ePush 1 ++ eLea 7 4 24 ++ (0xB9 :: le32 (n + 11 : Nat)) ++ [0x31, 0xC0] ++ [0xF3, 0x48, 0xAB] ++ ePop 1 ++ ePop 7 ++ ePop 0

/-- The frame taken down: what `:ret` and `:tailcall` begin with. -/
def teardownT : List UInt8 := eLoad 3 0xF8 ++ eMovRR 4 5 ++ ePop 5

def retT : List UInt8 := teardownT ++ [0xC3]

end Mvmproof
