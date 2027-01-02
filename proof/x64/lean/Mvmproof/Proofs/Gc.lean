import Mvmproof.Proofs.GcAlloc

/-!
# The hosted CLI's templates

`emitG`: what the translator emits with the collector, the bitmaps, the card barrier and the
shared-store guard on, as `gen/templates.lisp` generates it under `GC=1`.  `g` is where the
guard's routine is after its call, `k` where the cons-kind routine is after its call.
-/
namespace Mvmproof
variable [Gca]

def emitG (g k : Int) : Op → Option (List UInt8)
  | .setcar d s => some (setAtG d s (-1) g)
  | .setcdr d s => some (setAtG d s 7 g)
  | .objSet o idx s => some (setAtG o s (8 * idx + 7 : Nat) g)
  | .aset o i v => some (asetG o i v g)
  | .cons d a b => some (consG d a b k)
  | .allocCons d => some (allocConsG d k)
  | .allocObj d n st => some (allocObjG d n st)
  | .sapNew d a => some (sapNewG d a)
  | .allocVec v d n => some (allocVecG v d n)
  | _ => none

/-- The bare build's, of one thread: its stores have no shared-store guard. -/
def emitGb (k : Int) : Op → Option (List UInt8)
  | .setcar d s => some (setAtB d s (-1))
  | .setcdr d s => some (setAtB d s 7)
  | .objSet o idx s => some (setAtB o s (8 * idx + 7 : Nat))
  | .aset o i v => some (asetB o i v)
  | o => emitG 0 k o

/-- The cons-kind routine. -/
def consBitT : List UInt8 := markT true 12 ++ [0xC3]

end Mvmproof
