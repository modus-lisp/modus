import Mvmproof.Proofs.GcAlloc

/-!
# The hosted CLI's templates

`emitG`: what the translator emits with the collector, the bitmaps, the card barrier and the
shared-store guard on, as `gen/templates.lisp` generates it under `GC=1`.  `g` is where the
guard's routine is after its call, `k` where the cons-kind routine is after its call.
-/
namespace Mvmproof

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

/-- The cons-kind routine. -/
def consBitT : List UInt8 := markT true 12 ++ [0xC3]

/-- The stores and the allocations without a call. -/
theorem emitG_stores {o : Op} {c : List UInt8} (g k : Int) (ho : o.ok) (he : emitG g k o = some c) :
    match o with
    | .setcar .. | .setcdr .. | .objSet .. => ImplG (fun _ => false) o c
    | .aset ob _ v => ImplG (kaset ob v) o c
    | .allocObj d _ _ | .sapNew d _ | .allocVec _ d _ => ImplA (kalloc true d) o c
    | _ => True := by
  cases o <;> first | trivial | (simp only [emitG, Option.some.injEq] at he; subst he; simp only [Op.ok] at ho)
  · exact setcarG_impl g ho.1 ho.2
  · exact setcdrG_impl g ho.1 ho.2
  · exact objSetG_impl g ho.1 ho.2.1 ho.2.2
  · exact asetG_impl g ho.1 ho.2.1 ho.2.2
  · exact allocObjG_impl ho.1 ho.2.1 ho.2.2.1
  · exact sapNewG_impl ho.1 ho.2.1 ho.2.2
  · exact allocVecG_impl ho.1 ho.2.1 ho.2.2

end Mvmproof
