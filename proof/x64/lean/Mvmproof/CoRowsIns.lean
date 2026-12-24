import Mvmproof.CoRowsBody
import Mvmproof.CoBindBody
import Mvmproof.CoEntryBody
import Mvmproof.CoMidBody
import Mvmproof.CoProgvBody

/-!
# The instructions of `%co-entry`'s bindings, from the rows of `CoRowsBody.lean`; and all of its middle that is followed
-/
namespace Mvmproof.Co.Entry
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind

/-- The instructions of a save on a coroutine's way. -/
def saveP (r : Row) : List (Nat × List Ins) := [
  (r.p0, [.fr (.slotRef 4 r.cell), .br (.bnull 4) r.p1]),
  (r.p1, [.op (.li 4 536877936), .op (.shr 4 4 1), .op (.load 5 4 2), .op (.cmpImm 5 0), .br .beq r.x, .op (.li 4 536877152), .op (.shr 4 4 1), .tls (.load 5 4 3), .op (.cmpImm 5 0), .br .bne r.p2]),
  (r.p2, [.op (.li 0 r.key), .op (.li 1 r.cs), .tls (.setNargs 2), .call gvSaveFill, .op (.mov 4 16), .fr (.slotSet r.val 4)])]
/-- The instructions of a binding (`g` `%dynbind-c`) or an unbinding (`%dynunbind-c`). -/
def bindP (g : Nat) (r : Row) : List (Nat × List Ins) := [
  (r.p0, [.op (.li 16 536877760), .op (.shr 16 16 1), .op (.load 16 16 0), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne r.x, .fr (.slotRef 16 r.cell), .br (.bnull 16) r.p1]),
  (r.p1, [.op (.li 16 536877936), .op (.shr 16 16 1), .op (.load 16 16 2), .op (.shl 16 16 1), .op (.cmpImm 16 0), .br .bne r.p2]),
  (r.p2, [.op (.li 0 r.key), .fr (.slotRef 1 r.val), .op (.li 2 r.cs), .tls (.setNargs 3), .call g])]

/-- The instructions of the rows. -/
def rowsP : List (Nat × List Ins) := saves.flatMap saveP ++ (binds.flatMap (bindP dynbindC) ++ unbinds.flatMap (bindP dynunbindC))

/-- What of `%co-entry` between its beginning and its end is followed. -/
def midParts : List (Nat × List Ins) := rowsP ++ (Mid.headP ++ (Mid.armP ++ (Mid.outP ++ (Mid.mvsP ++ (Mid.fnsP ++ (Progv.preP ++ ((13885, [.call Progv.coRun]) :: Progv.postP)))))))
end Mvmproof.Co.Entry
