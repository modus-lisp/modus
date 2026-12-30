import A64proof.Kernel
import A64proof.Touch

/-!
# A step of one thread among several

`stepK` has a STLXR that always stores.  With others at work it may fail: `Own` has both.  (It also lets one succeed after another thread has written there, which no CPU does: so there are more runs here than there are, never fewer.)
-/
namespace A64proof
open Mvmproof

/-- The instruction the machine is at. -/
def insAt (code : List UInt32) (base : Nat) (m : A) : Option I := (fetch code base m.pc.toNat).bind fun w => decode w.toNat
/-- After a STLXR that has not stored: Ws gets 1. -/
def A.stfail (m : A) (s : Nat) : A := ({ m with pc := m.pc + 4 } : A).wz s 1

/-- What this thread's machine does next.  What the others do is not in it. -/
inductive Own (κ : Nat → Ans) (code : List UInt32) (base : Nat) : A × List KEv → A × List KEv → Prop
  | step {x y : A × List KEv} (e : stepK κ code base x = some y) : Own κ code base x y
  | fail {m : A} {l : List KEv} {s t n : Nat} (e : insAt code base m = some (.stlxr s t n)) : Own κ code base (m, l) (m.stfail s, l)

/-- It stores. -/
def isSto : I → Bool
  | .strPre .. | .stur .. | .str .. | .stlxr .. | .strb .. | .stp .. | .stpPre .. | .stpPost .. | .stx .. | .strw .. => true
  | _ => false

namespace Gcr
/-- What an instruction on symbols writes; and a run (as `Cs.runT`), in order. -/
def Cs.touchW (s : Cs) (i : I) : List (Ex × Nat) := if isSto i then s.touch i else []
def Cs.runW (T : List I) (stop : List Nat) : Nat → Nat → Cs → List Bool → List (Ex × Nat)
  | 0, _, _, _ => []
  | n + 1, pc, s, or =>
    match Cs.step T pc s or with
    | none => []
    | some (pc', s', or', _) =>
      let l := match T[pc]? with | some i => s.touchW i | none => []
      if stop.contains pc' then l else l ++ Cs.runW T stop n pc' s' or'
end Gcr
end A64proof
