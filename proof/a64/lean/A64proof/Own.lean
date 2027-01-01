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

/-- `clrex`: what LDAXR has marked is forgotten.  `stepK` has no rule for it; here it is a step that changes nothing but the place, as a STLXR may fail anyway. -/
def wClrex : UInt32 := 0xD5033F5F
def A.on (m : A) : A := { m with pc := m.pc + 4 }

/-- One of the pair. -/
def isEx : I → Bool | .stlxr .. | .ldaxr .. => true | _ => false

/-- What this thread's machine does next.  What the others do is not in it. -/
inductive Own (κ : Nat → Ans) (code : List UInt32) (base : Nat) : A × List KEv → A × List KEv → Prop
  | step {x y : A × List KEv} (e : stepK κ code base x = some y) : Own κ code base x y
  | fail {m : A} {l : List KEv} {s t n : Nat} (e : insAt code base m = some (.stlxr s t n)) : Own κ code base (m, l) (m.stfail s, l)
  | clrex {m : A} {l : List KEv} (e : fetch code base m.pc.toNat = some wClrex) : Own κ code base (m, l) (m.on, l)

/-- The same, where it matters that nobody has come between a LDAXR and its STLXR.  The last component is what the last LDAXR found: a STLXR stores only if that is still there.
(A CPU's stores only if nobody has written there at all; so this too has more runs than there are.) -/
inductive OwnX (κ : Nat → Ans) (code : List UInt32) (base : Nat) : (A × List KEv) × UInt64 → (A × List KEv) × UInt64 → Prop
  | load {m : A} {l : List KEv} {v : UInt64} {t n : Nat} (e : insAt code base m = some (.ldaxr t n)) : OwnX κ code base ((m, l), v) ((exec (.ldaxr t n) m, l), read64 m.mem (m.rs n))
  | store {m : A} {l : List KEv} {v : UInt64} {s t n : Nat} (e : insAt code base m = some (.stlxr s t n)) (h : read64 m.mem (m.rs n) = v) : OwnX κ code base ((m, l), v) ((exec (.stlxr s t n) m, l), v)
  | fail {m : A} {l : List KEv} {v : UInt64} {s t n : Nat} (e : insAt code base m = some (.stlxr s t n)) : OwnX κ code base ((m, l), v) ((m.stfail s, l), v)
  | clrex {m : A} {l : List KEv} {v : UInt64} (e : fetch code base m.pc.toNat = some wClrex) : OwnX κ code base ((m, l), v) ((m.on, l), v)
  | other {x y : A × List KEv} {v : UInt64} (e : stepK κ code base x = some y) (n : ∀ i, insAt code base x.1 = some i → isEx i = false) : OwnX κ code base (x, v) (y, v)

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
