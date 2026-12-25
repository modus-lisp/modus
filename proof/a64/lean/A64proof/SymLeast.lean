import A64proof.SymMul

/-!
# The product with -2^62

The absolute value of the least fixnum is none: `0 - x` calls `GENERIC-SUBTRACT`, whose result is compared with 2^31 - 1 and forgotten, and the limbs are 0 and 1.  The
product with another fixnum has the low limb 0 and as high limb the other one's opposite; that of the least fixnum with itself has three limbs.
-/
namespace A64proof
namespace Sym
open Mvmproof

/-- -2^62 -/
def leastW : UInt64 := 0x8000000000000000
/-- With the least fixnum for the operands named. -/
def Sy.lit (s : Sy) (a b : Option Nat) : Sy :=
  let one := fun (s : Sy) (r : Option Nat) => match r with | some r => { s with reg := s.reg.set r (some (.k leastW)) } | none => s
  one (one s a) b

/-- Which operand is the other one: V0 (`fst`) or V1; whether it is below 0; whether it has two digits. -/
structure LCase where
  fst : Bool
  neg : Bool
  big : Bool
  deriving DecidableEq, Repr, Inhabited

def LCase.r (c : LCase) : Nat := if c.fst then 0 else 1
def LCase.s0 (c : LCase) : Sy := two.lit (some (1 - c.r)) none
/-- The other one's absolute value. -/
def LCase.q (c : LCase) : E := if c.neg then .x 200 else .x c.r
def LCase.absD (c : LCase) : List (Nat × E) := if c.neg then [(200, .sub (.k 0) (.x c.r))] else []
/-- It is taken apart, and put together again. -/
def LCase.digD (c : LCase) : List (Nat × E) :=
  if c.big then
    [(201, loD c.q), (202, hiD c.q), (203, loD (.x 201)), (204, hiD (.x 201)), (205, .add (.x 202) (.x 204)), (206, loD (.x 205)), (207, hiD (.x 205)),
     (208, .mul (.x 206) shE), (209, .add (.x 203) (.x 208))]
  else [(201, hiD c.q), (202, loD c.q), (203, loD (.x 201)), (204, .mul (.x 203) shE), (209, .add (.x 202) (.x 204)), (210, hiD (.x 201))]
def LCase.sgnD (c : LCase) : List (Nat × E) := if c.neg then [] else [(211, .sub (.k 0) (.x 209))]
def LCase.defs (c : LCase) : List (Nat × E) := c.absD ++ (c.digD ++ c.sgnD)
/-- The high limb. -/
def LCase.hi (c : LCase) : E := if c.neg then .x 209 else .x 211

/-- A new object's address is no unbound marker. -/
def lbF (l : List Nat) : List (C × Bool) := l.map fun m => (.tz (lbE (objE m)) (lbE (objE m)), false)
def leastFix (n : Nat) (l : List Nat) : List (C × Bool) := [(.room n, true), (.tz (.x 17) (.k 1), true), (.eq (.k tWord) (.x 19), false), (.eq (.x 19) (.x 19), true)] ++ lbF l
def LCase.n (c : LCase) : Nat := if c.big then 464 else 336
def LCase.absF (c : LCase) : List (C × Bool) :=
  [(.tz (.x c.r) (.k 1), true), (.obj (.x c.r), false), (.lt (.x c.r) (.k 0), c.neg), (.eq (.x c.r) (.k 0), false)] ++ (if c.neg then isMinus c.r (.x 200) else [])
def LCase.digF (c : LCase) : List (C × Bool) :=
  [(.le c.q dgE, !c.big), (.eq (.x 209) (.k 0), false)] ++
  if c.big then [(.eq (.x 202) (.k 0), false), (.eq (.x 207) (.k 0), true), (.eq (.x 206) (.k 0), false)] else [(.eq (.x 210) (.k 0), true)]
def LCase.sgnF (c : LCase) : List (C × Bool) := [(.eq c.hi m1E, false), (.eq c.hi (.k 0), false)]
def LCase.facts (c : LCase) : List (C × Bool) := leastFix c.n [0, 64] ++ ((c.absF ++ (c.digF ++ c.sgnF)) ++ (evenF c.defs ++ defF c.defs))

def leastCases : List LCase := [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c => ⟨a, b, c⟩

/-- The stack that a run may take. -/
def leastZ : Nat := 3056

/-- Of the least fixnum with itself. -/
def sqF : List (C × Bool) := leastFix 576 [0, 64, 96, 480]
def sqS : Sy := two.lit (some 0) (some 1)

/-- As `okOb`; besides, the shared-store guard is not in the way. -/
def okOb' (n w : Nat) (o : Ob) : Bool := o == .lone || okOb n w o
/-- The result is an object of -1 and an array with the sign, the number of limbs, and the limbs 0, 0 and 1: 2^124. -/
def sqB (n w z0 : Nat) (x : Option (Sy × List Ob × Nat)) : Bool :=
  match x with
  | some (r, obs, z) => r.get 16 == some (objE (n - 32)) && r.get 17 == some (.add (.x 17) (.k (UInt64.ofNat n))) && r.get 18 == some (.x 18) && r.get 19 == some (.x 19) &&
      last n w r.mem (n - 32) (.k (objHeader 2 0x30)) && last n w r.mem (n - 16) m1E && last n w r.mem (n - 8) (objE (n - 96)) &&
      last n w r.mem (n - 96) (.k (objHeader 5 0x32)) && last n w r.mem (n - 80) (.k 2) && last n w r.mem (n - 72) (.k 6) &&
      last n w r.mem (n - 64) (.k 0) && last n w r.mem (n - 56) (.k 0) && last n w r.mem (n - 48) (.k 2) &&
      r.mem.all (fun x => okAt n w x.b x.o x.n) && obs.all (okOb' n w) && z ≤ z0
  | none => false

end Sym
end A64proof
