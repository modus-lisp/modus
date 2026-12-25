import A64proof.Sym

/-!
# `GENERIC-ADD` at an overflow: what a run starts from

`x 0` and `x 1` are the operands, `x 17`, `x 18`, `x 19` VA, VL and VN.
-/
namespace A64proof
namespace Sym
open Mvmproof

/-- V0 and V1 are the operands. -/
def two : Sy := ⟨[some (.x 0), some (.x 1), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some (.x 17), some (.x 18), some (.x 19)], none, [], [], []⟩

/-- A word without its top bit. -/
def lowE (e : E) : E := .band e (.k 0x7FFFFFFFFFFFFFFE)
/-- The low limb of the sum, and the new object. -/
def sumE : E := .add (lowE (.x 0)) (lowE (.x 1))
def newE : E := .add (.x 17) (.k 9)

/-- What the branches ask of two fixnums whose sum is none: both are negative or neither (`neg`), and one is far from 0: the first (`w` = 0) or the second,
the first being less than half of the greatest fixnum (1) or just that (2). -/
def addFacts (neg : Bool) (w : Nat) : List (C × Bool) :=
  let a := E.x 0; let b := E.x 1; let hi := E.k 0x3FFFFFFFFFFFFFFE; let lo := E.k 0xC000000000000000
  [(.tz a (.k 1), true), (.tz b (.k 1), true), (.obj a, false), (.obj b, false), (.eq (.tag a) (.k 18), false), (.eq (.tag b) (.k 18), false),
   (.eq (.k tW) (.x 19), false), (.eq (.x 19) (.x 19), true), (.lt a (.k 0), neg), (.lt b (.k 0), neg),
   (.lt sumE (.k 0), !neg), (.eq (.band (lowE sumE) (.k 5)) (.k 1), false), (.lt (.add (.x 17) (.k 32)) (.x 18), true),
   (.obj newE, true), (.cons newE (.x 19), false), (.eq (.tag newE) (.k 18), true)] ++
  (match neg, w with
   | false, 0 => [(.eq a hi, false), (.lt a hi, false)]
   | false, 1 => [(.eq a hi, false), (.lt a hi, true), (.lt a lo, false), (.eq b hi, false), (.lt b hi, false)]
   | false, _ => [(.eq a hi, true), (.lt a hi, false), (.lt a lo, false), (.eq b hi, false), (.lt b hi, false)]
   | true, 0 => [(.eq a hi, false), (.lt a hi, true), (.lt a lo, true)]
   | true, _ => [(.eq a hi, false), (.lt a hi, true), (.lt a lo, false), (.eq b hi, false), (.lt b hi, true), (.lt b lo, true)])

/-- The cases there are. -/
def addCases : List (Bool × Nat) := [(false, 0), (false, 1), (false, 2), (true, 0), (true, 1)]

/-- What a run may ask for. -/
def addObs : List Ob :=
  [.own (.x fsI) nargsA 4, .own (.x fsI) mvA 8, .low (.add (.x 17) (.k 32)), .low (.x 18), .heap (.x 17), .own (.x 17) 0 32, .own (.x 17) 0 8,
   .own (.x 17) 16 8, .own (.x 17) 24 8] ++
  [0, 16, 24].flatMap fun o => [.sep (.x 17) o 8 (.x fsI) nargsA 4, .sep (.x 17) o 8 (.x fsI) mvA 8]
/-- Where a run may write. -/
def addWr : List (E × UInt64 × Nat) := [(.x 17, 0, 8), (.x 17, 8, 8), (.x 17, 16, 8), (.x 17, 24, 8), (.x fsI, nargsA, 4), (.x fsI, mvA, 8)]

/-- The stack a run may take, in bytes. -/
def addZ : Nat := 1936

/-- The word written last there, and nothing else asked for. -/
def last (l : List W) (o : UInt64) (v : E) : Bool :=
  match rd l (.x 17) o 8 with
  | some (w, obs) => w == v && obs.all (addObs.contains ·)
  | none => false

/-- The result is a new object with the limbs `lo` and `hi`, and nothing else happened. -/
def bigB (lo hi : E) (x : Option (Sy × List Ob × Nat)) : Bool :=
  match x with
  | some (r, obs, z) => r.get 16 == some newE && r.get 17 == some (.add (.x 17) (.k 32)) && r.get 18 == some (.x 18) && r.get 19 == some (.x 19) &&
      last r.mem 0 (.k (objHeader 2 0x30)) && last r.mem 16 lo && last r.mem 24 hi &&
      r.mem.all (fun w => addWr.contains (w.b, w.o, w.n)) && obs.all (addObs.contains ·) && z ≤ addZ
  | none => false

end Sym
end A64proof
