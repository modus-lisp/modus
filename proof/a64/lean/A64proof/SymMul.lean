import A64proof.SymAdd

/-!
# The product: what the branches ask, and the words on the way

`GENERIC-MULTIPLY` takes the absolute values, multiplies them in digits of 31 bits, puts the digits together to limbs of 62 bits, and then the sign.  Its runs
differ in the signs, in whether one operand has one digit only, in whether the first one's low digit or the product's high digit is 0, and, for a product below 0,
in whether its low limb is 0.  A word that is computed on the way has a number, from 200 on (`MCase.defs`), so an expression has no more than one operation.
-/
namespace A64proof
namespace Sym
open Mvmproof

/-- 2^31 - 1 and -1, as fixnums. -/
def dgE : E := .k 0xFFFFFFFE
def m1E : E := .k 0xFFFFFFFFFFFFFFFE
/-- 2^31 -/
def shE : E := .k 0x100000000
/-- The low digit of a limb, and the rest. -/
def loD (e : E) : E := .band e dgE
def hiD (e : E) : E := .band (.sar e 31) m1E

/-- Which digits: the second operand has one, the first has, or both have two; and then, whether the first one's low digit is 0, and the product's high one. -/
inductive MK
  | b1
  | a1
  | two (z0 z3 : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- The signs, the digits, and whether the product's low limb is 0. -/
structure MCase where
  sa : Bool
  sb : Bool
  k : MK
  lz : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The operands' absolute values. -/
def MCase.a (c : MCase) : E := if c.sa then .x 200 else .x 0
def MCase.b (c : MCase) : E := if c.sb then .x 201 else .x 1
def MCase.neg (c : MCase) : Bool := c.sa != c.sb

/-- The product of `p` and of `q`, that has one digit. -/
def mulS (p q : E) : List (Nat × E) :=
  [(210, loD p), (211, .mul (.x 210) q), (212, hiD p), (213, .mul (.x 212) q), (214, hiD (.x 211)), (215, .add (.x 213) (.x 214)),
   (216, loD (.x 211)), (217, loD (.x 215)), (218, .mul (.x 217) shE), (219, .add (.x 216) (.x 218)), (220, hiD (.x 215))]
/-- Of two with two digits.  Where the first one's low digit is 0 its row is left out. -/
def mulL (p q : E) (z0 : Bool) : List (Nat × E) :=
  [(202, loD p), (203, hiD p), (204, loD q), (205, hiD q)] ++
  (if z0 then
    [(210, .mul (.x 203) (.x 204)), (211, loD (.x 210)), (212, hiD (.x 210)), (213, .mul (.x 203) (.x 205)), (214, .add (.x 213) (.x 212)),
     (215, loD (.x 214)), (216, hiD (.x 214)), (217, .mul (.x 211) shE), (218, .mul (.x 216) shE), (219, .add (.x 215) (.x 218))]
  else
    [(210, .mul (.x 202) (.x 204)), (211, loD (.x 210)), (212, hiD (.x 210)), (213, .mul (.x 202) (.x 205)), (214, .add (.x 213) (.x 212)),
     (215, loD (.x 214)), (216, hiD (.x 214)), (220, .mul (.x 203) (.x 204)), (221, .add (.x 215) (.x 220)), (222, loD (.x 221)), (223, hiD (.x 221)),
     (224, .mul (.x 203) (.x 205)), (225, .add (.x 216) (.x 224)), (226, .add (.x 225) (.x 223)), (227, loD (.x 226)), (228, hiD (.x 226)),
     (230, .mul (.x 222) shE), (231, .add (.x 211) (.x 230)), (232, .mul (.x 228) shE), (233, .add (.x 227) (.x 232))])

/-- The product's limbs, without the sign. -/
def MCase.lo (c : MCase) : E := match c.k with
  | .b1 | .a1 => .x 219
  | .two z0 _ => if z0 then .x 217 else .x 231
def MCase.hi (c : MCase) : E := match c.k with
  | .b1 | .a1 => .x 220
  | .two z0 z3 => match z0, z3 with
    | true, true => .x 215
    | true, false => .x 219
    | false, true => .x 227
    | false, false => .x 233
/-- And with it. -/
def MCase.lo' (c : MCase) : E := if c.neg then (if c.lz then .k 0 else .x 251) else c.lo
def MCase.hi' (c : MCase) : E := if c.neg then (if c.lz then .x 250 else .x 252) else c.hi

/-- The names: for the absolute values, for the digits, for the sign. -/
def MCase.absD (c : MCase) : List (Nat × E) :=
  (if c.sa then [(200, .sub (.k 0) (.x 0))] else []) ++ (if c.sb then [(201, .sub (.k 0) (.x 1))] else [])
def MCase.magD (c : MCase) : List (Nat × E) := match c.k with | .b1 => mulS c.a c.b | .a1 => mulS c.b c.a | .two z0 _ => mulL c.a c.b z0
def MCase.sgnD (c : MCase) : List (Nat × E) :=
  if c.neg then (250, .sub (.k 0) c.hi) :: (if c.lz then [] else [(251, .add (.bxor c.lo (.k 0x7FFFFFFFFFFFFFFE)) (.k 2)), (252, .add (.x 250) m1E)]) else []
def MCase.defs (c : MCase) : List (Nat × E) := c.absD ++ (c.magD ++ c.sgnD)

def defF (D : List (Nat × E)) : List (C × Bool) := D.map fun d => (.eq (.x d.1) d.2, true)
def evenF (D : List (Nat × E)) : List (C × Bool) := D.map fun d => (.tz (.x d.1) (.k 1), true)

/-- Of any operands: they are fixnums, and there are `n` bytes of room. -/
def mulFix (n : Nat) : List (C × Bool) :=
  [(.room n, true), (.tz (.x 17) (.k 1), true), (.tz (.x 0) (.k 1), true), (.tz (.x 1) (.k 1), true), (.obj (.x 0), false), (.obj (.x 1), false),
   (.eq (.k tWord) (.x 19), false), (.eq (.x 19) (.x 19), true)]
def isMinus (r : Nat) (e : E) : List (C × Bool) := [(.sov (.k 0) (.x r), false), (.lt e (.k 0), false)]
def MCase.absF (c : MCase) : List (C × Bool) :=
  [(.lt (.x 0) (.k 0), c.sa), (.lt (.x 1) (.k 0), c.sb), (.eq (.x 0) (.k 0), false), (.eq (.x 1) (.k 0), false)] ++
  ((if c.sa then isMinus 0 (.x 200) else []) ++ (if c.sb then isMinus 1 (.x 201) else []))
def MCase.magF (c : MCase) : List (C × Bool) := match c.k with
  | .b1 => [(.le c.a dgE, false), (.le c.b dgE, true)]
  | .a1 => [(.le c.a dgE, true), (.le c.b dgE, false)]
  | .two z0 z3 => [(.le c.a dgE, false), (.le c.b dgE, false), (.eq (.x 203) (.k 0), false), (.eq (.x 205) (.k 0), false), (.eq (.x 202) (.k 0), z0),
      (.eq (.x (if z0 then 216 else 228)) (.k 0), z3)]
def MCase.sgnF (c : MCase) : List (C × Bool) :=
  (.eq c.hi (.k 0), false) :: (.eq c.hi' m1E, false) ::
  (if c.neg then (.eq c.lo (.k 0), c.lz) :: (.eq c.hi' (.k 0), false) :: (if c.lz then [] else [(.eq (.x 251) m1E, false)]) else [(.eq c.lo m1E, false)])
def MCase.asks (c : MCase) : List (C × Bool) := c.absF ++ (c.magF ++ c.sgnF)

/-- The stack that a run may take. -/
def mulZ : Nat := 3024
/-- The bytes for the objects made on the way. -/
def MCase.n (c : MCase) : Nat := match c.k with | .b1 | .a1 => 224 | .two .. => 352
def MCase.facts (c : MCase) : List (C × Bool) := mulFix c.n ++ (c.asks ++ (evenF c.defs ++ defF c.defs))

def mulCases : List MCase :=
  [false, true].flatMap fun sa => [false, true].flatMap fun sb =>
    [.b1, .a1, .two false false, .two false true, .two true false, .two true true].flatMap fun k =>
      (if sa != sb then [false, true] else [false]).map fun lz => ⟨sa, sb, k, lz⟩

end Sym
end A64proof
