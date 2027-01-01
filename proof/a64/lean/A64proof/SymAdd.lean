import A64proof.Sym

/-!
# `GENERIC-ADD` and `GENERIC-SUBTRACT` at an overflow: what a run starts from

`x 0` and `x 1` are the operands, `x 17`, `x 18`, `x 19` VA, VL and VN.
-/
namespace A64proof
namespace Sym
open Mvmproof

/-- V0 and V1 are the operands. -/
def two : Sy := ⟨[some (.x 0), some (.x 1), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some (.x 17), some (.x 18), some (.x 19)], none, [], [], []⟩

/-- A word without its top bit. -/
def lowE (e : E) : E := .band e (.k 0x7FFFFFFFFFFFFFFE)
def hiE : E := .k 0x3FFFFFFFFFFFFFFE
def loE : E := .k 0xC000000000000000

/-! ## New objects -/

/-- The object made `m` bytes from VA. -/
def objE (m : Nat) : E := .add (.x 17) (.k (UInt64.ofNat m + 9))
/-- Is 0 where the low byte is that of an unbound marker. -/
def lbE (e : E) : E := .bxor (.band e (.k 255)) (.k 5)

/-- What is asked of an object made `m` bytes from VA. -/
def objFact (m : Nat) : List (C × Bool) :=
  [(.lt (.add (.x 17) (.k (UInt64.ofNat (m + 32)))) (.x 18), true), (.obj (objE m), true), (.cons (objE m) (.x 19), false), (.eq (objE m) (.x 19), false), (.eq (objE m) (.k tW), false),
   (.eq (.tag (objE m)) (.k 18), true), (.eq (.tag (objE m)) (.k 2), false), (.tz (lbE (objE m)) (lbE (objE m)), false)]
/-- And of VA, V0, V1 and VN, the first two being fixnums. -/
def fixFacts : List (C × Bool) :=
  [(.tz (.x 17) (.k 1), true), (.tz (.x 0) (.k 1), true), (.tz (.x 1) (.k 1), true), (.obj (.x 0), false), (.obj (.x 1), false),
   (.eq (.tag (.x 0)) (.k 18), false), (.eq (.tag (.x 1)) (.k 18), false), (.eq (.k tW) (.x 19), false), (.eq (.x 19) (.x 19), true)]

/-! ## The sum -/

/-- The low limb of the sum. -/
def sumE : E := .add (lowE (.x 0)) (lowE (.x 1))

/-- What the branches ask of two fixnums whose sum is none: both are negative or neither (`neg`), and one is far from 0: the first (`w` = 0) or the second,
the first being less than half of the greatest fixnum (1) or just that (2). -/
def addRest (neg : Bool) (w : Nat) : List (C × Bool) :=
  match neg, w with
  | false, 0 => [(.eq (.x 0) hiE, false), (.lt (.x 0) hiE, false)]
  | false, 1 => [(.eq (.x 0) hiE, false), (.lt (.x 0) hiE, true), (.lt (.x 0) loE, false), (.eq (.x 1) hiE, false), (.lt (.x 1) hiE, false)]
  | false, _ => [(.eq (.x 0) hiE, true), (.lt (.x 0) hiE, false), (.lt (.x 0) loE, false), (.eq (.x 1) hiE, false), (.lt (.x 1) hiE, false)]
  | true, 0 => [(.eq (.x 0) hiE, false), (.lt (.x 0) hiE, true), (.lt (.x 0) loE, true)]
  | true, _ => [(.eq (.x 0) hiE, false), (.lt (.x 0) hiE, true), (.lt (.x 0) loE, false), (.eq (.x 1) hiE, false), (.lt (.x 1) hiE, true), (.lt (.x 1) loE, true)]
def addSgn (neg : Bool) : List (C × Bool) := [(.lt (.x 0) (.k 0), neg), (.lt (.x 1) (.k 0), neg), (.lt sumE (.k 0), !neg)]
def addFacts (neg : Bool) (w : Nat) : List (C × Bool) := fixFacts ++ (objFact 0 ++ (addSgn neg ++ addRest neg w))

/-- The cases there are. -/
def addCases : List (Bool × Nat) := [(false, 0), (false, 1), (false, 2), (true, 0), (true, 1)]

/-! ## The difference

It is the sum with the second operand negated, and the least fixnum is found by comparing with a bignum that is made for that.  Its negation is a bignum too. -/

def negE : E := .sub (.k 0) (.x 1)
def difE : E := .add (lowE (.x 0)) (lowE negE)

/-- Where the second operand is: from 2^53 on, between -2^53 and that, just -2^53, or below. -/
def farFacts (r : Nat) : List (C × Bool) :=
  match r with
  | 0 => [(.lt (.x 1) (.k 0x40000000000000), false)]
  | 1 => [(.lt (.x 1) (.k 0x40000000000000), true), (.eq (.x 1) (.k 0xFFC0000000000000), false), (.lt (.x 1) (.k 0xFFC0000000000000), false)]
  | 2 => [(.lt (.x 1) (.k 0x40000000000000), true), (.eq (.x 1) (.k 0xFFC0000000000000), true), (.lt (.x 1) (.k 0xFFC0000000000000), false)]
  | _ => [(.lt (.x 1) (.k 0x40000000000000), true), (.eq (.x 1) (.k 0xFFC0000000000000), false), (.lt (.x 1) (.k 0xFFC0000000000000), true)]

/-- As `addRest`. -/
def subRest (neg : Bool) (w : Nat) : List (C × Bool) :=
  match neg, w with
  | false, 0 => [(.eq (.x 0) hiE, false), (.lt (.x 0) hiE, false)]
  | false, 1 => [(.eq (.x 0) hiE, false), (.lt (.x 0) hiE, true), (.lt (.x 0) loE, false), (.eq (.x 1) hiE, false), (.lt (.x 1) hiE, true), (.lt (.x 1) loE, true)]
  | false, _ => [(.eq (.x 0) hiE, true), (.lt (.x 0) hiE, false), (.lt (.x 0) loE, false), (.eq (.x 1) hiE, false), (.lt (.x 1) hiE, true), (.lt (.x 1) loE, true)]
  | true, 0 => [(.eq (.x 0) hiE, false), (.lt (.x 0) hiE, true), (.lt (.x 0) loE, true)]
  | true, _ => [(.eq (.x 0) hiE, false), (.lt (.x 0) hiE, true), (.lt (.x 0) loE, false), (.eq (.x 1) hiE, false), (.lt (.x 1) hiE, false)]
/-- One operand is negative, the first (`neg`) or the second.  `least`: the second is the least fixnum. -/
def subSgn (neg least : Bool) : List (C × Bool) :=
  [(.obj negE, false), (.eq (.tag negE) (.k 18), false), (.eq (.x 1) (.k 0x8000000000000000), least), (.eq (lowE (.x 1)) (.k 0), least), (.lt (.x 0) (.k 0), neg), (.lt (.x 1) (.k 0), !neg)]
def subDif (neg least : Bool) : List (C × Bool) := if least then [] else [(.lt negE (.k 0), neg), (.lt difE (.k 0), !neg)]
def subFacts (neg least : Bool) (w r : Nat) : List (C × Bool) :=
  fixFacts ++ (objFact 0 ++ (objFact 32 ++ ((if least then objFact 64 else []) ++ (subSgn neg least ++ (subDif neg least ++ (farFacts r ++ subRest neg w))))))

def subCases : List (Bool × Bool × Nat × Nat) :=
  [(false, false, 0, 1), (false, false, 0, 2), (false, false, 0, 3), (false, false, 1, 3), (false, false, 2, 3), (false, true, 0, 3), (false, true, 1, 3), (false, true, 2, 3),
   (true, false, 0, 0), (true, false, 0, 1), (true, false, 1, 0)]

/-! ## What a run may do, with `n` bytes of room and `w` bytes of the thread's window from the count of values on -/

/-- These bytes are the program's: in the room, the argument count, or the count of values and what follows it. -/
def okAt (n w : Nat) (b : E) (o : UInt64) (m : Nat) : Bool :=
  (b = .x 17 && o.toNat + m ≤ n) || (b = .x fsI && ((o = nargsA && m = 4) || (mvA.toNat ≤ o.toNat && o.toNat + m ≤ mvA.toNat + w)))
def inWin (w : Nat) (b : E) (o : UInt64) (m : Nat) : Bool := b = .x fsI && ((o = nargsA && m = 4) || (mvA.toNat ≤ o.toNat && o.toNat + m ≤ mvA.toNat + w))
def okOb (n w : Nat) : Ob → Bool
  | .own b o m => okAt n w b o m
  | .low (.x r) => r = 18 || r = 17
  | .low (.add (.x r) (.k c)) => r = 17 && c.toNat ≤ n
  | .heap (.x r) => r = 17 && 0 < n
  | .heap (.add (.x r) (.k c)) => r = 17 && c.toNat < n && c.toNat % 16 = 0
  | .sep b o m b' o' m' => (b = .x 17 && o.toNat + m ≤ n && inWin w b' o' m') || (b' = .x 17 && o'.toNat + m' ≤ n && inWin w b o m)
  | .quiet l => 8 < w && l.all fun x => okAt n w x.b x.o x.n
  | _ => false

/-- The word written last there, and nothing else asked for. -/
def last (n w : Nat) (l : List W) (o : Nat) (v : E) : Bool :=
  match rd l (.x 17) (UInt64.ofNat o) 8 with
  | some (x, obs) => x == v && obs.all (okOb n w)
  | none => false

/-- The result is an object with the limbs `lo` and `hi`, the last that was made in the `n` bytes, and nothing else happened. -/
def bigB (n w z0 : Nat) (lo hi : E) (x : Option (Sy × List Ob × Nat)) : Bool :=
  match x with
  | some (r, obs, z) => r.get 16 == some (objE (n - 32)) && r.get 17 == some (.add (.x 17) (.k (UInt64.ofNat n))) && r.get 18 == some (.x 18) && r.get 19 == some (.x 19) &&
      last n w r.mem (n - 32) (.k (objHeader 2 0x30)) && last n w r.mem (n - 16) lo && last n w r.mem (n - 8) hi &&
      r.mem.all (fun x => okAt n w x.b x.o x.n) && obs.all (okOb n w) && z ≤ z0
  | none => false

/-- The stack that a run may take, in bytes. -/
def addZ : Nat := 1936
def subZ : Nat := 2192

end Sym
end A64proof
