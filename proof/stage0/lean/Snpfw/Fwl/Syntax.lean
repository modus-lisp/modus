import Snpfw.Machine

/-!
# FWL as data, and what it means

The abstract syntax of FWL (after the parser has inlined constants), and its semantics in the
monad `M` the shallow definitions in `Gen/` use.  Every value is a `UInt64`; a form that has no
value (a store, a `when`) has the value 0, which the compiler makes true as well (it clears RAX),
so the semantics needs no types.

Built up one construct at a time (docs/compiler.md).  Now: literals, variables, the binary
operators, `let`, sequencing, the primitives, comparisons and the connectives, `if`, `when`, `for`, `fold`, calls, `tref`, `fail`.
-/

namespace Snpfw.Fwl

inductive BinOp where
  | add | sub | mul | and | or | xor | shl | shr
  deriving DecidableEq, Repr

inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

inductive PrimOp where
  | vmgexitMsr | pvalidate | load8 | load64 | store8 | store64 | ioOut | ioIn | handover
  deriving DecidableEq, Repr

mutual
inductive Expr where
  | lit (n : UInt64)
  | var (x : String)
  | bin (op : BinOp) (a b : Expr)
  | letE (x : String) (e body : Expr)
  /-- run `a`, then `b`; the value is `b`'s -/
  | seq (a b : Expr)
  | prim (p : PrimOp) (args : Args)
  /-- `(if c a b)` -/
  | ite (c : Cond) (a b : Expr)
  /-- `(when c body...)`; `(unless c ...)` is `when` of `not c`.  The value is 0. -/
  | when (c : Cond) (body : Expr)
  /-- `(for (v lo hi) body...)`: `hi` is evaluated once, before the first iteration.  The
  value is 0. -/
  | forE (v : String) (lo hi body : Expr)
  /-- `(fold (v lo hi) ((x init)...) (step ...) rest...)`: the carried variables `xs` start as
  `inits`; each iteration's `step` ends in `(next ...)`, their new values; then `rest` runs with
  the final values.  `hi` is evaluated once. -/
  | foldE (v : String) (lo hi : Expr) (xs : List String) (inits : Args) (step : FStep) (rest : Expr)
  /-- A call of a procedure: its parameters and body (the body is carried here, so the meaning
  of a call is structural; FWL has no recursion), whether it returns a value (else 0), and
  `addr`, where its code is (the linker's choice, checked by `wf`).  `f` names it, for the
  linker. -/
  | call (f : String) (params : List String) (body : Expr) (hasValue : Bool) (addr : Nat) (args : Args)
  /-- `(tref name idx)`: entry `idx` of the constant table (0 out of range, as `Array.getD`) -/
  | tref (name : String) (t : List UInt64) (idx : Expr)
  /-- `(fail code)`: stop the firmware -/
  | fail (code : UInt64)
inductive Args where
  | nil
  | cons (e : Expr) (rest : Args)
/-- Conditions: FWL's `bool`, which only `if`, `when` and the connectives take. -/
inductive Cond where
  | cmp (op : CmpOp) (a b : Expr)
  | not (c : Cond)
  /-- short-circuit: `b` runs only if `a` holds -/
  | and (a b : Cond)
  | or (a b : Cond)
/-- A fold's step: every path ends in `next`. -/
inductive FStep where
  | next (args : Args)
  | seq (e : Expr) (s : FStep)
  | letS (x : String) (e : Expr) (s : FStep)
  | ite (c : Cond) (a b : FStep)
  /-- a `fold` whose rest is again a step (it ends in the outer `next`) -/
  | foldS (v : String) (lo hi : Expr) (xs : List String) (inits : Args) (step rest : FStep)
end

/-! ## Semantics -/

/-- Variables in scope.  An unbound name reads 0 (the parser rejects them; the compiler agrees). -/
abbrev Env := String → UInt64

def Env.set (ρ : Env) (x : String) (v : UInt64) : Env := fun y => if y = x then v else ρ y

/-- Bind the names to the values in turn (a later name wins; missing values read 0). -/
def Env.setMany (ρ : Env) : List String → List UInt64 → Env
  | [], _ => ρ
  | x :: xs, vs => (ρ.set x (vs.headD 0)).setMany xs vs.tail

def BinOp.eval : BinOp → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< b
  | .shr, a, b => a >>> b

/-- Unsigned, as FWL's `u64` is. -/
def CmpOp.eval : CmpOp → UInt64 → UInt64 → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)

def PrimOp.arity : PrimOp → Nat
  | .vmgexitMsr => 1 | .pvalidate => 3 | .load8 => 1 | .load64 => 1 | .store8 => 2
  | .store64 => 2 | .ioOut => 3 | .ioIn => 2 | .handover => 2

/-- Whether the primitive has a value (the others' value is 0). -/
def PrimOp.hasValue : PrimOp → Bool
  | .vmgexitMsr | .pvalidate | .load8 | .load64 | .ioIn => true
  | _ => false

/-- A primitive on its arguments (missing ones read 0, extra ones are ignored; the parser
checks arity). -/
def PrimOp.run (p : PrimOp) (a : List UInt64) : M UInt64 :=
  let x (i : Nat) := a.getD i 0
  match p with
  | .vmgexitMsr => Prim.vmgexitMsr (x 0)
  | .pvalidate => Prim.pvalidate (x 0) (x 1) (x 2)
  | .load8 => Prim.load8 (x 0)
  | .load64 => Prim.load64 (x 0)
  | .store8 => do Prim.store8 (x 0) (x 1); pure 0
  | .store64 => do Prim.store64 (x 0) (x 1); pure 0
  | .ioOut => do Prim.ioOut (x 0) (x 1) (x 2); pure 0
  | .ioIn => Prim.ioIn (x 0) (x 1)
  | .handover => do Prim.handover (x 0) (x 1); pure 0

mutual
def Expr.eval (ρ : Env) : Expr → M UInt64
  | .lit n => pure n
  | .var x => pure (ρ x)
  | .bin op a b => do
      let va ← a.eval ρ
      let vb ← b.eval ρ
      pure (op.eval va vb)
  | .letE x e body => do
      let v ← e.eval ρ
      body.eval (ρ.set x v)
  | .seq a b => do
      let _ ← a.eval ρ
      b.eval ρ
  | .prim p args => do
      let vs ← args.eval ρ
      p.run vs
  | .ite c a b => do
      let bc ← c.eval ρ
      if bc then a.eval ρ else b.eval ρ
  | .when c body => do
      let bc ← c.eval ρ
      if bc then do let _ ← body.eval ρ; pure 0 else pure 0
  | .forE v lo hi body => do
      let a ← lo.eval ρ
      let b ← hi.eval ρ
      forRange a b fun i => do let _ ← body.eval (ρ.set v i); pure ()
      pure 0
  | .foldE v lo hi xs inits step rest => do
      let a ← lo.eval ρ
      let b ← hi.eval ρ
      let vs0 ← inits.eval ρ
      let vs ← forFold a b vs0 fun i vs => step.eval ((ρ.set v i).setMany xs vs)
      rest.eval (ρ.setMany xs vs)
  | .call _ params body hv _ args => do
      let vs ← args.eval ρ
      let v ← body.eval (Env.setMany (fun _ => 0) params vs)
      pure (if hv then v else 0)
  | .tref _ t idx => do
      let i ← idx.eval ρ
      pure (t.getD i.toNat 0)
  | .fail code => throw code
def Args.eval (ρ : Env) : Args → M (List UInt64)
  | .nil => pure []
  | .cons e rest => do
      let v ← e.eval ρ
      let vs ← rest.eval ρ
      pure (v :: vs)
def Cond.eval (ρ : Env) : Cond → M Bool
  | .cmp op a b => do
      let va ← a.eval ρ
      let vb ← b.eval ρ
      pure (op.eval va vb)
  | .not c => do
      let b ← c.eval ρ
      pure (!b)
  | .and a b => do
      let ba ← a.eval ρ
      if ba then b.eval ρ else pure false
  | .or a b => do
      let ba ← a.eval ρ
      if ba then pure true else b.eval ρ
def FStep.eval (ρ : Env) : FStep → M (List UInt64)
  | .next args => args.eval ρ
  | .seq e s => do
      let _ ← e.eval ρ
      s.eval ρ
  | .letS x e s => do
      let w ← e.eval ρ
      s.eval (ρ.set x w)
  | .ite c a b => do
      let bc ← c.eval ρ
      if bc then a.eval ρ else b.eval ρ
  | .foldS v lo hi xs inits step rest => do
      let a ← lo.eval ρ
      let b ← hi.eval ρ
      let vs0 ← inits.eval ρ
      let vs ← forFold a b vs0 fun i vs => step.eval ((ρ.set v i).setMany xs vs)
      rest.eval (ρ.setMany xs vs)
end

def Args.length : Args → Nat
  | .nil => 0
  | .cons _ r => r.length + 1

end Snpfw.Fwl
