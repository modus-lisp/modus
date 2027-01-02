import Mvmproof.Program
import Lean.ToExpr

/-!
# Running a function's body on symbols

`Sy.run` follows a body from an instruction on, on expressions (`T`) in place of words, and says what must be so for
a run to go that way (`C`): how each branch went, which addresses were read and written, that no sum overflowed.
A called function is stepped over by its summary (`Summ`).  All of it is data, so the kernel can compute it;
`Proofs/Sym.lean` proves that a run of the spec (`Runs`) goes the way it says.

It knows the instructions the small runtime functions are made of, on vregs that are registers, and stops at any
other.
-/
namespace Mvmproof

/-- A word, or a memory. -/
inductive T
  | x (i : Nat)
  | k (w : UInt64)
  | add (a b : T) | sub (a b : T) | mul (a b : T) | and (a b : T) | or (a b : T) | xor (a b : T)
  | shl (a : T) (n : Nat) | shr (a : T) (n : Nat) | sar (a : T) (n : Nat)
  /-- the `n` bytes at `a` in memory `m` -/
  | ld (m a : T) (n : Nat)
  /-- a memory -/
  | mem (i : Nat)
  /-- `m` with the low `n` bytes of `v` at `a` -/
  | wr (m a v : T) (n : Nat)
  /-- the proof's own function `i` of the word -/
  | ap (i : Nat) (a : T)
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- What the variables stand for.  Every expression has a word and a memory, one of the two of no interest. -/
structure Val where
  x : Nat → UInt64 × (Nat → UInt8)
  m : Nat → UInt64 × (Nat → UInt8)
  /-- what `C.inv i` says of a memory and a word (the window's base given): facts a proof wants on the way -/
  I : Nat → UInt64 → (Nat → UInt8) → UInt64 → Prop := fun _ _ _ _ => True
  /-- the functions `T.ap` names -/
  F : Nat → UInt64 → UInt64 := fun _ _ => 0

/-- Words `x`, memory `m`. -/
def Val.of (x : Nat → UInt64) (m : Nat → UInt8) : Val := ⟨fun i => (x i, fun _ => 0), fun _ => (0, m), fun _ _ _ _ => True, fun _ _ => 0⟩

def T.ev (ρ : Val) : T → UInt64 × (Nat → UInt8)
  | .x i => ρ.x i
  | .k w => (w, fun _ => 0)
  | .add a b => ((a.ev ρ).1 + (b.ev ρ).1, fun _ => 0)
  | .sub a b => ((a.ev ρ).1 - (b.ev ρ).1, fun _ => 0)
  | .mul a b => (mulW (a.ev ρ).1 (b.ev ρ).1, fun _ => 0)
  | .and a b => ((a.ev ρ).1 &&& (b.ev ρ).1, fun _ => 0)
  | .or a b => ((a.ev ρ).1 ||| (b.ev ρ).1, fun _ => 0)
  | .xor a b => ((a.ev ρ).1 ^^^ (b.ev ρ).1, fun _ => 0)
  | .shl a n => (shlW (a.ev ρ).1 n, fun _ => 0)
  | .shr a n => (shrW (a.ev ρ).1 n, fun _ => 0)
  | .sar a n => (sarW (a.ev ρ).1 n, fun _ => 0)
  | .ld m a n => (readZ (m.ev ρ).2 (a.ev ρ).1 n, fun _ => 0)
  | .mem i => ρ.m i
  | .wr m a v n => (0, writeN (m.ev ρ).2 (a.ev ρ).1 (v.ev ρ).1 n)
  | .ap i a => (ρ.F i (a.ev ρ).1, fun _ => 0)

/-- The word, the memory. -/
def T.w (ρ : Val) (t : T) : UInt64 := (t.ev ρ).1
def T.mm (ρ : Val) (t : T) : Nat → UInt8 := (t.ev ρ).2

/-- Two constants are computed with. -/
def T.add' : T → T → T | .k a, .k b => .k (a + b) | a, b => .add a b
def T.sub' : T → T → T | .k a, .k b => .k (a - b) | a, b => .sub a b
def T.mul' : T → T → T | .k a, .k b => .k (mulW a b) | a, b => .mul a b
def T.and' : T → T → T | .k a, .k b => .k (a &&& b) | a, b => .and a b
def T.or' : T → T → T | .k a, .k b => .k (a ||| b) | a, b => .or a b
def T.xor' : T → T → T | .k a, .k b => .k (a ^^^ b) | a, b => .xor a b
def T.shl' : T → Nat → T | .k a, n => .k (shlW a n) | a, n => .shl a n
def T.shr' : T → Nat → T | .k a, n => .k (shrW a n) | a, n => .shr a n
def T.sar' : T → Nat → T | .k a, n => .k (sarW a n) | a, n => .sar a n

/-- The variables 0, 1, ... replaced by `l`, memory 0 by `m`; the others stay. -/
def T.sub1 (t : T) (l : List T) (m : T) : T := match t with
  | .x i => l.getD i (.x i)
  | .k w => .k w
  | .add a b => T.add' (a.sub1 l m) (b.sub1 l m) | .sub a b => T.sub' (a.sub1 l m) (b.sub1 l m) | .mul a b => T.mul' (a.sub1 l m) (b.sub1 l m)
  | .and a b => T.and' (a.sub1 l m) (b.sub1 l m) | .or a b => T.or' (a.sub1 l m) (b.sub1 l m) | .xor a b => T.xor' (a.sub1 l m) (b.sub1 l m)
  | .shl a n => T.shl' (a.sub1 l m) n | .shr a n => T.shr' (a.sub1 l m) n | .sar a n => T.sar' (a.sub1 l m) n
  | .ld m' a n => .ld (m'.sub1 l m) (a.sub1 l m) n
  | .mem i => if i = 0 then m else .mem i
  | .wr m' a v n => .wr (m'.sub1 l m) (a.sub1 l m) (v.sub1 l m) n
  | .ap i a => .ap i (a.sub1 l m)

/-- The condition a branch looks at, of a compare's flags. -/
def ccOf : Op → Option (CC → Bool)
  | .beq => some (·.eq) | .bne => some (! ·.eq) | .blt => some (·.lt) | .bge => some (! ·.lt)
  | .ble => some fun c => c.eq || c.lt | .bgt => some fun c => !c.eq && !c.lt
  | _ => none

/-- What must be so. -/
inductive C
  | eq (a b : T)
  /-- after `cmp a b` (or `test`), the branch `o` is taken, or not -/
  | jc (o : Op) (cmp : Bool) (a b : T) (go : Bool)
  /-- `a` is `b`, or not (`bnull`, `bnnull`) -/
  | nl (a b : T) (go : Bool)
  | nov (k : Chk) (a b : T)
  /-- the `n` bytes at `a` are the program's, and not the words of the calling convention in the window -/
  | rd (a : T) (n : Nat)
  /-- and not the collector's settings -/
  | wr (a : T) (n : Nat)
  /-- memory being `m`, `v` may be stored in the word at `a` of the object `t` -/
  | st (m a t v : T)
  /-- the proof's own fact `i` holds of the memory `m` and the word `a` -/
  | inv (i : Nat) (m a : T)
  /-- `a` is an object's word -/
  | ob (a : T)
  deriving Repr, Inhabited

def Op.expr : Op → Lean.Expr
  | .beq => .const ``Op.beq [] | .bne => .const ``Op.bne [] | .blt => .const ``Op.blt [] | .bge => .const ``Op.bge []
  | .ble => .const ``Op.ble [] | .bgt => .const ``Op.bgt [] | _ => .const ``Op.br []
instance : Lean.ToExpr Op := ⟨Op.expr, .const ``Op []⟩
deriving instance Lean.ToExpr for Chk
deriving instance Lean.ToExpr for C

/-- The two words of the calling convention in the window at `fs`. -/
def CcW (fs x : UInt64) : Prop := (x - (fs + nargsA)).toNat < 4 ∨ (x - (fs + mvA)).toNat < 8

def ccV (cmp : Bool) (a b : UInt64) : CC := if cmp then CC.cmp a b else CC.test a b

def C.holds [Gca] (ρ : Val) (E : Env) (gc : Bool) (fs : UInt64) : C → Prop
  | .eq a b => a.w ρ = b.w ρ
  | .jc o cmp a b go => (ccOf o).map (· (ccV cmp (a.w ρ) (b.w ρ))) = some go
  | .nl a b go => (a.w ρ == b.w ρ) = go
  | .nov k a b => chkOv k (a.w ρ) (b.w ρ) = false
  | .rd a n => ∀ i : Nat, i < n → E.O (a.w ρ + i.toUInt64) ∧ ¬ CcW fs (a.w ρ + i.toUInt64)
  | .wr a n => ∀ i : Nat, i < n → E.O (a.w ρ + i.toUInt64) ∧ ¬ CcW fs (a.w ρ + i.toUInt64) ∧
      (gc = true → ∀ c ∈ cfgWords, 8 ≤ (a.w ρ + i.toUInt64 - c).toNat)
  | .st m a t v => gc = true → ∀ M : Nat → UInt8, (∀ y : UInt64, ¬ CcW fs y → M y.toNat = m.mm ρ y.toNat) →
      CardIn E.G M (a.w ρ) ∧ Guarded E M fs (guardLets M fs (t.w ρ) (v.w ρ) = true)
  | .inv i m a => ρ.I i fs (m.mm ρ) (a.w ρ)
  | .ob a => isObj (a.w ρ) nilWord = true

def C.sub1 (c : C) (l : List T) (m : T) : C := match c with
  | .eq a b => .eq (a.sub1 l m) (b.sub1 l m)
  | .jc o c a b g => .jc o c (a.sub1 l m) (b.sub1 l m) g
  | .nl a b g => .nl (a.sub1 l m) (b.sub1 l m) g
  | .nov k a b => .nov k (a.sub1 l m) (b.sub1 l m)
  | .rd a n => .rd (a.sub1 l m) n
  | .wr a n => .wr (a.sub1 l m) n
  | .st m' a t v => .st (m'.sub1 l m) (a.sub1 l m) (t.sub1 l m) (v.sub1 l m)
  | .inv i m' a => .inv i (m'.sub1 l m) (a.sub1 l m)
  | .ob a => .ob (a.sub1 l m)

/-- What is known at an instruction: the vregs, the frame slots, the pushed words, the last compare, the nargs
word, the memory. -/
structure Sy where
  r : List (Option T)
  sl : List (Option T)
  /-- a word nobody knows can be pushed, and then its pop leaves the register unknown -/
  st : List (Option T)
  cc : Option (Bool × T × T)
  na : Option T
  m : T
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

def gr (l : List (Option T)) (v : Nat) : Option T := (l[v]?).join

/-- A vreg that is a register. -/
def inReg (v : Nat) : Bool := v < 9 || (16 ≤ v && v < 20)

/-- The variable that is the GS base. -/
def gsV : Nat := 50
/-- And the FS base. -/
def fsV : Nat := 51

/-- What a function does, seen from its caller: `n` arguments (variables 0 to n-1; 17 and 18 are VA and VL), its result, the memory after
(from memory 0), what must be so, and the stack it wants.  `na` is what the nargs word says: 255, the arguments past the required ones are a list in
the last register. -/
structure Summ where
  n : Nat
  res : T
  m : T := .mem 0
  cs : List C := []
  need : Nat
  na : Nat := n
  deriving Repr, Lean.ToExpr, Inhabited

/-- For the instructions that set one vreg: which, to what; whether the flags stay. -/
def Sy.val (s : Sy) : Op → Option (Nat × T × Bool × List C)
  | .mov d a => do let x ← gr s.r a; pure (d, x, true, [])
  | .li d w => some (d, .k w, true, [])
  | .add d a b => do let x ← gr s.r a; let y ← gr s.r b; pure (d, x.add' y, false, [])
  | .sub d a b => do let x ← gr s.r a; let y ← gr s.r b; pure (d, x.sub' y, false, [])
  | .mul d a b => do let x ← gr s.r a; let y ← gr s.r b; pure (d, x.mul' y, false, [])
  | .band d a b => do let x ← gr s.r a; let y ← gr s.r b; pure (d, x.and' y, false, [])
  | .bor d a b => do let x ← gr s.r a; let y ← gr s.r b; pure (d, x.or' y, false, [])
  | .bxor d a b => do let x ← gr s.r a; let y ← gr s.r b; pure (d, x.xor' y, false, [])
  | .neg d a => do let x ← gr s.r a; pure (d, T.sub' (.k 0) x, false, [])
  | .shl d a n => do let x ← gr s.r a; pure (d, x.shl' n, false, [])
  | .shr d a n => do let x ← gr s.r a; pure (d, x.shr' n, false, [])
  | .sar d a n => do let x ← gr s.r a; pure (d, x.sar' n, false, [])
  | .car d a => do let x ← gr s.r a; let p := x.sub' (.k 1); pure (d, .ld s.m p 8, true, [.rd p 8])
  | .cdr d a => do let x ← gr s.r a; let p := x.add' (.k 7); pure (d, .ld s.m p 8, true, [.rd p 8])
  | .objRef d o i => do
    let x ← gr s.r o; let p := x.add' (.k (UInt64.ofNat (8 * i + 7))); if i < 256 then pure (d, .ld s.m p 8, true, [.rd p 8]) else none
  | .aref d o i => do
    let x ← gr s.r o; let y ← gr s.r i; let p := (x.add' (y.shl' 2)).add' (.k 7); pure (d, .ld s.m p 8, false, [.rd p 8])
  | .load d a w => do let x ← gr s.r a; if w < 4 then pure (d, .ld s.m x (2 ^ w), true, [.rd x (2 ^ w)]) else none
  | .arrayLen d a => do
    let x ← gr s.r a; let p := x.sub' (.k 9)
    if d ≠ 19 ∧ d ≠ 17 ∧ a ≠ 17 ∧ gr s.r 19 = some (.k nilWord) then pure (d, .shl (.shr (.ld s.m p 8) 8) 1, false, [.rd p 8, .ob x]) else none
  | .objSubtag d a => do
    let x ← gr s.r a; let p := x.sub' (.k 9)
    if d ≠ 19 ∧ d ≠ 17 ∧ a ≠ 17 ∧ gr s.r 19 = some (.k nilWord) then pure (d, .shl (.and (.ld s.m p 8) (.k 0xFF)) 1, false, [.rd p 8, .ob x]) else none
  | .objTag d a => do let x ← gr s.r a; pure (d, (x.and' (.k 0xF)).shl' 1, false, [])
  | _ => none

/-- What a callee's variable `i` is: an argument, VA or VL; any other stays. -/
def Sy.arg (s : Sy) (n i : Nat) : Option T := if i < n ∨ i = 17 ∨ i = 18 then gr s.r i else some (.x i)
def Sy.args (s : Sy) (n : Nat) : List T := (List.range 19).map fun i => (s.arg n i).getD (.k 0)

/-- `e`, or what the hints say to call it. -/
def fixT (h : List (T × T)) (e : T) : T × List C :=
  match h.find? (fun p => p.1 == e) with
  | some p => (p.2, [.eq e p.2])
  | none => (e, [])

/-- A branch's way: computed if it can be, else the next answer of `or`. -/
def way (or : List Bool) (o : Op) (cmp : Bool) (a b : T) : Option (Bool × List C × List Bool) :=
  match a, b with
  | .k x, .k y => (ccOf o).map fun f => (f (ccV cmp x y), [], or)
  | _, _ => match or with
    | g :: or => some (g, [.jc o cmp a b g], or)
    | [] => none

def wayN (or : List Bool) (a b : T) : Option (Bool × List C × List Bool) :=
  match a, b with
  | .k x, .k y => some (x == y, [], or)
  | _, _ => match or with
    | g :: or => some (g, [.nl a b g], or)
    | [] => none

/-- One instruction, at `pc`: the next, the state then, what must be so, the answers left, the stack wanted. -/
def Sy.step (h : List (T × T)) (sum : Nat → Option Summ) (pc : Nat) (s : Sy) (or : List Bool) : Ins → Option (Nat × Sy × List C × List Bool × Nat)
  | .op (.cmp a b) => do let x ← gr s.r a; let y ← gr s.r b; if inReg a && inReg b then pure (pc + 1, { s with cc := some (true, x, y) }, [], or, 0) else none
  | .op (.test a b) => do let x ← gr s.r a; let y ← gr s.r b; if inReg a && inReg b then pure (pc + 1, { s with cc := some (false, x, y) }, [], or, 0) else none
  | .op (.cmpImm a i) => do let x ← gr s.r a; if inReg a then pure (pc + 1, { s with cc := some (true, x, .k (sx32 i)) }, [], or, 0) else none
  | .op (.testImm a i) => do let x ← gr s.r a; if inReg a then pure (pc + 1, { s with cc := some (false, x, .k (sx32 i)) }, [], or, 0) else none
  | .op (.store a v w) => do
    let x ← gr s.r a; let y ← gr s.r v
    if inReg a && inReg v && w < 4 then pure (pc + 1, { s with m := .wr s.m x y (2 ^ w) }, [.wr x (2 ^ w)], or, 0) else none
  | .op (.setcdr d v) => do
    let x ← gr s.r d; let y ← gr s.r v; let p := x.add' (.k 7)
    if inReg d && inReg v then pure (pc + 1, { s with m := .wr s.m p y 8, cc := none }, [.wr p 8, .st s.m p x y], or, 16) else none
  | .op (.aset o i v) => do
    let x ← gr s.r o; let j ← gr s.r i; let y ← gr s.r v; let p := (x.add' (j.shl' 2)).add' (.k 7)
    if inReg o && inReg i && inReg v then pure (pc + 1, { s with r := s.r.set 16 none, m := .wr s.m p y 8, cc := none }, [.wr p 8, .st s.m p x y], or, 16) else none
  | .op o => do
    let (d, e, keep, cs) ← s.val o
    if inReg d && (uses o).all inReg then
      let (e, cs') := fixT h e
      let r := s.r.set d (some e)
      pure (pc + 1, { s with r := if kO o 16 then r.set 16 none else r, cc := if keep then s.cc else none }, cs ++ cs', or, 0)
    else none
  | .br .br t => some (t, s, [], or, 0)
  | .br (.bnull r) t => do
    let x ← gr s.r r; let y ← gr s.r 19; let (g, cs, or) ← wayN or x y
    if inReg r then pure (if g then t else pc + 1, { s with cc := none }, cs, or, 0) else none
  | .br (.bnnull r) t => do
    let x ← gr s.r r; let y ← gr s.r 19; let (g, cs, or) ← wayN or x y
    if inReg r then pure (if g then pc + 1 else t, { s with cc := none }, cs, or, 0) else none
  | .br o t => do
    let (cmp, a, b) ← s.cc; let (g, cs, or) ← way or o cmp a b
    pure (if g then t else pc + 1, s, cs, or, 0)
  | .chk ck d a b => do
    let x ← gr s.r a; let y ← gr s.r b
    if inReg d && inReg a && inReg b then
      let e := match ck with | .add => x.add' y | .sub => x.sub' y | .mul => x.mul' y
      let (e, cs') := fixT h e
      let cs := match x, y with | .k u, .k v => if chkOv ck u v then [.nov ck x y] else [] | _, _ => [.nov ck x y]
      pure (pc + 1, { s with r := s.r.set d (some e), cc := none }, cs ++ cs', or, 0)
    else none
  | .fr (.push r) => if inReg r then some (pc + 1, { s with st := gr s.r r :: s.st }, [], or, 0) else none
  | .fr (.pop d) => match s.st with
    | x :: st => if inReg d then some (pc + 1, { s with r := s.r.set d x, st := st }, [], or, 0) else none
    | [] => none
  | .fr (.slotRef d i) => do let x ← gr s.sl i; if inReg d then pure (pc + 1, { s with r := s.r.set d (some x) }, [], or, 0) else none
  | .fr (.slotSet i r) => do
    if inReg r && i < s.sl.length then pure (pc + 1, { s with sl := s.sl.set i (gr s.r r) }, [], or, 0) else none
  | .fr (.enter np) => if np ≤ 4 ∧ np ≤ s.sl.length then some (pc + 1, s, [], or, 0) else none
  | .skip _ => some (pc + 1, s, [], or, 0)
  | .tls (.setNargs n) => if n < 256 then some (pc + 1, { s with na := some (.k (UInt64.ofNat n)) }, [], or, 0) else none
  | .tls (.setMv n) => if n < 256 then some (pc + 1, s, [], or, 0) else none
  | .tls (.getNargs d) => do
    let e ← s.na; if inReg d then pure (pc + 1, { s with r := (s.r.set 16 none).set d (some (e.shl' 1)), cc := none }, [], or, 0) else none
  | .tls (.cpuRef d off) =>
    let p := T.add' (.x gsV) (.k (UInt64.ofNat off))
    if inReg d && off < 65536 then some (pc + 1, { s with r := s.r.set d (some (.ld s.m p 8)) }, [.rd p 8], or, 0) else none
  | .tls (.load d a w) => do
    let x ← gr s.r a; let p := T.add' (.x fsV) x
    if inReg d && inReg a && w < 4 then pure (pc + 1, { s with r := s.r.set d (some (.ld s.m p (2 ^ w))) }, [.rd p (2 ^ w)], or, 0) else none
  | .tls (.store a v w) => do
    let x ← gr s.r a; let y ← gr s.r v; let p := T.add' (.x fsV) x
    if inReg a && inReg v && w < 4 then pure (pc + 1, { s with m := .wr s.m p y (2 ^ w) }, [.wr p (2 ^ w)], or, 0) else none
  | .call g => do
    let S ← sum g
    if S.n ≤ 4 ∧ s.na = some (.k (UInt64.ofNat S.na)) ∧ gr s.r 19 = some (.k nilWord) ∧ (List.range 19).all (fun i => (s.arg S.n i).isSome) then
      let l := s.args S.n
      let (e, cs') := fixT h (S.res.sub1 l s.m)
      pure (pc + 1, { s with r := [none, none, none, none, gr s.r 4, none, none, none, none, none, none, none, none, none, none, none, some e,
                                   gr s.r 17, gr s.r 18, gr s.r 19],
                             cc := none, na := none, m := S.m.sub1 l s.m }, S.cs.map (·.sub1 l s.m) ++ cs', or, 8 + S.need)
    else none
  | _ => none

/-- As far as it goes: where it stopped, the state there, what must be so, the stack wanted. `fuel` steps at most.
`n`: the frame's slots. -/
def Sy.run (h : List (T × T)) (sum : Nat → Option Summ) (F : Fn) : Nat → Nat → Sy → List Bool → Nat × Sy × List C × Nat
  | 0, pc, s, _ => (pc, s, [], frameBytes F.n + 8 + 8 * s.st.length + 40)
  | fuel + 1, pc, s, or =>
    let w := frameBytes F.n + 8 + 8 * s.st.length + 40
    match F.body[pc]?.bind (s.step h sum pc or) with
    | none => (pc, s, [], w)
    | some (pc', s', cs, or', nd) =>
      let (q, t, cs', w') := Sy.run h sum F fuel pc' s' or'
      (q, t, cs ++ cs', max (max w (if nd = 0 then 0 else frameBytes F.n + 8 * s.st.length + 40 + nd)) w')

/-- At a function's entry: `n` arguments, VA, VL, NIL; `k` in the nargs word. -/
def Sy.enter (F : Fn) (n : Nat) (k : Nat := n) : Sy where
  r := (List.range 20).map fun v => if v < n then some (.x v) else if v = 17 ∨ v = 18 then some (.x v) else if v = 19 then some (.k nilWord) else none
  sl := List.replicate F.n none
  st := []
  cc := none
  na := some (.k (UInt64.ofNat k))
  m := .mem 0

/-- The summary of a function, from its run to a `:ret`. -/
def Sy.summ (h : List (T × T)) (sum : Nat → Option Summ) (F : Fn) (n fuel : Nat) (or : List Bool) (k : Nat := n) : Option Summ :=
  let (pc, s, cs, w) := Sy.run h sum F fuel 0 (Sy.enter F n k) or
  match F.body[pc]?, gr s.r 16 with
  | some .ret, some e =>
    if n ≤ 4 ∧ gr s.r 17 = some (.x 17) ∧ gr s.r 18 = some (.x 18) ∧ gr s.r 19 = some (.k nilWord) then some ⟨n, e, s.m, cs, w, k⟩ else none
  | _, _ => none

end Mvmproof
