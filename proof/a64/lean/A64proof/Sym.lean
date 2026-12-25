import A64proof.Program

/-!
# Runs of bytecode with unknown operands

`run` follows a function's bytecode with expressions in place of words: `E.x i` is an unknown word, the rest is what the instructions make of
them.  A branch goes by a list of facts about the unknowns, given beforehand; `run` fails where it would need another.  What it asks for
besides, that some bytes are the program's or that an object may start somewhere, it writes down (`Ob`).  `Proofs/Sym.lean` says that a result
of `run` is a run (`Runs`) for all words with those facts.

It knows the few instructions that the arithmetic behind an overflow goes through, and only addresses that are an unknown and a constant.
-/
namespace A64proof
namespace Sym
open Mvmproof

inductive E
  | k (w : UInt64)
  | x (i : Nat)
  | add (a b : E)
  | sub (a b : E)
  | band (a b : E)
  | bor (a b : E)
  | bxor (a b : E)
  | shl (a : E) (n : Nat)
  | shr (a : E) (n : Nat)
  | sar (a : E) (n : Nat)
  /-- the product of two fixnums, as `mul` has it -/
  | mul (a b : E)
  /-- the low four bits, as a fixnum -/
  | tag (a : E)
  deriving DecidableEq, Repr, Inhabited

def E.ev (ρ : Nat → UInt64) : E → UInt64
  | .k w => w
  | .x i => ρ i
  | .add a b => a.ev ρ + b.ev ρ
  | .sub a b => a.ev ρ - b.ev ρ
  | .band a b => a.ev ρ &&& b.ev ρ
  | .bor a b => a.ev ρ ||| b.ev ρ
  | .bxor a b => a.ev ρ ^^^ b.ev ρ
  | .shl a n => shlW (a.ev ρ) n
  | .shr a n => shrW (a.ev ρ) n
  | .sar a n => sarW (a.ev ρ) n
  | .mul a b => mulW (a.ev ρ) (b.ev ρ)
  | .tag a => (a.ev ρ &&& 0xF) <<< 1

/-- `e + c` -/
def E.plus (e : E) (c : UInt64) : E :=
  match e with
  | .k w => .k (w + c)
  | .add a (.k w) => if w + c = 0 then a else .add a (.k (w + c))
  | e => if c = 0 then e else .add e (.k c)
def E.mkAdd (a b : E) : E :=
  match a, b with
  | a, .k c => a.plus c
  | .k c, b => b.plus c
  | a, b => .add a b
def E.mkSub (a b : E) : E :=
  match b with
  | .k c => a.plus (0 - c)
  | b => .sub a b
def E.mk2 (f : UInt64 → UInt64 → UInt64) (g : E → E → E) (a b : E) : E :=
  match a, b with
  | .k v, .k w => .k (f v w)
  | a, b => g a b
/-- A product; by 0 and by 1 it is no computation. -/
def E.mkMul (a b : E) : E := match a with
  | .k 0 => .k 0
  | .k 2 => b
  | _ => E.mk2 mulW .mul a b
def E.mk1 (f : UInt64 → UInt64) (g : E → E) (a : E) : E :=
  match a with
  | .k v => .k (f v)
  | a => g a

/-- An address: an expression and a constant. -/
def E.split (e : E) : E × UInt64 :=
  match e with
  | .k w => (.k 0, w)
  | .add a (.k w) => (a, w)
  | e => (e, 0)

/-- What a branch asks. -/
inductive C
  | eq (a b : E)
  | lt (a b : E)
  | le (a b : E)
  /-- the two have no bit in common -/
  | tz (a b : E)
  | tn (a b : E)
  | obj (a : E)
  /-- a cons, where `b` is NIL -/
  | cons (a b : E)
  /-- there are `n` bytes of room at VA (`x 17`), below VL, all below 2^63; VA is a multiple of 16, and neither T nor NIL (`x 19`) is an address in them -/
  | room (n : Nat)
  /-- a checked sum, difference or product overflows -/
  | aov (a b : E)
  | sov (a b : E)
  | mov (a b : E)
  deriving DecidableEq, Repr, Inhabited

def roomB (a l v : UInt64) (n : Nat) : Bool :=
  decide (a.toNat % 16 = 0 ∧ a.toNat + n < l.toNat ∧ l.toNat < 2 ^ 63 ∧ n ≤ (tWord - a).toNat ∧ n ≤ (v - a).toNat)

def C.ev (ρ : Nat → UInt64) : C → Bool
  | .eq a b => a.ev ρ == b.ev ρ
  | .lt a b => slt (a.ev ρ) (b.ev ρ)
  | .le a b => a.ev ρ == b.ev ρ || slt (a.ev ρ) (b.ev ρ)
  | .tz a b => a.ev ρ &&& b.ev ρ == 0
  | .tn a b => sgn (a.ev ρ &&& b.ev ρ)
  | .obj a => isObj (a.ev ρ)
  | .cons a b => isCons (a.ev ρ) (b.ev ρ)
  | .room n => roomB (ρ 17) (ρ 18) (ρ 19) n
  | .aov a b => addOv (a.ev ρ) (b.ev ρ)
  | .sov a b => subOv (a.ev ρ) (b.ev ρ)
  | .mov a b => mulOv (sarW (a.ev ρ) 1) (b.ev ρ)

def look (F : List (C × Bool)) (c : C) : Option Bool :=
  match F with
  | [] => none
  | (d, b) :: F => if d = c then some b else look F c

/-- The name a fact gives to a word: `x i = e`. -/
def nmL (F : List (C × Bool)) (e : E) : E :=
  match F with
  | [] => e
  | (.eq (.x i) d, true) :: F => if d = e then .x i else nmL F e
  | _ :: F => nmL F e
/-- Constants, unknowns and places in the heap need none. -/
def nm (F : List (C × Bool)) (e : E) : E :=
  match e with
  | .k _ | .x _ | .tag _ | .add (.x 17) (.k _) => e
  | e => nmL F e

/-- Bit 0, where that is known. -/
def bit0 (F : List (C × Bool)) : E → Option Bool
  | .k w => some (w &&& 1 != 0)
  | .add a b | .sub a b | .bxor a b => do some (xor (← bit0 F a) (← bit0 F b))
  | .bor a b => do some ((← bit0 F a) || (← bit0 F b))
  | .band a b => match bit0 F a, bit0 F b with
    | some x, some y => some (x && y)
    | some false, _ | _, some false => some false
    | _, _ => none
  | .shl _ n => if 0 < n then some false else none
  | .tag _ => some false
  | .mul _ b => if bit0 F b = some false then some false else none
  | e => (look F (.tz e (.k 1))).map (!·)

/-- The room there is, as far as a fact says. -/
def roomN : List (C × Bool) → Option Nat
  | [] => none
  | (.room n, true) :: _ => some n
  | _ :: F => roomN F

/-- How far from VA, for a place in the room. -/
def E.rm : E → Option UInt64
  | .add (.x i) (.k c) => if i = 17 then some c else none
  | _ => none
/-- The answers about a place in the room. -/
def C.inRoom (n : Nat) : C → Option Bool
  | .lt a b => if b = .x 18 then (if a = .x 17 then some true else a.rm.bind fun c => if c.toNat ≤ n then some true else none) else none
  | .obj a => a.rm.bind fun c => if c.toNat < n then some (c &&& 0xF == 9) else none
  | .cons a b => if b = .x 19 then a.rm.bind fun c => if c.toNat < n then some (c &&& 0xF == 1) else none else none
  | .eq (.tag a) (.k w) => a.rm.bind fun c => some ((c &&& 0xF) <<< 1 == w)
  | .eq a b => if b = .k tWord ∨ b = .x 19 then a.rm.bind fun c => if c.toNat < n then some false else none else none
  | _ => none

/-- An odd constant is no even word, and an even word has no object's tag. -/
def C.par (F : List (C × Bool)) : C → Option Bool
  | .eq (.tag a) (.k w) => if w &&& 2 ≠ 0 ∧ bit0 F a = some false then some false else none
  | .eq a (.k w) => if w &&& 1 ≠ 0 ∧ bit0 F a = some false then some false else none
  | _ => none

def C.dec0 (F : List (C × Bool)) (c : C) : Option Bool :=
  match c with
  | .eq (.k a) (.k b) => some (a == b)
  | .lt (.k a) (.k b) => some (slt a b)
  | .tz (.k a) (.k b) => some (a &&& b == 0)
  | .tn (.k a) (.k b) => some (sgn (a &&& b))
  | .obj (.k a) => some (isObj a)
  | .aov (.k a) (.k b) => some (addOv a b)
  | .sov (.k a) (.k b) => some (subOv a b)
  | .mov (.k a) (.k b) => some (mulOv (sarW a 1) b)
  | .lt (.band a (.k m)) (.k w) => if w = 0 ∧ sgn m = false then some false else look F (.lt (.band a (.k m)) (.k w))
  | .tz a b => if b = .k 1 ∧ bit0 F a = some false then some true else if (a = b ∨ b = .k 1) ∧ bit0 F a = some true then some false else look F (.tz a b)
  | c => look F c

def C.dec (F : List (C × Bool)) (c : C) : Option Bool :=
  match c.dec0 F with
  | some b => some b
  | none => match (roomN F).bind c.inRoom with
    | some b => some b
    | none => c.par F

/-- A write: `n` bytes of `v` at `b + o`. -/
structure W where
  b : E
  o : UInt64
  v : E
  n : Nat
  deriving DecidableEq, Repr, Inhabited

def mems (ρ : Nat → UInt64) (M : Nat → UInt8) : List W → Nat → UInt8
  | [] => M
  | w :: l => writeN (mems ρ M l) (w.b.ev ρ + w.o) (w.v.ev ρ) w.n

/-- `n` bytes at `o` and `n'` at `o'` have none in common. -/
def apart (o : UInt64) (n : Nat) (o' : UInt64) (n' : Nat) : Bool := n ≤ (o' - o).toNat && n' ≤ (o - o').toNat

/-- What has to hold besides the facts. -/
inductive Ob
  /-- `n` bytes at `b + o` are the program's -/
  | own (b : E) (o : UInt64) (n : Nat)
  /-- an object may start there -/
  | heap (a : E)
  /-- below 2^63 -/
  | low (a : E)
  /-- `n` bytes at `b + o` and `n'` at `b' + o'` have none in common -/
  | sep (b : E) (o : UInt64) (n : Nat) (b' : E) (o' : UInt64) (n' : Nat)
  /-- nobody asks the threads to stop, the word where that is asked is the program's, and none of these writes is there -/
  | quiet (l : List W)
  /-- there is one thread, or this is the main one: the shared-store guard lets any word go -/
  | lone
  deriving DecidableEq, Repr, Inhabited

/-- The unknown that is the thread's window, and the one that is the stop flag's word at the start. -/
def fsI : Nat := 100
def stI : Nat := 101

def Ob.holds (c : Env) (ρ : Nat → UInt64) : Ob → Prop
  | .own b o n => ∀ i : Nat, i < n → c.O (b.ev ρ + o + i.toUInt64)
  | .heap a => c.H (a.ev ρ) ∧ (a.ev ρ).toNat % 16 = 0
  | .low a => (a.ev ρ).toNat < 2 ^ 63
  | .sep b o n b' o' n' => ∀ i j : Nat, i < n → j < n' → b.ev ρ + o + i.toUInt64 ≠ b'.ev ρ + o' + j.toUInt64
  | .quiet l => ρ stI = 0 ∧ (∀ i : Nat, i < 4 → c.O (stopFlag + i.toUInt64)) ∧ ∀ w ∈ l, ∀ i j : Nat, i < 4 → j < w.n → stopFlag + i.toUInt64 ≠ w.b.ev ρ + w.o + j.toUInt64
  | .lone => readZ c.g thr 4 = 0 ∨ c.fs = 0

/-- What was written last at `b + o`, `n` bytes, and which places have to be apart for that. -/
def rd (l : List W) (b : E) (o : UInt64) (n : Nat) : Option (E × List Ob) :=
  match l with
  | [] => none
  | w :: l =>
    if w.b = b then (if w.o = o ∧ w.n = n then some (w.v, []) else if apart o n w.o w.n then rd l b o n else none)
    else (rd l b o n).map fun r => (r.1, .sep b o n w.b w.o w.n :: r.2)

structure Sy where
  /-- V0 to V19 as far as known -/
  reg : List (Option E)
  cc : Option (C × C)
  st : List (Option E)
  sl : List (Nat × Option E)
  mem : List W
  deriving DecidableEq, Repr, Inhabited

def Sy.get (s : Sy) (r : Nat) : Option E := (s.reg[r]?).join
/-- Vd gets `v`; the other name of its register is lost. -/
def Sy.set (s : Sy) (d : Nat) (v : Option E) : Sy := { s with reg := (s.reg.set (other d) none).set d v }
def slotOf (l : List (Nat × Option E)) (i : Nat) : Option E :=
  match l with
  | [] => none
  | (j, v) :: l => if j = i then v else slotOf l i

/-- The word at `b + o`, for an instruction that reads it. -/
def Sy.word (s : Sy) (a : E) : Option (E × List Ob) := do
  let (v, l) ← rd s.mem a.split.1 a.split.2 8
  some (v, .own a.split.1 a.split.2 8 :: l)

/-- The header's part that `obj-subtag` and `array-len` take. -/
def Sy.hdr (F : List (C × Bool)) (s : Sy) (r : Nat) (f : UInt64 → UInt64) : Option (E × List Ob) := do
  let e ← s.get r
  if ← (C.obj e).dec F then
    let (h, o) ← s.word (e.plus (0 - 9))
    match h with
    | .k w => some (.k (f w), o)
    | _ => none
  else some (.k 0, [])

/-- An instruction that puts one word in Vd: the word. -/
def val (F : List (C × Bool)) (s : Sy) : Op → Option (Nat × E × List Ob)
  | .li d w => some (d, .k w, [])
  | .add d a b => do some (d, (← s.get a).mkAdd (← s.get b), [])
  | .sub d a b => do some (d, (← s.get a).mkSub (← s.get b), [])
  | .band d a b => do some (d, E.mk2 (· &&& ·) .band (← s.get a) (← s.get b), [])
  | .bor d a b => do some (d, E.mk2 (· ||| ·) .bor (← s.get a) (← s.get b), [])
  | .bxor d a b => do some (d, E.mk2 (· ^^^ ·) .bxor (← s.get a) (← s.get b), [])
  | .shl d a n => do some (d, E.mk1 (shlW · n) (.shl · n) (← s.get a), [])
  | .shr d a n => do some (d, E.mk1 (shrW · n) (.shr · n) (← s.get a), [])
  | .sar d a n => do some (d, E.mk1 (sarW · n) (.sar · n) (← s.get a), [])
  | .neg d a => do some (d, (E.k 0).mkSub (← s.get a), [])
  | .inc d => do some (d, (← s.get d).plus 2, [])
  | .dec d => do some (d, (← s.get d).plus (0 - 2), [])
  | .car d a => do let (v, o) ← s.word ((← s.get a).plus (0 - 1)); some (d, v, o)
  | .cdr d a => do let (v, o) ← s.word ((← s.get a).plus 7); some (d, v, o)
  | .atom d a => do let n ← s.get 19; let c ← (C.cons (← s.get a) n).dec F; if d ≠ 19 then some (d, if c then n else .k tWord, []) else none
  | .objTag d a => do some (d, E.mk1 (fun w => (w &&& 0xF) <<< 1) .tag (← s.get a), [])
  | .consp d a => do let n ← s.get 19; let c ← (C.cons (← s.get a) n).dec F; if d ≠ 19 then some (d, if c then .k tWord else n, []) else none
  | .aref d a i => do
    match ← s.get i with
    | .k j => let (v, o) ← s.word ((← s.get a).plus ((j <<< 2) + 7)); some (d, v, o)
    | _ => none
  | .objRef d a i => do let (v, o) ← s.word ((← s.get a).plus (UInt64.ofNat (8 * i + 7))); if i < 256 then some (d, v, o) else none
  | .objSubtag d a => do let (v, o) ← s.hdr F a (fun h => (h &&& 0xFF) <<< 1); some (d, v, o)
  | .arrayLen d a => do let (v, o) ← s.hdr F a (fun h => (h >>> 8) <<< 1); some (d, v, o)
  | _ => none

/-- The word a tagged store puts somewhere is no pointer: the shared-store guard lets it go. -/
def plainW (F : List (C × Bool)) (v : E) : Option Unit :=
  if bit0 F v = some false then some () else do
    if ← (C.eq (E.mk2 (· &&& ·) .band v (.k 5)) (.k 1)).dec F then none else some ()

/-- What is asked for a store of `v`. -/
def goes (F : List (C × Bool)) (v : E) : List Ob := match plainW F v with | some _ => [] | none => [.lone]

def zeros (b : E) (o : UInt64) : Nat → List W
  | 0 => []
  | n + 1 => ⟨b, o + UInt64.ofNat (8 * n), .k 0, 8⟩ :: zeros b o n

/-- An instruction that is no branch. -/
def op (F : List (C × Bool)) (s : Sy) (o : Op) : Option (Sy × List Ob) :=
  match o with
  | .mov d a => if d < 20 ∧ a < 20 then
      some (if a = other d then { s with reg := s.reg.set d (s.get a) } else s.set d (s.get a), []) else none
  | .cmp a b => do some ({ s with cc := some (.eq (← s.get a) (← s.get b), .lt (← s.get a) (← s.get b)) }, [])
  | .cmpImm a w => do some ({ s with cc := some (.eq (← s.get a) (.k (sx32 w)), .lt (← s.get a) (.k (sx32 w))) }, [])
  | .test a b => do some ({ s with cc := some (.tz (← s.get a) (← s.get b), .tn (← s.get a) (← s.get b)) }, [])
  | .testImm a w => do some ({ s with cc := some (.tz (← s.get a) (.k (sx32 w)), .tn (← s.get a) (.k (sx32 w))) }, [])
  | .gcCheckN n w => do
    let a ← s.get 17; let l ← s.get 18
    if 0 < n ∧ n < 2 ^ 31 then
      if ← (C.lt (a.plus (UInt64.ofNat n)) l).dec F then some ({ s with cc := none }, [.low (a.plus (UInt64.ofNat n)), .low l]) else none
    else none
  | .gcCheck => do
    let a ← s.get 17; let l ← s.get 18
    if ← (C.lt a l).dec F then some ({ s with cc := none }, [.low a, .low l]) else none
  | .gcCheckR r kind _ => do
    let a ← s.get 17; let l ← s.get 18
    match ← s.get r with
    | .k c =>
      if kind < 2 ∧ c.toNat < 2 ^ 63 then
        let e := a.plus ((if kind = 0 then c <<< 3 else sarW c 1) + 32)
        if ← (C.lt e l).dec F then some ({ s with cc := none }, [.low e, .low l]) else none
      else none
    | _ => none
  | .cons d x y => do
    let a ← s.get 17; let v ← s.get x; let w ← s.get y
    if d < 16 then
      let p := a.split
      some ({ (s.set d (some (a.plus 1))).set 17 (some (a.plus 16)) with
        cc := none, mem := ⟨p.1, p.2 + 8, w, 8⟩ :: ⟨p.1, p.2, v, 8⟩ :: s.mem }, [.heap a, .own p.1 p.2 16])
    else none
  | .allocVec .array d r => do
    let a ← s.get 17
    match ← s.get r with
    | .k c =>
      let n := c.toNat
      if d < 16 ∧ n < 256 then
        let p := a.split
        some ({ (s.set d (some (a.plus 9))).set 17 (some (a.plus (UInt64.ofNat (objSize n)))) with
          cc := none, mem := zeros p.1 (p.2 + 8) (n + 1) ++ ⟨p.1, p.2, .k (objHeader n 0x32), 8⟩ :: s.mem }, [.heap a, .own p.1 p.2 (objSize n), .low a])
      else none
    | _ => none
  | .allocObj d n t => do
    let a ← s.get 17
    if d < 16 ∧ n < 65536 ∧ t < 256 then
      let p := a.split
      some ({ (s.set d (some (a.plus 9))).set 17 (some (a.plus (UInt64.ofNat (objSize n)))) with
        cc := none, mem := zeros p.1 (p.2 + 8) (n + 1) ++ ⟨p.1, p.2, .k (objHeader n t), 8⟩ :: s.mem }, [.heap a, .own p.1 p.2 (objSize n)])
    else none
  | .aset a i r => do
    let o ← s.get a; let j ← s.get i; let v ← s.get r
    match j with
    | .k j => let p := (o.plus ((j <<< 2) + 7)).split
              some ({ s with cc := none, mem := ⟨p.1, p.2, v, 8⟩ :: s.mem }, .own p.1 p.2 8 :: goes F v)
    | _ => none
  | .objSet a i r => do
    let o ← s.get a; let v ← s.get r
    let p := (o.plus (UInt64.ofNat (8 * i + 7))).split
    if i < 256 then some ({ s with cc := none, mem := ⟨p.1, p.2, v, 8⟩ :: s.mem }, .own p.1 p.2 8 :: goes F v) else none
  | o => do
    let (d, v, obs) ← val F s o
    if d < 20 then some ({ s.set d (some (nm F v)) with cc := match o with | .li .. | .objRef .. | .car .. | .cdr .. => s.cc | _ => none }, obs) else none

/-- Whether a branch jumps, and the state then. -/
def br (F : List (C × Bool)) (s : Sy) : Op → Option (Bool × Sy)
  | .br => some (true, s)
  | .beq => do let c ← s.cc; some (← c.1.dec F, s)
  | .bne => do let c ← s.cc; some (!(← c.1.dec F), s)
  | .blt => do let c ← s.cc; some (← c.2.dec F, s)
  | .bge => do let c ← s.cc; some (!(← c.2.dec F), s)
  | .ble => do
    let c ← s.cc
    match c with
    | (.eq a b, .lt a' b') => if a' = a ∧ b' = b then (match look F (.le a b) with | some r => some (r, s) | none => do some ((← c.1.dec F) || (← c.2.dec F), s)) else none
    | _ => do some ((← c.1.dec F) || (← c.2.dec F), s)
  | .bgt => do
    let c ← s.cc
    match c with
    | (.eq a b, .lt a' b') => if a' = a ∧ b' = b then (match look F (.le a b) with | some r => some (!r, s) | none => do some (!(← c.1.dec F) && !(← c.2.dec F), s)) else none
    | _ => do some (!(← c.1.dec F) && !(← c.2.dec F), s)
  | .bnull r => do some (← (C.eq (← s.get r) (← s.get 19)).dec F, { s with cc := none })
  | .bnnull r => do some (!(← (C.eq (← s.get r) (← s.get 19)).dec F), { s with cc := none })
  | _ => none

def frm (n : Nat) (s : Sy) : FOp → Option Sy
  | .push r => if r < 20 then some { s with st := s.get r :: s.st } else none
  | .pop d => match s.st with
    | [] => none
    | v :: l => if d < 20 then some { s.set d v with st := l } else none
  | .slotRef d i => match slotOf s.sl i with
    | some v => if d < 20 ∧ i < n then some (s.set d (some v)) else none
    | none => none
  | .slotSet i r => if i < n ∧ r < 20 then some { s with sl := (i, s.get r) :: s.sl } else none
  | .enter np => if np ≤ 4 ∧ np ≤ n then some s else none
  | _ => none

def ext (F : List (C × Bool)) (s : Sy) : XOp → Option (Sy × List Ob)
  | .skip _ => some (s, [])
  | .poll off _ => if r19' off then some ({ s with cc := none }, [.quiet s.mem]) else none
  | .tls (.setNargs n) => if n < 256 then some ({ s with mem := ⟨.x fsI, nargsA, .k (UInt64.ofNat n), 4⟩ :: s.mem }, [.own (.x fsI) nargsA 4]) else none
  | .tls (.setMv n) => if n < 256 then some ({ s with mem := ⟨.x fsI, mvA, .k (UInt64.ofNat (2 * n)), 8⟩ :: s.mem }, [.own (.x fsI) mvA 8]) else none
  | .tls (.getNargs d) => match rd s.mem (.x fsI) nargsA 4 with
    | some (.k w, l) => if d < 20 ∧ w.toNat < 2 ^ 32 then some ({ s.set d (some (.k (w <<< 1))) with cc := none }, .own (.x fsI) nargsA 4 :: l) else none
    | _ => none
  | .tls (.load d a 3) => match s.get a with
    | some (.k w) => do
      let (v, l) ← rd s.mem (.x fsI) w 8
      if d < 20 then some (s.set d (some v), .own (.x fsI) w 8 :: l) else none
    | _ => none
  | .tls (.store a v 3) => match s.get a with
    | some (.k w) => do some ({ s with mem := ⟨.x fsI, w, ← s.get v, 8⟩ :: s.mem }, [.own (.x fsI) w 8])
    | _ => none
  | .chk sub d a b off => do
    let x ← s.get a; let y ← s.get b
    if ← (if sub then C.sov x y else C.aov x y).dec F then none else
    if d < 20 ∧ r19' off then some ({ s.set d (some (nm F (if sub then x.mkSub y else x.mkAdd y))) with cc := none }, []) else none
  | .mulc d a b off => do
    let x ← s.get a; let y ← s.get b
    if ← (C.mov x y).dec F then none else
    if d < 20 ∧ r19' off then some ({ s.set d (some (nm F (x.mkMul y))) with cc := none }, []) else none
  | .arith .mul d a b => do
    let x ← s.get a; let y ← s.get b
    if d < 20 then some ({ s.set d (some (nm F (x.mkMul y))) with cc := none }, []) else none
  | .logi k d a w => do
    let e ← s.get a
    if d < 20 then some ({ s.set d (some (nm F (match k with | .and => E.mk2 (· &&& ·) .band e (.k w) | .or => E.mk2 (· ||| ·) .bor e (.k w) | .xor => E.mk2 (· ^^^ ·) .bxor e (.k w)))) with cc := none }, []) else none
  | .addi d a k => do
    let e ← s.get a
    if d < 20 then some ({ s.set d (some (nm F (e.plus (UInt64.ofInt k)))) with cc := none }, []) else none
  | _ => none

/-- What a callee finds, and the caller's state after the call. -/
def Sy.goIn (s : Sy) : Sy := ⟨(List.range 20).map fun r => if 9 ≤ r ∧ r ≤ 15 then none else s.get r, none, [], [], s.mem⟩
def Sy.back (s t : Sy) : Sy := { s with reg := (List.range 20).map fun r => if 4 ≤ r ∧ r ≤ 15 then s.get r else if 16 ≤ r then t.get r else none, cc := none, mem := t.mem }

/-- The instructions a run goes by: for each function its number, its slots, and those of its instructions, each with its place.  They are in short pieces, each with the
last place in it: the kernel evaluates `run` in a proof, and a walk along a long list is what takes its time. -/
abbrev Tbl := List (Nat × Nat × List (Nat × List (Nat × Ins)))

def insP (l : List (Nat × Ins)) (pc : Nat) : Option Ins :=
  match l with
  | [] => none
  | (q, i) :: l => match Nat.beq q pc with | true => some i | false => insP l pc
def ins (l : List (Nat × List (Nat × Ins))) (pc : Nat) : Option Ins :=
  match l with
  | [] => none
  | (q, p) :: l => match Nat.ble pc q with | true => insP p pc | false => ins l pc
def Tbl.at (T : Tbl) (f pc : Nat) : Option (Nat × Ins) :=
  match T with
  | [] => none
  | (g, n, l) :: T => match Nat.beq g f with | true => (ins l pc).map ((n, ·)) | false => Tbl.at T f pc

/-- A checked difference that overflows, the program's function `G` behind it: where the result goes, that function, and what it finds. -/
def over (F : List (C × Bool)) (G : Option Nat) (s : Sy) : XOp → Option (Nat × Nat × Sy)
  | .chk true d a b off => do
    let g ← G
    let x ← s.get a; let y ← s.get b
    if (← (C.sov x y).dec F) && (d < 20 ∧ r19' off) then
      some (d, g, ⟨(List.range 20).map fun r => if r = 0 then some x else if r = 1 then some y else if 9 ≤ r ∧ r ≤ 16 then none else s.get r, none, [], [], ⟨.x fsI, nargsA, .k 2, 4⟩ :: s.mem⟩)
    else none
  | _ => none
/-- After it: its result is in Vd, V0-VR are as they were. -/
def Sy.got (s t : Sy) (d : Nat) : Sy := { s with reg := (List.range 20).map fun r => if r ≤ 16 then s.get r else t.get r, cc := none, mem := t.mem }.set d (t.get 16)

/-- From instruction `pc` of function `f` to its return: the state then, what has to hold, and the stack it needs.  `G`: the function behind a checked difference, when a run may
go through it. -/
def run (T : Tbl) (F : List (C × Bool)) (G : Option Nat) : Nat → Nat → Nat → Sy → Option (Sy × List Ob × Nat)
  | 0, _, _, _ => none
  | fuel + 1, f, pc, s =>
    match T.at f pc with
    | none => none
    | some (n, i) =>
      let fr := 112 + localsOf n + 16 * s.st.length
      let on := fun (obs : List Ob) (pc : Nat) (s : Sy) => match run T F G fuel f pc s with
        | some (r, obs', z) => some (r, obs ++ obs', max (fr + 16) z)
        | none => none
      match i with
      | .op o => match op F s o with
        | some (s', obs) => on obs (pc + 1) s'
        | none => none
      | .br o t => match br F s o with
        | some (true, s') => on [] t s'
        | some (false, s') => on [] (pc + 1) s'
        | none => none
      | .bchk x d a _ => match s.get x, val F s (.arrayLen d a) with
        | some (.k i), some (_, .k l, obs) => if x < 20 ∧ x ≠ d ∧ x ≠ other d ∧ d < 20 ∧ a < 20 ∧ oob i l = false then on obs (pc + 1) { s.set d (some (.k l)) with cc := none } else none
        | _, _ => none
      | .fr o => match frm n s o with
        | some s' => on [] (pc + 1) s'
        | none => none
      | .x o => match ext F s o with
        | some (s', obs) => on obs (pc + 1) s'
        | none => match over F G s o with
          | some (d, g, s1) => match run T F G fuel g 0 s1 with
            | some (t, obs, z) => match t.get 16, on (.own (.x fsI) nargsA 4 :: obs) (pc + 1) (s.got t d) with
              | some _, some (r, obs', z') => some (r, obs', max (fr + 32 + max z 16) z')
              | _, _ => none
            | none => none
          | none => none
      | .call g => match run T F G fuel g 0 s.goIn with
        | some (t, obs, z) => match on obs (pc + 1) (s.back t) with
          | some (r, obs', z') => some (r, obs', max (fr + z) z')
          | none => none
        | none => none
      | .ret => some (s, [], fr + 16)
      | _ => none

end Sym
end A64proof
