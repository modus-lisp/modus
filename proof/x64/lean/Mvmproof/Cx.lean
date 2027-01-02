import Mvmproof.X64
import Lean.ToExpr
import Lean.Elab.Tactic

/-!
# Running machine code on symbols

`Sym.lean` runs the spec's instructions on expressions; this runs the machine's.  It is for code the translator does not make from bytecode: the
collector (`emit-gc-trampoline`).  `Cs` is the machine: registers, the words pushed, what the flags come from, memory off the stack, each an
expression (`Ex`).  `Cs.run` follows a routine from an offset on and says what must be so for a run to go that way (`Cn`).  All of it is data;
`Proofs/Cx.lean` proves that the machine goes the way it says.
-/
namespace Mvmproof

/-- A word, or a memory. -/
inductive Ex
  /-- a word of the proof's.  41 is the FS base, 4 the stack's top, 4096 + `n` the address of the routine's offset `n` -/
  | x (i : Nat)
  | k (w : UInt64)
  /-- the GS base -/
  | gs
  | add (a b : Ex) | sub (a b : Ex) | and (a b : Ex) | or (a b : Ex) | xor (a b : Ex)
  | shl (a : Ex) (n : Nat) | shr (a : Ex) (n : Nat) | sar (a : Ex) (n : Nat)
  /-- `a` with bit `i` (mod 64) set -/
  | bts (a i : Ex)
  /-- the `n` bytes at `a` in memory `m` -/
  | ld (m a : Ex) (n : Nat)
  /-- a memory of the proof's -/
  | mem (i : Nat)
  /-- `m` with the low `n` bytes of `v` at `a` -/
  | wr (m a v : Ex) (n : Nat)
  /-- `m` with `n` words copied from `s` up to `d` up, one after the other -/
  | cp (m d s n : Ex)
  /-- `m` with the word `v` `n` times from `a` up -/
  | fl (m a v n : Ex)
  /-- `m` with the low byte of `v` `n` times from `a` up -/
  | fb (m a v n : Ex)
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

structure Vl where
  x : Nat → UInt64
  m : Nat → (Nat → UInt8)
  /-- GS base, the vector registers and the registers from R15 on, which this code leaves alone -/
  z : UInt64 × (Nat → XV) × (Nat → UInt64)

def Ex.ev (ρ : Vl) : Ex → UInt64 × (Nat → UInt8)
  | .x i => (ρ.x i, fun _ => 0)
  | .k w => (w, fun _ => 0)
  | .gs => (ρ.z.1, fun _ => 0)
  | .add a b => ((a.ev ρ).1 + (b.ev ρ).1, fun _ => 0)
  | .sub a b => ((a.ev ρ).1 - (b.ev ρ).1, fun _ => 0)
  | .and a b => ((a.ev ρ).1 &&& (b.ev ρ).1, fun _ => 0)
  | .or a b => ((a.ev ρ).1 ||| (b.ev ρ).1, fun _ => 0)
  | .xor a b => ((a.ev ρ).1 ^^^ (b.ev ρ).1, fun _ => 0)
  | .shl a n => ((a.ev ρ).1 <<< (UInt64.ofNat n &&& 63), fun _ => 0)
  | .shr a n => ((a.ev ρ).1 >>> (UInt64.ofNat n &&& 63), fun _ => 0)
  | .sar a n => (Sh.val .sar (a.ev ρ).1 (UInt64.ofNat n), fun _ => 0)
  | .bts a i => ((a.ev ρ).1 ||| 1 <<< ((i.ev ρ).1 &&& 63), fun _ => 0)
  | .ld m a n => (readZ (m.ev ρ).2 (a.ev ρ).1 n, fun _ => 0)
  | .mem i => (0, ρ.m i)
  | .wr m a v n => (0, writeN (m.ev ρ).2 (a.ev ρ).1 (v.ev ρ).1 n)
  | .cp m d s n => (0, movsqUp (m.ev ρ).2 (d.ev ρ).1 (s.ev ρ).1 (n.ev ρ).1.toNat)
  | .fl m a v n => (0, stosUp (m.ev ρ).2 (a.ev ρ).1 (v.ev ρ).1 8 (n.ev ρ).1.toNat)
  | .fb m a v n => (0, stosUp (m.ev ρ).2 (a.ev ρ).1 (v.ev ρ).1 1 (n.ev ρ).1.toNat)

/-- The word, the memory. -/
def Ex.w (ρ : Vl) (t : Ex) : UInt64 := (t.ev ρ).1
def Ex.mm (ρ : Vl) (t : Ex) : Nat → UInt8 := (t.ev ρ).2

/-- Sums keep one constant, on the right. -/
def Ex.add' : Ex → Ex → Ex
  | .k a, .k b => .k (a + b)
  | .add a (.k c), .k b => if c + b = 0 then a else .add a (.k (c + b))
  | a, .k b => if b = 0 then a else .add a (.k b)
  | a, b => .add a b
def Ex.sub' : Ex → Ex → Ex | a, .k b => a.add' (.k (0 - b)) | a, b => .sub a b
def Ex.and' : Ex → Ex → Ex | .k a, .k b => .k (a &&& b) | a, b => .and a b
def Ex.or' : Ex → Ex → Ex | .k a, .k b => .k (a ||| b) | a, b => .or a b
def Ex.xor' (a b : Ex) : Ex := if a = b then .k 0 else match a, b with | .k a, .k b => .k (a ^^^ b) | a, b => .xor a b

/-- What a branch asks. -/
inductive Qn
  | eq (a b : Ex)
  | lt (a b : Ex)
  | le (a b : Ex)
  /-- signed -/
  | sl (a b : Ex)
  /-- bit `i` (mod 64) of `a` -/
  | bit (a i : Ex)
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

def Qn.val (ρ : Vl) : Qn → Bool
  | .eq a b => a.w ρ == b.w ρ
  | .lt a b => decide (a.w ρ < b.w ρ)
  | .le a b => decide (a.w ρ ≤ b.w ρ)
  | .sl a b => slt (a.w ρ) (b.w ρ)
  | .bit a i => (a.w ρ >>> (i.w ρ &&& 63)) &&& 1 == 1

/-- Two constants are compared; nothing is below 0. -/
def Qn.now : Qn → Option Bool
  | .eq (.k a) (.k b) => some (a == b)
  | .lt (.k a) (.k b) => some (decide (a < b))
  | .le (.k a) (.k b) => some (decide (a ≤ b))
  | .sl (.k a) (.k b) => some (slt a b)
  | .lt _ (.k 0) => some false
  | _ => none

/-- What the flags come from. -/
inductive Fg
  /-- a `sub` or `cmp` of the two -/
  | cmp (a b : Ex)
  /-- an `and` or `test`: its result -/
  | res (a : Ex)
  /-- CF is this bit -/
  | bit (a i : Ex)
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- The question a condition is, and the answer for which it holds. -/
def Fg.ask : Fg → Cc → Option (Qn × Bool)
  | .cmp a b, .e => some (.eq a b, true) | .cmp a b, .ne => some (.eq a b, false)
  | .cmp a b, .b => some (.lt a b, true) | .cmp a b, .ae => some (.lt a b, false)
  | .cmp a b, .be => some (.le a b, true) | .cmp a b, .a => some (.le a b, false)
  | .cmp a b, .l => some (.sl a b, true) | .cmp a b, .ge => some (.sl a b, false)
  | .cmp a b, .le => some (.sl b a, false) | .cmp a b, .g => some (.sl b a, true)
  | .res a, .e => some (.eq a (.k 0), true) | .res a, .ne => some (.eq a (.k 0), false)
  | .bit a i, .b => some (.bit a i, true) | .bit a i, .ae => some (.bit a i, false)
  | _, _ => none

/-- What must be so. -/
inductive Cn
  /-- the question has this answer -/
  | q (a : Qn) (b : Bool)
  /-- the `n` bytes at `a`, which are read, are not among the stack's -/
  | off (a : Ex) (n : Nat)
  /-- the `n` bytes at `a`, which are written (or read and written) -/
  | offw (a : Ex) (n : Nat)
  /-- the word at `a`, which is `y`, is compared with 0 -/
  | offz (a y : Ex)
  /-- nor are the `n` words -/
  | offs (a n : Ex)
  /-- nor are the `n` bytes -/
  | offb (a n : Ex)
  /-- the `n` bytes at `a` and the `m` bytes at `b` are apart -/
  | dj (a : Ex) (n : Nat) (b : Ex) (m : Nat)
  /-- the `n` bytes at `a` and the `m` words at `b` are apart -/
  | djs (a : Ex) (n : Nat) (b m : Ex)
  /-- the `n` bytes at `a` and the `m` bytes at `b` are apart -/
  | djb (a : Ex) (n : Nat) (b m : Ex)
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- The words `a` and `b` are apart: known, if they are two distances from one place. -/
def Ex.apart : Ex → Ex → Bool
  | .add a (.k c), .add b (.k d) => a == b && far c d
  | .add a (.k c), b => a == b && far c 0
  | a, .add b (.k d) => a == b && far 0 d
  | .k c, .k d => far c d
  | _, _ => false
where far (c d : UInt64) : Bool := decide (8 ≤ (d - c).toNat ∧ 8 ≤ (c - d).toNat)

/-- The `n` bytes at `a`, 8 or fewer, and what must be so for them to be that: the last word written there, or what was there before writes elsewhere. -/
def Ex.look (a : Ex) (m : Ex) (n : Nat := 8) : Ex × List Cn := match m with
  | .wr m b v 8 => if a = b ∧ n = 8 then (v, []) else
      let (e, cs) := Ex.look a m n
      (e, if a.apart b then cs else .dj a n b 8 :: cs)
  | .cp m d _ c => let (e, cs) := Ex.look a m n; (e, .djs a n d c :: cs)
  | .fl m d _ c => let (e, cs) := Ex.look a m n; (e, .djs a n d c :: cs)
  | .fb m d _ c => let (e, cs) := Ex.look a m n; (e, .djb a n d c :: cs)
  | m => (.ld m a n, [])

/-- The machine: registers (4's entry means nothing), the words pushed, the flags, memory. -/
structure Cs where
  r : List Ex
  st : List Ex := []
  fl : Option Fg := none
  m : Ex := .mem 0
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

def Cs.g (s : Cs) (i : Nat) : Ex := s.r.getD i (.k 0)
def Cs.set (s : Cs) (i : Nat) (e : Ex) : Cs := { s with r := s.r.set i e }

/-- A register an instruction may name: not RSP, and not R15, which this code does not use. -/
abbrev Rg (d : Nat) : Prop := d < 15 ∧ d ≠ 4

/-- The register file at a routine's start: each its own variable. -/
def Cs.init : Cs := ⟨(List.range 16).map .x, [], none, .mem 0⟩

def Mo.ex (a : Mo) (s : Cs) : Option Ex :=
  if ¬ (a.b.all (fun b => decide (Rg b)) ∧ a.i.all fun p => decide (Rg p.1 ∧ p.2 < 64)) then none else
    let b : Ex := match a.b with | some b => s.g b | none => .k 0
    let e : Ex := match a.i with | some (i, n) => b.add' (.shl (s.g i) n) | none => b
    let e := e.add' (.k a.d)
    some (if a.fs then Ex.add' (.x 41) e else e)

/-- One of the collector's forms. -/
def Cs.gi (s : Cs) : GI → Option (Cs × List Cn)
  -- only ZF is known
  | .testI32 d i => if ¬ Rg d then none else some ({ s with fl := some (.res ((s.g d).and' (.k i.toUInt64))) }, [])
  | .load n d a => if ¬ (Rg d ∧ (n = 8 ∨ n = 4)) then none else do
      let a ← a.ex s; let (y, cs) := a.look s.m n
      pure (s.set d y, .off a n :: cs)
  | .cld => some (s, [])
  | .aluR .cmp d a => if ¬ Rg d then none else do
      let a ← a.ex s; let (y, cs) := a.look s.m
      pure ({ s with fl := some (.cmp (s.g d) y) }, .off a 8 :: cs)
  | .cmpI a i => do
      let a ← a.ex s; let (y, cs) := a.look s.m
      pure ({ s with fl := some (.cmp y (.k i)) }, .off a 8 :: cs)
  | .bt a b => if ¬ Rg b then none else do
      let a ← a.ex s; let a := a.add' (.shl (.sar (s.g b) 6) 3); let (y, cs) := a.look s.m
      pure ({ s with fl := some (.bit y (s.g b)) }, .off a 8 :: cs)
  | .incM a => do
      let a ← a.ex s; let (y, cs) := a.look s.m
      pure ({ s with fl := none, m := .wr s.m a (y.add' (.k 1)) 8 }, .offw a 8 :: cs)
  | .decM a => do
      let a ← a.ex s; let (y, cs) := a.look s.m
      pure ({ s with fl := none, m := .wr s.m a (y.sub' (.k 1)) 8 }, .offw a 8 :: cs)
  | .rmw .add a b => if ¬ Rg b then none else do
      let a ← a.ex s; let (y, cs) := a.look s.m
      pure ({ s with fl := none, m := .wr s.m a (y.add' (s.g b)) 8 }, .offw a 8 :: cs)
  | .rmw .sub a b => if ¬ Rg b then none else do
      let a ← a.ex s; let (y, cs) := a.look s.m
      pure ({ s with fl := none, m := .wr s.m a (y.sub' (s.g b)) 8 }, .offw a 8 :: cs)
  | .store w a b => if ¬ (Rg b ∧ w = 8) then none else do
      let a ← a.ex s
      pure ({ s with m := .wr s.m a (s.g b) 8 }, [.offw a 8])
  -- the word is what RAX is: the other way is not followed
  | .cmpxchg a b => if ¬ Rg b then none else do
      let a ← a.ex s; let (y, cs) := a.look s.m
      pure ({ s with fl := some (.cmp (s.g 0) y), m := .wr s.m a (s.g b) 8 }, .offw a 8 :: .q (.eq (s.g 0) y) true :: cs)
  | .movsq =>
      let d := s.g 7; let c := s.g 6; let n := s.g 1
      some ({ ((s.set 6 (c.add' (.shl n 3))).set 7 (d.add' (.shl n 3))).set 1 (.k 0) with m := .cp s.m d c n }, [.offs d n, .offs c n])
  | _ => none

/-- One instruction that only goes on to the next.  At most `cap` words are pushed. -/
def Cs.ins (cap : Nat) (s : Cs) : Instr → Option (Cs × List Cn)
  | .movRR d b => if ¬ (Rg d ∧ b < 16) then none else some (s.set d (if b = 4 then Ex.add' (.x 4) (.k (0 - UInt64.ofNat (8 * s.st.length))) else s.g b), [])
  | .movImm d w | .movImm32 d w => if ¬ Rg d then none else some (s.set d (.k w), [])
  | .movImmZ d w => if ¬ Rg d then none else some (s.set d (.k w.toUInt64), [])
  | .load d b o => if ¬ (Rg d ∧ b < 16) then none else
      if b = 4 then (if o.toNat % 8 = 0 then (s.st[o.toNat / 8]?).map fun e => (s.set d e, []) else none) else
      let a := (s.g b).add' (.k o)
      let (e, cs) := a.look s.m
      some (s.set d e, .off a 8 :: cs)
  | .loadAbs d a => if ¬ Rg d then none else
      let (e, cs) := (Ex.k a).look s.m
      some (s.set d e, .off (.k a) 8 :: cs)
  | .loadFsAbs d a => if ¬ Rg d then none else
      let a := Ex.add' (.x 41) (.k a)
      let (e, cs) := a.look s.m
      some (s.set d e, .off a 8 :: cs)
  | .loadGsAbs d a => if ¬ Rg d then none else
      let a := Ex.add' .gs (.k a)
      let (e, cs) := a.look s.m
      some (s.set d e, .off a 8 :: cs)
  | .store b o v => if b = 4 then (if ¬ (o = 0 ∧ Rg v) then none else match s.st with
      | _ :: st => some ({ s with st := s.g v :: st }, [])
      | [] => none) else if ¬ (Rg b ∧ Rg v) then none else
      let a := (s.g b).add' (.k o)
      some ({ s with m := .wr s.m a (s.g v) 8 }, [.offw a 8])
  | .storeI b o v => if ¬ Rg b then none else
      let a := (s.g b).add' (.k o)
      some ({ s with m := .wr s.m a (.k v) 8 }, [.offw a 8])
  | .storeAbsI a v => some ({ s with m := .wr s.m (.k a) (.k v) 8 }, [.offw (.k a) 8])
  | .storeFs w a v => if w ≠ 8 then none else let a := Ex.add' (.x 41) (.k a); some ({ s with m := .wr s.m a (.k v) 8 }, [.offw a 8])
  | .storeFsAbs a b => if ¬ Rg b then none else let a := Ex.add' (.x 41) (.k a); some ({ s with m := .wr s.m a (s.g b) 8 }, [.offw a 8])
  | .mfence => some (s, [])
  -- a register cleared
  | .xor32 d b => if ¬ (Rg d ∧ b = d) then none else some ({ s.set d (.k 0) with fl := none }, [])
  | .alu op d b => if ¬ (Rg d ∧ Rg b) then none else
      let x := s.g d; let y := s.g b
      match op with
      | .add => some ({ s.set d (x.add' y) with fl := none }, [])
      | .sub => some ({ s.set d (x.sub' y) with fl := some (.cmp x y) }, [])
      | .cmp => some ({ s with fl := some (.cmp x y) }, [])
      | .and => some ({ s.set d (x.and' y) with fl := some (.res (x.and' y)) }, [])
      | .or => some ({ s.set d (x.or' y) with fl := none }, [])
      | .xor => some ({ s.set d (x.xor' y) with fl := none }, [])
  | .aluImm op d w => if d = 4 then (if ¬ (op = .add ∧ (w = 16 ∨ w = 8)) then none else match s.st with
      | _ :: st => if w = 8 then some ({ s with st := st, fl := none }, []) else match st with
        | _ :: st => some ({ s with st := st, fl := none }, [])
        | [] => none
      | [] => none) else if ¬ Rg d then none else
      let x := s.g d; let y := Ex.k w
      match op with
      | .add => some ({ s.set d (x.add' y) with fl := none }, [])
      | .sub => some ({ s.set d (x.sub' y) with fl := some (.cmp x y) }, [])
      | .cmp => some ({ s with fl := some (.cmp x y) }, [])
      | .and => some ({ s.set d (x.and' y) with fl := some (.res (x.and' y)) }, [])
      | .or => some ({ s.set d (x.or' y) with fl := none }, [])
      | .xor => some ({ s.set d (x.xor' y) with fl := none }, [])
  | .aluAbs op d a => if ¬ Rg d then none else
      let x := s.g d; let (y, cs) := (Ex.k a).look s.m; let cs := Cn.off (.k a) 8 :: cs
      match op with
      | .add => some ({ s.set d (x.add' y) with fl := none }, cs)
      | .sub => some ({ s.set d (x.sub' y) with fl := some (.cmp x y) }, cs)
      | .cmp => some ({ s with fl := some (.cmp x y) }, cs)
      | _ => none
  | .test d b => if ¬ (Rg d ∧ Rg b) then none else some ({ s with fl := some (.res (if d = b then s.g d else (s.g d).and' (s.g b))) }, [])
  | .shImm k d n => if ¬ Rg d then none else
      let x := s.g d; let n := n.toNat
      some ({ s.set d (match k with | .shl => .shl x n | .shr => .shr x n | .sar => .sar x n) with fl := none }, [])
  | .push r => if ¬ (Rg r ∧ s.st.length < cap) then none else some ({ s with st := s.g r :: s.st }, [])
  | .pop r => if ¬ Rg r then none else match s.st with
      | e :: st => some ({ s.set r e with st := st }, [])
      | [] => none
  | .leaX d b i n o => if ¬ (Rg d ∧ Rg b ∧ Rg i ∧ n < 64) then none else some (s.set d (((s.g b).add' (.shl (s.g i) n)).add' (.k o)), [])
  | .bts d b => if ¬ (Rg d ∧ Rg b) then none else some ({ s.set d (.bts (s.g d) (s.g b)) with fl := none }, [])
  | .cmpAbs64 a i => let (y, cs) := (Ex.k a).look s.m; some ({ s with fl := some (.cmp y (.k (sx8 i))) }, .off (.k a) 8 :: cs)
  | .cmpMI b o i => if ¬ Rg b then none else let a := (s.g b).add' (.k o); let (y, cs) := a.look s.m; some ({ s with fl := some (.cmp y (.k (sx8 i))) }, (if i = 0 then .offz a y else .off a 8) :: cs)
  -- only ZF is known
  | .cmpAbs32 a i => if i ≠ 0 then none else let (y, cs) := (Ex.k a).look s.m 4; some ({ s with fl := some (.res y) }, .off (.k a) 4 :: cs)
  | .repStos w =>
      let d := s.g 7; let n := s.g 1
      if w = 1 then some ({ (s.set 7 (d.add' n)).set 1 (.k 0) with m := .fb s.m d (s.g 0) n }, [.offb d n]) else
      if w ≠ 8 then none else
      some ({ (s.set 7 (d.add' (.shl n 3))).set 1 (.k 0) with m := .fl s.m d (s.g 0) n }, [.offs d n])
  | .gc i => s.gi i
  | _ => none

/-- An instruction of a routine: its targets are offsets in the routine. -/
inductive Ri
  | i (x : Instr)
  | jcc (cc : Cc) (t : Nat)
  | jmp (t : Nat)
  | call (t : Nat)
  | ret
  /-- bytes that are no instructions (the text of a message): nothing is claimed of them, and no run goes on there -/
  | raw
  deriving DecidableEq, Repr

def Ri.at (A : Nat) : Ri → Instr
  | .i x => x
  | .jcc cc t => .jcc cc ((A + t : Nat) : Int)
  | .jmp t => .jmp ((A + t : Nat) : Int)
  | .call t => .call ((A + t : Nat) : Int)
  | .ret => .ret
  | .raw => .syscall

/-- A routine: its bytes, instruction by instruction. -/
abbrev Rt := List (List UInt8 × Ri)
def Rt.bytes (t : Rt) : List UInt8 := t.flatMap (·.1)

/-- The instructions from offset `o` on (`o` bytes from here). -/
def Rt.from : Rt → Nat → Option Rt
  | t, 0 => some t
  | [], _ + 1 => none
  | (b, _) :: t, o => if b.length ≤ o ∧ b ≠ [] then Rt.from t (o - b.length) else none

/-- Runs from offset `pc`, where the routine goes on with `t`, until a `pc` of `stop` (after the first instruction), or as far as it can.  `or` answers the questions that
are not known. Gives where it stopped, the state there and what must be so. -/
def Cs.run (T : Rt) (cap : Nat) (stop : List Nat) : Nat → Nat → Rt → Cs → List Bool → Nat × Cs × List Cn
  | 0, pc, _, s, _ => (pc, s, [])
  | _, pc, [], s, _ => (pc, s, [])
  | n + 1, pc, (b, i) :: t, s, or =>
    let go (pc : Nat) (t : Option Rt) (s : Cs) (or : List Bool) (cs : List Cn) : Nat × Cs × List Cn :=
      match t with
      | none => (pc, s, cs)
      | some t => if stop.contains pc then (pc, s, cs) else
        let (q, s', cs') := Cs.run T cap stop n pc t s or
        (q, s', cs ++ cs')
    match i with
    | .i x => match s.ins cap x with
      | some (s', cs) => go (pc + b.length) (some t) s' or cs
      | none => (pc, s, [])
    | .raw => (pc, s, [])
    | .jmp u => go u (T.from u) s or []
    | .call u => if u ≠ 0 ∧ s.st.length < cap then go u (T.from u) { s with st := .x (4096 + (pc + b.length)) :: s.st } or [] else (pc, s, [])
    | .ret => match s.st with
      | .x w :: st => if w < 4096 then (pc, s, []) else match T.from (w - 4096) with
        | some t => go (w - 4096) (some t) { s with st := st } or []
        | none => (pc, s, [])
      | _ => (pc, s, [])
    | .jcc cc u => match s.fl.bind (·.ask cc) with
      | none => (pc, s, [])
      | some (q, p) => match q.now with
        | some a => if a = p then go u (T.from u) s or [] else go (pc + b.length) (some t) s or []
        | none => match or with
          | [] => (pc, s, [])
          | g :: or => if g then go u (T.from u) s or [.q q p] else go (pc + b.length) (some t) s or [.q q (!p)]

/-- From offset `pc`. -/
def Cs.goes (T : Rt) (cap : Nat) (stop : List Nat) (pc : Nat) (s : Cs) (or : List Bool) : Option (Nat × Cs × List Cn) :=
  (T.from pc).map fun t => Cs.run T cap stop 4000 pc t s or

/-- `l` taken apart, as code at offset `o`; `D`: from where to where it is no code. -/
def Rt.dec (D : Nat × Nat) : Nat → Nat → List UInt8 → Option Rt
  | _, _, [] => some []
  | 0, _, _ => none
  | n + 1, o, l => if o = D.1 ∧ D.1 < D.2 then do
      let t ← Rt.dec D n D.2 (l.drop (D.2 - o))
      pure ((l.take (D.2 - o), .raw) :: t)
    else do
    let (i, k) ← fetch o l
    let i : Ri := match i with | .jcc cc t => .jcc cc t.toNat | .jmp t => .jmp t.toNat | .call t => .call t.toNat | .ret => .ret | i => .i i
    if k = 0 ∨ l.length < k then none else do
      let t ← Rt.dec D n (o + k) (l.drop k)
      pure ((l.take k, i) :: t)

/-- Every instruction of the routine decodes to what the table says, wherever the routine is and whatever follows it. -/
def Rt.Ok : Rt → Nat → Prop
  | [], _ => True
  | (b, i) :: t, o => (i ≠ .raw → ∀ (A : Nat) (rest : List UInt8), fetch (A + o) (b ++ rest) = some (i.at A, b.length)) ∧ Rt.Ok t (o + b.length)

deriving instance Lean.ToExpr for Alu
deriving instance Lean.ToExpr for Sh
deriving instance Lean.ToExpr for Cc
deriving instance Lean.ToExpr for FAr
deriving instance Lean.ToExpr for VOp
deriving instance Lean.ToExpr for VSh
deriving instance Lean.ToExpr for FI
deriving instance Lean.ToExpr for Mo
deriving instance Lean.ToExpr for GI
deriving instance Lean.ToExpr for Instr
deriving instance Lean.ToExpr for Ri

section
open Lean Elab Term Meta
unsafe def evalBytesU (e : Expr) : MetaM (List UInt8) := evalExpr (List UInt8) (mkApp (.const ``List [0]) (.const ``UInt8 [])) e
@[implemented_by evalBytesU] opaque evalBytes (e : Expr) : MetaM (List UInt8)

def rtLit (D : Nat × Nat) (t : Term) : TermElabM Expr := do
  let e ← elabTerm t (mkApp (.const ``List [0]) (.const ``UInt8 []))
  synthesizeSyntheticMVarsNoPostponing
  let l ← evalBytes (← instantiateMVars e)
  match Rt.dec D l.length 0 l with
  | some T => return toExpr (α := List (List UInt8 × Ri)) T
  | none => throwError "it does not decode"
/-- The table of a routine's bytes, as a literal. -/
elab "rt_lit% " t:term : term => rtLit (0, 0) t
/-- The same; the bytes from `a` to `b` are no code. -/
elab "rt_lit%[" a:num ", " b:num "] " t:term : term => rtLit (a.getNat, b.getNat) t

abbrev CsOut := Option (Nat × Cs × List Cn)
unsafe def evalGoesU (e : Expr) : MetaM CsOut := evalExpr CsOut (.const ``CsOut []) e
@[implemented_by evalGoesU] opaque evalGoes (e : Expr) : MetaM CsOut

/-- The value of a closed `Cs.goes`, as a literal. -/
elab "goes_lit% " t:term : term => do
  let e ← elabTerm t (Expr.const ``CsOut [])
  synthesizeSyntheticMVarsNoPostponing
  match ← evalGoes (← instantiateMVars e) with
  | some S => return toExpr S
  | none => throwError "no such offset"
end

theorem jmpB {A o t : Nat} {v : Int} (h : (o : Int) + 5 + v = t) : some (Instr.jmp (((A + o : Nat) : Int) + 5 + v), 5) = some ((Ri.jmp t).at A, 5) := by
  rw [Ri.at, show ((A + o : Nat) : Int) + 5 + v = ((A + t : Nat) : Int) by omega]
theorem jccB {A o t : Nat} {v : Int} {c : Cc} (h : (o : Int) + 6 + v = t) : some (Instr.jcc c (((A + o : Nat) : Int) + 6 + v), 6) = some ((Ri.jcc c t).at A, 6) := by
  rw [Ri.at, show ((A + o : Nat) : Int) + 6 + v = ((A + t : Nat) : Int) by omega]
macro "rt_ok" : tactic => `(tactic| repeat first
  | exact trivial
  | refine ⟨fun _ _ _ => rfl, ?_⟩
  | refine ⟨fun _ _ _ => jmpB (by decide), ?_⟩
  | refine ⟨fun _ _ _ => jccB (by decide), ?_⟩
  | refine ⟨fun h => absurd rfl h, ?_⟩
  | refine ⟨fun _ _ r => by rcases r with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl, ?_⟩)

end Mvmproof
