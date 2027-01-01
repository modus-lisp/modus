import A64proof.A64
import Lean.ToExpr
import Lean.Elab.Tactic

/-!
# Running machine code on symbols

`Sym.lean` runs the spec's instructions on expressions; this runs the machine's.  It is for code the translator does not make from bytecode: the collector
(`emit-aarch64-native-gc-trampoline`).  `Cs` is the machine: registers, what the flags come from, memory, each an expression (`Ex`).  `Cs.run` follows a routine from
one instruction on, for given answers to what it asks, and says what must be so for a run to go that way (`Cn`).  All of it is data; `Proofs/Cx.lean` proves that the
machine goes the way it says.  The stack is memory like any other.
-/
namespace A64proof.Gcr
open Mvmproof A64proof

/-- A word, or a memory. -/
inductive Ex
  /-- a word of the proof's.  0-30 are the registers and 31 SP, where a run starts; 40 is the routine's address, 41 TPIDR_EL0 -/
  | x (i : Nat)
  | k (w : UInt64)
  | add (a b : Ex) | sub (a b : Ex) | and (a b : Ex) | or (a b : Ex)
  | shl (a : Ex) (n : Nat) | shr (a : Ex) (n : Nat) | sar (a : Ex) (n : Nat)
  /-- `a` shifted left by `b` mod 64 -/
  | shv (a b : Ex)
  /-- the `n` bytes at `a` in memory `m` -/
  | ld (m a : Ex) (n : Nat)
  /-- a memory of the proof's -/
  | mem (i : Nat)
  /-- `m` with the low `n` bytes of `v` at `a` -/
  | wr (m a v : Ex) (n : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

structure Vl where
  x : Nat → UInt64
  m : Nat → (Nat → UInt8)
  /-- the vector registers, which this code leaves alone -/
  q : Nat → XV := fun _ => ⟨0, 0⟩

def Ex.ev (ρ : Vl) : Ex → UInt64 × (Nat → UInt8)
  | .x i => (ρ.x i, fun _ => 0)
  | .k w => (w, fun _ => 0)
  | .add a b => ((a.ev ρ).1 + (b.ev ρ).1, fun _ => 0)
  | .sub a b => ((a.ev ρ).1 - (b.ev ρ).1, fun _ => 0)
  | .and a b => ((a.ev ρ).1 &&& (b.ev ρ).1, fun _ => 0)
  | .or a b => ((a.ev ρ).1 ||| (b.ev ρ).1, fun _ => 0)
  | .shl a n => ((a.ev ρ).1 <<< n.toUInt64, fun _ => 0)
  | .shr a n => ((a.ev ρ).1 >>> n.toUInt64, fun _ => 0)
  | .sar a n => (sarW (a.ev ρ).1 n, fun _ => 0)
  | .shv a b => ((a.ev ρ).1 <<< ((b.ev ρ).1 &&& 63), fun _ => 0)
  | .ld m a n => (readZ (m.ev ρ).2 (a.ev ρ).1 n, fun _ => 0)
  | .mem i => (0, ρ.m i)
  | .wr m a v n => (0, writeN (m.ev ρ).2 (a.ev ρ).1 (v.ev ρ).1 n)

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
/-- `mov` is an `orr` with zero. -/
def Ex.or' : Ex → Ex → Ex
  | .k a, b => if a = 0 then b else .or (.k a) b
  | a, b => .or a b

/-- What a branch asks. -/
inductive Qn
  | eq (a b : Ex)
  | lt (a b : Ex)
  /-- signed -/
  | sl (a b : Ex)
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

def Qn.val (ρ : Vl) : Qn → Bool
  | .eq a b => a.w ρ == b.w ρ
  | .lt a b => decide (a.w ρ < b.w ρ)
  | .sl a b => slt (a.w ρ) (b.w ρ)

/-- Two constants are compared; nothing is below 0. -/
def Qn.now : Qn → Option Bool
  | .eq (.k a) (.k b) => some (a == b)
  | .lt (.k a) (.k b) => some (decide (a < b))
  | .sl (.k a) (.k b) => some (slt a b)
  | .lt _ (.k 0) => some false
  | _ => none

/-- What the flags come from: a `subs` of the two, or an `ands` with this result. -/
inductive Fg
  | cmp (a b : Ex)
  | res (a : Ex)
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- The question a condition is, and the answer for which it holds. -/
def Fg.ask : Fg → Nat → Option (Qn × Bool)
  | .cmp a b, 0 => some (.eq a b, true)
  | .cmp a b, 1 => some (.eq a b, false)
  | .cmp a b, 2 => some (.lt a b, false)
  | .cmp a b, 3 => some (.lt a b, true)
  | .cmp a b, 8 => some (.lt b a, true)
  | .cmp a b, 9 => some (.lt b a, false)
  | .cmp a b, 12 => some (.sl b a, true)
  | .cmp a b, 13 => some (.sl b a, false)
  | .res a, 0 => some (.eq a (.k 0), true)
  | .res a, 1 => some (.eq a (.k 0), false)
  | _, _ => none

/-- What must be so. -/
inductive Cn
  /-- the question has this answer -/
  | q (a : Qn) (b : Bool)
  /-- the `n` bytes at `a` and the `m` bytes at `b` are apart -/
  | dj (a : Ex) (n : Nat) (b : Ex) (m : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- The `n` bytes at `a` and the `m` at `b` are apart: known, if they are two distances from one place. -/
def Ex.apart (n m : Nat) : Ex → Ex → Bool
  | .add a (.k c), .add b (.k d) => a == b && far c d
  | .add a (.k c), b => a == b && far c 0
  | a, .add b (.k d) => a == b && far 0 d
  | .k c, .k d => far c d
  | _, _ => false
where far (c d : UInt64) : Bool := decide (n ≤ (d - c).toNat ∧ m ≤ (c - d).toNat)

/-- The `n` bytes at `a`, 8 or fewer, and what must be so for them to be that: the last word written there, or what was there before writes elsewhere. -/
def Ex.look (a : Ex) (m : Ex) (n : Nat := 8) : Ex × List Cn := match m with
  | .wr m b v u => if a = b ∧ n = 8 ∧ u = 8 then (v, []) else
      let (e, cs) := Ex.look a m n
      (e, if a.apart n u b then cs else .dj a n b u :: cs)
  | m => (.ld m a n, [])

/-- The machine: x0-x30 and SP, the flags, memory. -/
structure Cs where
  r : List Ex
  fl : Option Fg := none
  m : Ex := .mem 0
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

def Cs.gs (s : Cs) (i : Nat) : Ex := s.r.getD i (.k 0)
def Cs.gz (s : Cs) (i : Nat) : Ex := if i = 31 then .k 0 else s.gs i
def Cs.ss (s : Cs) (i : Nat) (e : Ex) : Cs := { s with r := s.r.set i e }
def Cs.sz (s : Cs) (i : Nat) (e : Ex) : Cs := if i = 31 then s else s.ss i e

/-- Where a run starts: each register its own variable. -/
def Cs.init : Cs := ⟨(List.range 32).map .x, none, .mem 0⟩

def Cs.op (s : Cs) : Op2 → Ex | .reg r => s.gz r | .imm w => .k w
/-- Register 31 is SP in the forms with an immediate, but as the target only if the flags stay. -/
def Cs.a1 (s : Cs) (n : Nat) : Op2 → Ex | .reg _ => s.gz n | .imm _ => s.gs n
def Cs.pt (s : Cs) (d : Nat) (e : Ex) : Op2 → Cs | .reg _ => s.sz d e | .imm _ => s.ss d e

/-- A load of `n` bytes at `a` into a register, and a store. -/
def Cs.lod (s : Cs) (t : Nat) (a : Ex) (n : Nat) : Cs × List Cn := let (e, cs) := a.look s.m n; (s.sz t e, cs)
def Cs.sto (s : Cs) (t : Nat) (a : Ex) (n : Nat) : Cs := { s with m := .wr s.m a (s.gz t) n }
/-- Two words. -/
def Cs.lod2 (s : Cs) (t t2 : Nat) (a : Ex) : Cs × List Cn :=
  let (e, cs) := a.look s.m 8; let (e2, cs2) := (a.add' (.k 8)).look s.m 8; ((s.sz t e).sz t2 e2, cs ++ cs2)
def Cs.sto2 (s : Cs) (t t2 : Nat) (a : Ex) : Cs := { s with m := .wr (.wr s.m a (s.gz t) 8) (a.add' (.k 8)) (s.gz t2) 8 }

/-- The registers an instruction names are fields of 5 bits.  (`decode` gives no others.) -/
def rok (i : I) : Bool :=
  let l (r : List Nat) : Bool := r.all fun x => decide (x < 32)
  let o : Op2 → Bool | .reg r => l [r] | .imm _ => true
  match i with
  | .addsub _ _ d n p | .logic _ d n p => l [d, n] && o p
  | .lsl d n _ | .lsr d n _ | .asr d n _ | .ldr d n _ | .str d n _ | .ldrb d n _ | .strb d n _ | .ldrw d n _ | .strw d n _ | .ldur _ d n _ | .ldaxr d n => l [d, n]
  | .lslv d n r | .ldp d r n _ | .stp d r n _ | .stpPre d r n _ | .stpPost d r n _ | .ldpPost d r n _ | .stlxr r d n => l [d, n, r]
  | .movz d _ _ | .movn d _ _ | .movk d _ _ | .mrsTp d | .ret d | .cbnzw d _ => l [d]
  | .nop | .dmb | .b _ | .bl _ | .bcond _ _ => true
  | _ => false

/-- One instruction that only goes on to the next. -/
def Cs.ins (s : Cs) : I → Option (Cs × List Cn)
  | .addsub true true d n o => some ({ s with fl := some (.cmp (s.a1 n o) (s.op o)) }.sz d ((s.a1 n o).sub' (s.op o)), [])
  | .addsub true false d n o => some (s.pt d ((s.a1 n o).sub' (s.op o)) o, [])
  | .addsub false false d n o => some (s.pt d ((s.a1 n o).add' (s.op o)) o, [])
  | .logic .and d n o => some (s.pt d ((s.gz n).and' (s.op o)) o, [])
  | .logic .orr d n o => some (s.pt d ((s.gz n).or' (s.op o)) o, [])
  | .logic .ands d n o => some ({ s with fl := some (.res ((s.gz n).and' (s.op o))) }.sz d ((s.gz n).and' (s.op o)), [])
  | .lsl d n k => some (s.sz d (.shl (s.gz n) k), [])
  | .lsr d n k => some (s.sz d (.shr (s.gz n) k), [])
  | .asr d n k => some (s.sz d (.sar (s.gz n) k), [])
  | .lslv d n r => some (s.sz d (.shv (s.gz n) (s.gz r)), [])
  | .movz d i h => some (s.sz d (.k (UInt64.ofNat (i * 2 ^ (16 * h)))), [])
  | .movn d i h => some (s.sz d (.k (UInt64.ofNat (2 ^ 64 - 1 - i * 2 ^ (16 * h)))), [])
  | .movk d i h => match s.gz d with
      | .k w => some (s.sz d (.k (UInt64.ofNat (w.toNat - w.toNat / 2 ^ (16 * h) % 65536 * 2 ^ (16 * h) + i * 2 ^ (16 * h)))), [])
      | _ => none
  | .ldr t n o => some (s.lod t ((s.gs n).add' (.k (UInt64.ofNat o))) 8)
  | .str t n o => some (s.sto t ((s.gs n).add' (.k (UInt64.ofNat o))) 8, [])
  | .ldrb t n o => some (s.lod t ((s.gs n).add' (.k (UInt64.ofNat o))) 1)
  | .strb t n o => some (s.sto t ((s.gs n).add' (.k (UInt64.ofNat o))) 1, [])
  | .ldrw t n o => some (s.lod t ((s.gs n).add' (.k (UInt64.ofNat o))) 4)
  | .strw t n o => some (s.sto t ((s.gs n).add' (.k (UInt64.ofNat o))) 4, [])
  | .ldur z t n o => if z ≤ 3 then some (s.lod t ((s.gs n).add' (.k (UInt64.ofInt o))) (2 ^ z)) else none
  | .ldp t t2 n o => some (s.lod2 t t2 ((s.gs n).add' (.k (UInt64.ofInt o))))
  | .stp t t2 n o => some (s.sto2 t t2 ((s.gs n).add' (.k (UInt64.ofInt o))), [])
  | .stpPre t t2 n o => let a := (s.gs n).add' (.k (UInt64.ofInt o)); some ((s.sto2 t t2 a).ss n a, [])
  | .stpPost t t2 n o => some ((s.sto2 t t2 (s.gs n)).ss n ((s.gs n).add' (.k (UInt64.ofInt o))), [])
  | .ldpPost t t2 n o => let (s', cs) := s.lod2 t t2 (s.gs n); some (s'.ss n ((s.gs n).add' (.k (UInt64.ofInt o))), cs)
  | .ldaxr t n => some (s.lod t (s.gs n) 8)
  | .stlxr q t n => some ((s.sto t (s.gs n) 8).sz q (.k 0), [])
  | .mrsTp t => some (s.sz t (.x 41), [])
  | .nop | .dmb => some (s, [])
  | _ => none

/-- The way back to instruction `i` of the routine. -/
def wayTo (i : Nat) : Ex := .add (.x 40) (.k (UInt64.ofNat (4 * i)))

/-- The branch at `pc` of `off` words, to an instruction of the routine. -/
def tgt (pc : Nat) (off : Int) : Option Nat := if 0 ≤ (pc : Int) + off then some ((pc : Int) + off).toNat else none

/-- A question at `pc`: known, or answered by the first of `or`. -/
def Qn.go (q : Qn) (p : Bool) (or : List Bool) : Option (Bool × List Bool × List Cn) :=
  match q.now with
  | some a => some (a == p, or, [])
  | none => match or with
    | [] => none
    | g :: or => some (g, or, [.q q (g == p)])

/-- One step of the run: the next instruction, the state, the answers left, what must be so. -/
def Cs.step (T : List I) (pc : Nat) (s : Cs) (or : List Bool) : Option (Nat × Cs × List Bool × List Cn) :=
  match T[pc]? with
  | none => none
  | some (.b off) => (tgt pc off).map fun u => (u, s, or, [])
  | some (.bl off) => (tgt pc off).map fun u => (u, s.ss 30 (wayTo (pc + 1)), or, [])
  | some (.ret n) => if ¬ n < 32 then none else match s.gz n with
    | .add (.x 40) (.k w) => if w.toNat % 4 = 0 then some (w.toNat / 4, s, or, []) else none
    | _ => none
  | some (.bcond c off) => do
    let (q, p) ← s.fl.bind (·.ask c)
    let (g, or, cs) ← q.go p or
    if g then (tgt pc off).map fun u => (u, s, or, cs) else some (pc + 1, s, or, cs)
  | some (.cbz t off) => if ¬ t < 32 then none else do
    let (g, or, cs) ← (Qn.eq (s.gz t) (.k 0)).go true or
    if g then (tgt pc off).map fun u => (u, s, or, cs) else some (pc + 1, s, or, cs)
  | some (.cbnzw t off) => if ¬ t < 32 then none else do
    let (.k w) := s.gz t | none
    if w.toNat % 2 ^ 32 = 0 then some (pc + 1, s, or, []) else (tgt pc off).map fun u => (u, s, or, [])
  | some i => if rok i then (s.ins i).map fun (s, cs) => (pc + 1, s, or, cs) else none

/-- Runs from `pc` until a `pc` of `stop` (after the first instruction), or as far as it can.  `or` answers the questions that are not known.  Gives where it
stopped, the state there and what must be so. -/
def Cs.run (T : List I) (stop : List Nat) : Nat → Nat → Cs → List Bool → Nat × Cs × List Cn
  | 0, pc, s, _ => (pc, s, [])
  | n + 1, pc, s, or =>
    match Cs.step T pc s or with
    | none => (pc, s, [])
    | some (pc', s', or', cs) => if stop.contains pc' then (pc', s', cs) else
      let (q, s2, cs2) := Cs.run T stop n pc' s' or'
      (q, s2, cs ++ cs2)

abbrev CsOut := Nat × Cs × List Cn
abbrev Cs.goes (T : List I) (stop : List Nat) (pc : Nat) (s : Cs) (or : List Bool) : CsOut := Cs.run T stop 2000 pc s or

deriving instance Lean.ToExpr for LOp
deriving instance Lean.ToExpr for Op2
deriving instance Lean.ToExpr for I

section
open Lean Elab Term Meta
unsafe def evalInsU (e : Expr) : MetaM (Option (List I)) := evalExpr (Option (List I)) (mkApp (.const ``Option [0]) (mkApp (.const ``List [0]) (.const ``I []))) e
@[implemented_by evalInsU] opaque evalIns (e : Expr) : MetaM (Option (List I))

/-- What the words say. -/
def decAll (l : List UInt32) : Option (List I) := l.mapM fun w => decode w.toNat

/-- The instructions of a routine's words, as a literal. -/
elab "dec_lit% " t:term : term => do
  let e ← elabTerm (← `(decAll $t)) (mkApp (.const ``Option [0]) (mkApp (.const ``List [0]) (.const ``I [])))
  synthesizeSyntheticMVarsNoPostponing
  match ← evalIns (← instantiateMVars e) with
  | some T => return toExpr T
  | none => throwError "a word that is not modelled"

unsafe def evalGoesU (e : Expr) : MetaM CsOut := evalExpr CsOut (.const ``CsOut []) e
@[implemented_by evalGoesU] opaque evalGoes (e : Expr) : MetaM CsOut

/-- The value of a closed `Cs.goes`, as a literal. -/
elab "goes_lit% " t:term : term => do
  let e ← elabTerm t (Expr.const ``CsOut [])
  synthesizeSyntheticMVarsNoPostponing
  return toExpr (← evalGoes (← instantiateMVars e))
end

end A64proof.Gcr
