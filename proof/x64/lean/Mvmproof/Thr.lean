import Mvmproof.Cx

/-!
# One thread's code while others write, as a table

`Cx.lean` runs code that has the memory to itself.  Here other threads write between any two instructions.  So what a run knows is only what cannot change under it: `Nd` says, for one place in the code, what the registers are,
which words of memory are known, and what the last comparison came to.  A word that others may write is read afresh each time, and the run then goes on in two ways: the word was 0, or it was not.

`Nd.step` is one instruction from there: `none` if it is a form that is not here, or if it touches a word that the routine (`Env.W`) does not name.  All of it is data; `Proofs/Thr.lean` proves that the machine does what it says.
-/
namespace Mvmproof.Thr
open Mvmproof

/-- What is known of a word: it is this expression's value; it is not 0; nothing; it is what the word `i` of memory has in it now. -/
inductive Av
  | e (x : Ex)
  | nz
  | any
  | wd (i : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- A routine: its code; the words of memory it touches; what is asked of the call, as comparisons of an expression with a number and their answers; the words that other threads look at; where it is over, if that is not at a return; the pieces of code that it calls, each with its distance. -/
structure Env where
  T : Rt
  W : List Ex
  fa : List (Ex × UInt64 × Bool)
  sh : List Nat
  stop : List Nat := []
  U : List (Nat × Rt) := []

/-- What an instruction did to memory that others could see: read a word, which was 0 or was not; found it to be `w`, or not; found two words the same, or not; found one value less than another, or equal; wrote a word; asked the kernel. -/
inductive Ev
  | rd (i : Nat) (z : Bool)
  | is (i : Nat) (w : UInt64) (z : Bool)
  | cp (i j : Nat) (z : Bool)
  | ord (a b : Ex) (lt eq : Bool)
  | wr (i : Nat)
  | sys
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- A place in the code and what is known there. -/
structure Nd where
  pc : Nat
  /-- a name for where the thread is, for whoever uses the table -/
  tag : Nat
  /-- registers 0 to 15 -/
  r : List Av
  /-- ZF, if it is known -/
  f : Option Bool := none
  /-- CF -/
  c : Option Bool := none
  /-- what is in these words -/
  kn : List (Nat × Av) := []
  /-- a plain store to a word of `sh` may not have reached memory yet, on a CPU that lets later loads pass it -/
  buf : Bool := false
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

def Nd.g (n : Nd) (i : Nat) : Av := n.r.getD i .any
/-- What is known of the word `i`. -/
def look (i : Nat) : List (Nat × Av) → Option Av
  | [] => none
  | (j, v) :: l => if j = i then some v else look i l
/-- Which of the words this is. -/
def idx (a : Ex) : List Ex → Option Nat
  | [] => none
  | b :: l => if a = b then some 0 else (idx a l).map (· + 1)

/-- An address: a register and a distance. -/
def Nd.ad (E : Env) (n : Nd) (b : Nat) (o : UInt64) : Option Nat := match n.g b with
  | .e x => idx (x.add' (.k o)) E.W
  | _ => none

/-- What is read there. -/
def Nd.ld (n : Nd) (i : Nat) : List (Av × List Ev) := match look i n.kn with
  | some v => [(v, [])]
  | none => [(.e (.k 0), [.rd i true]), (.nz, [.rd i false])]

/-- The word `i` is about to be written. -/
def Av.fgt (i : Nat) : Av → Av
  | .wd j => if j = i then .any else .wd j
  | v => v
def Nd.fgt (n : Nd) (i : Nat) : Nd := { n with r := n.r.map (·.fgt i), kn := (n.kn.filter fun p => p.1 != i).map fun p => (p.1, p.2.fgt i) }
/-- `v` is stored there. -/
def Nd.sto (E : Env) (n : Nd) (i : Nat) (v : Av) : Nd := let m := n.fgt i; { m with kn := (i, v.fgt i) :: m.kn, buf := n.buf || E.sh.contains i }

def fact (x : Ex) (w : UInt64) : List (Ex × UInt64 × Bool) → Option Bool
  | [] => none
  | (y, u, b) :: l => if y = x ∧ u = w then some b else fact x w l
def _root_.Mvmproof.Ex.num : Ex → Option UInt64 | .k c => some c | _ => none
/-- Is it `w`? -/
def Env.is (E : Env) (w : UInt64) : Av → Option Bool
  | .e x => match x.num with | some c => some (c == w) | none => fact x w E.fa
  | .nz => if w = 0 then some false else none
  | _ => none

def _root_.Mvmproof.Ex.parts : Ex → Ex × UInt64 | .add a (.k c) => (a, c) | x => (x, 0)
/-- A sum of two that are not numbers: its constant is on the right. -/
def _root_.Mvmproof.Ex.plus (x y : Ex) : Ex := (Ex.add x.parts.1 y.parts.1).add' (.k (x.parts.2 + y.parts.2))

def Nd.to (n : Nd) (pc : Nat) : Nd := { n with pc := pc }
def Nd.set (n : Nd) (d : Nat) (v : Av) : Nd := { n with r := n.r.set d v }
def Nd.fl (n : Nd) (f c : Option Bool) : Nd := { n with f := f, c := c }
abbrev Nd.zf (n : Nd) (f : Option Bool) : Nd := n.fl f none

/-- The registers the kernel leaves alone, and no others: RAX, RCX and R11 are anything. -/
def Nd.called (n : Nd) : Nd := { ((n.set 1 .any).set 11 .any).set 0 .any with f := none, c := none }
/-- The call is a `futex`. -/
def Nd.ftx (n : Nd) : Bool := n.g 0 == .e (.k 202)

/-- One instruction that goes on to the next: how it may come out, and what others could see of it. -/
def Nd.ins (E : Env) (n : Nd) : Instr → Option (List (Nd × List Ev))
  | .push r => if ¬ (r < 16 ∧ r ≠ 4) then none else match n.g 4 with
    | .e x => (idx (x.add' (.k (0 - 8))) E.W).map fun i => [((n.sto E i (n.g r)).set 4 (.e (x.add' (.k (0 - 8)))), [.wr i])]
    | _ => none
  | .gc (.pushI w) => match n.g 4 with
    | .e x => (idx (x.add' (.k (0 - 8))) E.W).map fun i => [((n.sto E i (.e (.k w))).set 4 (.e (x.add' (.k (0 - 8)))), [.wr i])]
    | _ => none
  | .pop r => if ¬ (r < 16 ∧ r ≠ 4) then none else match n.g 4 with
    | .e x => (idx (x.add' (.k 0)) E.W).map fun i => (n.ld i).map fun (v, ev) => ((n.set 4 (.e (x.add' (.k 8)))).set r v, ev)
    | _ => none
  | .load d b o => if ¬ (d < 16 ∧ b < 16) then none else (n.ad E b o).map fun i => (n.ld i).map fun (v, ev) => (n.set d v, ev)
  | .loadAbs d a => if ¬ d < 16 then none else (idx (.k a) E.W).map fun i => (n.ld i).map fun (v, ev) => (n.set d v, ev)
  | .loadGsAbs d a => if ¬ d < 16 then none else (idx (.add .gs (.k a)) E.W).map fun i => (n.ld i).map fun (v, ev) => (n.set d v, ev)
  | .store b o s => if ¬ (b < 16 ∧ s < 16) then none else (n.ad E b o).map fun i => [(n.sto E i (n.g s), [.wr i])]
  | .storeI b o w => if ¬ b < 16 then none else (n.ad E b o).map fun i => [(n.sto E i (.e (.k w)), [.wr i])]
  | .movRR d s => if ¬ (d < 16 ∧ s < 16) then none else some [(n.set d (n.g s), [])]
  | .movImm d w | .movImm32 d w => if ¬ d < 16 then none else some [(n.set d (.e (.k w)), [])]
  | .movImmZ d w => if ¬ d < 16 then none else some [(n.set d (.e (.k w.toUInt64)), [])]
  | .lea d b o => if ¬ (d < 16 ∧ b < 16) then none else match n.g b with
    | .e x => some [(n.set d (.e (x.add' (.k o))), [])]
    | _ => some [(n.set d .any, [])]
  | .xor32 d s => if ¬ (d < 16 ∧ s = d) then none else some [((n.set d (.e (.k 0))).zf none, [])]
  | .aluImm .add d w => if ¬ d < 16 then none else match n.g d with
    | .e x => some [((n.set d (.e (x.add' (.k w)))).zf none, [])]
    | _ => some [((n.set d .any).zf none, [])]
  | .aluImm .sub d w => if ¬ d < 16 then none else match n.g d with
    | .e x => some [((n.set d (.e (x.add' (.k (0 - w))))).zf none, [])]
    | _ => some [((n.set d .any).zf none, [])]
  | .alu .add d s => if ¬ (d < 16 ∧ s < 16) then none else match n.g d, n.g s with
    | .e x, .e y => some [((n.set d (.e (x.plus y))).zf none, [])]
    | _, _ => some [((n.set d .any).zf none, [])]
  | .storeFsAbs a s => if ¬ s < 16 then none else (idx (.add (.x 41) (.k a)) E.W).map fun i => [(n.sto E i (n.g s), [.wr i])]
  -- a register that has what is in a word now, against another word
  | .cmpFsAbs d a => if ¬ d < 16 then none else match n.g d with
    | .wd j => (idx (.add (.x 41) (.k a)) E.W).map fun i => [(n.zf (some true), [.cp i j true]), (n.zf (some false), [.cp i j false])]
    | _ => none
  | .aluImm .cmp d w => if ¬ d < 16 then none else some [(n.zf (E.is w (n.g d)), [])]
  | .shImm .shl d c => if ¬ (d < 16 ∧ c.toNat < 64) then none else match n.g d with
    | .e x => some [((n.set d (.e (.shl x c.toNat))).zf none, [])]
    | _ => some [((n.set d .any).zf none, [])]
  | .cmpAbs64 a w => (idx (.k a) E.W).map fun i => (n.ld i).map fun (v, ev) => (n.zf (E.is (sx8 w) v), ev)
  | .cmpMI b o w => if ¬ b < 16 then none else (n.ad E b o).map fun i => match look i n.kn with
    | some v => [(n.zf (E.is (sx8 w) v), [])]
    | none => [(n.zf (some true), [.is i (sx8 w) true]), (n.zf (some false), [.is i (sx8 w) false])]
  -- the low half of a word that is known
  | .cmpAbs32 a w => if w ≠ 0 then none else (idx (.k a) E.W).bind fun i => match look i n.kn with
    | some (.e x) => some [(n.zf (fact (.and x (.k 0xFFFFFFFF)) 0 E.fa), [])]
    | _ => none
  | .mfence => some [({ n with buf := false }, [])]
  | .xchgM b o s => if ¬ (b < 16 ∧ s < 16 ∧ s ≠ 4) then none else (n.ad E b o).map fun i => (n.ld i).map fun (v, ev) =>
      ({ (n.fgt i).set s (v.fgt i) with buf := false }, ev ++ [.wr i])
  | .gc (.incM ⟨some b, none, o, false⟩) | .gc (.decM ⟨some b, none, o, false⟩) => if ¬ b < 16 then none else (n.ad E b o).map fun i => [({ n.fgt i with f := none, c := none, buf := false }, [.wr i])]
  | .alu .cmp d s => if ¬ (d < 16 ∧ s < 16) then none else match n.g d, n.g s with
    | .e a, .e b => some [(n.fl (some false) (some true), [.ord a b true false]), (n.fl (some true) (some false), [.ord a b false true]), (n.fl (some false) (some false), [.ord a b false false])]
    | _, _ => some [(n.fl none none, [])]
  | .storeAbsI a w => (idx (.k a) E.W).map fun i => [(n.sto E i (.e (.k w)), [.wr i])]
  -- RAX is 0 and the word is not known
  | .gc (.cmpxchg ⟨none, none, a, false⟩ s) => if ¬ (s < 16 ∧ n.g 0 = .e (.k 0)) then none else (idx (.k a) E.W).bind fun i => match look i n.kn with
    | none => some [({ (n.sto E i (n.g s)).zf (some true) with buf := false }, [.rd i true, .wr i]), ({ (n.set 0 .nz).zf (some false) with buf := false }, [.rd i false])]
    | some _ => none
  | .syscall => if n.ftx then some [(n.called, [.sys])] else none
  | _ => none

/-- How an instruction may come out: at these places; or it is the return. -/
inductive Out
  | go (l : List (Nd × List Ev))
  | ret
  deriving DecidableEq, Repr, Inhabited

/-- The instruction at `pc`, and the distance of the piece of code that it is in. -/
def findAt (pc : Nat) : List (Nat × Rt) → Option (Nat × List UInt8 × Ri)
  | [] => none
  | (o, T) :: l => match if o ≤ pc then T.from (pc - o) else none with
    | some (x :: _) => some (o, x)
    | _ => findAt pc l
def Env.segs (E : Env) : List (Nat × Rt) := (0, E.T) :: E.U
def Env.at (E : Env) (pc : Nat) : Option (Nat × List UInt8 × Ri) := findAt pc E.segs

/-- The way back that a call left: the word at the stack's top is the distance `w` from the routine. -/
def Nd.back (E : Env) (n : Nd) : Option (Ex × Nat) := match n.g 4 with
  | .e x => match (idx (x.add' (.k 0)) E.W).bind fun i => look i n.kn with
    | some (.e (.add (.x 40) (.k w))) => if (E.at w.toNat).isSome && !E.U.isEmpty then some (x, w.toNat) else none
    | _ => none
  | _ => none

/-- One instruction. -/
def Nd.step (E : Env) (n : Nd) : Option Out := match E.at n.pc with
  | some (_, b, .i x) => (n.ins E x).map fun l => .go (l.map fun (n', ev) => (n'.to (n.pc + b.length), ev))
  | some (o, _, .jmp t) => some (.go [(n.to (o + t), [])])
  | some (o, b, .jcc .e t) => some (.go (match n.f with
    | some z => [(n.to (if z then o + t else n.pc + b.length), [])]
    | none => [(n.to (o + t), []), (n.to (n.pc + b.length), [])]))
  | some (o, b, .jcc .ne t) => some (.go (match n.f with
    | some z => [(n.to (if z then n.pc + b.length else o + t), [])]
    | none => [(n.to (o + t), []), (n.to (n.pc + b.length), [])]))
  | some (o, b, .jcc .ae t) => some (.go (match n.c with
    | some z => [(n.to (if z then n.pc + b.length else o + t), [])]
    | none => [(n.to (o + t), []), (n.to (n.pc + b.length), [])]))
  | some (o, b, .call t) => if E.U.isEmpty || o + t == 0 then none else match n.g 4 with
    | .e x => (idx (x.add' (.k (0 - 8))) E.W).map fun i => .go [(((n.sto E i (.e (.add (.x 40) (.k (UInt64.ofNat (n.pc + b.length)))))).set 4 (.e (x.add' (.k (0 - 8))))).to (o + t), [.wr i])]
    | _ => none
  | some (_, _, .ret) => match n.back E with
    | some (x, w) => some (.go [((n.set 4 (.e (x.add' (.k 8)))).to w, [])])
    | none => some .ret
  | _ => none

/-- It is at a call of the kernel; at the return. -/
def Nd.atSys (E : Env) (n : Nd) : Bool := match E.at n.pc with | some (_, _, .i .syscall) => true | _ => false
def Nd.atRet (E : Env) (n : Nd) : Bool := match E.at n.pc with | some (_, _, .ret) => (n.back E).isNone | _ => false

/-! ## Covering -/

/-- What is known of `i` by `v` is no more than by `u`. -/
def Av.le (u v : Av) : Bool := v == .any || u == v || (v == .nz && match u with | .e (.k c) => c != 0 | _ => false)
/-- `m` asks for no more than `n` has. -/
def Nd.le (n m : Nd) : Bool :=
  n.pc == m.pc && n.r.length == 16 && m.r.length == 16 && (List.range 16).all (fun i => (n.g i).le (m.g i)) &&
  (match m.f with | none => true | some b => n.f == some b) && (match m.c with | none => true | some b => n.c == some b) &&
  m.kn.all (fun p => p.2 == .any || p.2 == .wd p.1 || match look p.1 n.kn with | some u => u.le p.2 | none => false) &&
  (!n.buf || m.buf)

/-- The words that what is known here rests on. -/
def Nd.uses (n : Nd) : List Nat := n.kn.map (·.1) ++ (n.r ++ n.kn.map (·.2)).filterMap fun | .wd i => some i | _ => none

/-- No word of the others' is read while a store of this thread's may be on its way. -/
def Nd.fenced (n : Nd) (ev : List Ev) : Bool := ev.all fun | .rd _ _ | .is _ _ _ | .cp _ _ _ => !n.buf | _ => true
/-- **The table is right**: from each place every instruction comes out at one of the table's, and `mv` allows it.  `own t`: the words that others leave alone while the thread is at `t`; what is known rests on these alone.
No word of the others' is read while a store of this thread's may be on its way.  At `stop` the routine is over. -/
def Env.chk (E : Env) (own : Nat → List Nat) (mv : Nat → Nat → List Ev → Bool) (en : Nd → Bool) (L : List Nd) : Bool :=
  L.all fun n => n.uses.all (fun i => decide (i < E.W.length) && (own n.tag).contains i) && en n && (E.stop.contains n.pc || match n.step E with
    | none => false
    | some .ret => true
    | some (.go l) => l.all fun (n', ev) => n.fenced ev && L.any fun m => n'.le m && mv n.tag m.tag ev)

/-! ## A loop

`.x 30` is a number that goes with the thread: how often it has been round.  At a step it may become another (`s`), if what is known afterwards is so with that. -/

/-- It does not say `.x 30`. -/
def _root_.Mvmproof.Ex.fr : Ex → Bool | .x i => i != 30 | .k _ | .gs => true | .add a b | .and a b | .sub a b => a.fr && b.fr | .shl a _ | .shr a _ => a.fr | _ => false
def Env.fr (E : Env) (i : Nat) : Bool := (E.W.getD i (.k 0)).fr
def Av.fr (E : Env) : Av → Bool | .e x => x.fr | .wd i => E.fr i | _ => true
/-- `m` asks for no more than `n` has, if `.x 30` is `s` in `m`. -/
def Av.leS (E : Env) (s : Ex) (u v : Av) : Bool := if v = .e (.x 30) then u == .e s else v.fr E && u.le v
def Nd.leS (E : Env) (s : Ex) (n m : Nd) : Bool :=
  n.pc == m.pc && n.r.length == 16 && m.r.length == 16 && (List.range 16).all (fun i => (n.g i).leS E s (m.g i)) &&
  (match m.f with | none => true | some b => n.f == some b) && (match m.c with | none => true | some b => n.c == some b) &&
  m.kn.all (fun p => E.fr p.1 && (p.2 == .any || p.2 == .wd p.1 || match look p.1 n.kn with | some u => u.leS E s p.2 | none => false)) &&
  (!n.buf || m.buf)
/-- `chk`, with `ss` for what `.x 30` may become. -/
def Env.chkL (E : Env) (own : Nat → List Nat) (mv : Nat → Nat → Option Ex → List Ev → Bool) (en : Nd → Bool) (ss : List Ex) (L : List Nd) : Bool :=
  L.all fun n => n.uses.all (fun i => decide (i < E.W.length) && (own n.tag).contains i) && en n && (E.stop.contains n.pc || match n.step E with
    | none => false
    | some .ret => true
    | some (.go l) => l.all fun (n', ev) => n.fenced ev && L.any fun m => (n'.le m && mv n.tag m.tag none ev) || ss.any fun s => n'.leS E s m && mv n.tag m.tag (some s) ev)

/-! ## Making the table (no proof rests on this) -/

/-- What the word that says which region is active may hold: the address of the region's block; and, for region 0, also 0 (`z`), which is what it holds until somebody writes it. -/
def rgX (r0 z : Bool) : Ex := if r0 then .k (if z then 0 else 0x10000040) else .x 22

/-- `place`: the tag after a step; `trim`: what is worth keeping there. -/
partial def Env.make (E : Env) (place : Nd → Nd → List Ev → Nat) (trim : Nd → Nd) (starts : List Nd) : List Nd := Id.run do
  let mut done : Array Nd := #[]
  let mut todo := starts
  while !todo.isEmpty && done.size < 2000 do
    match todo with
    | [] => pure ()
    | n :: r =>
      todo := r
      if done.contains n then continue
      done := done.push n
      if E.stop.contains n.pc then continue
      if let some (.go l) := n.step E then
        for (n', ev) in l do todo := trim { n' with tag := place n n' ev } :: todo
  return done.toList

section
open Lean Elab Term Meta
unsafe def evalNdsU (e : Expr) : MetaM (List Nd) := evalExpr (List Nd) (mkApp (.const ``List [0]) (.const ``Nd [])) e
@[implemented_by evalNdsU] opaque evalNds (e : Expr) : MetaM (List Nd)
/-- The value of a closed list of places, as a literal. -/
elab "nds_lit% " t:term : term => do
  let e ← elabTerm t (mkApp (.const ``List [0]) (.const ``Nd []))
  synthesizeSyntheticMVarsNoPostponing
  return toExpr (← evalNds (← instantiateMVars e))
end
end Mvmproof.Thr
