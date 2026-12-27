import Mvmproof.Program

/-!
# What the translator leaves out

Two things it finds while it goes through a function (`%x64-note-fact`, `%x64-idle-push-end` in
`mvm/translate-x64.lisp`):

* **A type test asked before.**  After `obj-tag Vt Vs`, `cmp-imm Vt 18`, `bne` the word in Vs has tag 9;
  after `obj-subtag Vt Vs`, `cmp-imm Vt i` (`i` not 0), `bne` it is an object pointer.  The header reads
  that follow do not ask again (`Ins.var`), until Vs is written, some other instruction comes, or a branch lands.
* **An idle push.**  `push Vs`, one to three loads into other registers, `pop Vs`: neither the push nor
  the pop has code (`Ins.skip`).

`optP P` is the program `P` with these changes.  `Proofs/Opt.lean`: a run of `P` is one of `optP P`.
-/
namespace Mvmproof

/-- What is known at an instruction. -/
structure Fs where
  /-- of this vreg's word -/
  fact : Option (Nat × Known) := none
  /-- the vreg `.1` has the tag or the subtag of the word in `.2.1` -/
  test : Option (Nat × Nat × Known) := none
  /-- the flags are that test's: when they say "equal", the word in `.1` is `.2` -/
  armed : Option (Nat × Known) := none
  /-- the vreg whose push was left out -/
  idle : Option Nat := none

/-- After a write of Vd. -/
def Fs.wr (x : Fs) (d : Nat) : Fs :=
  if d = 19 then { idle := x.idle } else
  { fact := x.fact.filter fun p => p.1 != d
    test := x.test.filter fun p => p.1 != d && p.2.1 != d
    idle := x.idle }

/-- After Vd got the tag or subtag of the word in Vs. -/
def Fs.tst (x : Fs) (d s : Nat) (k : Known) : Fs :=
  if d = s ∨ d = 19 then x.wr d else { x.wr d with test := some (d, s, k) }

def Fs.about (x : Fs) (s : Nat) : Known :=
  match x.fact with
  | some (r, k) => if r = s then k else .none
  | none => .none

/-- The vreg a load sets. -/
def loadOf : Ins → Option Nat
  | .op (.li d _) | .op (.mov d _) | .var _ (.li d _) | .fr (.slotRef d _) | .fr (.frameAddr d) => some d
  | _ => none

/-- From instruction `pc`: at most `k` loads into registers not Vv's, then `pop Vv`; no branch lands there. -/
def idleOk (lab : Nat → Bool) (v : Nat) : Nat → Nat → List Ins → Bool
  | _, _, [] => false
  | k, pc, i :: r => !lab pc && match i, k with
    | .fr (.pop d), _ => d == v
    | _, 0 => false
    | i, k + 1 => match loadOf i with
      | some d => (phys d).isSome && d != v && idleOk lab v k (pc + 1) r
      | none => false

/-- The push of Vv at `pc` is idle. -/
def idleAt (lab : Nat → Bool) (v pc : Nat) (r : List Ins) : Bool :=
  (phys v).isSome && (match r with | .fr (.pop _) :: _ => false | _ => true) && idleOk lab v 3 (pc + 1) r

/-- What is known after the instruction at `pc`; `r` is what follows it. -/
def nextFs (lab : Nat → Bool) (pc : Nat) (x : Fs) (r : List Ins) : Ins → Fs
  | .op (.objTag d s) => x.tst d s .tagged
  | .op (.objSubtag d s) => x.tst d s .object
  | .op (.arrayLen d _) | .op (.li d _) | .op (.mov d _) | .fr (.frameAddr d) => x.wr d
  | .op (.cmpImm a i) =>
    { x with armed := match x.test with
      | some (t, o, k) => if a = t ∧ (if k = .tagged then i = 18 else sx32 i ≠ 0) then some (o, k) else none
      | none => none }
  | .op (.cmp _ _) | .op (.test _ _) | .op (.testImm _ _) | .br .beq _ | .br .blt _ | .br .bge _ => { x with armed := none }
  | .br .bne _ =>
    { x with armed := none
             fact := match x.armed with
               | some (o, k) => if x.fact = some (o, .object) then x.fact else some (o, k)
               | none => x.fact }
  | .fr (.push v) => if idleAt lab v pc r then { x with armed := none, idle := some v } else { x with armed := none }
  | .fr (.slotRef _ _) | .var _ (.li _ _) => { idle := x.idle }
  | _ => {}

/-- The instruction the translator makes the code of. -/
def optIns (lab : Nat → Bool) (pc : Nat) (x : Fs) (r : List Ins) : Ins → Ins
  | .op (.objSubtag d s) => match x.about s with
    | .none => .op (.objSubtag d s)
    | k => .var k (.objSubtag d s)
  | .op (.arrayLen d s) => match x.about s with
    | .none => .op (.arrayLen d s)
    | k => .var k (.arrayLen d s)
  | .fr (.push v) => if idleAt lab v pc r then .skip false else .fr (.push v)
  | .fr (.pop d) => if x.idle.isSome then .skip false else .fr (.pop d)
  | i => i

/-- What is known where a branch lands: nothing. -/
def Fs.at (lab : Nat → Bool) (pc : Nat) (x : Fs) : Fs := if lab pc then {} else x

def optGo (lab : Nat → Bool) : Nat → Fs → List Ins → List Ins
  | _, _, [] => []
  | pc, x, i :: r => optIns lab pc (x.at lab pc) r i :: optGo lab (pc + 1) (nextFs lab pc (x.at lab pc) r i) r

/-- The branches' targets. -/
def labs (b : List Ins) : Array Bool :=
  b.foldl (fun a i => match i with | .br _ t => a.setIfInBounds t true | _ => a) (Array.replicate (b.length + 1) false)

def optB (b : List Ins) : List Ins := let a := labs b; optGo (fun t => a[t]?.getD true) 0 {} b

def optP (P : Prog) : Prog := { P with fn := fun f => (P.fn f).map fun F => ⟨F.n, optB F.body⟩ }

end Mvmproof
