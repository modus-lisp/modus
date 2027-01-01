/-!
# The handshake that stops the other threads, as a small machine

A collection of the first thread's space (region 0) needs all other threads to stand still.  How they come to is a protocol over a few shared words: the stop flag (0x10000FC8), a state in each thread's record (+0x68), the SP a thread publishes there (+0x70),
and three words of region 0's block: the count of its collections (+0x20), the frontier and the limit (+0x30, +0x38).  This file has the protocol alone, written from the source (`emit-aarch64-stw-…`, traps 0x542 and 0x543 in `mvm/translate-aarch64.lisp`) by hand.
That the code does these steps is not shown here, but in `Proofs/ParkAll.lean`, `Proofs/TakeAll.lean`, `Proofs/SafsAll.lean` and `Proofs/ComeAll.lean` (`docs/plan.md`, section 30).

* A thread is at a place (`Pc`); one step (`next`) is one access to a shared word; whoever is to step is chosen from outside, and so is what a running thread does next (`Act`).  Memory is one, in one order.
* The word in a record is a function of its thread's place (`Pc.st`), as the thread is the only one that writes it.
* Addresses are not here.  `gen` counts how often the objects have moved; a thread's stack (`stk`), its frontier register (`x`) and the block's frontier (`front`) each have the number of the move they are up to date with.
* A failed `stlxr`, a futex wait that ends early, a loop that goes round once more: all are the same as not stepping.  So nothing is said about whether a wait ends.
* `V` says which version of the handshake: `old` is a3a12c59, `main1224` is 788fc779, `now` is 6fcf4e45.

Thread 0 is the first thread: region 0 is where it allocates, so for it alone the frontier matters.
-/
namespace A64proof.Stw

/-- The versions differ in four points. -/
structure V where
  /-- Who leaves a park says RUNNING and looks at the flag once more. -/
  recheck : Bool
  /-- The collector takes the stack of a thread that says RUNNING too, and passes over one that has published none. -/
  scan3 : Bool
  /-- After the wait in a safe leave the thread looks at region 0's block, still SAFE. -/
  early : Bool
  /-- A new thread's limit is 0 until it has a heap, so its polls leave it alone. -/
  lim0 : Bool
/-- a3a12c59. -/
def old : V := ⟨false, false, true, false⟩
/-- 788fc779. -/
def main1224 : V := ⟨true, true, true, false⟩
/-- 6fcf4e45. -/
def now : V := ⟨true, true, false, true⟩

/-- Where a thread is; what is named is the step to come.  `e`: the look at the block is the early one.  `b`: the thread came to park because the flag was taken when it wanted it. -/
inductive Pc
  /-- No thread; a new one that has not joined; its state is to be RUNNING. -/
  | out | born | j3
  | run
  /-- Safe enter: the count is noted, SP and frontier published, the state is to be SAFE. -/
  | sSnap | sPub | sSt
  /-- In a safe region.  Safe leave: RUNNING; the flag; SAFE again; the wait. -/
  | asleep | l3 | lFlag | l2 | lWait
  /-- The look at region 0's block: the count, then the frontier. -/
  | rCnt (e : Bool) | rFr (e : Bool)
  /-- Park: the count is noted, SP and frontier published, PARKED, the wait, RUNNING, the flag again, PARKED again, out. -/
  | pSnap | pPub (b : Bool) | p1 (b : Bool) | pWait (b : Bool) | p3 (b : Bool) | pChk (b : Bool) | pBack (b : Bool) | pOut (b : Bool)
  /-- The collector: take the flag; wait for thread `j`; collect, thread `j`'s stack being next; write the block; clear the flag. -/
  | cas | wait (j : Nat) | scan (j : Nat) | front | clear
  deriving DecidableEq, Repr

/-- The state in the thread's record: 0 not there, 1 PARKED, 2 SAFE, 3 RUNNING. -/
def Pc.st : Pc → Nat
  | .out | .born | .j3 => 0
  | .pWait _ | .p3 _ => 1
  | .asleep | .l3 | .lWait | .rCnt true | .rFr true => 2
  | _ => 3

/-- The holder of the flag is at one of these. -/
def Pc.holds : Pc → Bool
  | .wait _ | .scan _ | .front | .clear => true
  | _ => false

/-- Objects may be moving. -/
def Pc.moves : Pc → Bool
  | .scan _ | .front => true
  | _ => false

structure Th where
  pc : Pc
  /-- The move its stack is up to date with. -/
  stk : Nat
  /-- The move its frontier register is up to date with. -/
  x : Nat
  /-- The count it noted when it stopped (0x10005010 in its window). -/
  snap : Nat
  /-- It has never run: it has no object and has published no SP. -/
  emp : Bool

structure S where
  /-- The stop flag: who holds it. -/
  flag : Option Nat
  /-- Region 0's count of collections. -/
  count : Nat
  /-- The move that the frontier in region 0's block is up to date with; `none` once the first thread has allocated since. -/
  front : Option Nat
  /-- How often the objects have moved.  No word of memory has it. -/
  gen : Nat
  /-- Someone read or wrote through an address that is none. -/
  flt : Bool
  th : Nat → Th

/-- What a thread that has the choice does. -/
inductive Act
  /-- Goes on; allocates; goes into a safe region; finds the flag set at an allocation; wants to collect; ends; polls in a loop. -/
  | go | alloc | sleep | park | collect | exit | poll
  deriving DecidableEq, Repr

def upd (f : Nat → Th) (i : Nat) (t : Th) : Nat → Th := fun k => if k = i then t else f k

/-- Thread `i`, now `t`. -/
def S.put (s : S) (i : Nat) (t : Th) : S := { s with th := upd s.th i t }

/-- It runs (again): one that is new gets its first objects now. -/
def Th.runs (t : Th) (g : Nat) : Th := { t with pc := .run, stk := if t.emp then g else t.stk, emp := false }

/-- After the look at the block: the early one goes round again, the other one runs. -/
def Th.looked (t : Th) (e : Bool) (g : Nat) : Th := if e then { t with pc := .l3 } else t.runs g

/-- The collector takes the stack of a thread `u`: made up to date if it was so before this move.  An old address that was not seen to last time is not repaired. -/
def Th.seen (u : Th) (g : Nat) : Th := { u with stk := if u.stk + 1 = g then g else u.stk }

/-- One step of thread `i`, of `n`; `none` if it cannot do that. -/
def next (v : V) (n : Nat) (s : S) (i : Nat) (a : Act) : Option S :=
  let t := s.th i
  let to (p : Pc) : Option S := some (s.put i { t with pc := p })
  if n ≤ i then none else
  match t.pc with
  | .out => to .born
  | .born => if a = .poll then some { s with flt := s.flt || (s.flag.isSome && !v.lim0) } else to .j3
  | .j3 => to .lFlag
  | .run =>
    match a with
    | .alloc => some { s with front := if i = 0 then none else s.front }
    | .sleep => to .sSnap
    | .park => if s.flag = none then none else to .pSnap
    | .collect => to .cas
    | .exit => if i = 0 then none else some (s.put i { t with pc := .out, emp := true })
    | _ => some s
  | .sSnap => some (s.put i { t with pc := .sPub, snap := s.count })
  | .sPub => some { s.put i { t with pc := .sSt } with front := if i = 0 then some t.x else s.front }
  | .sSt => to .asleep
  | .asleep => to .l3
  | .l3 => to .lFlag
  | .lFlag => if s.flag = none then to (.rCnt false) else to .l2
  | .l2 => to .lWait
  | .lWait => if s.flag = none then (if v.early then to (.rCnt true) else to .l3) else none
  | .rCnt e => if i ≠ 0 ∨ s.count = t.snap then some (s.put i (t.looked e s.gen)) else some (s.put i { t with pc := .rFr e, snap := s.count })
  | .rFr e => match s.front with
    | none => some { s with flt := true }
    | some g => some (s.put i ({ t with x := g }.looked e s.gen))
  | .pSnap => some (s.put i { t with pc := .pPub false, snap := s.count })
  | .pPub b => some { s.put i { t with pc := .p1 b } with front := if i = 0 then some t.x else s.front }
  | .p1 b => to (.pWait b)
  | .pWait b => if s.flag = none then to (.p3 b) else none
  | .p3 b => if v.recheck then to (.pChk b) else to (.pOut b)
  | .pChk b => if s.flag = none then to (.pOut b) else to (.pBack b)
  | .pBack b => to (.pWait b)
  | .pOut b => if b then to .cas else to (.rCnt false)
  | .cas => if s.flag = none then some { s.put i { t with pc := .wait 0 } with flag := some i } else to (.pPub true)
  | .wait j =>
    if n ≤ j then some { s.put i { t with pc := .scan 0, stk := if t.stk = s.gen then s.gen + 1 else t.stk } with gen := s.gen + 1 }
    else if j = i ∨ (s.th j).pc.st ≠ 3 then to (.wait (j + 1)) else none
  | .scan j =>
    if n ≤ j then some { s.put i { t with pc := .front } with count := s.count + 1 }
    else
      let u := s.th j
      let s' := s.put i { t with pc := .scan (j + 1) }
      if j = i ∨ u.pc.st = 0 ∨ (u.pc.st = 3 ∧ v.scan3 = false) then some s'
      else if u.emp then some { s' with flt := s.flt || !v.scan3 }
      else some (s'.put j (u.seen s.gen))
  | .front => some { s.put i { t with pc := .clear, x := if i = 0 then s.gen else t.x, snap := s.count } with front := some s.gen }
  | .clear => some { s.put i { t with pc := .run } with flag := none }

/-- The start: the first thread runs, `m` threads in all do, and all is up to date. -/
def init (m : Nat) : S := ⟨none, 0, some 0, 0, false, fun i => ⟨if i < m then .run else .out, 0, 0, 0, decide (m ≤ i)⟩⟩

/-- A run: who steps, and with what choice. -/
def steps (v : V) (n : Nat) : S → List (Nat × Act) → Option S
  | s, [] => some s
  | s, (i, a) :: l => (next v n s i a).bind fun s => steps v n s l

/-! ## What must not be -/

/-- Thread `i` runs with an address on its stack that is out of date. -/
def S.lost (s : S) (i : Nat) : Prop := (s.th i).pc = .run ∧ (s.th i).stk ≠ s.gen
/-- The first thread runs, and will allocate where the objects are no more. -/
def S.stale (s : S) : Prop := (s.th 0).pc = .run ∧ (s.th 0).x ≠ s.gen
/-- Thread `i` runs while thread `j` moves the objects. -/
def S.during (s : S) (i j : Nat) : Prop := (s.th i).pc = .run ∧ (s.th j).pc.moves = true

instance (s : S) (i : Nat) : Decidable (s.lost i) := inferInstanceAs (Decidable (_ ∧ _))
instance (s : S) : Decidable s.stale := inferInstanceAs (Decidable (_ ∧ _))
instance (s : S) (i j : Nat) : Decidable (s.during i j) := inferInstanceAs (Decidable (_ ∧ _))

/-- None of it, whichever threads one looks at. -/
structure S.Good (s : S) : Prop where
  flt : s.flt = false
  lost : ∀ i, ¬ s.lost i
  stale : ¬ s.stale
  during : ∀ i j, ¬ s.during i j

/-! ## All runs -/

/-- Another thread holds the flag. -/
def S.taken (s : S) (i : Nat) : Prop := s.flag ≠ none ∧ s.flag ≠ some i

/-- The condition that a3a12c59 needs: while another holds the flag, no thread wakes (goes on from a safe region or from a park, or looks at the block early), and no new one joins or polls. -/
def Calm (s : S) (i : Nat) (a : Act) : Prop := s.taken i →
  match (s.th i).pc with
  | .l3 | .j3 | .p3 _ | .rCnt true | .rFr true => False
  | .born => a ≠ .poll
  | .lFlag => (s.th i).emp = false
  | _ => True

/-- What a run can come to; with `c`, only by steps that are `Calm`. -/
inductive Reach (v : V) (n : Nat) (c : Bool) : S → Prop
  | init (m : Nat) (h0 : 0 < m) (h : m ≤ n) : Reach v n c (init m)
  | step {s s' : S} (i : Nat) (a : Act) (h : Reach v n c s) (hc : c = true → Calm s i a) (e : next v n s i a = some s') : Reach v n c s'

end A64proof.Stw
