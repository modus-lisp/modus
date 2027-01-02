import A64proof.BoxM
import A64proof.Lane
import A64proof.Block
import A64proof.Proofs.Cache
import A64proof.Ext
import A64proof.Handler
import A64proof.Sys
import A64proof.Slow
import A64proof.Thunk
import A64proof.Homes

/-!
# Programs: functions, branches, calls

A program (`Prog`) is numbered functions, each a frame size and its instructions, with branches by
index.  The five instructions of a bounds check are one here, `Ins.bchk`, as the translator takes them.  `Runs E P f pc z B K R`: function `f`, at instruction `pc` in the activation
`B` with the vregs in `K` unknown, ends as `R` says: at its
`:ret`, or by a longjmp to a handler armed before (`End`).  It is a big-step relation, so it speaks of the runs that end.  It gives a run no
meaning when

* an instruction computes with a vreg that is unknown (never set, or lost in a call or a
  template): unknown words may only be moved, pushed, popped and stored to frame slots;
* it reads a frame slot never written, or pops more than was pushed;
* it reads or writes memory in the stack or among the system's addresses, the word that counts the threads among them;
* a signal comes, or a GC check calls the collector with VA unknown, on a stack that is not one of whole words, or without what `Gc.pre` asks: such a run can only end at the call (`End.coll`);
* a divisor is 0 or an operand of `div` or `mod` is not a fixnum (`XOp.pre`);
* a checked sum or product overflows, or a thread asks for the world to stop, and the program does not say what is behind that (`Prog.gen`, `Prog.stw`);
* it comes to an instruction no slice has, or one the spec lacks;
* it reads the closure environment where nothing set it;
* it uses the thread's window (`XOp.win`, the handler traps, the argument count) when that is not where it was at the start, `E.fs`;
* it saves a context with V4 or the closure environment unknown, or switches away with a handler armed since the function was entered;
* a `setjmp` finds 170 handlers armed, or a `longjmp` none of the program's;
* an `&rest` function has fewer slots than arguments to copy, or an argument count of 2^31 or more;
* a block operation's span runs over the end of memory, or it moves words and its count is not a fixnum;
* a system call is one that does not come back as `Kernel.lean` says (`nrOkA`), or is `raw` with a number it has no meaning for (`SysA.pre`), or the kernel writes a byte that is not the program's;
* the stack runs out: `z` is the free bytes below SP when `f` was entered, and every instruction
  wants its frame, the pushed words and one pushed word more inside them, and a block operation of words with threads two.

**A call.**  The callee starts with the caller's registers but V9-V15 (`goIn`), an empty operand stack,
nothing in its frame slots, and the caller's pushed words above it.  When it returns the caller has
its pushed words and its frame again, V4-V13 (the callee's prologue saved their registers) and V14,
V15 (in the caller's own frame); VR is the result; VA, VL and VN are the callee's.  V0-V3 are
unknown.  When the callee ends by a longjmp, so does the caller.

**A handler.**  `setjmp` arms one and goes on with NIL in VR (`arm`).  When the run from there ends by a longjmp to that handler,
the function goes on after the `setjmp` once more, with T in VR (`land`, `kLand`).

**A system call.**  The kernel's answers are settled beforehand (`E.kern`); the activation's `w` is what the program has asked, the
last first.  V0 and VR hold the result; V1-V3 are lost.  `exit` and `exit_group` end the run (`End.exit`).

**A context switch.**  `restore-ctx` leaves this stack.  How the machine is when something comes back to it is the next of `E.kern`'s answers.  The run ends
(`End.away`), for the callers too, unless the answer names a `save-ctx` of an activation on this stack: that one goes on there (`Runs.resume`).

**An allocation.**  Where the collector's bitmaps are the system's (`Env.C`) nothing is said of the marks (`Runs.op`, `Runs.b`).  A program may count them among its own bytes; then
its memory has them after it (`Runs.opM`, `Runs.bM`), and `Proofs/Kept.lean` says that the heap stays as a collection asks.

**A collection.**  At a GC check without room the collector is called.  What it makes of the words is settled beforehand, as the kernel's answers are (`E.gc`).  The function goes on with its vregs, frame
slots, pushed words and arguments so changed, VA and VL new (`Runs.gcOn`, `Act.gcd`), and so do its callers when it returns: an end says which collections there were (`Act.mvs`, `End.afts`).
The run may also be followed only up to the call (`Runs.gc`).  `Proofs/Settled.lean` has an `E.gc` that is what the collector's own code does.

**An overflow.**  The checked arithmetic calls a function of the program's with the two operands (`genB`, `Runs.slow`); after it Vd holds the result, VA, VL
and VN are the callee's, and everything else is as it was (`gotA`).

**The end.**  At an instruction the CPU refuses, or at the trap that calls the collector, the run ends (`End.stop`).  So it does where the shared-store guard
refuses a store or a block operation (`Runs.opR`, `Runs.blkR`): nothing is stored, and the thread's window says where (`refMem`).
-/

namespace A64proof
open Mvmproof

/-- What a cold call is made of, but for the call (below). -/
inductive SIns where
  | push (r : Nat)
  | pop (d : Nat)
  | mov (d s : Nat)
  | nargs (n : Nat)
  deriving Repr, Inhabited

/-- What a cold call calls: a function by `bl`, or, in code made at run time, the one whose address is then in the linkage cell at `a`. -/
inductive Callee where
  | fn (g : Nat)
  | cell (a : UInt64)
  deriving Repr, Inhabited

inductive Ins where
  | op (o : Op)
  /-- a conditional branch, or `:br`, to instruction `t` -/
  | br (o : Op) (t : Nat)
  /-- `cmp-imm x 0; blt t; array-len d a; cmp x d; bge t` (`bchk_five`) -/
  | bchk (x d a t : Nat)
  | fr (o : FOp)
  | call (g : Nat)
  /-- `call-ind Vr`: the function whose tagged address `Vr` holds -/
  | callInd (r : Nat)
  /-- code made at run time: a call of the function whose address is, at that time, in the linkage cell at `a`.  The cell is the program's own memory -/
  | callC (a : UInt64)
  | ret
  /-- slice 7's family (`Ext.lean`) -/
  | x (o : XOp)
  /-- the closure environment gets Vr, before a call; Vd gets it, at a closure's entry -/
  | setCenv (r : Nat)
  | getCenv (d : Nat)
  /-- the doubles in the FP vregs (`Fp.lean`) -/
  | f (o : FpOp)
  /-- a new box (`Box.lean`) -/
  | b (o : BOp)
  /-- a single in an FP vreg, or a packed array's lane (`Lane.lean`) -/
  | lane (o : LaneOp)
  /-- `bulk-move`, `bulk-fill` (`Block.lean`): the operation is mvmproof's -/
  | blk (o : Mvmproof.BOp)
  /-- a shared cold call (`a64-cold-call-match`): `pre`, a call of `c`, `post`, and to instruction `t`.
  The translator puts these instructions once behind the program for all the places that have the same ones -/
  | cold (pre : List SIns) (c : Callee) (post : List SIns) (t : Nat)
  /-- `trap #x0510`: arms a handler; VR is NIL, and T when a longjmp comes back to it.  `v`: where the routine is, when the code finds its address in
  the word `pushV`, as code made at run time does (`popV` for the next two) -/
  | setjmp (v : Option UInt64 := none)
  /-- `trap #x0511`: to the handler armed last, which it disarms -/
  | longjmp (v : Option UInt64 := none)
  /-- `trap #x0512`: disarms the handler armed last -/
  | clearH (v : Option UInt64 := none)
  /-- `trap #x0530`: an `&rest` function's arguments past the fourth, from the caller's pushed words to the slots from 4 on -/
  | copyArgs
  /-- a system-call trap: `three` is #x0502, `six` #x050B -/
  | sys (k : SysK)
  /-- a system call with its number in the trap (`SysA`) -/
  | sysA (k : SysA)
  /-- `trap #x0310`, `#x0311`: VR gets the time, or the ticks a second -/
  | clock (freq : Bool)
  /-- `trap #x0531`: VR gets the address of V0 bytes for new code -/
  | page
  /-- `trap #x0532`: a call of the function at the address V0 (a fixnum), one unknown word under what it finds on the stack -/
  | jit
  /-- `trap #x0300`: V0's character to standard output -/
  | serial
  /-- `trap #x0500`: `exit_group` with V0 -/
  | exit
  /-- `trap #x0541`: the thread's window from here on is the one at V0, a fixnum -/
  | setTp
  /-- `trap #x0540`: V0 the new thread's number, a fixnum -/
  | clone
  /-- `trap #x0520`: the signal handler installed -/
  | signals
  /-- `save-ctx Vq`: this context (SP, x29, x27, x19, where to go on) to the area whose address, untagged, is in Vq; Vq is 0, and 2 (the
  fixnum 1) when a switch comes back to it -/
  | saveCtx (q : Nat)
  /-- `restore-ctx Vq`: to the context in the area whose address is in Vq -/
  | restoreCtx (q : Nat)
  /-- Vs to Vd: a read or a write of a frame slot that has a register (`Homes.lean`) -/
  | movH (d s : Nat)
  /-- FRAME-ENTER with the slots of `hs` in registers -/
  | enterH (np : Nat) (hs : List (Nat × Nat))
  /-- `trap #x0542`, and `#x0543` (`out`), of a thread that others know of: what they leave is in `Env.gc`, as for a collection.  With no thread table, or in
  code that no other thread runs beside, the trap is `.x (.safe out)` -/
  | trap (out : Bool)
  /-- `trap #x0543` of a thread whose words others may move while it is in the safe region: what is in the registers then is old -/
  | wake
  /-- `yield`'s poll, in a thread that others stop: what it finds in the flag is in `Env.gc`.  Where the flag is the program's own to read, the poll is
  `.x (.poll off false)` -/
  | look (off : Int)
  /-- an instruction the CPU refuses, or the call of the collector: the run ends there -/
  | stop (o : Stop)
  /-- an instruction the spec does not have (its opcode): no run goes through it -/
  | other (opc : Nat)
  deriving Inhabited

/-- A run may go through it. -/
def Ins.spec : Ins → Bool
  | .other _ => false
  | .op o => Covered o
  | .x o => decide o.ok
  | .look off => decide (XOp.poll off false).ok
  | .f o => decide (okF o)
  | .b o => decide o.ok
  | .lane o => decide o.ok
  | .blk o => decide (okBlk o)
  | .setCenv r | .getCenv r => decide (okReg r)
  | .sys k => sysOk k
  | .saveCtx q | .restoreCtx q => decide (okCtx q)
  | .movH d s => decide (okReg d) && decide (okReg s)
  | .enterH _ hs => decide (okHs hs)
  | _ => true

structure Fn where
  n : Nat
  body : List Ins

/-- A thunk that the JIT writes: it goes on to a function, by the address in its own cache word (`cache`; one kind has none) if that is not 0, else to
function `to`, which finds in the thread's window which name was called: `idx` (`Thunk.lean`). -/
structure Thk where
  cache : Bool
  idx : Nat
  to : Nat
  deriving Repr, Inhabited, DecidableEq

structure Prog where
  fn : Nat → Option Fn
  /-- the function a tagged address means -/
  ptr : UInt64 → Option Nat
  /-- the `save-ctx` (function, index) that a saved context's address goes on at -/
  lab : UInt64 → Option (Nat × Nat) := fun _ => none
  /-- the signal handler's address: it is in the words of the `trap #x0520` that installs it (function, index) -/
  sig : Nat → Nat → UInt64 := fun _ _ => 0
  /-- the functions behind the checked arithmetic, when the slow ways are in the description -/
  gen : Gen → Option Nat := fun _ => none
  /-- `yield`'s slow way is in the description -/
  stw : Bool := false
  /-- the thunk that a tagged address means -/
  thk : UInt64 → Option Thk := fun _ => none
  /-- a function that was defined again, its call pad patched: where the pad has the address that calls go to now -/
  pad : Nat → Option UInt64 := fun _ => none
  /-- the address behind the shared-store guard's call at an instruction (function, index): a refusal writes it -/
  site : Nat → Nat → UInt64 := fun _ _ => 0

/-- An instruction's words up to the one behind the guard's call; 0 when it does not call it. -/
def gSite : Ins → Nat
  | .op o => gEnd o
  | .blk o => if o.barrier then gBlk o else 0
  | _ => 0

/-- The caller's activation after the call, `s1` being the callee's last state, `w` what had been asked of the kernel by then. -/
def backA (B : Act) (s1 : S) (w : List Ev) : Act :=
  { B with s := ⟨fun v => if 4 ≤ v ∧ v ≤ 15 then B.s.reg v else s1.reg v, none, none, s1.mem⟩, w := w, fp := fun _ => none }

/-- The vregs unknown after a call, and those unknown in the callee. -/
def kBack (K K1 : Nat → Bool) : Nat → Bool := fun v => if 4 ≤ v ∧ v ≤ 15 then K v else if 16 ≤ v then K1 v else true
def kIn (K : Nat → Bool) : Nat → Bool := fun v => K v || (9 ≤ v && v ≤ 15)

/-- What a callee finds in the registers.  V9-V15 are no way to give it anything (`kIn`), so here they are 0, whatever is in the machine's: its run is the same
wherever its caller keeps its own values. -/
def inReg (r : Nat → UInt64) : Nat → UInt64 := fun v => if 9 ≤ v ∧ v ≤ 15 then 0 else r v
def inS (s : S) : S := { s with reg := inReg s.reg }
def _root_.Mvmproof.Act.goIn (B : Act) (up : List (Option UInt64)) : Act := { B with s := inS B.s }.enter up

/-- The free bytes a frame of `n` slots and `len` pushed words leave have room for a push. -/
def Fits (n len z : Nat) : Prop := 112 + localsOf n + 16 * len + 16 ≤ z

/-- The free bytes below SP at a call made from such a frame. -/
def down (n len z : Nat) : Nat := z - 112 - localsOf n - 16 * len

/-- Where the thread's window is, by the program's log. -/
def tpOf (E : Env) (w : List Ev) : UInt64 := tpW E.kern E.fs w

/-- The instructions around a cold call's call, one after the other, with at most `D` words pushed. -/
inductive Line (E : Env) (D : Nat) : List SIns → Act → (Nat → Bool) → Act → (Nat → Bool) → Prop
  | nil {B K} : Line E D [] B K B K
  | push {B K r l B' K'} : okReg r → B.stack.length < D →
      Line E D l { B with stack := known K B.s r :: B.stack } K B' K' → Line E D (.push r :: l) B K B' K'
  | pop {B K d l B1 B' K'} : okReg d → stepF 0 K B (.pop d) = some B1 →
      Line E D l B1 (kF K B (.pop d)) B' K' → Line E D (.pop d :: l) B K B' K'
  | mov {B K d s l B' K'} : okReg d → okReg s → K s = false →
      Line E D l { B with s := B.s.set d (B.s.reg s) } (kAfter (.mov d s) K) B' K' → Line E D (.mov d s :: l) B K B' K'
  /-- of a vreg that may hold nothing: then so may Vd -/
  | movU {B K d s l B' K'} : okReg d → okReg s → K s = true →
      Line E D l B (kU K d) B' K' → Line E D (.mov d s :: l) B K B' K'
  | nargs {B K n l B' K'} : n < 256 → tpOf E B.w = E.fs → (∀ i : Nat, i < 4 → E.O (E.fs + nargsA + i.toUInt64)) →
      Line E D l { B with s := stepX E.fs B.s (.tls (.setNargs n)) } K B' K' → Line E D (.nargs n :: l) B K B' K'

/-- An activation after the collections `gs`, the first of them first; each is the number of the kernel's answers before it. -/
def _root_.Mvmproof.Act.mvs (gc : Nat → Gc) : List Nat → Act → Act
  | [], B => B
  | n :: gs, B => (B.mv (gc n)).mvs gc gs

/-- An activation after the collection that its GC check called: it asked for the time twice. -/
def _root_.Mvmproof.Act.gcd (B : Act) (g : Gc) : Act := { B.mv g with w := .call (clkCall false) g.n2 :: .call (clkCall false) g.n1 :: B.w }

/-- An activation after a trap into a safe region, or out of one, that others know of: memory is what is there when it is over, VR is NIL.  One entry in the log
is its own. -/
def _root_.Mvmproof.Act.trapd (B : Act) (g : Gc) : Act :=
  { B.mv g with s := (((B.mv g).s.set 16 ((B.mv g).s.reg 19)).clobber), w := .call (clkCall false) g.n1 :: B.w }

/-- After a safe region in which the words have moved: what is in the registers is old, but for VA, VL, VN, and VR, which is NIL. -/
def _root_.Mvmproof.Act.waked (B : Act) (g : Gc) : Act := { B.trapd g with cenv := none }
def kWake (K : Nat → Bool) : Nat → Bool := fun v => if v = 16 then false else if 17 ≤ v ∧ v ≤ 19 then K v else true

/-- After a poll that has found in the flag what others wrote.  It has an entry of its own in the log. -/
def _root_.Mvmproof.Act.looked (B : Act) (g : Gc) : Act := { B with s := B.s.clobber, w := .call (clkCall false) g.n1 :: B.w }

/-- How a run ends.  `ret r Kr`: at its `:ret`, in the state `r`, the vregs in `Kr` unknown.  `thr d s Kt B KB`: by a
longjmp to the handler at depth `d` (the one armed last), `s` the state then (its memory; VA, VL and VN, `Kt` saying
which are unknown), and `B` the activation of the handler's owner as that left it last (at the longjmp, or at the call the
longjmp came out of), `KB` its unknown vregs.  `s.reg 27` is x27, the closure environment.  `exit c s w`: the process ends with the code `c`.
`stop i s K w`: at the word `i`, of an instruction that no run goes past.  `away a M B KB w`: a context switch left this stack and one came back to it: the
machine is as `a` says, the program's memory `M`; `B` and `KB` are as in `thr`, of the activation that switched away or of one that called it.  `coll s K w gs W`: a GC check
found no room and called the collector, `s` the state then: the run is not followed further.  `W` says which words this activation and its callers hold (`Held`).  `w` is always what the kernel had been asked, and `gs` the collections the run went through,
the first first: what the callers' words have become follows from it (`Act.mvs`), and `B` in `thr` and `away` is as they left it. -/
inductive End where
  | ret (r : S) (Kr : Nat → Bool) (w : List Ev) (gs : List Nat := [])
  | thr (d : Nat) (s : S) (Kt : Nat → Bool) (B : Act) (KB : Nat → Bool) (w : List Ev) (gs : List Nat := [])
  | exit (c : UInt64) (s : S) (w : List Ev)
  | stop (i : UInt32) (s : S) (K : Nat → Bool) (w : List Ev)
  | away (a : Ans) (M : Nat → UInt8) (B : Act) (KB : Nat → Bool) (w : List Ev) (gs : List Nat := [])
  | coll (s : S) (K : Nat → Bool) (w : List Ev) (gs : List Nat) (W : Bool → UInt64 → Prop)

def End.w : End → List Ev
  | .ret _ _ w _ | .thr _ _ _ _ _ w _ | .exit _ _ w | .stop _ _ _ w | .away _ _ _ _ w _ | .coll _ _ w _ _ => w

/-- The same end, collection `n` coming before the run, and the collections `gs`. -/
def End.aft (n : Nat) : End → End
  | .ret r Kr w gs => .ret r Kr w (n :: gs)
  | .thr d s Kt B KB w gs => .thr d s Kt B KB w (n :: gs)
  | .away a M B KB w gs => .away a M B KB w (n :: gs)
  | .coll s K w gs W => .coll s K w (n :: gs) W
  | R => R
def End.afts : List Nat → End → End
  | [], R => R
  | n :: gs, R => (End.afts gs R).aft n

/-- An activation has the word `x`: in a slot, parked by a `setjmp` (V9-V13, at 265 to 269: `arm`), pushed, as an argument on the stack, as the closure environment, or in a vreg, V17 and V18 left out.  `call`: at a call, only in one that the callee
saves or that is in the frame, V4-V15.  In V9-V13 only with `h`: a function with slots in registers and the same without do not agree there. -/
def Held (n : Nat) (K : Nat → Bool) (B : Act) (call h : Bool) (x : UInt64) : Prop :=
  (∃ i, (i < n ∨ 265 ≤ i ∧ i ≤ 269) ∧ B.slot i = some x) ∨ some x ∈ B.stack ∨ some x ∈ B.up ∨ B.cenv = some x ∨
    ∃ v, okReg v ∧ v ≠ 17 ∧ v ≠ 18 ∧ K v = false ∧ B.s.reg v = x ∧ (call = true → 4 ≤ v ∧ v ≤ 15) ∧ (9 ≤ v ∧ v ≤ 13 → h = true)

/-- The same end for the caller, whose activation was `B` at the call: at a collection its words are held, too, as the collections before that one have left them. -/
def End.under (gc : Nat → Gc) (n : Nat) (K : Nat → Bool) (B : Act) : End → End
  | .coll s K1 w gs W => .coll s K1 w gs fun h x => W h x ∨ Held n K (B.mvs gc gs) true h x
  | R => R

/-- No caller goes on after it. -/
def End.over : End → Bool
  | .exit .. | .stop .. | .coll .. => true
  | _ => false

/-- After a system call answered `a`: V0 and VR the result, the kernel's bytes written. -/
def sysdA (B : Act) (k : SysK) (a : Ans) : Act :=
  { B with s := ⟨fun v => if v = 0 ∨ v = 16 then a.ret + a.ret else B.s.reg v, none, none, a.put B.s.mem⟩, w := .call (k.call B.s.reg) B.s.mem :: B.w, fp := fun _ => none }

def sysdN (B : Act) (k : SysA) (a : Ans) : Act :=
  { B with s := ⟨fun v => if v = 0 ∨ v = 16 then k.res a.ret else B.s.reg v, none, none, a.put B.s.mem⟩, w := .call (k.call B.s.reg) B.s.mem :: B.w, fp := fun _ => none }

/-- After the clock was read, the answer `a`. -/
def clockd (B : Act) (freq : Bool) (a : Ans) : Act :=
  { B with s := B.s.set 16 (a.ret + a.ret), w := .call (clkCall freq) B.s.mem :: B.w }

/-- After a page from the arena, and after one from the kernel. -/
def pageBump (B : Act) : Act :=
  let cur := readZ B.s.mem bumpA 8
  { B with s := ⟨fun v => if v = 0 ∨ v = 16 then cur + cur else B.s.reg v, none, none, writeN B.s.mem bumpA (cur + pageSz (B.s.reg 0)) 8⟩ }
def pageMap (B : Act) (a : Ans) : Act :=
  { B with s := ⟨fun v => if v = 0 ∨ v = 16 then a.ret + a.ret else B.s.reg v, none, none, a.put B.s.mem⟩, w := .call (pageCall (B.s.reg 0)) B.s.mem :: B.w, fp := fun _ => none }

/-- At `%JIT-CALL`'s call, `x` the word it pushed. -/
def jitB (B : Act) (x : Option UInt64) : Act := { B with s := B.s.set 0 (sarW (B.s.reg 0) 1), stack := x :: B.stack }

/-- The vregs unknown after a system call, and after a character out. -/
def kSys (K : Nat → Bool) : Nat → Bool := fun v => if v = 0 ∨ v = 16 then false else if v ≤ 3 then true else K v
def kOut (K : Nat → Bool) : Nat → Bool := fun v => K v || v == 0 || v == 1 || v == 2 || v == 16

/-- After `setjmp`, on the way in: VR is NIL, one handler more, and V9-V13 are parked in the frame: in the words
`slot (256 + v)`, which no instruction can name (a frame has at most 256 slots). -/
def arm (K : Nat → Bool) (B : Act) : Act :=
  { B with s := (B.s.set 16 (B.s.reg 19)).clobber, hd := B.hd + 1,
           slot := fun i => if 265 ≤ i ∧ i ≤ 269 then known K B.s (i - 256) else B.slot i, fp := fun _ => none }

/-- T (`#xDEAD1009`) -/
def tW : UInt64 := 0xDEAD1009

/-- Where a longjmp to `B`'s handler lands, `B` being the activation at the setjmp and `B'` its owner as it left it: VR is
T; V9-V13 are what the owner parked last (a setjmp inside the body parks over this one's); V14, V15 and the slots are as
the owner left them; the operand stack is its words up to the setjmp's depth; VA, VL, VN and the memory are the
thrower's (`s`); the rest is lost. -/
def land (B : Act) (s : S) (Kt : Nat → Bool) (B' : Act) (w : List Ev) : Act :=
  { B with s := ⟨fun v => if v = 16 then tW else if 9 ≤ v ∧ v ≤ 13 then (B'.slot (256 + v)).getD 0 else if v = 14 ∨ v = 15 then B'.s.reg v else s.reg v,
                 none, none, s.mem⟩,
           stack := B'.stack.drop (B'.stack.length - B.stack.length), slot := B'.slot, cenv := if Kt 27 then none else some (s.reg 27), w := w, fp := fun _ => none }

def kLand (Kt : Nat → Bool) (B' : Act) (KB : Nat → Bool) : Nat → Bool := fun v =>
  if v = 16 then false else if 9 ≤ v ∧ v ≤ 13 then (B'.slot (256 + v)).isNone else if v = 14 ∨ v = 15 then KB v else if 17 ≤ v then Kt v else true

/-- The thrower's state, x27 with it. -/
def _root_.Mvmproof.Act.thrown (B : Act) : S := { B.s with reg := upd B.s.reg 27 (B.cenv.getD 0) }
def _root_.Mvmproof.Act.kThrown (B : Act) (K : Nat → Bool) : Nat → Bool := fun v => if v = 27 then B.cenv.isNone else K v

/-! ### Threads, and other stacks -/

/-- After `trap #x0541`: V0 is 0. -/
def tpdA (B : Act) : Act :=
  { B with s := ⟨fun v => if v = 0 ∨ v = 16 then 0 else B.s.reg v, none, none, B.s.mem⟩, w := .call (tpCall (sarW (B.s.reg 0) 1)) B.s.mem :: B.w, fp := fun _ => none }

/-- After `clone`, in the thread that asked. -/
def clonedA (B : Act) (a : Ans) : Act :=
  { B with s := ⟨fun v => if v = 0 ∨ v = 16 then a.ret + a.ret else B.s.reg v, none, none, a.put B.s.mem⟩, w := .call (cloneCall B.s.reg) B.s.mem :: B.w, fp := fun _ => none }
def kRes (K : Nat → Bool) : Nat → Bool := fun v => if v = 0 ∨ v = 16 then false else K v

/-! `trap #x0520`: the handler for SIGSEGV, SIGBUS, SIGFPE and SIGILL, 64 KiB from the kernel for its stack, and, if it got them, that stack told.
Whatever the kernel answers to the first four and the last goes by unseen. -/

/-- One more call: the memory and the log after it. -/
def askA (κ : Nat → Ans) (x : (Nat → UInt8) × List Ev) (c : KCall) : (Nat → UInt8) × List Ev := ((κ x.2.length).put x.1, .call c x.1 :: x.2)
def altMapCall : KCall := ⟨9, 0, 0x10000, 3, 0x22, 0xFFFFFFFFFFFFFFFF, 0⟩
def sigsRun (κ : Nat → Ans) (h : UInt64) (l : List Nat) (x : (Nat → UInt8) × List Ev) : (Nat → UInt8) × List Ev := l.foldl (fun x n => askA κ x (sigCall n h)) x
def altRun (κ : Nat → Ans) (x : (Nat → UInt8) × List Ev) : (Nat → UInt8) × List Ev :=
  let p := (κ x.2.length).ret
  if p.toNat + 4095 < 2 ^ 64 then askA κ (askA κ x altMapCall) (altCall p) else askA κ x altMapCall
/-- After it: V0 and VR are NIL, V19's value; V1-V3 are lost. -/
def signalsA (B : Act) (κ : Nat → Ans) (h : UInt64) : Act :=
  let x := altRun κ (sigsRun κ h sigNrs (B.s.mem, B.w))
  { B with s := ⟨fun v => if v = 0 ∨ v = 16 then B.s.reg 19 else B.s.reg v, none, none, x.1⟩, w := x.2, fp := fun _ => none }
def kSig (K : Nat → Bool) : Nat → Bool := fun v => if v = 0 ∨ v = 16 then K 19 else if v < 4 then true else K v

/-- Memory with a context in the area at `a`. -/
def ctxMem (M : Nat → UInt8) (a sp bp cx v4 ip : UInt64) : Nat → UInt8 :=
  write64 (write64 (write64 (write64 (write64 M a sp) (a + 8) bp) (a + 0x10) cx) (a + 0x18) v4) (a + 0x28) ip
/-- The words of an area, all the program's. -/
def Env.area (E : Env) (a : UInt64) : Prop := ∀ o ∈ [0, 8, 0x10, 0x18, 0x28], ∀ i : Nat, i < 8 → E.O (a + o + i.toUInt64)

/-- After `save-ctx Vq`, on the way in (`x` is 0). -/
def ctxRegs (q : Nat) (x : UInt64) (r : Nat → UInt64) : Nat → UInt64 := fun v => if v = 0 ∨ v = 16 ∨ v = q then x else r v
def kCtx (q : Nat) (K : Nat → Bool) : Nat → Bool := fun v => if v = 0 ∨ v = 16 ∨ v = q then false else K v
def savedA (B : Act) (q : Nat) (M : Nat → UInt8) : Act := { B with s := ⟨ctxRegs q 0 B.s.reg, none, none, M⟩ }

/-- What the log says of a switch away, to the context at Vq. -/
def leaveCall (E : Env) (B : Act) (q : Nat) : KCall :=
  let r := fun o => readZ B.s.mem (B.s.reg q + o) 8
  ⟨0x100000003, r 0, r 8, r 0x10, r 0x18, r 0x28, tpOf E B.w⟩

/-- The activation `B` that a switch comes back to at its `save-ctx Vq`: `B'` is what it was when this stack was left, `len` how many of its words are
pushed; the registers are what the switch found, V14, V15, the slots and the words are in the frame and so as they were. -/
def backC (B B' : Act) (q len : Nat) (a : Ans) (M : Nat → UInt8) (w : List Ev) : Act :=
  { B with s := ⟨ctxRegs q 2 fun v => if v = 14 ∨ v = 15 then B'.s.reg v else a.reg (dreg v), none, none, M⟩,
           stack := B'.stack.drop (B'.stack.length - len), slot := B'.slot, cenv := some (a.reg 27), w := w, fp := fun _ => none }
def kBackC (KB : Nat → Bool) : Nat → Bool := fun v => if v = 14 ∨ v = 15 then KB v else false

/-- An overflow at the `XOp` `o`, of Va and Vb, the function `g` behind it.  It wants two pushed words, and the thread's window where it was. -/
structure GenAt (E : Env) (P : Prog) (F : Fn) (pc z : Nat) (B : Act) (K : Nat → Bool) (o : XOp) (g d a b : Nat) : Prop where
  ins : F.body[pc]? = some (.x o)
  gen : ∃ k, o.gen = some (k, d, a, b) ∧ P.gen k = some g
  ok : o.ok
  fit : Fits F.n (2 + B.stack.length) z
  tp : tpOf E B.w = E.fs
  cnt : ∀ i : Nat, i < 4 → E.O (E.fs + nargsA + i.toUInt64)
  ka : K a = false
  kb : K b = false
  over : ¬ o.pre B.s

/-- The activation at the call, its two pushed words unknown to the callee. -/
def genU (E : Env) (B : Act) (a b : Nat) : Act := genB E.fs B a b (none :: none :: B.stack)

/-- Where a thunk has its cache, from its tagged address. -/
def thkC (w : UInt64) : UInt64 := w + 85

/-- A call of the tagged address `w` arrives at function `g`, the memory being `M` before and `N` then, the thread's window at `t`.  A thunk's cache may hold
another thunk's address. -/
inductive Thru (E : Env) (P : Prog) (t : UInt64) (M : Nat → UInt8) : UInt64 → Nat → (Nat → UInt8) → Prop
  | fn {w g} : P.ptr w = some g → Thru E P t M w g M
  | hit {w g N T} : P.thk w = some T → T.cache = true → (∀ i : Nat, i < 8 → E.O (thkC w + i.toUInt64)) → readZ M (thkC w) 8 ≠ 0 →
      Thru E P t M (readZ M (thkC w) 8 + 3) g N → Thru E P t M w g N
  | miss {w T} : P.thk w = some T → (T.cache = true → (∀ i : Nat, i < 8 → E.O (thkC w + i.toUInt64)) ∧ readZ M (thkC w) 8 = 0) →
      (∀ i : Nat, i < 4 → E.O (t + idxA + i.toUInt64)) → Thru E P t M w T.to (writeN M (t + idxA) (UInt64.ofNat T.idx) 4)

/-- A call of `g0`, whose pad was patched, arrives at `g`. -/
def Red (E : Env) (P : Prog) (t : UInt64) (s : S) (g0 g : Nat) (N : Nat → UInt8) : Prop :=
  ∃ c, P.pad g0 = some c ∧ (∀ i : Nat, i < 8 → E.O (c + i.toUInt64)) ∧ Thru E P t s.mem (readZ s.mem c 8 + 3) g N

/-- With the memory `N`, as a thunk may leave it. -/
def _root_.Mvmproof.Act.withM (B : Act) (N : Nat → UInt8) : Act := { B with s := { B.s with mem := N } }

/-- Instruction `i` calls function `g`, as things are now: `g`'s tagged address is in Vq, or its address, untagged, is in the cell. -/
def Late (E : Env) (P : Prog) (t : UInt64) (s : S) (K : Nat → Bool) : Ins → Nat → (Nat → UInt8) → Prop
  | .callInd q, g, N => okReg q ∧ K q = false ∧ Thru E P t s.mem (s.reg q) g N
  | .callC a, g, N => (∀ i : Nat, i < 8 → E.O (a + i.toUInt64)) ∧ Thru E P t s.mem (readZ s.mem a 8 + 3) g N
  | .call g0, g, N => Red E P t s g0 g N
  | _, _, _ => False

/-- A cold call's callee is function `g`, as things are. -/
def Calls (E : Env) (P : Prog) (t : UInt64) (s : S) : Callee → Nat → (Nat → UInt8) → Prop
  | .fn g', g, N => (P.pad g' = none ∧ g' = g ∧ N = s.mem) ∨ Red E P t s g' g N
  | .cell a, g, N => (∀ i : Nat, i < 8 → E.O (a + i.toUInt64)) ∧ Thru E P t s.mem (readZ s.mem a 8 + 3) g N

/-- The word at `a`, the program's own, holds the address that the code relies on. -/
def Via (E : Env) (s : S) (a : UInt64) (v : Option UInt64) : Prop := ∀ w, v = some w → (∀ i : Nat, i < 8 → E.O (a + i.toUInt64)) ∧ readZ s.mem a 8 = w

inductive Runs (E : Env) (P : Prog) : Nat → Nat → Nat → Act → (Nat → Bool) → End → Prop
  | op {f pc z B K R F o s'} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.op o) →
      Can E K B.s o → step B.s o = .next s' → (∀ p ∈ pairOf B.s.reg o, E.Lets (tpOf E B.w) B.s.mem p.1 p.2) →
      Runs E P f (pc + 1) z { B with s := outS o B.s s' } (kAfter o K) R → Runs E P f pc z B K R
  /-- an allocation in a program that counts the collector's bitmaps among its own bytes: its memory has the marks, too (`outM`).  The object is apart from the
  bytes they are in (`Env.lend`).  Where the bitmaps are the system's the rule is `op`, and nothing is said of them -/
  | opM {f pc z B K R F o s'} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.op o) → InAlloc o = true →
      (∀ x, Bt E.g (B.s.reg 17) x → E.O x) → Can (E.lend (B.s.reg 17)) K B.s o → step B.s o = .next s' →
      Runs E P f (pc + 1) z { B with s := outM E.g o B.s s' } (kAfter o K) R → Runs E P f pc z B K R
  /-- the shared-store guard refuses: the run ends at its word 0, before the store -/
  | opR {f pc z B K F o p} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.op o) → InBarrier o = true → o.ok → (∀ v ∈ uses o, K v = false) →
      pairOf B.s.reg o = some p → E.Refuses (tpOf E B.w) B.s.mem p.1 p.2 →
      Runs E P f pc z B K (.stop 0 { B.s with mem := refMem B.s.mem (tpOf E B.w) (P.site f pc) } K B.w)
  /-- a move of a vreg that may hold nothing: then so may Vd -/
  | movU {f pc z B K R F d s} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.op (.mov d s)) →
      okReg d → okReg s → K s = true →
      Runs E P f (pc + 1) z B (kU K d) R → Runs E P f pc z B K R
  | brNext {f pc z B K R F o t s'} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.br o t) →
      o.isBr = true → o.ok → (∀ v ∈ uses o, K v = false) → step B.s o = .next s' →
      Runs E P f (pc + 1) z { B with s := s' } (kAfter o K) R → Runs E P f pc z B K R
  | brJump {f pc z B K R F o t s'} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.br o t) →
      o.isBr = true → o.ok → (∀ v ∈ uses o, K v = false) → step B.s o = .jump s' →
      Runs E P f t z { B with s := s' } (kAfter o K) R → Runs E P f pc z B K R
  | bchkOn {f pc z B K R F x d a t s'} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.bchk x d a t) →
      okReg x → x ≠ d ∧ x ≠ other d → K x = false → Can E K B.s (.arrayLen d a) → step B.s (.arrayLen d a) = .next s' →
      oob (B.s.reg x) (s'.reg d) = false →
      Runs E P f (pc + 1) z { B with s := s' } (kAfter (.arrayLen d a) K) R → Runs E P f pc z B K R
  | bchkBad {f pc z B K R F x d a t s'} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.bchk x d a t) →
      okReg x → x ≠ d ∧ x ≠ other d → K x = false → Can E K B.s (.arrayLen d a) → step B.s (.arrayLen d a) = .next s' →
      oob (B.s.reg x) (s'.reg d) = true →
      Runs E P f t z { B with s := s' } (kAfter (.arrayLen d a) K) R → Runs E P f pc z B K R
  | fr {f pc z B K R F o B'} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.fr o) →
      o.ok → (∀ v ∈ usesF o, K v = false) → stepF F.n K B o = some B' →
      Runs E P f (pc + 1) z B' (kF K B o) R → Runs E P f pc z B K R
  | call {f pc z B K R F g s1 K1 w gs} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.call g) → P.pad g = none →
      Runs E P g 0 (down F.n B.stack.length z) (B.goIn B.stack) (kIn K) (.ret s1 K1 w gs) →
      Runs E P f (pc + 1) z (backA (B.mvs E.gc gs) s1 w) (kBack K K1) R → Runs E P f pc z B K (R.afts gs)
  | callInd {f pc z B K R F i g s1 K1 w N gs} : P.fn f = some F → Fits F.n B.stack.length z →
      F.body[pc]? = some i → Late E P (tpOf E B.w) B.s K i g N →
      Runs E P g 0 (down F.n B.stack.length z) ((B.withM N).goIn B.stack) (kIn K) (.ret s1 K1 w gs) →
      Runs E P f (pc + 1) z (backA (B.mvs E.gc gs) s1 w) (kBack K K1) R → Runs E P f pc z B K (R.afts gs)
  | x {f pc z B K R F o} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.x o) →
      o.ok → (o.win = true → tpOf E B.w = E.fs) → (∀ v ∈ o.uses, K v = false) → (∀ i : Nat, i < (o.span E.fs B.s).2 → E.O ((o.span E.fs B.s).1 + i.toUInt64)) →
      (∀ i : Nat, i < (o.base E.fs).2 → E.O ((o.base E.fs).1 + i.toUInt64)) → o.pre B.s →
      Runs E P f (pc + 1) z { B with s := stepX E.fs B.s o } (kX o K) R → Runs E P f pc z B K R
  | f {f pc z B K R F o B'} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.f o) →
      okF o → (∀ v ∈ o.uses, K v = false) → (∀ p ∈ o.reads B.s, ∀ i : Nat, i < 32 → E.O (p + 7 + i.toUInt64)) → stepFpA B o = some B' →
      Runs E P f (pc + 1) z B' (kFp o K) R → Runs E P f pc z B K R
  | b {f pc z B K R F o B'} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.b o) →
      o.ok → (∀ v ∈ o.uses, K v = false) → (∀ p ∈ o.reads B.s, ∀ i : Nat, i < p.2 → E.O (p.1 + i.toUInt64)) →
      E.H (B.s.reg 17) → (∀ j : Nat, j < o.size → E.O (B.s.reg 17 + j.toUInt64)) → stepB B o = some B' →
      Runs E P f (pc + 1) z B' (kB o K) R → Runs E P f pc z B K R
  /-- as `opM` -/
  | bM {f pc z B K R F o B'} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.b o) →
      o.ok → (∀ v ∈ o.uses, K v = false) → (∀ x, Bt E.g (B.s.reg 17) x → E.O x) →
      (∀ p ∈ o.reads B.s, ∀ i : Nat, i < p.2 → (E.lend (B.s.reg 17)).O (p.1 + i.toUInt64)) →
      (∀ j : Nat, j < o.size → (E.lend (B.s.reg 17)).O (B.s.reg 17 + j.toUInt64)) → stepBM E.g B o = some B' →
      Runs E P f (pc + 1) z B' (kB o K) R → Runs E P f pc z B K R
  | lane {f pc z B K R F o B'} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.lane o) →
      o.ok → (∀ v ∈ o.uses, K v = false) → (∀ p ∈ o.spans B.s, ∀ i : Nat, i < p.2 → E.O (p.1 + i.toUInt64)) → stepLane B o = some B' →
      Runs E P f (pc + 1) z B' K R → Runs E P f pc z B K R
  /-- what it reads and writes is the program's, and no span runs over the end of memory (`fine`).  With more than one thread the guard lets every word
  through, and wants 32 bytes of stack -/
  | blk {f pc z B K R F o} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.blk o) →
      okBlk o → (∀ v ∈ o.uses, K v = false) → o.fine B.s.reg → (∀ i : Nat, i < (o.wr B.s.reg).2 → E.O ((o.wr B.s.reg).1 + i.toUInt64)) →
      (∀ i : Nat, i < (o.rd B.s.reg).2 → E.O ((o.rd B.s.reg).1 + i.toUInt64)) →
      (o.barrier = true → readZ E.g thr 4 ≠ 0 → Fits F.n (B.stack.length + 1) z) →
      (∀ j, j < (blkPairs B.s.reg B.s.mem o).1 → E.Lets (tpOf E B.w) B.s.mem ((blkPairs B.s.reg B.s.mem o).2 j).1 ((blkPairs B.s.reg B.s.mem o).2 j).2) →
      Runs E P f (pc + 1) z { B with s := Mvmproof.stepB B.s o } K R → Runs E P f pc z B K R
  /-- it refuses the `J`th word, the ones before let through: nothing is stored -/
  | blkR {f pc z B K F o J} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.blk o) →
      okBlk o → (∀ v ∈ o.uses, K v = false) → o.fine B.s.reg → (∀ i : Nat, i < (o.rd B.s.reg).2 → E.O ((o.rd B.s.reg).1 + i.toUInt64)) →
      Fits F.n (B.stack.length + 1) z → J < (blkPairs B.s.reg B.s.mem o).1 →
      (∀ j, j < J → E.Lets (tpOf E B.w) B.s.mem ((blkPairs B.s.reg B.s.mem o).2 j).1 ((blkPairs B.s.reg B.s.mem o).2 j).2) →
      E.Refuses (tpOf E B.w) B.s.mem ((blkPairs B.s.reg B.s.mem o).2 J).1 ((blkPairs B.s.reg B.s.mem o).2 J).2 →
      Runs E P f pc z B K (.stop 0 { B.s with mem := refMem B.s.mem (tpOf E B.w) (P.site f pc) } K B.w)
  | setCenv {f pc z B K R F q} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.setCenv q) →
      okReg q → K q = false →
      Runs E P f (pc + 1) z { B with cenv := some (B.s.reg q) } K R → Runs E P f pc z B K R
  | getCenv {f pc z B K R F d w} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.getCenv d) →
      okReg d → B.cenv = some w →
      Runs E P f (pc + 1) z { B with s := B.s.set d w } (kill K d) R → Runs E P f pc z B K R
  /-- a move in the translator's own words: of a word the program knows, (`k99` differs only in a mark that is of no register) -/
  | movH {f pc z B K R F d s K2} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.movH d s) → okReg d → okReg s → K s = false →
      (K2 = kill K d ∨ K2 = k99 d K (kill K d)) → Runs E P f (pc + 1) z (B.set d (B.s.reg s)) K2 R → Runs E P f pc z B K R
  /-- and of one it may not know -/
  | movHU {f pc z B K R F d s K2} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.movH d s) → okReg d → okReg s → K s = true →
      (K2 = kU K d ∨ K2 = k99 d K (kU K d)) → Runs E P f (pc + 1) z B K2 R → Runs E P f pc z B K R
  | enterH {f pc z B K R F np hs} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.enterH np hs) → okHs hs →
      np - 4 ≤ B.up.length → np ≤ F.n →
      Runs E P f (pc + 1) z (enterHS hs B K (np - 4)).1 (enterHS hs B K (np - 4)).2 R → Runs E P f pc z B K R
  /-- its instructions one by one.  They start with no pushed word of their own and leave none, and the callee
  finds one unknown word between theirs and the ones that were there: where the stub keeps the way back -/
  | cold {f pc z B K R F pre ce g post t D B1 K1 s1 K2 B2 K3 w N gs} : P.fn f = some F → Fits F.n B.stack.length z →
      F.body[pc]? = some (.cold pre ce post t) → Fits F.n (D + (1 + B.stack.length)) z →
      Line E D pre { B with stack := [] } K B1 K1 → Calls E P (tpOf E B1.w) B1.s ce g N →
      Runs E P g 0 (down F.n (B1.stack.length + (1 + B.stack.length)) z) ((B1.withM N).goIn (B1.stack ++ none :: B.stack)) (kIn K1) (.ret s1 K2 w gs) →
      Line E D post (backA (B1.mvs E.gc gs) s1 w) (kBack K1 K2) B2 K3 → B2.stack = [] →
      Runs E P f t z { B2 with stack := (B.mvs E.gc gs).stack } K3 R → Runs E P f pc z B K (R.afts gs)
  /-- it leaves no handler of its own armed -/
  | ret {f pc z B K F} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .ret → B.hd = B.hd0 →
      Runs E P f pc z B K (.ret B.s K B.w)
  /-- a longjmp out of the callee to a handler of the caller's or further out: the caller leaves as it was at the call -/
  | callT {f pc z B K F g d s Kt B' KB w gs} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.call g) → P.pad g = none →
      Runs E P g 0 (down F.n B.stack.length z) (B.goIn B.stack) (kIn K) (.thr d s Kt B' KB w gs) →
      Runs E P f pc z B K (.thr d s Kt (B.mvs E.gc gs) K w gs)
  | callIndT {f pc z B K F i g d s Kt B' KB w N gs} : P.fn f = some F → Fits F.n B.stack.length z →
      F.body[pc]? = some i → Late E P (tpOf E B.w) B.s K i g N →
      Runs E P g 0 (down F.n B.stack.length z) ((B.withM N).goIn B.stack) (kIn K) (.thr d s Kt B' KB w gs) →
      Runs E P f pc z B K (.thr d s Kt ((B.withM N).mvs E.gc gs) K w gs)
  | coldT {f pc z B K F pre ce g post t D B1 K1 d s Kt B' KB w N gs} : P.fn f = some F → Fits F.n B.stack.length z →
      F.body[pc]? = some (.cold pre ce post t) → Fits F.n (D + (1 + B.stack.length)) z →
      Line E D pre { B with stack := [] } K B1 K1 → Calls E P (tpOf E B1.w) B1.s ce g N →
      Runs E P g 0 (down F.n (B1.stack.length + (1 + B.stack.length)) z) ((B1.withM N).goIn (B1.stack ++ none :: B.stack)) (kIn K1) (.thr d s Kt B' KB w gs) →
      Runs E P f pc z B K (.thr d s Kt (Act.mvs E.gc gs { B1.withM N with stack := B1.stack ++ none :: B.stack }) K1 w gs)
  /-- the way in: the body's run does not end in a longjmp to this handler -/
  | setjmp {f pc z B K R F v} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.setjmp v) → Via E B.s pushV v →
      tpOf E B.w = E.fs → K 19 = false → B.hd < 170 → Runs E P f (pc + 1) z (arm K B) (kill K 16) R →
      (∀ s Kt B' KB w gs, R ≠ .thr (B.hd + 1) s Kt B' KB w gs) → Runs E P f pc z B K R
  /-- the body's run ends in a longjmp to this handler: on from where it lands -/
  | caught {f pc z B K R F v s Kt B' KB w gs} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.setjmp v) → Via E B.s pushV v →
      tpOf E B.w = E.fs → K 19 = false → B.hd < 170 → Runs E P f (pc + 1) z (arm K B) (kill K 16) (.thr (B.hd + 1) s Kt B' KB w gs) →
      B.stack.length ≤ B'.stack.length →
      Runs E P f (pc + 1) z (land (B.mvs E.gc gs) s Kt B' w) (kLand Kt B' KB) R → Runs E P f pc z B K (R.afts gs)
  /-- a handler of this activation's own -/
  | clearH {f pc z B K R F v} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.clearH v) → Via E B.s popV v →
      tpOf E B.w = E.fs → B.hd0 < B.hd → Runs E P f (pc + 1) z { B with s := B.s.clobber, hd := B.hd - 1 } K R → Runs E P f pc z B K R
  /-- as many as the nargs dword says, but no more than 121 with the four in registers; the flags are lost -/
  | copyArgs {f pc z B K R F} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .copyArgs → tpOf E B.w = E.fs →
      (∀ i : Nat, i < 4 → E.O (E.fs + nargsA + i.toUInt64)) → (readZ B.s.mem (E.fs + nargsA) 4).toNat < 2 ^ 31 →
      (copyN (readZ B.s.mem (E.fs + nargsA) 4) ≠ 0 → 4 + copyN (readZ B.s.mem (E.fs + nargsA) 4) ≤ F.n) →
      Runs E P f (pc + 1) z { B with s := B.s.clobber, slot := enterSlots B.up B.slot (copyN (readZ B.s.mem (E.fs + nargsA) 4)) } K R →
      Runs E P f pc z B K R
  | longjmp {f pc z B K F v} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.longjmp v) → Via E B.s popV v →
      tpOf E B.w = E.fs → 0 < B.hd → Runs E P f pc z B K (.thr B.hd B.thrown (B.kThrown K) B K B.w)
  /-- a call that comes back (`nrOkA`), the kernel writing the program's bytes only.  It wants 32 bytes of stack -/
  | sys {f pc z B K R F k} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.sys k) → sysOk k = true →
      Fits F.n (B.stack.length + 1) z → (∀ v, v < k.nargs → K v = false) → nrOkA (remap (k.call B.s.reg).nr) = true →
      (∀ x, (E.kern B.w.length).wr x ≠ none → ∃ a, E.O a ∧ a.toNat = x) →
      Runs E P f (pc + 1) z (sysdA B k (E.kern B.w.length)) (kSys K) R → Runs E P f pc z B K R
  | sysA {f pc z B K R F k} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.sysA k) →
      Fits F.n (B.stack.length + 1) z → (∀ v ∈ k.uses, K v = false) → k.pre B.s.reg → nrOkA (remap (k.call B.s.reg).nr) = true →
      (∀ x, (E.kern B.w.length).wr x ≠ none → ∃ a, E.O a ∧ a.toNat = x) →
      Runs E P f (pc + 1) z (sysdN B k (E.kern B.w.length)) (kSys K) R → Runs E P f pc z B K R
  /-- the answer is the next one of the outside's; memory stays -/
  | clock {f pc z B K R F q} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.clock q) →
      Runs E P f (pc + 1) z (clockd B q (E.kern B.w.length)) (kill K 16) R → Runs E P f pc z B K R
  | pageBump {f pc z B K R F} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .page →
      Fits F.n (B.stack.length + 1) z → K 0 = false → (∀ i : Nat, i < 8 → E.O (bumpA + i.toUInt64)) → readZ B.s.mem bumpA 8 ≠ 0 →
      Runs E P f (pc + 1) z (pageBump B) (kSys K) R → Runs E P f pc z B K R
  | pageMap {f pc z B K R F} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .page →
      Fits F.n (B.stack.length + 1) z → K 0 = false → (∀ i : Nat, i < 8 → E.O (bumpA + i.toUInt64)) → readZ B.s.mem bumpA 8 = 0 →
      (∀ x, (E.kern B.w.length).wr x ≠ none → ∃ a, E.O a ∧ a.toNat = x) →
      Runs E P f (pc + 1) z (pageMap B (E.kern B.w.length)) (kSys K) R → Runs E P f pc z B K R
  /-- the callee is one of the program's functions: code made since is not in this description -/
  | jit {f pc z B K R F g s1 K1 w N gs} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .jit →
      Fits F.n (1 + B.stack.length) z → K 0 = false → Thru E P (tpOf E B.w) B.s.mem (sarW (B.s.reg 0) 1 + 3) g N →
      Runs E P g 0 (down F.n (1 + B.stack.length) z) (((jitB B none).withM N).goIn (none :: B.stack)) (kIn (kill K 0)) (.ret s1 K1 w gs) →
      Runs E P f (pc + 1) z (backA (B.mvs E.gc gs) s1 w) (kBack K K1) R → Runs E P f pc z B K (R.afts gs)
  | jitTh {f pc z B K F g d s Kt B' KB w N gs} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .jit →
      Fits F.n (1 + B.stack.length) z → K 0 = false → Thru E P (tpOf E B.w) B.s.mem (sarW (B.s.reg 0) 1 + 3) g N →
      Runs E P g 0 (down F.n (1 + B.stack.length) z) (((jitB B none).withM N).goIn (none :: B.stack)) (kIn (kill K 0)) (.thr d s Kt B' KB w gs) →
      Runs E P f pc z B K (.thr d s Kt (((jitB B none).withM N).mvs E.gc gs) (kill K 0) w gs)
  | jitX {f pc z B K F g R N} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .jit →
      Fits F.n (1 + B.stack.length) z → K 0 = false → Thru E P (tpOf E B.w) B.s.mem (sarW (B.s.reg 0) 1 + 3) g N →
      Runs E P g 0 (down F.n (1 + B.stack.length) z) (((jitB B none).withM N).goIn (none :: B.stack)) (kIn (kill K 0)) R → R.over = true →
      Runs E P f pc z B K (R.under E.gc F.n (kill K 0) ((jitB B none).withM N))
  | jitA {f pc z B K F g a M B' KB w N gs} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .jit →
      Fits F.n (1 + B.stack.length) z → K 0 = false → Thru E P (tpOf E B.w) B.s.mem (sarW (B.s.reg 0) 1 + 3) g N → B.hd = B.hd0 →
      Runs E P g 0 (down F.n (1 + B.stack.length) z) (((jitB B none).withM N).goIn (none :: B.stack)) (kIn (kill K 0)) (.away a M B' KB w gs) →
      Runs E P f pc z B K (.away a M (((jitB B none).withM N).mvs E.gc gs) (kill K 0) w gs)
  /-- `exit_group` through a system-call trap -/
  | sysX {f pc z B K F k} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.sys k) → sysOk k = true →
      Fits F.n (B.stack.length + 1) z → (∀ v, v < k.nargs → K v = false) → remap (k.call B.s.reg).nr = 94 →
      Runs E P f pc z B K (.exit (k.call B.s.reg).a1 B.s B.w)
  /-- a character out.  A `write` writes no memory -/
  | serial {f pc z B K R F} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .serial →
      Fits F.n (B.stack.length + 1) z → K 0 = false → (∀ x, (E.kern B.w.length).wr x = none) →
      Runs E P f (pc + 1) z { B with s := B.s.clobber, w := .out (sarW (B.s.reg 0) 1).toUInt8 :: B.w, fp := fun _ => none } (kOut K) R → Runs E P f pc z B K R
  | exit {f pc z B K F} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .exit →
      Fits F.n (B.stack.length + 1) z → K 0 = false → Runs E P f pc z B K (.exit (sarW (B.s.reg 0) 1) B.s B.w)
  /-- the run ends in the callee -/
  | callX {f pc z B K F g R} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.call g) → P.pad g = none →
      Runs E P g 0 (down F.n B.stack.length z) (B.goIn B.stack) (kIn K) R → R.over = true → Runs E P f pc z B K (R.under E.gc F.n K B)
  | callIndX {f pc z B K F i g R N} : P.fn f = some F → Fits F.n B.stack.length z →
      F.body[pc]? = some i → Late E P (tpOf E B.w) B.s K i g N →
      Runs E P g 0 (down F.n B.stack.length z) ((B.withM N).goIn B.stack) (kIn K) R → R.over = true → Runs E P f pc z B K (R.under E.gc F.n K (B.withM N))
  | coldX {f pc z B K F pre ce g post t D B1 K1 R N} : P.fn f = some F → Fits F.n B.stack.length z →
      F.body[pc]? = some (.cold pre ce post t) → Fits F.n (D + (1 + B.stack.length)) z →
      Line E D pre { B with stack := [] } K B1 K1 → Calls E P (tpOf E B1.w) B1.s ce g N →
      Runs E P g 0 (down F.n (B1.stack.length + (1 + B.stack.length)) z) ((B1.withM N).goIn (B1.stack ++ none :: B.stack)) (kIn K1) R → R.over = true →
      Runs E P f pc z B K (R.under E.gc F.n K1 { B1.withM N with stack := B1.stack ++ none :: B.stack })
  /-- a GC check without room: at the collector's first word -/
  | gc {f pc z B K F o s'} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.op o) → InCheck o = true → Can E K B.s o →
      step B.s o = .gc s' → Runs E P f pc z B K (.coll B.s K B.w [] (Held F.n K B false))
  /-- the same, and on after the collection: the program has brought about what it asks (`Gc.pre`), the limit is not 0, which would say that another thread asks this one to stop, the stack is one of whole words, and every word of this activation is what has become of it -/
  | gcOn {f pc z B K R F o s'} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.op o) → InCheck o = true → Can E K B.s o →
      step B.s o = .gc s' → K 17 = false → B.s.reg 18 ≠ 0 → (E.lo + z) % 8 = 0 → (E.gc B.w.length).pre B.s.mem (B.s.reg 17) (tpOf E B.w) →
      Runs E P f (pc + 1) z (B.gcd (E.gc B.w.length)) K R → Runs E P f pc z B K (R.aft B.w.length)
  /-- into a safe region or out of it, others being there: the program goes on with the memory that it finds then -/
  | trap {f pc z B K R F out} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.trap out) → K 19 = false → (E.gc B.w.length).tr →
      Runs E P f (pc + 1) z (B.trapd (E.gc B.w.length)) (kill K 16) R → Runs E P f pc z B K (R.aft B.w.length)
  /-- out of a safe region in which this thread's words were moved: its slots, its pushed words and its callers' are what has become of them, and the
  registers are old -/
  | wake {f pc z B K R F} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .wake → K 19 = false → (E.gc B.w.length).tm →
      Runs E P f (pc + 1) z (B.waked (E.gc B.w.length)) (kWake K) R → Runs E P f pc z B K (R.aft B.w.length)
  /-- a GC check of a thread that is asked to stop: the limit is 0, so it calls the collector, and that waits until the others' collections are over -/
  | gcW {f pc z B K R F o s'} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.op o) → InCheck o = true → Can E K B.s o →
      step B.s o = .gc s' → K 17 = false → (E.lo + z) % 8 = 0 → (E.gc B.w.length).stp →
      Runs E P f (pc + 1) z (B.gcd (E.gc B.w.length)) K R → Runs E P f pc z B K (R.aft B.w.length)
  /-- a poll, the flag being others' to write: no one asks -/
  | look0 {f pc z B K R F off} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.look off) → (XOp.poll off false).ok →
      (E.gc B.w.length).lk = some 0 → Runs E P f (pc + 1) z (B.looked (E.gc B.w.length)) K R → Runs E P f pc z B K R
  /-- and one that is asked: as `pollS` -/
  | lookS {f pc z B K R F off v} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.look off) → (XOp.poll off false).ok →
      (E.gc B.w.length).lk = some v → v ≠ 0 → tpOf E B.w = E.fs → K 18 = false →
      (B.s.reg 18 ≠ 0 → (∀ p ∈ clampRds E.fs B.s.mem, ∀ i : Nat, i < p.2 → E.O (p.1 + i.toUInt64)) ∧ ∀ i : Nat, i < 8 → E.O (limA E.fs B.s.mem + i.toUInt64)) →
      Runs E P f (pc + 1) z { B.looked (E.gc B.w.length) with s := clampS E.fs B.s } K R → Runs E P f pc z B K R
  /-- an instruction the CPU refuses, or the call of the collector -/
  | stop {f pc z B K F o} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.stop o) →
      Runs E P f pc z B K (.stop o.hd B.s K B.w)
  /-- the thread's window moved.  What goes to the window (`XOp.win`, the handler traps, the argument count) has a meaning only while it is
  where it was, at `E.fs` -/
  | setTp {f pc z B K R F} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .setTp →
      Fits F.n (B.stack.length + 1) z → K 0 = false → Runs E P f (pc + 1) z (tpdA B) (kRes K) R → Runs E P f pc z B K R
  /-- in the thread that asked, which goes on.  `clone` wants 64 bytes of stack; the child has one of its own.  That the new thread writes nothing
  this one goes by is assumed, here and at every step after -/
  | clone {f pc z B K R F} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .clone →
      Fits F.n (B.stack.length + 3) z → (∀ v, v < 3 → K v = false) → sarW (B.s.reg 1) 1 ≠ 0 → (E.kern B.w.length).ret ≠ 0 →
      (∀ x, (E.kern B.w.length).wr x ≠ none → ∃ a, E.O a ∧ a.toNat = x) →
      Runs E P f (pc + 1) z (clonedA B (E.kern B.w.length)) (kRes K) R → Runs E P f pc z B K R
  /-- the handler's own words are compared and no more: no run here has a signal come -/
  | signals {f pc z B K R F} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .signals →
      Fits F.n (B.stack.length + 3) z → (∀ i, i < 6 → ∀ x, (E.kern (B.w.length + i)).wr x ≠ none → ∃ a, E.O a ∧ a.toNat = x) →
      Runs E P f (pc + 1) z (signalsA B E.kern (P.sig f pc)) (kSig K) R → Runs E P f pc z B K R
  /-- V4 and the closure environment known (they are saved); `sp`, `bp` and `ip` are where this frame is and this instruction's way back -/
  | saveCtx {f pc z B K R F q sp bp cx ip} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.saveCtx q) →
      okCtx q → K q = false → K 4 = false → B.cenv = some cx → E.area (B.s.reg q) → P.lab ip = some (f, pc) →
      bp.toNat + localsOf F.n + 112 = E.lo + z → sp.toNat + 16 * B.stack.length = bp.toNat →
      Runs E P f (pc + 1) z (savedA B q (ctxMem B.s.mem (B.s.reg q) sp bp cx (B.s.reg 4) ip)) (kCtx q K) R → Runs E P f pc z B K R
  /-- the others run, `E.kern`'s answer being what they leave: they write only the program's bytes, so nothing of this stack and its handlers -/
  | restoreCtx {f pc z B K F q} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.restoreCtx q) →
      okCtx q → K q = false → B.hd = B.hd0 → E.area (B.s.reg q) → (∀ i : Nat, i < 8 → E.O (lockA + i.toUInt64)) →
      (∀ x, (E.kern B.w.length).wr x ≠ none → ∃ a, E.O a ∧ a.toNat = x) →
      Runs E P f pc z B K (.away (E.kern B.w.length) ((E.kern B.w.length).put (write64 B.s.mem lockA 0)) B K
        (.call (leaveCall E B q) (write64 B.s.mem lockA 0) :: B.w))
  /-- the same, the run not followed past it -/
  | restoreOff {f pc z B K F q} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.restoreCtx q) →
      okCtx q → Runs E P f pc z B K (.stop (eMovReg 16 (dreg q)) B.s K B.w)
  /-- the callee switched away; its caller has armed no handler -/
  | callA {f pc z B K F g a M B' KB w gs} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.call g) → P.pad g = none → B.hd = B.hd0 →
      Runs E P g 0 (down F.n B.stack.length z) (B.goIn B.stack) (kIn K) (.away a M B' KB w gs) → Runs E P f pc z B K (.away a M (B.mvs E.gc gs) K w gs)
  | callIndA {f pc z B K F i g a M B' KB w N gs} : P.fn f = some F → Fits F.n B.stack.length z →
      F.body[pc]? = some i → Late E P (tpOf E B.w) B.s K i g N → B.hd = B.hd0 →
      Runs E P g 0 (down F.n B.stack.length z) ((B.withM N).goIn B.stack) (kIn K) (.away a M B' KB w gs) → Runs E P f pc z B K (.away a M ((B.withM N).mvs E.gc gs) K w gs)
  | coldA {f pc z B K F pre ce g post t D B1 K1 a M B' KB w N gs} : P.fn f = some F → Fits F.n B.stack.length z →
      F.body[pc]? = some (.cold pre ce post t) → Fits F.n (D + (1 + B.stack.length)) z → B.hd = B.hd0 →
      Line E D pre { B with stack := [] } K B1 K1 → Calls E P (tpOf E B1.w) B1.s ce g N →
      Runs E P g 0 (down F.n (B1.stack.length + (1 + B.stack.length)) z) ((B1.withM N).goIn (B1.stack ++ none :: B.stack)) (kIn K1) (.away a M B' KB w gs) →
      Runs E P f pc z B K (.away a M (Act.mvs E.gc gs { B1.withM N with stack := B1.stack ++ none :: B.stack }) K1 w gs)
  /-- the switch back is to the `save-ctx` at `p` of this very activation: on from there, Vq 2.  It has armed no handler since it was entered -/
  | resume {f pc z B K R F p q len a M B' KB w gs} : P.fn f = some F → Fits F.n B.stack.length z → B.hd = B.hd0 →
      Runs E P f pc z B K (.away a M B' KB w gs) → F.body[p]? = some (.saveCtx q) → okCtx q → P.lab a.pc = some (f, p) →
      (a.reg 29).toNat + localsOf F.n + 112 = E.lo + z → a.sp.toNat + 16 * len = (a.reg 29).toNat → len ≤ B'.stack.length →
      Runs E P f (p + 1) z (backC (B.mvs E.gc gs) B' q len a M w) (kCtx q (kBackC KB)) R → Runs E P f pc z B K (R.afts gs)
  /-- a checked sum, difference or product that overflows: a function of the program's is called with Va and Vb, and its result goes to Vd -/
  | slow {f pc z B K R F o g d a b s1 K1 w gs} : P.fn f = some F → Fits F.n B.stack.length z → GenAt E P F pc z B K o g d a b →
      Runs E P g 0 (down F.n (2 + B.stack.length) z) ((genU E B a b).goIn (none :: none :: B.stack)) (kIn (kGen K)) (.ret s1 K1 w gs) → K1 16 = false →
      Runs E P f (pc + 1) z (gotA (B.mvs E.gc gs) d s1 w) (kGot K K1 d) R → Runs E P f pc z B K (R.afts gs)
  | slowT {f pc z B K F o g d a b d' s Kt B' KB w gs} : P.fn f = some F → Fits F.n B.stack.length z → GenAt E P F pc z B K o g d a b →
      Runs E P g 0 (down F.n (2 + B.stack.length) z) ((genU E B a b).goIn (none :: none :: B.stack)) (kIn (kGen K)) (.thr d' s Kt B' KB w gs) →
      Runs E P f pc z B K (.thr d' s Kt ((genU E B a b).mvs E.gc gs) (kGen K) w gs)
  | slowX {f pc z B K F o g d a b R} : P.fn f = some F → Fits F.n B.stack.length z → GenAt E P F pc z B K o g d a b →
      Runs E P g 0 (down F.n (2 + B.stack.length) z) ((genU E B a b).goIn (none :: none :: B.stack)) (kIn (kGen K)) R → R.over = true →
      Runs E P f pc z B K (R.under E.gc F.n (kGen K) (genU E B a b))
  | slowA {f pc z B K F o g d a b x M B' KB w gs} : P.fn f = some F → Fits F.n B.stack.length z → GenAt E P F pc z B K o g d a b → B.hd = B.hd0 →
      Runs E P g 0 (down F.n (2 + B.stack.length) z) ((genU E B a b).goIn (none :: none :: B.stack)) (kIn (kGen K)) (.away x M B' KB w gs) →
      Runs E P f pc z B K (.away x M ((genU E B a b).mvs E.gc gs) (kGen K) w gs)
  /-- `yield` when a stop is asked for: the allocation limit VL is put by and becomes 0 (`clampS`); that the program goes on is all this says -/
  | pollS {f pc z B K R F off} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.x (.poll off false)) → (XOp.poll off false).ok → P.stw = true →
      tpOf E B.w = E.fs → K 18 = false → (∀ i : Nat, i < 4 → E.O (stopFlag + i.toUInt64)) → readZ B.s.mem stopFlag 4 ≠ 0 →
      (B.s.reg 18 ≠ 0 → (∀ p ∈ clampRds E.fs B.s.mem, ∀ i : Nat, i < p.2 → E.O (p.1 + i.toUInt64)) ∧ ∀ i : Nat, i < 8 → E.O (limA E.fs B.s.mem + i.toUInt64)) →
      Runs E P f (pc + 1) z { B with s := clampS E.fs B.s } K R → Runs E P f pc z B K R
  /-- a `safepoint` then: the same, and the run ends at the call of the collector -/
  | pollP {f pc z B K F off} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.x (.poll off true)) → (XOp.poll off true).ok → P.stw = true →
      tpOf E B.w = E.fs → K 18 = false → (∀ i : Nat, i < 4 → E.O (stopFlag + i.toUInt64)) → readZ B.s.mem stopFlag 4 ≠ 0 →
      (B.s.reg 18 ≠ 0 → (∀ p ∈ clampRds E.fs B.s.mem, ∀ i : Nat, i < p.2 → E.O (p.1 + i.toUInt64)) ∧ ∀ i : Nat, i < 8 → E.O (limA E.fs B.s.mem + i.toUInt64)) →
      Runs E P f pc z B K (.stop (Stop.collect).hd (clampS E.fs B.s) K B.w)

theorem Runs.fits {E : Env} {P : Prog} {f pc z : Nat} {B : Act} {K : Nat → Bool} {R : End}
    (h : Runs E P f pc z B K R) : ∃ F, P.fn f = some F ∧ Fits F.n B.stack.length z := by
  cases h <;> exact ⟨_, by assumption, by assumption⟩

/-! ## The program in memory -/

/-- What the slot cache may hold after an instruction.  (A collection leaves other words in VA and VL than in a slot that had the same.) -/
def Cache.next (C : Cache) : Ins → Cache
  | .op o => if InCheck o then (C.op o).filter fun e => decide (e.2 ≤ 16) else C.op o
  | .br o _ => C.op o
  | .bchk _ d a _ => C.op (.arrayLen d a)
  | .fr o => C.fr o
  | .x o => match o.dst with
    | some d => C.kill d
    | none => C
  | .f o => match dstF o with
    | some d => C.kill d
    | none => C
  | .b o => (C.kill o.dst).kill 17
  | .lane _ => C
  | .blk _ => C
  | .setCenv _ => C
  | .getCenv d => C.kill d
  | .movH d _ => C.kill d
  | .trap _ => (C.kill 16).filter fun e => decide (e.2 ≤ 16)
  | .look _ => C.filter fun e => decide (e.2 ≤ 16)
  | _ => []

theorem Cache.next_op {C : Cache} {o : Op} {e : Nat × Nat} (h : e ∈ C.next (.op o)) : e ∈ C.op o ∧ (InCheck o = true → e.2 ≤ 16) := by
  have h : e ∈ if InCheck o then (C.op o).filter fun e => decide (e.2 ≤ 16) else C.op o := h
  split at h
  · obtain ⟨a, b⟩ := List.mem_filter.mp h; exact ⟨a, fun _ => of_decide_eq_true b⟩
  · rename_i n; exact ⟨h, fun q => absurd q n⟩

/-- A read of frame slot `i`: a load, or from a register that holds it. -/
def SlotAt [Loc] (code : List UInt32) (C : Cache) (i j d s : Nat) : Prop :=
  HasAt code i (emitF (.slotRef d s)) j ∨
    ∃ v, (s, v) ∈ C ∧ okReg v ∧ (phys v).isSome ∧ (phys d).isSome ∧ HasAt code i (slotCT d v) j

/-- A trap that is one step (`Runs.trap`), in the code that `Runs` is told of: its first word is taken out, so that no run goes in; the machine's code has it
(`Pth.goesX`). -/
def trapT (out : Bool) : List UInt32 := 0 :: (if out then safeOutT else safeInT).tail

/-- A poll whose flag others write (`Runs.look0`), in the code that `Runs` is told of: the word that loads the flag is taken out. -/
def lookT (off : Int) : List UInt32 := [eAddImm 16 18 0xFC8, 0, eSubsImm 31 16 0] ++ [eBcondOff 1 off]

def SIns.emit [Loc] : SIns → List UInt32
  | .push r => emitF (.push r)
  | .pop d => emitF (.pop d)
  | .mov d s => A64proof.emit (.mov d s)
  | .nargs n => emitX (.tls (.setNargs n))

def lineT [Loc] (l : List SIns) : List UInt32 := l.flatMap SIns.emit

/-- `str x15,[sp,#-16]!`, `ldr x15,[sp],#16` -/
def eStr15 : UInt32 := enc 0xF81F0FEF
def eLdr15 : UInt32 := enc 0xF84107EF

/-- A shared cold call's own words: x15 is the way back. -/
def stubT [Loc] (pre post : List SIns) (H : List UInt32) : List UInt32 :=
  eStr15 :: (lineT pre ++ (H ++ (lineT post ++ [eLdr15, eBr 15])))

/-- `H` is its call, at word `p`. -/
def CalleeAt (base : Nat) (ent : Nat → Nat) (p : Nat) (H : List UInt32) : Callee → Prop
  | .fn g => ∃ k : Int, (-2 ^ 25 ≤ k ∧ k < 2 ^ 25) ∧ (p : Int) + k = ent g ∧ H = [eBl k]
  | .cell a => ∃ off : Int, -2 ^ 20 ≤ off ∧ off < 2 ^ 20 ∧ (((base + 4 * p) / 4096 : Nat) : Int) + off = (a.toNat / 4096 : Nat) ∧ a.toNat % 8 = 0 ∧ H = callCT off a.toNat

/-- The translator's words for one instruction are at word `i`, up to `j`: the offsets of the
branches and the calls are the ones that reach their targets.  `C`: the slot cache before it. -/
def InsAt [Loc] (code : List UInt32) (base : Nat) (ent adr : Nat → Nat) (C : Cache) (i j : Nat) : Ins → Prop
  | .op o => OpAt code base i j o
  | .br o t => ∃ off : Int, -2 ^ 18 ≤ off ∧ off < 2 ^ 18 ∧ (j : Int) - 1 + off = adr t ∧ HasAt code i (brT o off) j
  | .bchk x d a t => ∃ off : Int, -2 ^ 18 ≤ off ∧ off < 2 ^ 18 ∧ (j : Int) - 1 + off = adr t ∧ HasAt code i (bchkT x d a off) j
  | .fr (.slotRef d s) => SlotAt code C i j d s
  | .fr o => HasAt code i (emitF o) j
  | .call g => ∃ off : Int, -2 ^ 25 ≤ off ∧ off < 2 ^ 25 ∧ (i : Int) + off = ent g ∧ HasAt code i [eBl off] j
  | .callInd r => HasAt code i (callIndT r) j
  | .callC a => ∃ off : Int, -2 ^ 20 ≤ off ∧ off < 2 ^ 20 ∧ (((base + 4 * i) / 4096 : Nat) : Int) + off = (a.toNat / 4096 : Nat) ∧ a.toNat % 8 = 0 ∧
      HasAt code i (callCT off a.toNat) j
  | .ret => HasAt code i retT j
  | .x o => HasAt code i (emitX o) j
  | .f o => HasAt code i (emitFp o) j
  | .lane o => HasAt code i (emitLane o) j
  | .blk o => ∃ g k, (o.barrier = true → Linked code base (j - 1) 116 k ∧ CallTo code base (i + guardAt o) g guardSub) ∧ HasAt code i (emitBlk g k o) j
  | .b o => ∃ ms, LinkedB code base (i + (preB o).length + 1) 0xE18 ms ∧ HasAt code i (emitB ms o) j
  | .setCenv r => HasAt code i (setCenvT r) j
  | .getCenv d => HasAt code i (getCenvT d) j
  | .cold pre ce post t => ∃ (off so : Int) (s : Nat) (H : List UInt32), (-2 ^ 18 ≤ off ∧ off < 2 ^ 18) ∧ (-2 ^ 25 ≤ so ∧ so < 2 ^ 25) ∧
      (i : Int) + off = adr t ∧ (i : Int) + 1 + so = s ∧ CalleeAt base ent (s + 1 + (lineT pre).length) H ce ∧
      stubT pre post H <+: code.drop s ∧ base + 4 * (s + (stubT pre post H).length) < 2 ^ 64 ∧ HasAt code i [eAdr 15 off, eB26 so] j
  | .setjmp v => ∃ H, CallH code base (i + 5) 0xF90 hPushT v H ∧ HasAt code i (setjmpT H) j
  | .longjmp v => ∃ H, CallH code base (i + 12) 0xF98 hPopT v H ∧ HasAt code i (longjmpT H) j
  | .clearH v => ∃ H, CallH code base (i + 5) 0xF98 hPopT v H ∧ HasAt code i (clearT H) j
  | .copyArgs => HasAt code i copyT j
  | .sys k => HasAt code i (sysT k) j
  | .sysA k => HasAt code i (sysAT k) j
  | .clock q => HasAt code i (clockT q) j
  | .page => HasAt code i pageT j
  | .jit => HasAt code i jitT j
  | .serial => HasAt code i serialT j
  | .exit => HasAt code i exitT j
  | .setTp => HasAt code i setTpT j
  | .clone => HasAt code i cloneT j
  | .signals => HasAt code i sigT j
  | .saveCtx q => HasAt code i (saveCtxT q) j
  | .restoreCtx q => HasAt code i (restoreCtxT q) j
  | .movH d s => HasAt code i (movHT d s) j
  | .enterH np hs => HasAt code i (enterHT hs (np - 4)) j
  | .trap out => HasAt code i (trapT out) j
  | .wake => HasAt code i (trapT true) j
  | .look off => Tail code base i (.poll off false) clampT 28 ∧ HasAt code i (lookT off) j
  | .stop o => HasAt code i (stopT o) j
  | .other _ => True

/-- The call pad of a function in a built image: three `mov x17,x17`, and a fourth or a `movz x17` that
says how many arguments the callers may leave unpacked. -/
def padT (n : Option Nat) : List UInt32 :=
  [eMovReg 17 17, eMovReg 17 17, eMovReg 17 17, match n with | some k => eMovz 17 (0x5200 + k) 0 | none => eMovReg 17 17]

/-- The whole program is in memory.  Calls land on `ent f`.  In a built image that is the call pad,
and the function object's address is the word after it, `obj f`; code compiled at run time has no pad
and the two are one.  The prologue is at `obj f`, and instruction `i` at `adr f i`; NOPs may follow
its words.  All are word numbers.  `cch f i` is the slot cache before instruction `i`: empty where a
branch goes. -/
structure Placed (P : Prog) (code : List UInt32) (base : Nat) (ent obj : Nat → Nat) (adr : Nat → Nat → Nat)
    (cch : Nat → Nat → Cache) : Prop where
  size : ∀ f F, P.fn f = some F → F.n ≤ 256
  pad : ∀ f F, P.fn f = some F → P.pad f = none → ent f = obj f ∨ ∃ n, (∀ k, n = some k → k < 256) ∧ HasAt code (ent f) (padT n) (obj f)
  red : ∀ f c, P.pad f = some c → c.toNat = base + 4 * ent f + 8 ∧ patchT <+: code.drop (ent f) ∧ base + 4 * (ent f + 4) < 2 ^ 64
  pro : ∀ f F (h : P.fn f = some F), letI := Loc.of F.n (size f F h); HasAt code (obj f) prologueT (adr f 0)
  ins : ∀ f F pc i (h : P.fn f = some F), F.body[pc]? = some i → i.spec = true →
    letI := Loc.of F.n (size f F h); ∃ j k, InsAt code base ent (adr f) (cch f pc) (adr f pc) j i ∧
      HasAt code j (List.replicate k eNop) (adr f (pc + 1))
  cch0 : ∀ f, cch f 0 = []
  cchN : ∀ f (F : Fn) (pc : Nat) (i : Ins), P.fn f = some F → F.body[pc]? = some i → i.spec = true → ∀ e ∈ cch f (pc + 1), e ∈ (cch f pc).next i
  cchB : ∀ f (F : Fn) (pc : Nat) (i : Ins) (t : Nat), P.fn f = some F → F.body[pc]? = some i → (∃ o, i = Ins.br o t) ∨ (∃ x d a, i = Ins.bchk x d a t) ∨ (∃ p g q, i = Ins.cold p g q t) → cch f t = []
  low : ∀ f i, base + 4 * adr f i < 2 ^ 64
  /-- a function's tagged address: 3 more than its own, which is 16-byte aligned -/
  ptr : ∀ w g, P.ptr w = some g → w.toNat = base + 4 * obj g + 3 ∧ (base + 4 * obj g) % 16 = 0
  thk : ∀ w T, P.thk w = some T → T.idx < 2 ^ 32 ∧ base + 4 * obj T.to < 2 ^ 64 ∧ ∃ i, w.toNat = base + 4 * i + 3 ∧ (base + 4 * i) % 16 = 0 ∧
    thunkT T.cache T.idx (base + 4 * obj T.to) <+: code.drop i ∧ base + 4 * (i + 24) < 2 ^ 64
  /-- a saved context's address is in its `save-ctx`'s words -/
  lab : ∀ w f p, P.lab w = some (f, p) → w.toNat = base + 4 * (adr f p + ctxBack)
  /-- a signal handler's address is in its trap's words -/
  sig : ∀ f F p, P.fn f = some F → F.body[p]? = some .signals → P.sig f p = UInt64.ofNat (base + 4 * (adr f p + sigEntry))
  /-- what a refusal writes is the address behind the guard's call -/
  site : ∀ f F p i, P.fn f = some F → F.body[p]? = some i → gSite i ≠ 0 → P.site f p = UInt64.ofNat (base + 4 * (adr f p + gSite i))
  /-- the tails of the checked arithmetic.  Behind one the cache holds no vreg that a callee does not keep -/
  gen : ∀ f F p o k d a b g (h : P.fn f = some F), F.body[p]? = some (.x o) → o.gen = some (k, d, a, b) → P.gen k = some g →
    letI := Loc.of F.n (size f F h); ∃ T, GenAdr T (base + 4 * obj g) ∧ Tail code base (adr f p) o (genT a b T) (T.length + 15) ∧ ∀ e ∈ cch f (p + 1), e.2 ≤ 16
  /-- and those of `yield` and `safepoint` -/
  stw : ∀ f F p off q (h : P.fn f = some F), F.body[p]? = some (.x (.poll off q)) → P.stw = true →
    letI := Loc.of F.n (size f F h); Tail code base (adr f p) (.poll off q) (pollT q) (pollN q) ∧ ∀ e ∈ cch f (p + 1), e.2 ≤ 16

end A64proof
