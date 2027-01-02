import Mvmproof.Traps
import Mvmproof.Proofs.Lift
import Mvmproof.Tls
import Mvmproof.Block
import Mvmproof.Crypt
import Mvmproof.Ask
import Mvmproof.Fp

/-!
# Programs: functions, branches, calls

A program is numbered functions; a function is a frame size and its instructions, branches by
index.  `Runs E P gc f pc z A K r Kr`: function `f`, at instruction `pc` in the activation `A`
with the vregs in `K` unknown, comes to its `:ret` with the state `r`, where the vregs in `Kr`
are unknown.  It is a big-step relation, so it speaks of the runs that end.  It gives a run no
meaning when

* an instruction computes with a vreg that is unknown (never set, or lost in a call or a
  template): unknown words may only be pushed, popped and stored to frame slots;
* it reads a frame slot never written, or pops more than was pushed;
* it reads or writes memory in the stack or in the collector's tables (an allocation's marks are not its own writes; if the
  bitmaps are not counted among the tables but as the program's bytes, its memory shows them: `opM`);
* a system call does not come back to the next instruction as called (`KCall.ok`), or the kernel
  writes bytes that are not the program's;
* a GC check calls the collector, unless the outside says what the collection did (`gcGo`): the run ends there (`gcEnd`);
* the stack runs out: `z` is the free bytes below the return address when `f` was entered, and
  every instruction wants its frame, the pushed words and five words more inside them.

**A call.**  The callee starts with the caller's registers, an empty operand stack, nothing in
its frame slots, and the caller's pushed words above it, then what is known of the caller's frame (`Act.ups`).  When it returns the caller has its
pushed words and its frame again, V4 (RBX, saved by the callee's prologue) and V9-V15 (spill
slots of the caller's own frame); VR is the result; VA, VL and VN are the callee's.  V0-V3 and
V5-V8 are unknown: x64 passes them in registers the callee is free to use.

**A collection.**  It is outside: the answer says what it made of each word it scanned (`Ans.mv`, here `ρ`), and it
scans every word of the stack, the frames of the callers too.  A run with collections in it ends in a `moved ρ R`, `ρ` what
they made of a word all together; a caller goes on with `ρ` of what it had (`Act.mv`).  V4 is unknown where a longjmp lands:
the RBX a `setjmp` saved is not scanned if the stack is the running one, and is if it waits.
-/
namespace Mvmproof
variable [Gca]

/-- The checked arithmetic: `add-checked`, `sub-checked`, `mul-checked`. -/
inductive Chk | add | sub | mul
  deriving DecidableEq, Repr

/-- The system-call traps: `three` (#x0502), `six` (#x050B) and `mapS` (#x0504, a shared
anonymous `mmap` of V0 bytes), fixnum words untagged and the result tagged; `raw` (#x0503), the
arguments and the result as they are. -/
inductive SysK | three | six | mapS | raw
  deriving DecidableEq, Repr

/-- The call made, `r` the vregs. -/
def SysK.call (r : Nat → UInt64) : SysK → KCall
  | .three => ⟨sarW (r 0) 1, sarW (r 1) 1, sarW (r 2) 1, sarW (r 3) 1, 0, 0, 0⟩
  | .six => ⟨sarW (r 0) 1, sarW (r 1) 1, sarW (r 2) 1, sarW (r 3) 1, sarW (r 4) 1, sarW (r 5) 1, sarW (r 6) 1⟩
  | .mapS => ⟨9, 0, sarW (r 0) 1, 3, 0x21, 0xFFFFFFFFFFFFFFFF, 0⟩
  | .raw => ⟨sarW (r 0) 1, r 1, r 2, r 3, 0, 0, 0⟩

/-- The vregs it reads: V0 to V(n-1). -/
def SysK.nargs : SysK → Nat
  | .three | .raw => 4
  | .six => 7
  | .mapS => 1

/-- V0 and VR after it. -/
def SysK.res (w : UInt64) : SysK → UInt64
  | .raw => w
  | _ => w + w

inductive Ins where
  | op (o : Op)
  /-- `o` in the other form the translator has for it: a header read (`obj-subtag`, `array-len`) without the
  questions `k` answers, `li` with the ten-byte move (`li-const`) -/
  | var (k : Known) (o : Op)
  /-- a conditional branch, or `:br`, to instruction `t` -/
  | br (o : Op) (t : Nat)
  | fr (o : FOp)
  | call (g : Nat)
  /-- `call-ind Vr`: the function whose tagged address `Vr` holds; `jit`: `trap #x0532`
  (%JIT-CALL), the address in V0 a fixnum -/
  | callInd (jit : Bool) (r : Nat)
  | ret
  | tail (g : Nat)
  /-- an instruction that does nothing: `:nop`, `:write-barrier` (a stub), and the frame-alloc and
  frame-free traps (`#x100`-`#x2FF`, the frame is allocated whole at entry).  `one`: the
  translator emits a one-byte no-op for it, else no code at all. -/
  | skip (one : Bool)
  /-- a window or CPU word's opcode, `atomic-xchg`, `fence` (`Tls.lean`) -/
  | tls (o : TOp)
  /-- `bulk-move`, `bulk-fill`, and the kernels that are plain loops (`Block.lean`) -/
  | blk (o : BOp)
  /-- the kernels that are AES in counter mode and GHASH (`Crypt.lean`) -/
  | crypt (o : COp)
  /-- `fn-addr Vd`: function `g`'s tagged address -/
  | fnAddr (d g : Nat)
  /-- `yield`: the stop-the-world poll of a loop's back edge -/
  | yield
  /-- `add-checked Vd Va Vb` (`sub-`, `mul-checked`): `add` (`sub`, `mul`) when the result has no
  signed overflow; with one, a call of GENERIC-ADD (-SUBTRACT, -MULTIPLY), not in the spec -/
  | chk (k : Chk) (d a b : Nat)
  /-- `set-cenv Vs`: the closure environment (R13) gets Vs, before an indirect call -/
  | setCenv (s : Nat)
  /-- `get-cenv Vd`: Vd gets the closure environment, at a closure's entry -/
  | getCenv (d : Nat)
  /-- `trap #x0530` (COPY-OVERFLOW-ARGS) -/
  | copyArgs
  /-- `trap #x0510` (SETJMP): arms a handler; VR is NIL, and T when a longjmp comes back to it -/
  | setjmp
  /-- `trap #x0511` (LONGJMP): to the handler armed last, which it disarms -/
  | longjmp
  /-- `trap #x0512` (CLEAR-HANDLER): disarms the handler armed last -/
  | clearH
  /-- the hosted build's system calls -/
  | sys (k : SysK)
  /-- `trap #x0300`: V0's character to standard output (`write(1, _, 1)`) -/
  | serial
  /-- `trap #x0500`: `exit_group(V0 >> 1)` -/
  | exit
  /-- `trap #x0311`, `#x0531`, `#x0542`, `#x0543` (`Traps.lean`) -/
  | trap (o : TrOp)
  /-- `trap #x0310`, and the `:kernel`s that are `cpuid` (`Ask.lean`) -/
  | cpu (o : CpuOp)
  /-- an instruction the CPU refuses, or the call of the collector: the run ends there -/
  | stop (o : Stop)
  /-- `trap #x0540` (%SPAWN-THREAD): V0 the thread's number, a fixnum -/
  | clone
  /-- `trap #x0520` (%INIT-SIGNAL-HANDLING): NIL in V0 -/
  | signals
  /-- a double-float instruction on the FP registers (`Fp.lean`) -/
  | fp (o : FpOp)
  /-- `save-ctx Vq`: this context (RSP, RBX, RBP, where to go on) to the area whose address, untagged,
  is in Vq; Vq is 0, and 2 (the fixnum 1) when a switch comes back to it -/
  | saveCtx (q : Nat)
  /-- `restore-ctx Vq`: to the context in the area whose address is in Vq -/
  | restoreCtx (q : Nat)
  /-- an instruction the spec does not have (its opcode): no run goes through it -/
  | other (opc : Nat)

structure Fn where
  n : Nat
  body : List Ins

structure Prog where
  fn : Nat → Option Fn
  /-- the function a tagged address means -/
  ptr : UInt64 → Option Nat
  /-- the `save-ctx` (function, index) that a saved context's address goes on at -/
  lab : UInt64 → Option (Nat × Nat) := fun _ => none
  /-- the addresses of the signal handler and its restorer that a `trap #x0520` (function, index) has in it -/
  sig : Nat → Nat → UInt64 × UInt64 := fun _ _ => (0, 0)

/-- The callee's activation: the closure environment is the caller's. -/
def Act.enter (A : Act) (up : List (Option UInt64)) : Act :=
  ⟨A.s.clobber, [], fun _ => none, up, A.cenv, A.hd, A.hd, A.w, fun _ => none, A.sb⟩

/-- The activation of what a function of `n` slots calls. -/
def Act.sub (A : Act) (n : Nat) : Act := A.enter (A.ups n)

/-- The caller's after the call, `s1` being the callee's last state and `w` what the kernel was
asked by then, `b` the bases.  The callee may have set the closure environment. -/
def Act.back (A : Act) (s1 : S) (b : Bases) (w : List Ev) : Act :=
  { A with s := ⟨fun v => if v = 4 ∨ spilled v then A.s.reg v else s1.reg v, none, none, s1.mem⟩, cenv := none, w := w, fp := fun _ => none, sb := b }

/-- The vregs unknown after a call. -/
def kBack (K K1 : Nat → Bool) : Nat → Bool :=
  fun v => if v = 4 ∨ spilled v then K v else if 16 ≤ v then K1 v else true

def Op.isBr : Op → Bool
  | .br | .beq | .bne | .blt | .bge | .ble | .bgt | .bvs | .bnull _ | .bnnull _ => true
  | _ => false

/-- `var k o` may run in `s`: `k` is so of the word whose header is read. -/
def Op.varOk (k : Known) (s : S) : Op → Prop
  | .li _ _ => True
  | .objSubtag _ r | .arrayLen _ r => k.holds (s.reg r) (s.reg 19)
  | _ => False

/-- The bytes of `var k o`. -/
def emitV (k : Known) : Op → List UInt8
  | .li d w => liLongT d w
  | .objSubtag d s => hdrT k false d s
  | .arrayLen d s => hdrT k true d s
  | _ => []

/-- A called function's tagged address, from the word in the vreg. -/
def tgt (jit : Bool) (w : UInt64) : UInt64 := if jit then sarW w 1 + 3 else w

/-- The register `call-ind Vr` destroys: the vreg's own, or RAX. -/
def indK (r : Nat) (K : Nat → Bool) : Nat → Bool := fun v => K v || v == (if spilled r then 16 else r)

/-- The vregs unknown after `fn-addr Vd`: a spilled destination goes through RAX. -/
def kFn (d : Nat) (K : Nat → Bool) : Nat → Bool :=
  fun v => (K v && v != d) || (spilled d && v == 16 && v != d)

/-- The hosted runtime's stop-the-world flag: a thread that wants the world stopped sets it. -/
def stopFlag : UInt64 := 0x10000FC8
/-- The word the `yield` poll reads: the stop flag, or the bare build's deadline. -/
def pollW : UInt64 := if bareM then 0x10000D30 else stopFlag

/-- The checked ops' operation, value and overflow; `add-checked`'s and `sub-checked`'s ALU op. -/
def chkOp : Chk → Nat → Nat → Nat → Op
  | .add, d, a, b => .add d a b
  | .sub, d, a, b => .sub d a b
  | .mul, d, a, b => .mul d a b
def chkVal : Chk → UInt64 → UInt64 → UInt64
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => mulW x y
def chkOv : Chk → UInt64 → UInt64 → Bool
  | .add, x, y => addOv x y
  | .sub, x, y => subOv x y
  | .mul, x, y => mulOv (sarW x 1) y
def chkAlu (sub : Bool) : Alu := if sub then .sub else .add

/-- The free bytes a frame of `n` slots and `len` pushed words leave. -/
def Fits (n len z : Nat) : Prop := frameBytes n + 8 + 8 * len + 40 ≤ z

/-- NIL (`+nil-value+`). -/
def nilWord : UInt64 := 0xDEAD0001

/-- How a run ends.  `ret r Kr b`: at its `:ret`, in the state `r`, the vregs in `Kr` unknown, the bases `b`.
`thr d s g Kt B KB`: by a longjmp to the handler at depth `d` (the one armed last), `s` the state
then (its memory; VA, VL and VN, `Kt` saying which are unknown), `g` the GS base, and `B` the activation of the
handler's owner as that left it last (at the longjmp, or at the call the longjmp came out of),
`KB` its unknown vregs.  `away n lo h r M b B KB`: by a switch away, at the moment some other context
switches to one that is on this stack (the registers `r`, the memory `M` and the bases `b` are that switch's); `B` is
the activation as it left last (at the `restore-ctx`, or the call it came out of), its frame `n` slots;
`h` handlers were armed at the switch, and never fewer than `lo` since the run began.  `exit c s`: by `exit_group(c)`, in the state `s`.  `w` is what the
kernel was asked by then. -/
inductive Ends where
  | ret (r : S) (Kr : Nat → Bool) (b : Bases) (w : List Ev)
  | thr (d : Nat) (s : S) (g : UInt64) (Kt : Nat → Bool) (B : Act) (KB : Nat → Bool) (w : List Ev)
  | exit (c : UInt64) (s : S) (w : List Ev)
  | away (n lo h : Nat) (r : Nat → UInt64) (M : Nat → UInt8) (b : Bases) (B : Act) (KB : Nat → Bool) (w : List Ev)
  /-- at an instruction the CPU refuses, or at the call of the collector, in the state `s`, the vregs in `K` unknown -/
  | stop (o : Stop) (s : S) (K : Nat → Bool) (w : List Ev)
  /-- as `R`, with collections on the way: a word of the callers' frames is `ρ` of what it was -/
  | moved (ρ : UInt64 → UInt64) (R : Ends)
  /-- not followed past the switch away at the head of `w`: the way back is not one this run goes on from; or past the
  `arch_prctl` there, which the kernel refused; or past the collection there, which did not do what is asked of one -/
  | off (w : List Ev)

def Ends.log : Ends → List Ev
  | .ret _ _ _ w | .thr _ _ _ _ _ _ w | .exit _ _ w | .away _ _ _ _ _ _ _ _ w | .stop _ _ _ w | .off w => w
  | .moved _ R => R.log

/-- The end of a run that began after collections that made `ρ w` of each word `w`: what its callers see of them. -/
def Ends.mv (ρ : UInt64 → UInt64) : Ends → Ends
  | .moved ρ' R => .moved (fun w => ρ' (ρ w)) R
  | .exit c s w => .exit c s w
  | .stop o s K w => .stop o s K w
  | .off w => .off w
  | R => .moved ρ R

/-- The depth of the handler it longjmps to. -/
def Ends.to : Ends → Option Nat
  | .thr d _ _ _ _ _ _ => some d
  | .moved _ R => R.to
  | _ => none

/-- The ends that pass out through every caller. -/
def Ends.quits : Ends → Prop
  | .exit .. | .stop .. | .off _ => True
  | _ => False

/-- The same end, `d` handlers armed at some time on the way. -/
def Ends.low (d : Nat) : Ends → Ends
  | .away n lo h r M b B KB w => .away n (min lo d) h r M b B KB w
  | .moved ρ R => .moved ρ (R.low d)
  | R => R

/-- An activation after a collection that made `ρ w` of each word `w`: its registers, its spill slots, its frame, its pushed
words and its caller's.  (VA, VL and VN are not scanned.) -/
def Act.mv (ρ : UInt64 → UInt64) (A : Act) : Act :=
  { A with s := { A.s with reg := fun v => if 17 ≤ v then A.s.reg v else ρ (A.s.reg v) },
           stack := A.stack.map (Option.map ρ), slot := fun i => (A.slot i).map ρ, up := A.up.map (Option.map ρ), cenv := A.cenv.map ρ }

/-- What the program knows of the registers at a check's call of the collector (RAX is the check's own). -/
def gcG (K : Nat → Bool) (A : Act) : Nat → Option UInt64
  | 6 => known K A.s 0 | 7 => known K A.s 1 | 8 => known K A.s 2 | 9 => known K A.s 3 | 3 => known K A.s 4
  | 1 => known K A.s 5 | 2 => known K A.s 6 | 10 => known K A.s 7 | 11 => known K A.s 8
  | 12 => known K A.s 17 | 14 => known K A.s 18 | 15 => known K A.s 19 | 13 => A.cenv
  | _ => none

/-- The same, and of the words on the stack, the frame's `n` slots and its callers'. -/
def gcR (n : Nat) (K : Nat → Bool) (A : Act) : Roots := ⟨gcG K A, fun w => some w ∈ A.ups n⟩

/-- After a collection answered `a`. -/
def Act.swept (A : Act) (n : Nat) (K : Nat → Bool) (a : Ans) : Act :=
  { A.mv a.mv with
    s := ⟨fun v => if v = 17 then a.reg 12 else if v = 18 then a.reg 14 else if 17 ≤ v then A.s.reg v else a.mv (A.s.reg v), none, none, a.oput A.s.mem⟩,
    w := .gc (gcR n K A) A.s.mem A.sb :: A.w, fp := fun _ => none }

/-- What is asked of a collection's answer, the frame's return address `z` bytes above the stack's low end: it scanned
this stack to its top, its words at multiples of 8; it left the addresses in it alone, and the handler frames.  (What it did
to the heap the program finds in `a.oth`.) -/
structure Env.Swept (E : Env) (z : Nat) (a : Ans) : Prop where
  top : a.top = E.hi
  al : E.hi % 8 = 0 ∧ (E.lo + z) % 8 = 0
  own : ∀ w : UInt64, E.lo ≤ w.toNat → w.toNat < E.hi → a.mv w = w
  oth : ∀ x, a.oth x ≠ none → ∀ y : UInt64, y.toNat = x → ¬ E.H y

/-- What is asked of the answer that brings a stack back from its wait: the same of the collections meanwhile, `a.mv` what they
together made of a word; but they moved the handler frames' saved RBX words. -/
structure Env.Held (E : Env) (z : Nat) (a : Ans) : Prop where
  top : a.top = E.hi
  low : E.lo ≤ (a.reg 4).toNat
  al : E.hi % 8 = 0 ∧ (E.lo + z) % 8 = 0
  own : ∀ w : UInt64, E.lo ≤ w.toNat → w.toNat < E.hi → a.mv w = w
  oth : ∀ x, a.oth x ≠ none → ∀ y : UInt64, y.toNat = x → ¬ E.Hk y

/-- After `setjmp`, on the way in: VR is NIL, one handler more. -/
def Act.arm (A : Act) : Act := { A with s := (A.s.set 16 nilWord).clobber, hd := A.hd + 1, fp := fun _ => none }

/-- Where a longjmp to `A`'s handler lands, `A` being the activation at the setjmp: VR is T, the spill slots and frame
slots are the owner's as it left them (`B`), the operand stack its words up to the setjmp's depth, VA, VL and VN the thrower's
(`s`; GS too, `g`); the other registers (V0-V3, V5-V8: RCX, R10, R11 come back as the words the body wrote over them) and
the closure environment are lost.  So is V4: RBX is the word the handler frame has, and a collection moves that word if the
stack was waiting then, and not if it was running. -/
def Act.land (A : Act) (s : S) (g : UInt64) (B : Act) (w : List Ev) : Act :=
  { A with s := ⟨fun v => if v = 16 then tWord else if spilled v then B.s.reg v else s.reg v, none, none, s.mem⟩,
           stack := B.stack.drop (B.stack.length - A.stack.length), slot := B.slot, cenv := none, w := w, fp := fun _ => none, sb := ⟨A.sb.fs, g⟩ }

def kLand (Kt KB : Nat → Bool) : Nat → Bool :=
  fun v => if v = 16 then false else if spilled v then KB v else if 17 ≤ v then Kt v else true

/-- The words `save-ctx` leaves in the area at `a`. -/
def ctxWords (M : Nat → UInt8) (a sp bx bp ip : UInt64) : Nat → UInt8 :=
  write64 (write64 (write64 (write64 M a sp) (a + 0x18) bx) (a + 0x38) bp) (a + 0x28) ip

/-- The vregs unknown after a `save-ctx`: V8 and VR (R11, RAX) are its scratch. -/
def kSave (q : Nat) (K : Nat → Bool) : Nat → Bool := fun v => (K v || v == 8 || v == 16) && v != q

/-- The scheduler's lock: `restore-ctx` releases it on the way out. -/
def schedLock : UInt64 := 0x10000FC0

/-- The call `c` was to move a segment base, and the answer `a` is not that it did just that. -/
def Refused (a : Ans) (c : KCall) (M : Nat → UInt8) : Prop := c.nr = 158 ∧ ¬ (a.ret = 0 ∧ ∀ x, a.put M x = M x)

/-- Where a switch back lands, `B` the activation as it left: the registers are the switch's (RBX the
one saved), the spill slots and the frame slots as they were, the bases `b`, the operand stack its `len` words of
the time of the `save-ctx`. -/
def Act.back2 (B : Act) (r : Nat → UInt64) (M : Nat → UInt8) (b : Bases) (len h : Nat) (w : List Ev) : Act :=
  { B with s := ⟨fun v => match phys v with | some p => r p | none => B.s.reg v, none, none, M⟩,
           stack := B.stack.drop (B.stack.length - len), cenv := none, hd := h, w := w, fp := fun _ => none, sb := b }

/-- V4, VA, VL and VN are known then, and what was known of the spilled ones. -/
def kBack2 (KB : Nat → Bool) : Nat → Bool := fun v => if spilled v then KB v else !(v == 4 || decide (17 ≤ v))

/-- After a system call answered `a`: V0 and VR the result, the kernel's bytes written, the bases moved if
that was the call. -/
def Act.sysd (A : Act) (k : SysK) (a : Ans) : Act :=
  { A with s := ⟨fun v => if v = 0 ∨ v = 16 then k.res a.ret else A.s.reg v, none, none, (a.on (k.call A.s.reg)).put A.s.mem⟩,
           w := .call (k.call A.s.reg) A.s.mem :: A.w, fp := fun _ => none, sb := A.sb.after (k.call A.s.reg) a.ret }

/-- After the call `nr args` answered `a`: the kernel's bytes written. -/
def askS (κ : Nat → Ans) (x : (Nat → UInt8) × List Ev) (nr : UInt64) (args : List Arg) : (Nat → UInt8) × List Ev :=
  ((κ x.2.length).put x.1, .callW nr args x.1 :: x.2)

/-- After `trap #x0520`'s calls: the four handlers; the `mmap`; and the alternate stack, if there is one. -/
def sigS (κ : Nat → Ans) (h r : UInt64) (x : (Nat → UInt8) × List Ev) : (Nat → UInt8) × List Ev :=
  let x4 := sigNrs.foldl (fun x n => askS κ x 13 (sigArgs h r n)) x
  let x5 := askS κ x4 9 altMap
  let p := (κ x4.2.length).ret
  if p < 0xFFFFFFFFFFFFF000 then askS κ x5 131 (altArgs p) else x5

/-- What the program knows of the registers at the `jmp rax` of a `restore-ctx` from the area at `a`: the
address, RBX, RSP and RBP it loads, and VA, VL, VN. -/
def leftR (K : Nat → Bool) (s : S) (a : UInt64) : Nat → Option UInt64
  | 0 => some (read64 s.mem (a + 0x28)) | 3 => some (read64 s.mem (a + 0x18))
  | 4 => some (read64 s.mem a) | 5 => some (read64 s.mem (a + 0x38))
  | 12 => known K s 17 | 14 => known K s 18 | 15 => known K s 19
  | _ => none

/-- The switch away as an event: the lock released. -/
def Act.leave (A : Act) (K : Nat → Bool) (q : Nat) : Ev :=
  .away (A.s.reg q) (leftR K A.s (A.s.reg q)) (write64 A.s.mem schedLock 0) A.sb

/-- The words COPY-OVERFLOW-ARGS copies, from the nargs dword `w`: none when it is under 5 (as
a signed dword), else `min w 121 - 4`. -/
def copyN (w : UInt64) : Nat :=
  let n := w.toUInt32.toNat
  if n < 5 ∨ 2 ^ 31 ≤ n then 0 else min n 121 - 4

/-- The free bytes below the return address of a call made from such a frame. -/
def down (n len z : Nat) : Nat := z - 16 - frameBytes n - 8 * len

/-- A new box's 48 bytes are the program's; with the collector on they are not the words that say
where its tables are, and the box's start bit is in the tables. -/
def BoxOk (gc : Bool) (E : Env) (s : S) : Prop :=
  (∀ i : Nat, i < 48 → E.O (s.reg 17 + i.toUInt64)) ∧
  (gc = true → (∀ i : Nat, i < 48 → ∀ a ∈ cfgWords, 8 ≤ (s.reg 17 + i.toUInt64 - a).toNat) ∧ BitIn E.G false s.mem (s.reg 17))

/-- The same with the box's bitmap word among the bytes the program follows: it is not in the box, nor in the words that say where the bitmap is. -/
structure BoxM (E : Env) (s : S) : Prop where
  o : ∀ i : Nat, i < 48 → E.O (s.reg 17 + i.toUInt64)
  cfg : ∀ i : Nat, i < 48 → ∀ a ∈ cfgWords, 8 ≤ (s.reg 17 + i.toUInt64 - a).toNat
  bit : ∀ x : UInt64, (x - bitWord false s.mem (s.reg 17)).toNat < 8 → E.O x ∧ (∀ a ∈ cfgWords, 8 ≤ (x - a).toNat) ∧ 48 ≤ (x - s.reg 17).toNat

/-- `t`: the program follows the bitmap. -/
def BoxC (gc t : Bool) (E : Env) (s : S) : Prop := cond t (gc = true ∧ BoxM E s) (BoxOk gc E s)

/-- With `t`, the start bit of the object at `va` set. -/
def Act.bit (A : Act) (t : Bool) (va : UInt64) : Act := { A with s := { A.s with mem := cond t (setBit false A.s.mem va) A.s.mem } }

/-- The store of a word into an object that `o` is: which object, which word. -/
def Op.asks : Op → Option (Nat × Nat)
  | .setcar d s | .setcdr d s | .objSet d _ s | .aset d _ s => some (d, s)
  | _ => none

/-- The shared-store guard goes on: no second thread or coroutine was started, or what it reads of the window is
the program's and `p`, that it lets the store through. -/
def Guarded (E : Env) (M : Nat → UInt8) (fs : UInt64) (p : Prop) : Prop :=
  (read64 M livesA).toUInt32 = 0 ∨ (∀ a ∈ guardWords, ∀ i : Nat, i < 8 → E.O (fs + a + i.toUInt64)) ∧ p

inductive Runs (E : Env) (P : Prog) (gc : Bool) : Nat → Nat → Nat → Act → (Nat → Bool) → Ends → Prop
  | op {f pc z A K R F o s'} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.op o) →
      o.isBr = false → Can gc E K A.s o →
      (gc = true → bareM = false → ∀ t v, o.asks = some (t, v) → Guarded E A.s.mem A.sb.fs
        (Fits F.n (A.stack.length + 1) z ∧ guardLets A.s.mem A.sb.fs (A.s.reg t) (A.s.reg v) = true)) → step A.s o = .next s' →
      Runs E P gc f (pc + 1) z { A with s := outS o s' } (kAfter o K) R → Runs E P gc f pc z A K R
  /-- an allocation whose marks land in bytes the program follows (the bitmaps are not in `E.T`): it finds the bits set there -/
  | opM {f pc z A K R F o s'} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.op o) →
      gc = true → o.allocs = true → CanM E K A.s o → step A.s o = .next s' →
      Runs E P gc f (pc + 1) z { A with s := outM o A.s s' } (kAfter o K) R → Runs E P gc f pc z A K R
  | var {f pc z A K R F k o s'} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.var k o) →
      o.varOk k A.s → Can gc E K A.s o → step A.s o = .next s' →
      Runs E P gc f (pc + 1) z { A with s := s' } (kAfter o K) R → Runs E P gc f pc z A K R
  | brNext {f pc z A K R F o t s'} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.br o t) →
      o.isBr = true → o.ok → (∀ v ∈ uses o, K v = false) → step A.s o = .next s' →
      Runs E P gc f (pc + 1) z { A with s := s' } (kAfter o K) R → Runs E P gc f pc z A K R
  | brJump {f pc z A K R F o t s'} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.br o t) →
      o.isBr = true → o.ok → (∀ v ∈ uses o, K v = false) → step A.s o = .jump s' →
      Runs E P gc f t z { A with s := s' } (kAfter o K) R → Runs E P gc f pc z A K R
  | fr {f pc z A K R F o A'} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.fr o) →
      o.ok → (∀ v ∈ usesF o, K v = false) → stepF F.n K A o = some A' →
      Runs E P gc f (pc + 1) z A' (kF K A o) R → Runs E P gc f pc z A K R
  | call {f pc z A K R F g s1 K1 b w} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.call g) →
      Runs E P gc g 0 (down F.n A.stack.length z) (A.sub F.n) (fun v => K v || spilled v) (.ret s1 K1 b w) →
      Runs E P gc f (pc + 1) z (A.back s1 b w) (kBack K K1) R → Runs E P gc f pc z A K R
  | callInd {f pc z A K R F j q g s1 K1 b w} : P.fn f = some F → Fits F.n A.stack.length z →
      F.body[pc]? = some (.callInd j q) → okReg q → K q = false → P.ptr (tgt j (A.s.reg q)) = some g →
      Runs E P gc g 0 (down F.n A.stack.length z) (A.sub F.n) (fun v => indK q K v || spilled v) (.ret s1 K1 b w) →
      Runs E P gc f (pc + 1) z (A.back s1 b w) (kBack (indK q K) K1) R → Runs E P gc f pc z A K R
  /-- a longjmp out of the callee to a handler of the caller's or further out: the caller leaves
  as it was at the call -/
  | callT {f pc z A K F g d s g' Kt B KB w} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.call g) →
      Runs E P gc g 0 (down F.n A.stack.length z) (A.sub F.n) (fun v => K v || spilled v) (.thr d s g' Kt B KB w) →
      Runs E P gc f pc z A K (.thr d s g' Kt A K w)
  | callIndT {f pc z A K F j q g d s g' Kt B KB w} : P.fn f = some F → Fits F.n A.stack.length z →
      F.body[pc]? = some (.callInd j q) → okReg q → K q = false → P.ptr (tgt j (A.s.reg q)) = some g →
      Runs E P gc g 0 (down F.n A.stack.length z) (A.sub F.n) (fun v => indK q K v || spilled v) (.thr d s g' Kt B KB w) →
      Runs E P gc f pc z A K (.thr d s g' Kt A K w)
  /-- with collections in the callee -/
  | callG {f pc z A K R F g ρ s1 K1 b w} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.call g) →
      Runs E P gc g 0 (down F.n A.stack.length z) (A.sub F.n) (fun v => K v || spilled v) (.moved ρ (.ret s1 K1 b w)) →
      Runs E P gc f (pc + 1) z ((A.mv ρ).back s1 b w) (kBack K K1) R → Runs E P gc f pc z A K (R.mv ρ)
  | callIndG {f pc z A K R F j q g ρ s1 K1 b w} : P.fn f = some F → Fits F.n A.stack.length z →
      F.body[pc]? = some (.callInd j q) → okReg q → K q = false → P.ptr (tgt j (A.s.reg q)) = some g →
      Runs E P gc g 0 (down F.n A.stack.length z) (A.sub F.n) (fun v => indK q K v || spilled v) (.moved ρ (.ret s1 K1 b w)) →
      Runs E P gc f (pc + 1) z ((A.mv ρ).back s1 b w) (kBack (indK q K) K1) R → Runs E P gc f pc z A K (R.mv ρ)
  | callGT {f pc z A K F g ρ d s g' Kt B KB w} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.call g) →
      Runs E P gc g 0 (down F.n A.stack.length z) (A.sub F.n) (fun v => K v || spilled v) (.moved ρ (.thr d s g' Kt B KB w)) →
      Runs E P gc f pc z A K (.moved ρ (.thr d s g' Kt (A.mv ρ) K w))
  | callIndGT {f pc z A K F j q g ρ d s g' Kt B KB w} : P.fn f = some F → Fits F.n A.stack.length z →
      F.body[pc]? = some (.callInd j q) → okReg q → K q = false → P.ptr (tgt j (A.s.reg q)) = some g →
      Runs E P gc g 0 (down F.n A.stack.length z) (A.sub F.n) (fun v => indK q K v || spilled v) (.moved ρ (.thr d s g' Kt B KB w)) →
      Runs E P gc f pc z A K (.moved ρ (.thr d s g' Kt (A.mv ρ) K w))
  /-- a switch away in the callee, and back to a context of the caller's or further out -/
  | callA {f pc z A K F g ρ n lo h r M b B KB w} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.call g) →
      Runs E P gc g 0 (down F.n A.stack.length z) (A.sub F.n) (fun v => K v || spilled v) (.moved ρ (.away n lo h r M b B KB w)) →
      Runs E P gc f pc z A K (.moved ρ (.away F.n lo h r M b (A.mv ρ) K w))
  | callIndA {f pc z A K F j q g ρ n lo h r M b B KB w} : P.fn f = some F → Fits F.n A.stack.length z →
      F.body[pc]? = some (.callInd j q) → okReg q → K q = false → P.ptr (tgt j (A.s.reg q)) = some g →
      Runs E P gc g 0 (down F.n A.stack.length z) (A.sub F.n) (fun v => indK q K v || spilled v) (.moved ρ (.away n lo h r M b B KB w)) →
      Runs E P gc f pc z A K (.moved ρ (.away F.n lo h r M b (A.mv ρ) K w))
  /-- the callee exits, or is not followed -/
  | callX {f pc z A K F g R} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.call g) →
      Runs E P gc g 0 (down F.n A.stack.length z) (A.sub F.n) (fun v => K v || spilled v) R → R.quits →
      Runs E P gc f pc z A K R
  | callIndX {f pc z A K F j q g R} : P.fn f = some F → Fits F.n A.stack.length z →
      F.body[pc]? = some (.callInd j q) → okReg q → K q = false → P.ptr (tgt j (A.s.reg q)) = some g →
      Runs E P gc g 0 (down F.n A.stack.length z) (A.sub F.n) (fun v => indK q K v || spilled v) R → R.quits →
      Runs E P gc f pc z A K R
  /-- with the handlers it armed disarmed -/
  | ret {f pc z A K F} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some .ret →
      A.hd = A.hd0 → Runs E P gc f pc z A K (.ret A.s K A.sb A.w)
  /-- with no handler of its own armed (a longjmp out of `g` goes to a handler of the caller's) -/
  | tail {f pc z A K R F g} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.tail g) →
      A.hd = A.hd0 → Runs E P gc g 0 z (A.enter A.up) (fun v => K v || spilled v || v == 4) R → Runs E P gc f pc z A K R
  | skip {f pc z A K R F one} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.skip one) →
      Runs E P gc f (pc + 1) z A K R → Runs E P gc f pc z A K R
  /-- the window's bytes are the program's (not the stack's, not the collector's tables) -/
  | tls {f pc z A K R F o} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.tls o) →
      o.ok → (∀ v ∈ o.uses, K v = false) → (bareM = true → A.sb.fs = 0) →
      (∀ i : Nat, i < (o.span A.sb.fs A.sb.gs A.s).2 → E.O ((o.span A.sb.fs A.sb.gs A.s).1 + i.toUInt64)) →
      Runs E P gc f (pc + 1) z { A with s := stepT A.sb.fs A.sb.gs A.s o } (kT o K) R → Runs E P gc f pc z A K R
  /-- what it reads and writes is the program's.  With the collector on, a move or fill of words
  is of an object's (each word has its card), and the shared-store guard lets each word through.
  The code pushes up to twelve words. -/
  | blk {f pc z A K R F o} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.blk o) →
      Fits F.n (A.stack.length + 7) z → o.ok → (∀ v ∈ o.uses, K v = false) → o.fine A.s.reg →
      (∀ i : Nat, i < (o.wr A.s.reg).2 → E.O ((o.wr A.s.reg).1 + i.toUInt64)) →
      (∀ i : Nat, i < (o.rd A.s.reg).2 → E.O ((o.rd A.s.reg).1 + i.toUInt64)) →
      (gc = true → o.barrier = true → (bareM = false → Guarded E A.s.mem A.sb.fs (o.lets A.s.mem A.sb.fs A.s.reg)) ∧
        ∀ i : Nat, i < (o.wr A.s.reg).2 → CardIn E.G A.s.mem ((o.wr A.s.reg).1 + UInt64.ofNat i)) →
      Runs E P gc f (pc + 1) z { A with s := stepB A.s o } (kB o K) R → Runs E P gc f pc z A K R
  /-- what it reads and writes is the program's.  The code saves eight registers and what it uses of the vector
  registers on the stack, 34 words at most.  What the FP registers hold is kept. -/
  | crypt {f pc z A K R F o} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.crypt o) →
      Fits F.n (A.stack.length + 29) z → o.ok → (∀ v ∈ o.uses, K v = false) → o.fine A.s.reg A.s.mem →
      (∀ i : Nat, i < (o.wr A.s.reg).2 → E.O ((o.wr A.s.reg).1 + i.toUInt64)) →
      (∀ i : Nat, i < (o.rdS A.s.reg).2 → E.O ((o.rdS A.s.reg).1 + i.toUInt64)) →
      (∀ i : Nat, i < (o.rdI A.s.reg).2 → E.O ((o.rdI A.s.reg).1 + i.toUInt64)) →
      Runs E P gc f (pc + 1) z { A with s := stepCr A.s o } (kCr o K) R → Runs E P gc f pc z A K R
  /-- `w` is `g`'s tagged address; the `or` that tags it changes the flags -/
  | fnAddr {f pc z A K R F d g w} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.fnAddr d g) →
      okReg d → P.ptr w = some g →
      Runs E P gc f (pc + 1) z { A with s := (A.s.set d w).clobber } (kFn d K) R → Runs E P gc f pc z A K R
  /-- no thread holds the stop flag, or the bare build's deadline word is 0 (`pollW`, a word of the program's): the poll
  goes on, and its compare changes the flags -/
  | yield {f pc z A K R F} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some .yield →
      read64 A.s.mem pollW = 0 → (∀ i : Nat, i < 8 → E.O (pollW + i.toUInt64)) →
      Runs E P gc f (pc + 1) z { A with s := A.s.clobber } K R → Runs E P gc f pc z A K R
  /-- no overflow: what `add` (`sub`) does -/
  | chk {f pc z A K R F k d a b s'} : P.fn f = some F → Fits F.n A.stack.length z →
      F.body[pc]? = some (.chk k d a b) → (chkOp k d a b).ok → (∀ v ∈ uses (chkOp k d a b), K v = false) →
      chkOv k (A.s.reg a) (A.s.reg b) = false → step A.s (chkOp k d a b) = .next s' →
      Runs E P gc f (pc + 1) z { A with s := s' } (kAfter (chkOp k d a b) K) R → Runs E P gc f pc z A K R
  /-- a spilled Vs comes through RAX: VR is lost -/
  | setCenv {f pc z A K R F q} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.setCenv q) →
      okReg q → K q = false →
      Runs E P gc f (pc + 1) z { A with cenv := some (A.s.reg q) } (fun v => K v || spilled q && v == 16) R →
      Runs E P gc f pc z A K R
  /-- the environment known: what `li Vd w` does -/
  | getCenv {f pc z A K R F d w s'} : P.fn f = some F → Fits F.n A.stack.length z →
      F.body[pc]? = some (.getCenv d) → okReg d → A.cenv = some w → step A.s (.li d w) = .next s' →
      Runs E P gc f (pc + 1) z { A with s := s' } (kAfter (.li d w) K) R → Runs E P gc f pc z A K R
  /-- the caller's words past the fourth to the slots from 4, as many as `copyN` of the nargs
  dword; V2, V5, V6, VR (R8, RCX, RDX, RAX) and the flags are lost -/
  | copyArgs {f pc z A K R F} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some .copyArgs →
      (bareM = true → A.sb.fs = 0) → (∀ i : Nat, i < 4 → E.O (A.sb.fs + nargsA + i.toUInt64)) →
      (copyN (readZ A.s.mem (A.sb.fs + nargsA) 4) ≠ 0 → 4 + copyN (readZ A.s.mem (A.sb.fs + nargsA) 4) ≤ F.n) →
      Runs E P gc f (pc + 1) z { A with s := A.s.clobber, slot := enterSlots A.up A.slot (copyN (readZ A.s.mem (A.sb.fs + nargsA) 4)) }
        (fun v => K v || v == 2 || v == 5 || v == 6 || v == 16) R →
      Runs E P gc f pc z A K R
  /-- the way in: the body's run does not end in a longjmp to this handler.  The four handler instructions want
  FS on this stack's own window (`E.fs`), where its handler frames are -/
  | setjmp {f pc z A K R F} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some .setjmp →
      A.sb.fs = E.fs → A.hd < 512 → Runs E P gc f (pc + 1) z A.arm (fun v => K v && v != 16) R →
      R.to ≠ some (A.hd + 1) → Runs E P gc f pc z A K R
  /-- the body's run ends in a longjmp to this handler: on from where it lands -/
  | caught {f pc z A K R F s g Kt B KB w} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some .setjmp →
      A.sb.fs = E.fs → A.hd < 512 → Runs E P gc f (pc + 1) z A.arm (fun v => K v && v != 16) (.thr (A.hd + 1) s g Kt B KB w) →
      A.stack.length ≤ B.stack.length →
      Runs E P gc f (pc + 1) z (A.land s g B w) (kLand Kt KB) R → Runs E P gc f pc z A K R
  /-- with collections in the body -/
  | caughtG {f pc z A K R F ρ s g Kt B KB w} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some .setjmp →
      A.sb.fs = E.fs → A.hd < 512 →
      Runs E P gc f (pc + 1) z A.arm (fun v => K v && v != 16) (.moved ρ (.thr (A.hd + 1) s g Kt B KB w)) →
      A.stack.length ≤ B.stack.length →
      Runs E P gc f (pc + 1) z ((A.mv ρ).land s g B w) (kLand Kt KB) R → Runs E P gc f pc z A K (R.mv ρ)
  /-- a handler of this activation's own -/
  | clearH {f pc z A K R R0 F} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some .clearH →
      A.sb.fs = E.fs →
      A.hd0 < A.hd → Runs E P gc f (pc + 1) z { A with s := A.s.clobber, hd := A.hd - 1, fp := fun _ => none } K R0 →
      R = R0.low (A.hd - 1) → Runs E P gc f pc z A K R
  /-- V4 known (it is saved), the area the program's; `sp`, `bp` and `ip` are where this frame is and
  this instruction's second way out -/
  | saveCtx {f pc z A K R F q sp bp ip} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.saveCtx q) →
      okReg q → K q = false → K 4 = false → (∀ o ∈ [0, 0x18, 0x38, 0x28], ∀ i : Nat, i < 8 → E.O (A.s.reg q + o + i.toUInt64)) →
      P.lab ip = some (f, pc) → bp.toNat + 8 = E.lo + z → sp.toNat + frameBytes F.n + 8 * A.stack.length = bp.toNat →
      Runs E P gc f (pc + 1) z
        { A with s := ({ A.s with mem := ctxWords A.s.mem (A.s.reg q) sp (A.s.reg 4) bp ip }.set q 0).clobber } (kSave q K) R →
      Runs E P gc f pc z A K R
  /-- the others run, `E.kern`'s answer being what they leave, this stack's words moved by their collections -/
  | restoreCtx {f pc z A K F q} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.restoreCtx q) →
      okReg q → K q = false → (∀ o ∈ [0, 0x18, 0x38, 0x28], ∀ i : Nat, i < 8 → E.O (A.s.reg q + o + i.toUInt64)) →
      (∀ i : Nat, i < 8 → E.O (schedLock + i.toUInt64)) → E.Held z (E.kern A.w.length) →
      Runs E P gc f pc z A K (.moved (E.kern A.w.length).mv (.away F.n A.hd A.hd (E.kern A.w.length).reg
        ((E.kern A.w.length).oput (write64 A.s.mem schedLock 0)) ⟨(E.kern A.w.length).fs, (E.kern A.w.length).gs⟩
        (A.mv (E.kern A.w.length).mv) K (A.leave K q :: A.w)))
  /-- the same, the run not followed past it -/
  | restoreOff {f pc z A K F q} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.restoreCtx q) →
      okReg q → K q = false → (∀ o ∈ [0, 0x18, 0x38, 0x28], ∀ i : Nat, i < 8 → E.O (A.s.reg q + o + i.toUInt64)) →
      (∀ i : Nat, i < 8 → E.O (schedLock + i.toUInt64)) → Runs E P gc f pc z A K (.off (A.leave K q :: A.w))
  /-- a run of this activation that switched away, and the switch back is to the `save-ctx` at `p`, in this
  frame: on from there, Vq 2 -/
  | resume {f pc z A K R F ρ p q len lo h r M b B KB w} : P.fn f = some F → Fits F.n A.stack.length z →
      Runs E P gc f pc z A K (.moved ρ (.away F.n lo h r M b B KB w)) → A.hd ≤ lo → B.hd0 = A.hd0 →
      F.body[p]? = some (.saveCtx q) → okReg q → P.lab (r 0) = some (f, p) → (r 5).toNat + 8 = E.lo + z → len ≤ B.stack.length →
      (r 4).toNat + frameBytes F.n + 8 * len = (r 5).toNat →
      Runs E P gc f (p + 1) z ((B.back2 r M b len h w).set q 2) (fun v => (kBack2 KB v || v == 16) && v != q) R →
      (∀ d, R.to = some d → d ≤ A.hd) → Runs E P gc f pc z A K (R.mv ρ)
  | longjmp {f pc z A K F} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some .longjmp →
      A.sb.fs = E.fs → 0 < A.hd → Runs E P gc f pc z A K (.thr A.hd A.s A.sb.gs K A K A.w)
  /-- a system call that returns (`KCall.ok`), the kernel writing the program's bytes only.  It wants
  eight words of stack, three more than the rest -/
  | sys {f pc z A K R F k} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.sys k) →
      Fits F.n (A.stack.length + 3) z → (∀ v, v < k.nargs → K v = false) → (k.call A.s.reg).ok = true →
      (∀ x, (E.kern A.w.length).wr x ≠ none → ∃ a, E.O a ∧ a.toNat = x) →
      Runs E P gc f (pc + 1) z (A.sysd k (E.kern A.w.length)) (fun v => K v && v != 0 && v != 16) R →
      Runs E P gc f pc z A K R
  /-- the kernel refuses to move a segment base (or writes memory of the program's at it): the run not followed past it -/
  | sysOff {f pc z A K F k} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.sys k) →
      Fits F.n (A.stack.length + 3) z → (∀ v, v < k.nargs → K v = false) → (k.call A.s.reg).ok = true →
      (∀ x, (E.kern A.w.length).wr x ≠ none → ∃ a, E.O a ∧ a.toNat = x) → Refused (E.kern A.w.length) (k.call A.s.reg) A.s.mem →
      Runs E P gc f pc z A K (.off (.call (k.call A.s.reg) A.s.mem :: A.w))
  /-- `exit_group` through a system-call trap -/
  | sysX {f pc z A K F k} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.sys k) →
      Fits F.n (A.stack.length + 3) z → (∀ v, v < k.nargs → K v = false) → (k.call A.s.reg).nr = 231 →
      Runs E P gc f pc z A K (.exit (k.call A.s.reg).a1 A.s A.w)
  /-- a character out: V0 (its word gets the character's byte) and VR (the kernel's result) are
  lost.  A `write` writes no memory (`Ans.on`) -/
  | serial {f pc z A K R F} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some .serial →
      K 0 = false →
      Runs E P gc f (pc + 1) z { A with s := A.s.clobber, w := .out (sarW (A.s.reg 0) 1).toUInt8 :: A.w, fp := fun _ => none }
        (fun v => K v || v == 0 || v == 16) R →
      Runs E P gc f pc z A K R
  /-- one of the small traps on its described path (`TrOp.fine`), its words the program's -/
  | trap {f pc z A K R F o} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.trap o) →
      Fits F.n (A.stack.length + o.extra) z → (∀ v ∈ o.uses, K v = false) → o.fine A.s.mem →
      (∀ a ∈ o.words A.s.mem, ∀ i : Nat, i < 8 → E.O (a + i.toUInt64)) →
      Runs E P gc f (pc + 1) z { A with s := stepTr A.s o } (kTr o K) R → Runs E P gc f pc z A K R
  /-- the clock read, `cpuid`: what they say comes from outside, as the kernel's answers do -/
  | cpu {f pc z A K R F o} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.cpu o) →
      Fits F.n (A.stack.length + o.extra) z → o.ok → (∀ v ∈ o.uses, K v = false) →
      Runs E P gc f (pc + 1) z { A with s := (A.s.set o.dst (o.res A.s.reg (E.kern A.w.length))).clobber, w := .cpu (o.q A.s.reg) :: A.w, fp := fun _ => none }
        (kCpu o K) R →
      Runs E P gc f pc z A K R
  /-- it goes no further.  (The collector is not in the spec, nor what a signal's handler does.) -/
  | stop {f pc z A K F o} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.stop o) →
      Runs E P gc f pc z A K (.stop o A.s (kStop o K) A.w)
  /-- a GC check that finds no room: at its call of the collector -/
  | gcEnd {f pc z A K F o s'} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.op o) →
      o.ok → (∀ v ∈ uses o, K v = false) → step A.s o = .gc s' →
      Runs E P gc f pc z A K (.stop .collect s' (fun v => K v || v == 16) A.w)
  /-- it finds no room, and there is some after the collection -/
  | gcGo {f pc z A K R F o s' s2} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.op o) →
      o.ok → (∀ v ∈ uses o, K v = false) → step A.s o = .gc s' → E.Swept z (E.kern A.w.length) →
      step (A.swept F.n K (E.kern A.w.length)).s o = .next s2 →
      Runs E P gc f (pc + 1) z { A.swept F.n K (E.kern A.w.length) with s := s2 } (kAfter o K) R →
      Runs E P gc f pc z A K (R.mv (E.kern A.w.length).mv)
  /-- it finds no room, and the answer is not what is asked of a collection: the run not followed past it -/
  | gcOff {f pc z A K F o s'} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.op o) →
      o.ok → (∀ v ∈ uses o, K v = false) → step A.s o = .gc s' → E.hi % 8 = 0 ∧ (E.lo + z) % 8 = 0 →
      ¬ (E.Swept z (E.kern A.w.length) ∧ E.col (.gc (gcR F.n K A) A.s.mem A.sb) (E.kern A.w.length)) →
      Runs E P gc f pc z A K (.off (.gc (gcR F.n K A) A.s.mem A.sb :: A.w))
  /-- a run with no collection is one with a collection that moves nothing -/
  | still {f pc z A K R F} : P.fn f = some F → Fits F.n A.stack.length z → E.hi % 8 = 0 ∧ (E.lo + z) % 8 = 0 →
      Runs E P gc f pc z A K R → Runs E P gc f pc z A K (R.mv _root_.id)
  /-- the thread has a stack; the answer is the parent's, its number or an error -/
  | clone {f pc z A K R F} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some .clone →
      Fits F.n (A.stack.length + 3) z → (∀ v, v < 3 → K v = false) → sarW (A.s.reg 1) 1 ≠ 0 → (E.kern A.w.length).ret ≠ 0 →
      (∀ i : Nat, i < 8 → E.O (cloneTls + i.toUInt64)) → (∀ x, (E.kern A.w.length).wr x ≠ none → ∃ a, E.O a ∧ a.toNat = x) →
      Runs E P gc f (pc + 1) z
        { A with s := ⟨fun v => if v = 0 ∨ v = 16 then (E.kern A.w.length).ret + (E.kern A.w.length).ret else A.s.reg v, none, none, (E.kern A.w.length).put A.s.mem⟩,
                 w := .callW 56 (cloneArgs A.s.reg (read64 A.s.mem cloneTls)) A.s.mem :: A.w, fp := fun _ => none } (kClone K) R →
      Runs E P gc f pc z A K R
  /-- five or six calls (`sigS`) -/
  | signals {f pc z A K R F} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some .signals →
      Fits F.n (A.stack.length + 6) z → K 19 = false →
      (∀ i, i < 6 → ∀ x, (E.kern (A.w.length + i)).wr x ≠ none → ∃ a, E.O a ∧ a.toNat = x) →
      Runs E P gc f (pc + 1) z
        (let x := sigS E.kern (P.sig f pc).1 (P.sig f pc).2 (A.s.mem, A.w)
         { A with s := ({ A.s with mem := x.1 }.set 0 (A.s.reg 19)).clobber, w := x.2, fp := fun _ => none })
        (fun v => (K v || v == 16) && v != 0) R →
      Runs E P gc f pc z A K R
  | exit {f pc z A K F} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some .exit →
      K 0 = false → Runs E P gc f pc z A K (.exit (sarW (A.s.reg 0) 1) A.s A.w)

  /-- the FP registers computed with are known, the bytes read or written are the program's, and so is a new
  box (`BoxOk`) -/
  | fp {f pc z A K R F o A'} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.fp o) →
      o.ok → (∀ v ∈ o.uses, K v = false) → (∀ p ∈ o.reads A.s, ∀ i : Nat, i < p.2 → E.O (p.1 + i.toUInt64)) →
      (o.boxes = true → BoxOk gc E A.s) → stepFp A o = some A' → Runs E P gc f (pc + 1) z A' (kFp o K) R → Runs E P gc f pc z A K R
  /-- a new box whose start bit is in bytes the program follows -/
  | fpM {f pc z A K R F o A'} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.fp o) →
      o.ok → (∀ v ∈ o.uses, K v = false) → (∀ p ∈ o.reads A.s, ∀ i : Nat, i < p.2 → E.O (p.1 + i.toUInt64)) →
      gc = true → o.boxes = true → BoxM E A.s → stepFp A o = some A' →
      Runs E P gc f (pc + 1) z (A'.bit true (A.s.reg 17)) (kFp o K) R → Runs E P gc f pc z A K R

theorem stepFp_same {A A' : Act} {o : FpOp} (h : stepFp A o = some A') : A'.w = A.w ∧ A'.hd = A.hd ∧ A'.hd0 = A.hd0 ∧
    A'.stack = A.stack := by
  cases o
  case laneSt four o i f =>
    cases four <;> simp only [stepFp] at h <;> obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h <;> cases h <;>
      exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals
    simp only [stepFp] at h
    (try rw [Option.map_eq_some_iff] at h)
    first
      | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
      | (split at h <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩)
      | (obtain ⟨_, _, h⟩ := h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem stepFp_sb {A A' : Act} {o : FpOp} (h : stepFp A o = some A') : A'.sb = A.sb := by
  cases o
  case laneSt four o i f =>
    cases four <;> simp only [stepFp] at h <;> obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h <;> cases h <;> rfl
  all_goals
    simp only [stepFp] at h
    (try rw [Option.map_eq_some_iff] at h)
    first
      | (cases h; rfl)
      | (split at h <;> cases h <;> rfl)
      | (obtain ⟨_, _, h⟩ := h; cases h; rfl)

theorem Runs.fits {E : Env} {P : Prog} {gc : Bool} {f pc z : Nat} {A : Act} {K : Nat → Bool} {R : Ends}
    (h : Runs E P gc f pc z A K R) : ∃ F, P.fn f = some F ∧ Fits F.n A.stack.length z := by
  cases h <;> exact ⟨_, by assumption, by assumption⟩

theorem stepF_w {n : Nat} {K : Nat → Bool} {A A' : Act} {o : FOp} (h : stepF n K A o = some A') : A'.w = A.w := by
  cases o <;> simp only [stepF] at h
  · cases h; rfl
  · split at h <;> cases h <;> rfl
  · split at h
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h
  · split at h <;> cases h; rfl
  · split at h
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h
  · split at h <;> cases h; rfl
  · cases h; rfl

theorem stepF_fp {n : Nat} {K : Nat → Bool} {A A' : Act} {o : FOp} (h : stepF n K A o = some A') : A'.fp = A.fp := by
  cases o <;> simp only [stepF] at h
  · cases h; rfl
  · split at h <;> cases h <;> rfl
  · split at h
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h
  · split at h <;> cases h; rfl
  · split at h
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h
  · split at h <;> cases h; rfl
  · cases h; rfl

theorem stepF_sb {n : Nat} {K : Nat → Bool} {A A' : Act} {o : FOp} (h : stepF n K A o = some A') : A'.sb = A.sb := by
  cases o <;> simp only [stepF] at h
  · cases h; rfl
  · split at h <;> cases h <;> rfl
  · split at h
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h
  · split at h <;> cases h; rfl
  · split at h
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h
  · split at h <;> cases h; rfl
  · cases h; rfl

theorem stepF_hd {n : Nat} {K : Nat → Bool} {A A' : Act} {o : FOp} (h : stepF n K A o = some A') :
    A'.hd = A.hd ∧ A'.hd0 = A.hd0 := by
  cases o <;> simp only [stepF] at h
  · cases h; exact ⟨rfl, rfl⟩
  · split at h <;> cases h <;> exact ⟨rfl, rfl⟩
  · split at h
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨rfl, rfl⟩
    · cases h
  · split at h <;> cases h; exact ⟨rfl, rfl⟩
  · split at h
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨rfl, rfl⟩
    · cases h
  · split at h <;> cases h; exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩

theorem Ends.mv_to (ρ : UInt64 → UInt64) (R : Ends) : (R.mv ρ).to = R.to := by cases R <;> rfl
theorem Ends.mv_log (ρ : UInt64 → UInt64) (R : Ends) : (R.mv ρ).log = R.log := by cases R <;> rfl
theorem Ends.low_to (d : Nat) (R : Ends) : (R.low d).to = R.to := by
  induction R with
  | moved _ _ ih => exact ih
  | _ => rfl
theorem Ends.low_log (d : Nat) (R : Ends) : (R.low d).log = R.log := by
  induction R with
  | moved _ _ ih => exact ih
  | _ => rfl
theorem Ends.quits.to {R : Ends} (h : R.quits) : R.to = none := by cases R <;> first | rfl | exact h.elim

/-- What the collections made of the word `w` is `w`. -/
def Ends.keeps (w : UInt64) : Ends → Prop
  | .moved ρ _ => ρ w = w
  | _ => True

theorem Ends.keeps.mv {w : UInt64} {ρ : UInt64 → UInt64} {R : Ends} (h : R.keeps w) (hr : ρ w = w) : (R.mv ρ).keeps w := by
  cases R <;> first | trivial | exact hr | (show _ = _; dsimp only; rw [hr]; exact h)

theorem Ends.keeps.low {w : UInt64} {d : Nat} {R : Ends} (h : R.keeps w) : (R.low d).keeps w := by cases R <;> exact h

/-- A run longjmps to no handler deeper than the ones armed at its start. -/
theorem Runs.thr_le {E : Env} {P : Prog} {gc : Bool} {f pc z : Nat} {A : Act} {K : Nat → Bool} {R : Ends}
    (h : Runs E P gc f pc z A K R) : ∀ {d}, R.to = some d → d ≤ A.hd := by
  induction h with
  | op _ _ _ _ _ _ _ _ ih | opM _ _ _ _ _ _ _ _ ih | var _ _ _ _ _ _ _ ih | brNext _ _ _ _ _ _ _ _ ih | brJump _ _ _ _ _ _ _ _ ih | skip _ _ _ _ ih
  | tls _ _ _ _ _ _ _ _ ih | blk _ _ _ _ _ _ _ _ _ _ _ ih | crypt _ _ _ _ _ _ _ _ _ _ _ ih | fnAddr _ _ _ _ _ _ ih | yield _ _ _ _ _ _ ih | chk _ _ _ _ _ _ _ _ ih
  | setCenv _ _ _ _ _ _ ih | getCenv _ _ _ _ _ _ _ ih | copyArgs _ _ _ _ _ _ _ ih
  | call _ _ _ _ _ _ ih | callInd _ _ _ _ _ _ _ _ _ ih => exact fun e => ih e
  | fr _ _ _ _ _ hs _ ih => exact fun e => by have := ih e; rw [(stepF_hd hs).1] at this; exact this
  | fpM _ _ _ _ _ _ _ _ _ hs _ ih => exact fun e => by have := ih e; rw [show (Act.bit _ _ _).hd = _ from (stepFp_same hs).2.1] at this; exact this
  | fp _ _ _ _ _ _ _ hs _ ih => exact fun e => by have := ih e; rw [(stepFp_same hs).2.1] at this; exact this
  | sys _ _ _ _ _ _ _ _ ih | serial _ _ _ _ _ ih | trap _ _ _ _ _ _ _ _ ih | cpu _ _ _ _ _ _ _ ih
  | clone _ _ _ _ _ _ _ _ _ _ ih | signals _ _ _ _ _ _ _ ih => exact fun e => ih e
  | saveCtx _ _ _ _ _ _ _ _ _ _ _ ih => exact fun e => ih e
  | restoreCtx | callA | callIndA => intro _ e; cases e
  | resume _ _ _ _ _ _ _ _ _ _ _ _ hd => exact fun e => hd _ (by rwa [Ends.mv_to] at e)
  | callT _ _ _ _ ih | callIndT _ _ _ _ _ _ _ ih | callGT _ _ _ _ ih | callIndGT _ _ _ _ _ _ _ ih => exact fun e => ih e
  | callG _ _ _ _ _ _ ih | callIndG _ _ _ _ _ _ _ _ _ ih => exact fun e => ih (by rwa [Ends.mv_to] at e)
  | ret | exit | sysX | sysOff | stop | gcEnd | gcOff | restoreOff => intro _ e; cases e
  | gcGo _ _ _ _ _ _ _ _ _ ih | still _ _ _ _ ih => exact fun e => ih (by rwa [Ends.mv_to] at e)
  | callX _ _ _ _ hq | callIndX _ _ _ _ _ _ _ hq => intro _ e; rw [hq.to] at e; cases e
  | tail _ _ _ _ _ ih => exact fun e => ih e
  | setjmp _ _ _ _ _ _ hn ih =>
    intro d e
    have := ih e
    have : d ≠ _ := fun h => hn (by rw [e, h])
    show d ≤ _; simp only [Act.arm] at *; omega
  | caught _ _ _ _ _ _ _ _ _ ih => exact fun e => ih e
  | caughtG _ _ _ _ _ _ _ _ _ ih => exact fun e => ih (by rwa [Ends.mv_to] at e)
  | @clearH _ _ _ _ _ _ R0 _ _ _ _ _ _ _ e0 ih =>
    intro d e
    subst e0
    have := ih (by rwa [Ends.low_to] at e)
    simp only at this; omega
  | longjmp => intro d e; cases e; exact Nat.le_refl _

/-- Collections leave a word alone that each of them does; and this stack's addresses. -/
theorem Runs.keeps {E : Env} {P : Prog} {gc : Bool} {f pc z : Nat} {A : Act} {K : Nat → Bool} {R : Ends}
    (h : Runs E P gc f pc z A K R) {w : UInt64} (hw : (E.lo ≤ w.toNat ∧ w.toNat < E.hi) ∨ ∀ i, (E.kern i).mv w = w) : R.keeps w := by
  induction h with
  | gcGo _ _ _ _ _ _ sw _ _ ih => exact ih.mv (hw.elim (fun h => sw.own w h.1 h.2) fun h => h _)
  | still _ _ _ _ ih => exact ih.mv rfl
  | callG _ _ _ _ _ ih1 ih | callIndG _ _ _ _ _ _ _ _ ih1 ih | caughtG _ _ _ _ _ _ _ _ ih1 ih
  | resume _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih => exact ih.mv ih1
  | callGT _ _ _ _ ih | callIndGT _ _ _ _ _ _ _ ih | callA _ _ _ _ ih | callIndA _ _ _ _ _ _ _ ih => exact ih
  | restoreCtx _ _ _ _ _ _ _ hh => exact hw.elim (fun h => hh.own w h.1 h.2) fun h => h _
  | ret | exit | sysX | sysOff | stop | gcEnd | gcOff | restoreOff | longjmp | callT | callIndT => trivial
  | clearH _ _ _ _ _ _ e ih => subst e; exact ih.low
  | _ => first | (rename_i ih; exact ih) | (rename_i ih _; exact ih)

/-! ## The program in memory -/

/-- The bytes `c` are at `a`, and `b` is the address after them. -/
def HasAt (code : List UInt8) (base a : Nat) (c : List UInt8) (b : Nat) : Prop :=
  base ≤ a ∧ b = a + c.length ∧ ∃ rest, code.drop (a - base) = c ++ rest

def rel32 (off : Int) : Prop := -2^31 ≤ off ∧ off < 2^31

/-- A conditional branch's compare (for `:bnull`, `:bnnull`) and its condition. -/
def brParts : Op → List UInt8 × Cc
  | .beq => ([], .e) | .bne => ([], .ne) | .blt => ([], .l) | .bge => ([], .ge)
  | .ble => ([], .le) | .bgt => ([], .g) | .bvs => ([], .o)
  | .bnull r => (cmpRRt 0 0x39 r 19, .e) | .bnnull r => (cmpRRt 0 0x39 r 19, .ne)
  | _ => ([], .e)

def brBytes (o : Op) (off : Int) : List UInt8 :=
  if o = .br then eJmpTo off else (brParts o).1 ++ eJccTo (brParts o).2.nibble off

/-- The cons-kind routine is at `T`. -/
def KindAt (code : List UInt8) (base T : Nat) : Prop :=
  T ≠ gcA ∧ base ≤ T ∧ ∃ rest, code.drop (T - base) = consBitT ++ rest

/-- At `h` the `call` with the offset bytes `g` goes to the collector. -/
def CallsGc (h : Nat) (g : List UInt8) : Prop := ∃ t : Int, (∀ r, fetch h (0xE8 :: g ++ r) = some (.call t, 5)) ∧ t.toNat = gcA

/-- `sub p, 3` (for the JIT's call `sar p, 1`), `call p`, RAX loaded first for a spilled vreg. -/
def eCallReg (p : Nat) : List UInt8 := if p < 8 then [0xFF, modrm 3 2 p] else [0x41, 0xFF, modrm 3 2 p]
def callIndT (jit : Bool) (r : Nat) : List UInt8 :=
  (if spilled r then loadV r 0 else []) ++ (if jit then eShImm 7 (dest r) 1 else eAluImm 5 0x2D (dest r) 3) ++ eCallReg (dest r)

/-- A no-op's code. -/
def skipT (one : Bool) : List UInt8 := if one then [0x90] else []

/-- `cmp qword [stopFlag], 0 ; je k`: over the clamp, `k` bytes, that runs when the flag is held; in the bare build
`cmp qword [deadlineW], 0 ; je 5`, over the call of its deadline routine -/
def yieldT (k : Int) : List UInt8 :=
  (if bareM then [0x48, 0x83, 0x3C, 0x25, 0x30, 0x0D, 0x00, 0x10, 0x00] else [0x48, 0x83, 0x3C, 0x25, 0xC8, 0x0F, 0x00, 0x10, 0x00]) ++ eJccTo 4 k

/-- `add-checked`, to its `jno`: R13 saved, `r13 := Va`, `r13 += Vb` (a spilled Vb through RAX);
`sub-checked`'s with `-=`. -/
def addPreT (sub : Bool) (a b : Nat) : List UInt8 :=
  ePush 13 ++ (match phys a with
    | some q => if q = 13 then [] else eMovRR 13 q
    | none => loadV a 13) ++ (match phys b with
    | some q => eAlu (chkAlu sub).opc 13 q
    | none =>
      let tmp := if (13 : Nat) = 0 then 13 else 0
      ePush tmp ++ loadV b tmp ++ eAlu (chkAlu sub).opc 13 tmp ++ ePop tmp)

/-- `mul-checked`, to its `jno`: R13 saved, `r13 := Va >> 1`, `imul r13, Vb` (a spilled Vb through
RAX). -/
def mulPreT (a b : Nat) : List UInt8 :=
  ePush 13 ++ loadV a 13 ++ eShImm 7 13 1 ++ (match phys b with
    | some q => eImul 13 q
    | none => ePush 0 ++ loadV b 0 ++ eImul 13 0 ++ ePop 0)

def chkPreT : Chk → Nat → Nat → List UInt8
  | .add, a, b => addPreT false a b
  | .sub, a, b => addPreT true a b
  | .mul, a, b => mulPreT a b

/-- `trap #x0530`: `mov eax, fs:[nargs]`, `cmp eax, 5`, `jl done`, `cmp eax, 121`, `jle nocap`,
`mov eax, 121`; nocap: `sub eax, 4`, `mov rdx, rbp`, `add rdx, 16`, `mov r8, rbp`,
`sub r8, 128`; loop: `test eax, eax`, `jz done`, `mov rcx, [rdx]`, `mov [r8], rcx`, `add rdx, 8`,
`sub r8, 8`, `dec eax`, `jmp loop`; done. -/
def copyArgsT : List UInt8 :=
  [0x64, 0xA1] ++ le64 nargsA ++
  [0x83, 0xF8, 0x05, 0x0F, 0x8C, 0x3F, 0, 0, 0, 0x83, 0xF8, 0x79, 0x0F, 0x8E, 0x05, 0, 0, 0,
   0xB8, 0x79, 0, 0, 0,
   0x83, 0xE8, 0x04, 0x48, 0x89, 0xEA, 0x48, 0x83, 0xC2, 0x10, 0x49, 0x89, 0xE8,
   0x49, 0x81, 0xE8, 0x80, 0, 0, 0,
   0x85, 0xC0, 0x0F, 0x84, 0x15, 0, 0, 0,
   0x48, 0x8B, 0x0A, 0x49, 0x89, 0x08, 0x48, 0x83, 0xC2, 0x08, 0x49, 0x83, 0xE8, 0x08, 0xFF, 0xC8,
   0xE9, 0xE3, 0xFF, 0xFF, 0xFF]

/-- The same in the bare build: no FS before the first. -/
def copyArgsB : List UInt8 := copyArgsT.tail

/-! ### The handler stack

Each thread's, in its window (FS-relative): the armed frame (RSP, RBP, IP, RBX), the depth (the
frames stored), the longjmp's scratch words, and the frames, 32 bytes each.  The first 512 frames
are in the window; deeper ones go to an extension the push reserves with `mmap`, which the spec
does not reach (`setjmp` asks for a depth under 512). -/

def hArmed : UInt64 := 0x10000180
def hDepth : UInt64 := 0x10000400
def hScratch : UInt64 := 0x10000C10
def hExt : UInt64 := 0x10005600

/-- `mov rax, fs:[hArmed + off]`, `mov fs:[r11 + off], rax` -/
def hToFrameT (off : Nat) : List UInt8 :=
  [0x64, 0x48, 0x8B, 0x04, 0x25] ++ le32 (hArmed.toNat + off) ++
  (if off = 0 then [0x64, 0x49, 0x89, 0x03] else [0x64, 0x49, 0x89, 0x43, UInt8.ofNat off])

/-- `mov r10, [r11 + off]` (with `fs:` when the frame is in the window), `mov fs:[hArmed + off], r10` -/
def hToArmedT (win : Bool) (off : Nat) : List UInt8 :=
  (if win then [0x64] else []) ++
  (if off = 0 then [0x4D, 0x8B, 0x13] else [0x4D, 0x8B, 0x53, UInt8.ofNat off]) ++
  [0x64, 0x4C, 0x89, 0x14, 0x25] ++ le32 (hArmed.toNat + off)

/-- `__handler_push` as far as its first `ret`: the armed frame to frame `depth`, one deeper.
At depth 512 and more it jumps on to the extension. -/
def hPushT : List UInt8 :=
  [0x64, 0x4C, 0x8B, 0x14, 0x25] ++ le32 hDepth.toNat ++ [0x49, 0x81, 0xFA, 0x00, 0x02, 0x00, 0x00] ++
  [0x0F, 0x83] ++ le32 82 ++ [0x4D, 0x6B, 0xDA, 0x20, 0x49, 0x81, 0xC3] ++ le32 0x10001000 ++
  hToFrameT 0 ++ hToFrameT 8 ++ hToFrameT 16 ++ hToFrameT 24 ++
  [0x49, 0xFF, 0xC2, 0x64, 0x4C, 0x89, 0x14, 0x25] ++ le32 hDepth.toNat ++ [0x4D, 0x31, 0xDB, 0xC3]

/-- `__handler_pop`: one shallower, that frame armed; at depth 0, the armed RSP word 0.  RAX, R10
and R11 kept. -/
def hPopT : List UInt8 :=
  [0x50, 0x41, 0x52, 0x41, 0x53, 0x64, 0x4C, 0x8B, 0x14, 0x25] ++ le32 hDepth.toNat ++
  [0x4D, 0x85, 0xD2, 0x0F, 0x84] ++ le32 177 ++
  [0x49, 0xFF, 0xCA, 0x64, 0x4C, 0x89, 0x14, 0x25] ++ le32 hDepth.toNat ++
  [0x49, 0x81, 0xFA, 0x00, 0x02, 0x00, 0x00, 0x0F, 0x83] ++ le32 71 ++
  [0x4D, 0x6B, 0xDA, 0x20, 0x49, 0x81, 0xC3] ++ le32 0x10001000 ++
  hToArmedT true 0 ++ hToArmedT true 8 ++ hToArmedT true 16 ++ hToArmedT true 24 ++
  [0xE9] ++ le32 94 ++
  -- the extension's frame
  [0x64, 0x4C, 0x8B, 0x1C, 0x25] ++ le32 hExt.toNat ++ [0x4C, 0x89, 0xD0, 0x48, 0x2D] ++ le32 512 ++
  [0x48, 0xC1, 0xE0, 0x05, 0x49, 0x01, 0xC3] ++
  hToArmedT false 0 ++ hToArmedT false 8 ++ hToArmedT false 16 ++ hToArmedT false 24 ++
  [0xE9] ++ le32 13 ++
  -- empty
  [0x64, 0x48, 0xC7, 0x04, 0x25] ++ le32 hArmed.toNat ++ le32 0 ++
  [0x41, 0x5B, 0x41, 0x5A, 0x58, 0xC3]

/-- `trap #x0510`: `push rcx`, `push r10`, `push r11`, `call __handler_push` (`k` its rel32),
`mov rcx, hArmed`, the armed frame's RSP, RBP and RBX, `lea rax, [rip+15]` (the resume point)
and its store, `mov rax, NIL`; the resume point: `pop r11`, `pop r10`, `pop rcx`. -/
def setjmpT (k : Int) : List UInt8 :=
  [0x51, 0x41, 0x52, 0x41, 0x53, 0xE8] ++ le32 k ++ [0x48, 0xB9] ++ le64 hArmed ++
  [0x64, 0x48, 0x89, 0x21, 0x64, 0x48, 0x89, 0x69, 0x08, 0x64, 0x48, 0x89, 0x59, 0x18,
   0x48, 0x8D, 0x05, 0x0F, 0x00, 0x00, 0x00, 0x64, 0x48, 0x89, 0x41, 0x10, 0x48, 0xB8] ++ le64 nilWord ++
  [0x41, 0x5B, 0x41, 0x5A, 0x59]

/-- `mov rdx, fs:[rcx + off]`, `mov fs:[hScratch + off], rdx` -/
def ljSaveT (off : Nat) : List UInt8 :=
  (if off = 0 then [0x64, 0x48, 0x8B, 0x11] else [0x64, 0x48, 0x8B, 0x51, UInt8.ofNat off]) ++
  [0x64, 0x48, 0x89, 0x14, 0x25] ++ le32 (hScratch.toNat + off)

/-- `trap #x0511`: the armed frame to the scratch words, `call __handler_pop` (`k`), then RDX,
RBP, RBX, RSP from the scratch, `mov eax, T`, `jmp rdx`. -/
def longjmpT (k : Int) : List UInt8 :=
  [0x48, 0xB9] ++ le64 hArmed ++ ljSaveT 0 ++ ljSaveT 8 ++ ljSaveT 16 ++ ljSaveT 24 ++ [0xE8] ++ le32 k ++
  [0x64, 0x48, 0x8B, 0x14, 0x25] ++ le32 (hScratch.toNat + 16) ++
  [0x64, 0x48, 0x8B, 0x2C, 0x25] ++ le32 (hScratch.toNat + 8) ++
  [0x64, 0x48, 0x8B, 0x1C, 0x25] ++ le32 (hScratch.toNat + 24) ++
  [0x64, 0x48, 0x8B, 0x24, 0x25] ++ le32 hScratch.toNat ++
  [0xB8, 0x09, 0x10, 0xAD, 0xDE, 0xFF, 0xE2]

/-- `trap #x0512`: `call __handler_pop`. -/
def clearT (k : Int) : List UInt8 := [0xE8] ++ le32 k

/-! ### The handler stack of the bare build

The same words, FS 0 and no prefix; the frames at `#x0FD00000`, and 1,024 of them (the spec stays at 512).  The two
helpers also keep the deepest depth seen (`#x10000D08`) and a count of pops to leave out (`#x10000D20`; 0 wherever the
program is, and a pop with it not 0 is not in the spec), and the traps mark the time they change the stack in
(`#x10000D28`, for an interrupt's handler). -/

def hDeep : UInt64 := 0x10000D08
def hSkip : UInt64 := 0x10000D20
def hTrans : UInt64 := 0x10000D28

/-- `mov rax, [hArmed + off]`, `mov [r11 + off], rax` -/
def hToFrameB (off : Nat) : List UInt8 :=
  [0x48, 0x8B, 0x04, 0x25] ++ le32 (hArmed.toNat + off) ++
  (if off = 0 then [0x49, 0x89, 0x03] else [0x49, 0x89, 0x43, UInt8.ofNat off])
/-- `mov r10, [r11 + off]`, `mov [hArmed + off], r10` -/
def hToArmedB (off : Nat) : List UInt8 :=
  (if off = 0 then [0x4D, 0x8B, 0x13] else [0x4D, 0x8B, 0x53, UInt8.ofNat off]) ++
  [0x4C, 0x89, 0x14, 0x25] ++ le32 (hArmed.toNat + off)

/-- `__handler_push` as far as its first `ret`.  At depth 1,024 and more it jumps on. -/
def hPushB : List UInt8 :=
  [0x4C, 0x8B, 0x14, 0x25] ++ le32 hDepth.toNat ++ [0x49, 0x81, 0xFA, 0x00, 0x04, 0x00, 0x00] ++
  [0x0F, 0x8D] ++ le32 98 ++ [0x4D, 0x6B, 0xDA, 0x20, 0x49, 0x81, 0xC3] ++ le32 0x0FD00000 ++
  hToFrameB 0 ++ hToFrameB 8 ++ hToFrameB 16 ++ hToFrameB 24 ++
  [0x49, 0xFF, 0xC2, 0x4C, 0x89, 0x14, 0x25] ++ le32 hDepth.toNat ++
  [0x4C, 0x8B, 0x1C, 0x25] ++ le32 hDeep.toNat ++ [0x4D, 0x39, 0xD3, 0x0F, 0x8D] ++ le32 8 ++
  [0x4C, 0x89, 0x14, 0x25] ++ le32 hDeep.toNat ++ [0x4D, 0x31, 0xDB, 0xC3]

/-- `__handler_pop`.  At depth 0 it counts that (`#x10000D10`) and the armed RSP word is 0. -/
def hPopB : List UInt8 :=
  [0x50, 0x41, 0x52, 0x41, 0x53, 0x4C, 0x8B, 0x14, 0x25] ++ le32 hSkip.toNat ++ [0x4D, 0x85, 0xD2, 0x0F, 0x84] ++ le32 16 ++
  [0x49, 0xFF, 0xCA, 0x4C, 0x89, 0x14, 0x25] ++ le32 hSkip.toNat ++ [0xE9] ++ le32 111 ++
  [0x4C, 0x8B, 0x14, 0x25] ++ le32 hDepth.toNat ++ [0x4D, 0x85, 0xD2, 0x0F, 0x84] ++ le32 74 ++
  [0x49, 0xFF, 0xCA, 0x4C, 0x89, 0x14, 0x25] ++ le32 hDepth.toNat ++
  [0x4D, 0x6B, 0xDA, 0x20, 0x49, 0x81, 0xC3] ++ le32 0x0FD00000 ++
  hToArmedB 0 ++ hToArmedB 8 ++ hToArmedB 16 ++ hToArmedB 24 ++ [0xE9] ++ le32 20 ++
  -- empty
  [0x48, 0xFF, 0x04, 0x25, 0x10, 0x0D, 0x00, 0x10, 0x48, 0xC7, 0x04, 0x25] ++ le32 hArmed.toNat ++ le32 0 ++
  [0x41, 0x5B, 0x41, 0x5A, 0x58, 0xC3]

/-- `mov qword [hTrans], v` -/
def hTransT (v : Nat) : List UInt8 := [0x48, 0xC7, 0x04, 0x25] ++ le32 hTrans.toNat ++ le32 v

/-- `trap #x0510`: as `setjmpT`, the mark set first and cleared after the frame is armed. -/
def setjmpB (k : Int) : List UInt8 :=
  [0x51, 0x41, 0x52, 0x41, 0x53] ++ hTransT 1 ++ [0xE8] ++ le32 k ++ [0x48, 0xB9] ++ le64 hArmed ++
  [0x48, 0x89, 0x21, 0x48, 0x89, 0x69, 0x08, 0x48, 0x89, 0x59, 0x18,
   0x48, 0x8D, 0x05, 0x1A, 0x00, 0x00, 0x00, 0x48, 0x89, 0x41, 0x10] ++ hTransT 0 ++ [0x48, 0xB8] ++ le64 nilWord ++
  [0x41, 0x5B, 0x41, 0x5A, 0x59]

/-- `mov rdx, [rcx + off]`, `mov [hScratch + off], rdx` -/
def ljSaveB (off : Nat) : List UInt8 :=
  (if off = 0 then [0x48, 0x8B, 0x11] else [0x48, 0x8B, 0x51, UInt8.ofNat off]) ++
  [0x48, 0x89, 0x14, 0x25] ++ le32 (hScratch.toNat + off)

/-- `trap #x0511`: as `longjmpT`, the mark set first and cleared before RAX, and no pops to leave out. -/
def longjmpB (k : Int) : List UInt8 :=
  hTransT 1 ++ [0x48, 0xC7, 0x04, 0x25] ++ le32 hSkip.toNat ++ le32 0 ++
  [0x48, 0xB9] ++ le64 hArmed ++ ljSaveB 0 ++ ljSaveB 8 ++ ljSaveB 16 ++ ljSaveB 24 ++ [0xE8] ++ le32 k ++
  [0x48, 0x8B, 0x14, 0x25] ++ le32 (hScratch.toNat + 16) ++ [0x48, 0x8B, 0x2C, 0x25] ++ le32 (hScratch.toNat + 8) ++
  [0x48, 0x8B, 0x1C, 0x25] ++ le32 (hScratch.toNat + 24) ++ [0x48, 0x8B, 0x24, 0x25] ++ le32 hScratch.toNat ++
  hTransT 0 ++ [0xB8, 0x09, 0x10, 0xAD, 0xDE, 0xFF, 0xE2]

/-- `trap #x0512`. -/
def clearB (k : Int) : List UInt8 := hTransT 1 ++ [0xE8] ++ le32 k ++ hTransT 0

/-! The two builds' -/

def hPushM : List UInt8 := if bareM then hPushB else hPushT
def hPopM : List UInt8 := if bareM then hPopB else hPopT
def setjmpM (k : Int) : List UInt8 := if bareM then setjmpB k else setjmpT k
def longjmpM (k : Int) : List UInt8 := if bareM then longjmpB k else longjmpT k
def clearM (k : Int) : List UInt8 := if bareM then clearB k else clearT k
/-- Where the helper's call ends in each, and where `setjmp`'s resume point is. -/
def sjC : Nat := if bareM then 22 else 10
def ljC : Nat := if bareM then 86 else 70
def clC : Nat := if bareM then 17 else 5
def sjR : Nat := if bareM then 76 else 56

/-- `save-ctx`: R11 the area; RSP, RBX, RBP stored. -/
def saveStT (q : Nat) : List UInt8 :=
  loadV q 11 ++ (eStoreM 11 4 0 ++ (eStoreM 11 3 0x18 ++ eStoreM 11 5 0x38))
/-- And the second way's address (`lea rax, [rip + 19]`); RAX 0.  Then it jumps over the second way in. -/
def savePreT (q : Nat) : List UInt8 :=
  saveStT q ++ (([rexW 0 0, 0x8D, modrm 0 0 5] ++ le32 19) ++ (eStoreM 11 0 0x28 ++ eMovImm 0 0))
/-- The second way in: RAX 2; and for both, RAX to Vq. -/
def ctxSaveT (q : Nat) : List UInt8 := savePreT q ++ (eJmpTo 10 ++ (eMovImm 0 2 ++ fromRax q))
/-- Where in it the second way in is. -/
def contOff (q : Nat) : Nat := (savePreT q).length + 5

/-- `mov qword [schedLock], 0` -/
def unlockT : List UInt8 := [0x48, 0xC7, 0x04, 0x25, 0xC0, 0x0F, 0x00, 0x10, 0, 0, 0, 0]
/-- `restore-ctx`: R11 the area; RAX, RBX, RBP and RSP from it; the lock released; `jmp rax`. -/
def ctxLoadT (q : Nat) : List UInt8 :=
  loadV q 11 ++ (eLoadM 0 11 0x28 ++ (eLoadM 3 11 0x18 ++ (eLoadM 5 11 0x38 ++ (eLoadM 4 11 0 ++ (unlockT ++ [0xFF, 0xE0])))))

/-- The system-call traps up to their `syscall`, and after it. -/
def SysK.pre : SysK → List UInt8
  -- push rsi, rdi, rdx, r8, r9; rax, rdi, rsi, rdx := V0-V3 >> 1; push r10; r10d, r8d, r9d := 0; push rcx, r11
  | .three => [0x56, 0x57, 0x52, 0x41, 0x50, 0x41, 0x51, 0x48, 0x89, 0xF0, 0x48, 0xD1, 0xF8, 0x48, 0xD1, 0xFF,
      0x4C, 0x89, 0xC6, 0x48, 0xD1, 0xFE, 0x4C, 0x89, 0xCA, 0x48, 0xD1, 0xFA, 0x41, 0x52,
      0x45, 0x31, 0xD2, 0x45, 0x31, 0xC0, 0x45, 0x31, 0xC9, 0x51, 0x41, 0x53]
  -- push rsi, rdi, r8, r9, rdx, r10; rax := V0, rsi := V2, r10 := V4, r8 := V5; xchg r9, rdx; the seven >> 1; push rcx, r11
  | .six => [0x56, 0x57, 0x41, 0x50, 0x41, 0x51, 0x52, 0x41, 0x52, 0x48, 0x89, 0xF0, 0x4C, 0x89, 0xC6,
      0x49, 0x89, 0xDA, 0x49, 0x89, 0xC8, 0x4C, 0x87, 0xCA, 0x48, 0xD1, 0xF8, 0x48, 0xD1, 0xFF, 0x48, 0xD1, 0xFE,
      0x48, 0xD1, 0xFA, 0x49, 0xD1, 0xFA, 0x49, 0xD1, 0xF8, 0x49, 0xD1, 0xF9, 0x51, 0x41, 0x53]
  -- push rdi, rdx, r8, r9, r10, r11; eax := 9; rdi := 0; rsi >> 1; edx := 3; r10d := 33; r8 := -1; r9 := 0; push rcx, r11
  | .mapS => [0x57, 0x52, 0x41, 0x50, 0x41, 0x51, 0x41, 0x52, 0x41, 0x53, 0xB8, 0x09, 0, 0, 0, 0x48, 0x31, 0xFF,
      0x48, 0xD1, 0xFE, 0xBA, 0x03, 0, 0, 0, 0x41, 0xBA, 0x21, 0, 0, 0, 0x49, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF,
      0x4D, 0x31, 0xC9, 0x51, 0x41, 0x53]
  -- push rdi, rdx, r8, r9; rax := V0 >> 1; rsi, rdx := V2, V3; push r10; r10d, r8d, r9d := 0; push rcx, r11
  | .raw => [0x57, 0x52, 0x41, 0x50, 0x41, 0x51, 0x48, 0x89, 0xF0, 0x48, 0xD1, 0xF8, 0x4C, 0x89, 0xC6, 0x4C, 0x89, 0xCA,
      0x41, 0x52, 0x45, 0x31, 0xD2, 0x45, 0x31, 0xC0, 0x45, 0x31, 0xC9, 0x51, 0x41, 0x53]
def SysK.post : SysK → List UInt8
  -- pop r11, rcx, r10; rax += rax; rsi := rax; pop r9, r8, rdx, rdi; drop one
  | .three => [0x41, 0x5B, 0x59, 0x41, 0x5A, 0x48, 0x01, 0xC0, 0x48, 0x89, 0xC6, 0x41, 0x59, 0x41, 0x58, 0x5A, 0x5F,
      0x48, 0x83, 0xC4, 0x08]
  | .six => [0x41, 0x5B, 0x59, 0x48, 0x01, 0xC0, 0x48, 0x89, 0xC6, 0x41, 0x5A, 0x5A, 0x41, 0x59, 0x41, 0x58, 0x5F,
      0x48, 0x83, 0xC4, 0x08]
  | .mapS => [0x41, 0x5B, 0x59, 0x48, 0x01, 0xC0, 0x48, 0x89, 0xC6, 0x41, 0x5B, 0x41, 0x5A, 0x41, 0x59, 0x41, 0x58, 0x5A, 0x5F]
  | .raw => [0x41, 0x5B, 0x59, 0x41, 0x5A, 0x48, 0x89, 0xC6, 0x41, 0x59, 0x41, 0x58, 0x5A, 0x5F]

def syscallT : List UInt8 := [0x0F, 0x05]
def sysT (k : SysK) : List UInt8 := k.pre ++ (syscallT ++ k.post)

/-- `trap #x0300`: push rsi, rdi, rdx; `mov rax, [rsp+16]`, `sar rax, 1`, `mov [rsp+16], al`;
rdi := 1, rsi := rsp+16, rdx := 1, rax := 1; push rcx, r11; and after the call the five popped:
V0 is its pushed word with the character over its low byte. -/
def serialPre : List UInt8 :=
  [0x56, 0x57, 0x52, 0x48, 0x8B, 0x44, 0x24, 0x10, 0x48, 0xD1, 0xF8, 0x88, 0x44, 0x24, 0x10,
   0x48, 0xC7, 0xC7, 1, 0, 0, 0, 0x48, 0x8D, 0x74, 0x24, 0x10, 0x48, 0xC7, 0xC2, 1, 0, 0, 0,
   0x48, 0xC7, 0xC0, 1, 0, 0, 0, 0x51, 0x41, 0x53]
def serialPost : List UInt8 := [0x41, 0x5B, 0x59, 0x5A, 0x5F, 0x5E]
def serialT : List UInt8 := serialPre ++ (syscallT ++ serialPost)

/-- `trap #x0500`: rdi := V0 >> 1, rax := 231, `syscall`. -/
def exitPre : List UInt8 := [0x48, 0x89, 0xF7, 0x48, 0xD1, 0xFF, 0x48, 0xC7, 0xC0, 0xE7, 0, 0, 0]
def exitT : List UInt8 := exitPre ++ syscallT

/-- `set-cenv Vs`: `mov r13, Vs`, a spilled Vs through RAX. -/
def setCenvT (q : Nat) : List UInt8 :=
  match phys q with
  | some p => eMovRR 13 p
  | none => loadV q 0 ++ eMovRR 13 0

/-- `get-cenv Vd`: `mov Vd, r13`, the spill store. -/
def getCenvT (d : Nat) : List UInt8 := eMovRR (dest d) 13 ++ storeScratch d

/-- Where the `jno` goes: the result to Vd, R13 back. -/
def addPostT (d : Nat) : List UInt8 := eMovRR (dest d) 13 ++ ePop 13 ++ storeScratch d

/-- `fn-addr`: `lea d, [rip + k]` to the function's object, `or d, 3`, the spill store. -/
def fnAddrT (d : Nat) (k : Int) : List UInt8 :=
  [rexW (dest d) 0, 0x8D, modrm 0 (dest d) 5] ++ le32 k ++ eAluImm Alu.or.ext Alu.or.raxOpc (dest d) 3 ++
    storeScratch d

/-- The translator's code for one instruction is at `a`, up to `b`: the branch offsets and the
calls' are the ones that reach their targets.  In a GC check the calls of the collector may go
anywhere; the spec has no run through them (one that comes to the first of them ends there).  The bare build has no
kernel under it: the system calls' code is no instruction's there. -/
def InsAt (code : List UInt8) (base : Nat) (gc : Bool) (ent obj adr : Nat → Nat) (a b : Nat) : Ins → Prop
  | .op .gcCheck => ∃ g : List UInt8, (g.length = 4 ∧ CallsGc (a + 9) g) ∧ HasAt code base a (gcCheckT (0xE8 :: g)) b
  | .op (.gcCheckN n _) => ∃ (g : List UInt8) (ge : _), (g.length = 4 ∧ CallsGc (a + ((eLea 0 12 n).length + 9)) g) ∧ (∀ c, ge = some c → c.length = 5) ∧
      HasAt code base a (gcCheckNT n (0xE8 :: g) ge) b
  | .op (.gcCheckR r kind _) => ∃ (g : List UInt8) (ge : _), (g.length = 4 ∧ CallsGc (a + ((if r = 16 then 1 else 0) + ((checkEndT r kind).length + 9))) g) ∧
      (∀ c, ge = some c → c.length = 5) ∧ HasAt code base a (gcCheckRT r kind (0xE8 :: g) ge) b
  | .op o =>
    if gc = true ∧ o.marked = true then
      ∃ g k bytes, (if bareM then emitGb k o else emitG g k o) = some bytes ∧ HasAt code base a bytes b ∧
        match o with
        | .cons _ x y => rel32 k ∧ ∃ T, ((a + (consPreG x y).length + 5 : Nat) : Int) + k = (T : Nat) ∧ KindAt code base T
        | .allocCons _ => rel32 k ∧ ∃ T, ((a + (markT false 12).length + 5 : Nat) : Int) + k = (T : Nat) ∧ KindAt code base T
        | .setcar d s | .setcdr d s | .objSet d _ s | .aset d _ s =>
          bareM = false → rel32 g ∧ ∃ T, ((a + guardEnd d s : Nat) : Int) + g = (T : Nat) ∧ GuardAt code base T
        | _ => True
    else HasAt code base a (emit o) b
  | .br o t => ∃ off, rel32 off ∧ (b : Int) + off = adr t ∧ HasAt code base a (brBytes o off) b
  | .fr o => HasAt code base a (emitF o) b
  | .call g => ∃ off, rel32 off ∧ ((b : Int) + off = ent g ∧ ent g ≠ gcA) ∧ HasAt code base a (eCallTo off) b
  | .callInd j r => HasAt code base a (callIndT j r) b
  | .ret => HasAt code base a retT b
  | .tail g => ∃ off, rel32 off ∧ (b : Int) + off = ent g ∧ HasAt code base a (teardownT ++ eJmpTo off) b
  | .skip one => HasAt code base a (skipT one) b
  | .tls o => HasAt code base a (if bareM then emitTb o else emitT o) b
  | .blk o => ∃ g r : Int, HasAt code base a (emitB gc g r o) b ∧ (gc = true → o.barrier = true → rel32 r ∧
      ∃ T : Nat, ((a + (o.pre gc g).length + 5 : Nat) : Int) + r = T ∧ RangeAt code base T ∧
      (bareM = false → rel32 g ∧ ∃ T' : Nat, ((a + guardAt o + 4 : Nat) : Int) + g = T' ∧ GuardAt code base T'))
  | .crypt o => HasAt code base a (emitC o) b
  | .var k o => HasAt code base a (emitV k o) b
  | .fnAddr d g => ∃ k, rel32 k ∧ (a + 7 : Int) + k = obj g ∧ obj g % 4 = 0 ∧ HasAt code base a (fnAddrT d k) b
  | .chk ck d x y => ∃ (k : Int) (c e : Nat), rel32 k ∧ (c : Int) + k = e ∧
      HasAt code base a (chkPreT ck x y ++ eJccTo 1 k) c ∧ HasAt code base e (addPostT d) b
  | .yield => ∃ (k : Int) (c : Nat), rel32 k ∧ (c : Int) + k = b ∧ HasAt code base a (yieldT k) c
  | .setCenv q => HasAt code base a (setCenvT q) b
  | .getCenv d => HasAt code base a (getCenvT d) b
  | .copyArgs => HasAt code base a (if bareM then copyArgsB else copyArgsT) b
  | .setjmp => ∃ k : Int, (rel32 k ∧ ((a : Int) + sjC + k).toNat ≠ gcA) ∧ HasAt code base a (setjmpM k) b ∧
      ∃ e, HasAt code base ((a : Int) + sjC + k).toNat hPushM e
  | .longjmp => ∃ k : Int, (rel32 k ∧ ((a : Int) + ljC + k).toNat ≠ gcA) ∧ HasAt code base a (longjmpM k) b ∧
      ∃ e, HasAt code base ((a : Int) + ljC + k).toNat hPopM e
  | .clearH => ∃ k : Int, (rel32 k ∧ ((a : Int) + clC + k).toNat ≠ gcA) ∧ HasAt code base a (clearM k) b ∧
      ∃ e, HasAt code base ((a : Int) + clC + k).toNat hPopM e
  | .sys k => bareM = false ∧ HasAt code base a (sysT k) b
  | .serial => bareM = false ∧ HasAt code base a serialT b
  | .exit => bareM = false ∧ HasAt code base a exitT b
  | .trap o => HasAt code base a (emitTr o) b
  | .cpu o => HasAt code base a (emitCpu o) b
  | .stop o => ∃ g : List UInt8, (g.length = 4 ∧ (o = .collect → CallsGc a g)) ∧ HasAt code base a (stopT g o) b
  | .clone => bareM = false ∧ HasAt code base a cloneT b
  | .signals => bareM = false ∧ ∃ g : List UInt8, g.length = 4 ∧ HasAt code base a (sigT g) b
  | .fp o => HasAt code base a (emitFp gc o) b
  | .saveCtx q => HasAt code base a (ctxSaveT q) b
  | .restoreCtx q => HasAt code base a (ctxLoadT q) b
  | .other _ => True

/-- One 8-byte no-op of the call pad, with the four bytes the redefinition code looks for. -/
def padT (b : Nat → UInt8) : List UInt8 := [0x0F, 0x1F, 0x84, 0x00, b 0, b 1, b 2, b 3]

/-- A function's first instructions: the prologue, and after it the clearing of the frame where there is one. -/
def ProAt (code : List UInt8) (base a n b : Nat) : Prop :=
  HasAt code base a (prologueT n) b ∨ ∃ c, HasAt code base a (prologueT n) c ∧ HasAt code base c (zeroT n) b

/-- The whole program is in memory.  Calls land on `ent f`.  In a built image that is the call
pad, two no-ops, and the function object's address `obj f` is the byte after them; code compiled
at run time has no pad and the two are one.  The prologue is at `obj f`, and instruction `i` at
`adr f i`. -/
structure Placed (P : Prog) (gc : Bool) (code : List UInt8) (base : Nat) (ent obj : Nat → Nat) (adr : Nat → Nat → Nat) : Prop where
  pad : ∀ f F, P.fn f = some F → ent f = obj f ∨ ∃ b b', HasAt code base (ent f) (padT b ++ padT b') (obj f)
  pro : ∀ f F, P.fn f = some F → F.n ≤ 504 ∧ ProAt code base (obj f) F.n (adr f 0)
  ins : ∀ f F pc i, P.fn f = some F → F.body[pc]? = some i →
    InsAt code base gc ent obj (adr f) (adr f pc) (adr f (pc + 1)) i
  low : ∀ f i, adr f i < 2 ^ 64
  ptr : ∀ w g, P.ptr w = some g → w.toNat = obj g + 3
  lab : ∀ w f p, P.lab w = some (f, p) → ∃ F q, P.fn f = some F ∧ F.body[p]? = some (.saveCtx q) ∧ w.toNat = adr f p + contOff q
  /-- the handler is the byte after the jump over it -/
  sig : ∀ f F p, P.fn f = some F → F.body[p]? = some .signals →
    (P.sig f p).1.toNat = adr f p + 5 ∧ (P.sig f p).2.toNat = adr f p + 5 + sigRest

end Mvmproof
