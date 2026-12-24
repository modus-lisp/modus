import A64proof.Proofs.Cache
import A64proof.Ext
import A64proof.Handler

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
* it reads or writes memory in the stack or among the system's addresses;
* a GC check calls the collector;
* a checked sum or product overflows, a divisor is 0 or an operand of `div` or `mod` is not a fixnum, or a thread asks for the world to stop (`XOp.pre`);
* it comes to an instruction no slice has, or one the spec lacks;
* it reads the closure environment where nothing set it (a call forgets it);
* a `setjmp` finds 170 handlers armed, or a `longjmp` none of the program's;
* an `&rest` function has fewer slots than arguments to copy, or an argument count of 2^31 or more;
* the stack runs out: `z` is the free bytes below SP when `f` was entered, and every instruction
  wants its frame, the pushed words and one pushed word more inside them.

**A call.**  The callee starts with the caller's registers but V14 and V15, an empty operand stack,
nothing in its frame slots, and the caller's pushed words above it.  When it returns the caller has
its pushed words and its frame again, V4-V13 (the callee's prologue saved their registers) and V14,
V15 (in the caller's own frame); VR is the result; VA, VL and VN are the callee's.  V0-V3 are
unknown.  When the callee ends by a longjmp, so does the caller.

**A handler.**  `setjmp` arms one and goes on with NIL in VR (`arm`).  When the run from there ends by a longjmp to that handler,
the function goes on after the `setjmp` once more, with T in VR (`land`, `kLand`).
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
  | ret
  /-- slice 7's family (`Ext.lean`) -/
  | x (o : XOp)
  /-- the closure environment gets Vr, before a call; Vd gets it, at a closure's entry -/
  | setCenv (r : Nat)
  | getCenv (d : Nat)
  /-- a shared cold call (`a64-cold-call-match`): `pre`, a call of `g`, `post`, and to instruction `t`.
  The translator puts these instructions once behind the program for all the places that have the same ones -/
  | cold (pre : List SIns) (g : Nat) (post : List SIns) (t : Nat)
  /-- `trap #x0510`: arms a handler; VR is NIL, and T when a longjmp comes back to it -/
  | setjmp
  /-- `trap #x0511`: to the handler armed last, which it disarms -/
  | longjmp
  /-- `trap #x0512`: disarms the handler armed last -/
  | clearH
  /-- `trap #x0530`: an `&rest` function's arguments past the fourth, from the caller's pushed words to the slots from 4 on -/
  | copyArgs
  /-- an instruction the spec does not have (its opcode): no run goes through it -/
  | other (opc : Nat)
  deriving Inhabited

/-- A run may go through it. -/
def Ins.spec : Ins → Bool
  | .other _ => false
  | .op o => Covered o
  | .x o => decide o.ok
  | .setCenv r | .getCenv r => decide (okReg r)
  | _ => true

structure Fn where
  n : Nat
  body : List Ins

structure Prog where
  fn : Nat → Option Fn
  /-- the function a tagged address means -/
  ptr : UInt64 → Option Nat

/-- The caller's activation after the call, `s1` being the callee's last state. -/
def backA (B : Act) (s1 : S) : Act :=
  { B with s := ⟨fun v => if 4 ≤ v ∧ v ≤ 15 then B.s.reg v else s1.reg v, none, none, s1.mem⟩, cenv := none }

/-- The vregs unknown after a call, and those unknown in the callee. -/
def kBack (K K1 : Nat → Bool) : Nat → Bool := fun v => if 4 ≤ v ∧ v ≤ 15 then K v else if 16 ≤ v then K1 v else true
def kIn (K : Nat → Bool) : Nat → Bool := fun v => K v || v == 14 || v == 15

/-- The free bytes a frame of `n` slots and `len` pushed words leave have room for a push. -/
def Fits (n len z : Nat) : Prop := 112 + localsOf n + 16 * len + 16 ≤ z

/-- The free bytes below SP at a call made from such a frame. -/
def down (n len z : Nat) : Nat := z - 112 - localsOf n - 16 * len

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
  | nargs {B K n l B' K'} : n < 256 → (∀ i : Nat, i < 4 → E.O (E.fs + nargsA + i.toUInt64)) →
      Line E D l { B with s := stepX E.fs B.s (.tls (.setNargs n)) } K B' K' → Line E D (.nargs n :: l) B K B' K'

/-- How a run ends.  `ret r Kr`: at its `:ret`, in the state `r`, the vregs in `Kr` unknown.  `thr d s Kt B KB`: by a
longjmp to the handler at depth `d` (the one armed last), `s` the state then (its memory; VA, VL and VN, `Kt` saying
which are unknown), and `B` the activation of the handler's owner as that left it last (at the longjmp, or at the call the
longjmp came out of), `KB` its unknown vregs. -/
inductive End where
  | ret (r : S) (Kr : Nat → Bool)
  | thr (d : Nat) (s : S) (Kt : Nat → Bool) (B : Act) (KB : Nat → Bool)

/-- After `setjmp`, on the way in: VR is NIL, one handler more, and V9-V13 are parked in the frame: in the words
`slot (256 + v)`, which no instruction can name (a frame has at most 256 slots). -/
def arm (K : Nat → Bool) (B : Act) : Act :=
  { B with s := (B.s.set 16 (B.s.reg 19)).clobber, hd := B.hd + 1,
           slot := fun i => if 265 ≤ i ∧ i ≤ 269 then known K B.s (i - 256) else B.slot i }

/-- T (`#xDEAD1009`) -/
def tW : UInt64 := 0xDEAD1009

/-- Where a longjmp to `B`'s handler lands, `B` being the activation at the setjmp and `B'` its owner as it left it: VR is
T; V9-V13 are what the owner parked last (a setjmp inside the body parks over this one's); V14, V15 and the slots are as
the owner left them; the operand stack is its words up to the setjmp's depth; VA, VL, VN and the memory are the
thrower's (`s`); the rest is lost. -/
def land (B : Act) (s : S) (B' : Act) : Act :=
  { B with s := ⟨fun v => if v = 16 then tW else if 9 ≤ v ∧ v ≤ 13 then (B'.slot (256 + v)).getD 0 else if v = 14 ∨ v = 15 then B'.s.reg v else s.reg v,
                 none, none, s.mem⟩,
           stack := B'.stack.drop (B'.stack.length - B.stack.length), slot := B'.slot, cenv := none }

def kLand (Kt : Nat → Bool) (B' : Act) (KB : Nat → Bool) : Nat → Bool := fun v =>
  if v = 16 then false else if 9 ≤ v ∧ v ≤ 13 then (B'.slot (256 + v)).isNone else if v = 14 ∨ v = 15 then KB v else if 17 ≤ v then Kt v else true

inductive Runs (E : Env) (P : Prog) : Nat → Nat → Nat → Act → (Nat → Bool) → End → Prop
  | op {f pc z B K R F o s'} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.op o) →
      Can E K B.s o → step B.s o = .next s' →
      Runs E P f (pc + 1) z { B with s := outS o B.s s' } (kAfter o K) R → Runs E P f pc z B K R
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
  | call {f pc z B K R F g s1 K1} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.call g) →
      Runs E P g 0 (down F.n B.stack.length z) (B.enter B.stack) (kIn K) (.ret s1 K1) →
      Runs E P f (pc + 1) z (backA B s1) (kBack K K1) R → Runs E P f pc z B K R
  | callInd {f pc z B K R F q g s1 K1} : P.fn f = some F → Fits F.n B.stack.length z →
      F.body[pc]? = some (.callInd q) → okReg q → K q = false → P.ptr (B.s.reg q) = some g →
      Runs E P g 0 (down F.n B.stack.length z) (B.enter B.stack) (kIn K) (.ret s1 K1) →
      Runs E P f (pc + 1) z (backA B s1) (kBack K K1) R → Runs E P f pc z B K R
  | x {f pc z B K R F o} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.x o) →
      o.ok → (∀ v ∈ o.uses, K v = false) → (∀ i : Nat, i < (o.span E.fs B.s).2 → E.O ((o.span E.fs B.s).1 + i.toUInt64)) → o.pre B.s →
      Runs E P f (pc + 1) z { B with s := stepX E.fs B.s o } (kX o K) R → Runs E P f pc z B K R
  | setCenv {f pc z B K R F q} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.setCenv q) →
      okReg q → K q = false →
      Runs E P f (pc + 1) z { B with cenv := some (B.s.reg q) } K R → Runs E P f pc z B K R
  | getCenv {f pc z B K R F d w} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.getCenv d) →
      okReg d → B.cenv = some w →
      Runs E P f (pc + 1) z { B with s := B.s.set d w } (kill K d) R → Runs E P f pc z B K R
  /-- its instructions one by one.  They start with no pushed word of their own and leave none, and the callee
  finds one unknown word between theirs and the ones that were there: where the stub keeps the way back -/
  | cold {f pc z B K R F pre g post t D B1 K1 s1 K2 B2 K3} : P.fn f = some F → Fits F.n B.stack.length z →
      F.body[pc]? = some (.cold pre g post t) → Fits F.n (D + (1 + B.stack.length)) z →
      Line E D pre { B with stack := [] } K B1 K1 →
      Runs E P g 0 (down F.n (B1.stack.length + (1 + B.stack.length)) z) (B1.enter (B1.stack ++ none :: B.stack)) (kIn K1) (.ret s1 K2) →
      Line E D post (backA B1 s1) (kBack K1 K2) B2 K3 → B2.stack = [] →
      Runs E P f t z { B2 with stack := B.stack } K3 R → Runs E P f pc z B K R
  /-- it leaves no handler of its own armed -/
  | ret {f pc z B K F} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .ret → B.hd = B.hd0 →
      Runs E P f pc z B K (.ret B.s K)
  /-- a longjmp out of the callee to a handler of the caller's or further out: the caller leaves as it was at the call -/
  | callT {f pc z B K F g d s Kt B' KB} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some (.call g) →
      Runs E P g 0 (down F.n B.stack.length z) (B.enter B.stack) (kIn K) (.thr d s Kt B' KB) →
      Runs E P f pc z B K (.thr d s Kt B K)
  | callIndT {f pc z B K F q g d s Kt B' KB} : P.fn f = some F → Fits F.n B.stack.length z →
      F.body[pc]? = some (.callInd q) → okReg q → K q = false → P.ptr (B.s.reg q) = some g →
      Runs E P g 0 (down F.n B.stack.length z) (B.enter B.stack) (kIn K) (.thr d s Kt B' KB) →
      Runs E P f pc z B K (.thr d s Kt B K)
  | coldT {f pc z B K F pre g post t D B1 K1 d s Kt B' KB} : P.fn f = some F → Fits F.n B.stack.length z →
      F.body[pc]? = some (.cold pre g post t) → Fits F.n (D + (1 + B.stack.length)) z →
      Line E D pre { B with stack := [] } K B1 K1 →
      Runs E P g 0 (down F.n (B1.stack.length + (1 + B.stack.length)) z) (B1.enter (B1.stack ++ none :: B.stack)) (kIn K1) (.thr d s Kt B' KB) →
      Runs E P f pc z B K (.thr d s Kt { B1 with stack := B1.stack ++ none :: B.stack } K1)
  /-- the way in: the body's run does not end in a longjmp to this handler -/
  | setjmp {f pc z B K R F} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .setjmp →
      K 19 = false → B.hd < 170 → Runs E P f (pc + 1) z (arm K B) (kill K 16) R →
      (∀ s Kt B' KB, R ≠ .thr (B.hd + 1) s Kt B' KB) → Runs E P f pc z B K R
  /-- the body's run ends in a longjmp to this handler: on from where it lands -/
  | caught {f pc z B K R F s Kt B' KB} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .setjmp →
      K 19 = false → B.hd < 170 → Runs E P f (pc + 1) z (arm K B) (kill K 16) (.thr (B.hd + 1) s Kt B' KB) →
      B.stack.length ≤ B'.stack.length →
      Runs E P f (pc + 1) z (land B s B') (kLand Kt B' KB) R → Runs E P f pc z B K R
  /-- a handler of this activation's own -/
  | clearH {f pc z B K R F} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .clearH →
      B.hd0 < B.hd → Runs E P f (pc + 1) z { B with s := B.s.clobber, hd := B.hd - 1 } K R → Runs E P f pc z B K R
  /-- as many as the nargs dword says, but no more than 121 with the four in registers; the flags are lost -/
  | copyArgs {f pc z B K R F} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .copyArgs →
      (∀ i : Nat, i < 4 → E.O (E.fs + nargsA + i.toUInt64)) → (readZ B.s.mem (E.fs + nargsA) 4).toNat < 2 ^ 31 →
      (copyN (readZ B.s.mem (E.fs + nargsA) 4) ≠ 0 → 4 + copyN (readZ B.s.mem (E.fs + nargsA) 4) ≤ F.n) →
      Runs E P f (pc + 1) z { B with s := B.s.clobber, slot := enterSlots B.up B.slot (copyN (readZ B.s.mem (E.fs + nargsA) 4)) } K R →
      Runs E P f pc z B K R
  | longjmp {f pc z B K F} : P.fn f = some F → Fits F.n B.stack.length z → F.body[pc]? = some .longjmp →
      0 < B.hd → Runs E P f pc z B K (.thr B.hd B.s K B K)

theorem Runs.fits {E : Env} {P : Prog} {f pc z : Nat} {B : Act} {K : Nat → Bool} {R : End}
    (h : Runs E P f pc z B K R) : ∃ F, P.fn f = some F ∧ Fits F.n B.stack.length z := by
  cases h <;> exact ⟨_, by assumption, by assumption⟩

/-! ## The program in memory -/

/-- What the slot cache may hold after an instruction. -/
def Cache.next (C : Cache) : Ins → Cache
  | .op o | .br o _ => C.op o
  | .bchk _ d a _ => C.op (.arrayLen d a)
  | .fr o => C.fr o
  | .x o => match o.dst with
    | some d => C.kill d
    | none => C
  | .setCenv _ => C
  | .getCenv d => C.kill d
  | _ => []

/-- A read of frame slot `i`: a load, or from a register that holds it. -/
def SlotAt [Loc] (code : List UInt32) (C : Cache) (i j d s : Nat) : Prop :=
  HasAt code i (emitF (.slotRef d s)) j ∨
    ∃ v, (s, v) ∈ C ∧ okReg v ∧ (phys v).isSome ∧ (phys d).isSome ∧ HasAt code i (slotCT d v) j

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
def stubT [Loc] (pre post : List SIns) (k : Int) : List UInt32 :=
  eStr15 :: (lineT pre ++ eBl k :: (lineT post ++ [eLdr15, eBr 15]))

/-- The `bl` at word `i` goes over `k` words to the routine `t`. -/
def CallTo (code : List UInt32) (base i : Nat) (k : Int) (t : List UInt32) : Prop :=
  (-2 ^ 25 ≤ k ∧ k < 2 ^ 25) ∧ ∃ s : Nat, (i : Int) + k = s ∧ t <+: code.drop s ∧ base + 4 * (s + t.length) < 2 ^ 64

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
  | .ret => HasAt code i retT j
  | .x o => HasAt code i (emitX o) j
  | .setCenv r => HasAt code i (setCenvT r) j
  | .getCenv d => HasAt code i (getCenvT d) j
  | .cold pre g post t => ∃ (off so k : Int) (s : Nat), (-2 ^ 18 ≤ off ∧ off < 2 ^ 18) ∧ (-2 ^ 25 ≤ so ∧ so < 2 ^ 25) ∧ (-2 ^ 25 ≤ k ∧ k < 2 ^ 25) ∧
      (i : Int) + off = adr t ∧ (i : Int) + 1 + so = s ∧ (s : Int) + (1 + (lineT pre).length : Nat) + k = ent g ∧
      stubT pre post k <+: code.drop s ∧ base + 4 * (s + (stubT pre post k).length) < 2 ^ 64 ∧ HasAt code i [eAdr 15 off, eB26 so] j
  | .setjmp => ∃ k : Int, CallTo code base (i + 5) k hPushT ∧ HasAt code i (setjmpT k) j
  | .longjmp => ∃ k : Int, CallTo code base (i + 12) k hPopT ∧ HasAt code i (longjmpT k) j
  | .clearH => ∃ k : Int, CallTo code base (i + 5) k hPopT ∧ HasAt code i (clearT k) j
  | .copyArgs => HasAt code i copyT j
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
  pad : ∀ f F, P.fn f = some F → ent f = obj f ∨ ∃ n, (∀ k, n = some k → k < 256) ∧ HasAt code (ent f) (padT n) (obj f)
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

end A64proof
