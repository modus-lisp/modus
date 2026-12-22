import Mvmproof.Proofs.Lift
import Mvmproof.Tls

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
* it reads or writes memory in the stack or in the collector's tables;
* a GC check calls the collector;
* the stack runs out: `z` is the free bytes below the return address when `f` was entered, and
  every instruction wants its frame, the pushed words and five words more inside them.

**A call.**  The callee starts with the caller's registers, an empty operand stack, nothing in
its frame slots, and the caller's pushed words above it.  When it returns the caller has its
pushed words and its frame again, V4 (RBX, saved by the callee's prologue) and V9-V15 (spill
slots of the caller's own frame); VR is the result; VA, VL and VN are the callee's.  V0-V3 and
V5-V8 are unknown: x64 passes them in registers the callee is free to use.
-/
namespace Mvmproof

/-- The checked arithmetic: `add-checked`, `sub-checked`, `mul-checked`. -/
inductive Chk | add | sub | mul
  deriving DecidableEq, Repr

inductive Ins where
  | op (o : Op)
  /-- a conditional branch, or `:br`, to instruction `t` -/
  | br (o : Op) (t : Nat)
  | fr (o : FOp)
  | call (g : Nat)
  /-- `call-ind Vr`: the function whose tagged address `Vr` holds -/
  | callInd (r : Nat)
  | ret
  | tail (g : Nat)
  /-- an instruction that does nothing: `:nop`, `:write-barrier` (a stub), and the frame-alloc and
  frame-free traps (`#x100`-`#x2FF`, the frame is allocated whole at entry).  `one`: the
  translator emits a one-byte no-op for it, else no code at all. -/
  | skip (one : Bool)
  /-- a window word's opcode (`Tls.lean`) -/
  | tls (o : TOp)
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
  /-- an instruction the spec does not have (its opcode): no run goes through it -/
  | other (opc : Nat)

structure Fn where
  n : Nat
  body : List Ins

structure Prog where
  fn : Nat → Option Fn
  /-- the function a tagged address means -/
  ptr : UInt64 → Option Nat

/-- The callee's activation: the closure environment is the caller's. -/
def Act.enter (A : Act) (up : List (Option UInt64)) : Act := ⟨A.s.clobber, [], fun _ => none, up, A.cenv⟩

/-- The caller's after the call, `s1` being the callee's last state.  The callee may have set
the closure environment. -/
def Act.back (A : Act) (s1 : S) : Act :=
  { A with s := ⟨fun v => if v = 4 ∨ spilled v then A.s.reg v else s1.reg v, none, none, s1.mem⟩, cenv := none }

/-- The vregs unknown after a call. -/
def kBack (K K1 : Nat → Bool) : Nat → Bool :=
  fun v => if v = 4 ∨ spilled v then K v else if 16 ≤ v then K1 v else true

def Op.isBr : Op → Bool
  | .br | .beq | .bne | .blt | .bge | .ble | .bgt | .bvs | .bnull _ | .bnnull _ => true
  | _ => false

/-- The register `call-ind Vr` destroys: the vreg's own, or RAX. -/
def indK (r : Nat) (K : Nat → Bool) : Nat → Bool := fun v => K v || v == (if spilled r then 16 else r)

/-- The vregs unknown after `fn-addr Vd`: a spilled destination goes through RAX. -/
def kFn (d : Nat) (K : Nat → Bool) : Nat → Bool :=
  fun v => (K v && v != d) || (spilled d && v == 16 && v != d)

/-- The hosted runtime's stop-the-world flag: a thread that wants the world stopped sets it. -/
def stopFlag : UInt64 := 0x10000FC8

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

/-- The words COPY-OVERFLOW-ARGS copies, from the nargs dword `w`: none when it is under 5 (as
a signed dword), else `min w 121 - 4`. -/
def copyN (w : UInt64) : Nat :=
  let n := w.toUInt32.toNat
  if n < 5 ∨ 2 ^ 31 ≤ n then 0 else min n 121 - 4

/-- The free bytes below the return address of a call made from such a frame. -/
def down (n len z : Nat) : Nat := z - 16 - frameBytes n - 8 * len

inductive Runs (E : Env) (P : Prog) (gc : Bool) : Nat → Nat → Nat → Act → (Nat → Bool) → S → (Nat → Bool) → Prop
  | op {f pc z A K r Kr F o s'} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.op o) →
      o.isBr = false → Can gc E K A.s o → step A.s o = .next s' →
      Runs E P gc f (pc + 1) z { A with s := outS o s' } (kAfter o K) r Kr → Runs E P gc f pc z A K r Kr
  | brNext {f pc z A K r Kr F o t s'} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.br o t) →
      o.isBr = true → o.ok → (∀ v ∈ uses o, K v = false) → step A.s o = .next s' →
      Runs E P gc f (pc + 1) z { A with s := s' } (kAfter o K) r Kr → Runs E P gc f pc z A K r Kr
  | brJump {f pc z A K r Kr F o t s'} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.br o t) →
      o.isBr = true → o.ok → (∀ v ∈ uses o, K v = false) → step A.s o = .jump s' →
      Runs E P gc f t z { A with s := s' } (kAfter o K) r Kr → Runs E P gc f pc z A K r Kr
  | fr {f pc z A K r Kr F o A'} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.fr o) →
      o.ok → (∀ v ∈ usesF o, K v = false) → stepF F.n K A o = some A' →
      Runs E P gc f (pc + 1) z A' (kF K A o) r Kr → Runs E P gc f pc z A K r Kr
  | call {f pc z A K r Kr F g s1 K1} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.call g) →
      Runs E P gc g 0 (down F.n A.stack.length z) (A.enter A.stack) (fun v => K v || spilled v) s1 K1 →
      Runs E P gc f (pc + 1) z (A.back s1) (kBack K K1) r Kr → Runs E P gc f pc z A K r Kr
  | callInd {f pc z A K r Kr F q g s1 K1} : P.fn f = some F → Fits F.n A.stack.length z →
      F.body[pc]? = some (.callInd q) → okReg q → K q = false → P.ptr (A.s.reg q) = some g →
      Runs E P gc g 0 (down F.n A.stack.length z) (A.enter A.stack) (fun v => indK q K v || spilled v) s1 K1 →
      Runs E P gc f (pc + 1) z (A.back s1) (kBack (indK q K) K1) r Kr → Runs E P gc f pc z A K r Kr
  | ret {f pc z A K F} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some .ret →
      Runs E P gc f pc z A K A.s K
  | tail {f pc z A K r Kr F g} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.tail g) →
      Runs E P gc g 0 z (A.enter A.up) (fun v => K v || spilled v || v == 4) r Kr → Runs E P gc f pc z A K r Kr
  | skip {f pc z A K r Kr F one} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.skip one) →
      Runs E P gc f (pc + 1) z A K r Kr → Runs E P gc f pc z A K r Kr
  /-- the window's bytes are the program's (not the stack's, not the collector's tables) -/
  | tls {f pc z A K r Kr F o} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.tls o) →
      o.ok → (∀ v ∈ o.uses, K v = false) →
      (∀ i : Nat, i < (o.span A.s).2 → E.O (E.fs + (o.span A.s).1 + i.toUInt64)) →
      Runs E P gc f (pc + 1) z { A with s := stepT E.fs A.s o } (kT o K) r Kr → Runs E P gc f pc z A K r Kr
  /-- `w` is `g`'s tagged address; the `or` that tags it changes the flags -/
  | fnAddr {f pc z A K r Kr F d g w} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.fnAddr d g) →
      okReg d → P.ptr w = some g →
      Runs E P gc f (pc + 1) z { A with s := (A.s.set d w).clobber } (kFn d K) r Kr → Runs E P gc f pc z A K r Kr
  /-- no thread holds the stop flag (a word of the program's): the poll goes on, and its
  compare changes the flags -/
  | yield {f pc z A K r Kr F} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some .yield →
      read64 A.s.mem stopFlag = 0 → (∀ i : Nat, i < 8 → E.O (stopFlag + i.toUInt64)) →
      Runs E P gc f (pc + 1) z { A with s := A.s.clobber } K r Kr → Runs E P gc f pc z A K r Kr
  /-- no overflow: what `add` (`sub`) does -/
  | chk {f pc z A K r Kr F k d a b s'} : P.fn f = some F → Fits F.n A.stack.length z →
      F.body[pc]? = some (.chk k d a b) → (chkOp k d a b).ok → (∀ v ∈ uses (chkOp k d a b), K v = false) →
      chkOv k (A.s.reg a) (A.s.reg b) = false → step A.s (chkOp k d a b) = .next s' →
      Runs E P gc f (pc + 1) z { A with s := s' } (kAfter (chkOp k d a b) K) r Kr → Runs E P gc f pc z A K r Kr
  /-- a spilled Vs comes through RAX: VR is lost -/
  | setCenv {f pc z A K r Kr F q} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some (.setCenv q) →
      okReg q → K q = false →
      Runs E P gc f (pc + 1) z { A with cenv := some (A.s.reg q) } (fun v => K v || spilled q && v == 16) r Kr →
      Runs E P gc f pc z A K r Kr
  /-- the environment known: what `li Vd w` does -/
  | getCenv {f pc z A K r Kr F d w s'} : P.fn f = some F → Fits F.n A.stack.length z →
      F.body[pc]? = some (.getCenv d) → okReg d → A.cenv = some w → step A.s (.li d w) = .next s' →
      Runs E P gc f (pc + 1) z { A with s := s' } (kAfter (.li d w) K) r Kr → Runs E P gc f pc z A K r Kr
  /-- the caller's words past the fourth to the slots from 4, as many as `copyN` of the nargs
  dword; V2, V5, V6, VR (R8, RCX, RDX, RAX) and the flags are lost -/
  | copyArgs {f pc z A K r Kr F} : P.fn f = some F → Fits F.n A.stack.length z → F.body[pc]? = some .copyArgs →
      (∀ i : Nat, i < 4 → E.O (E.fs + nargsA + i.toUInt64)) →
      (copyN (readZ A.s.mem (E.fs + nargsA) 4) ≠ 0 → 4 + copyN (readZ A.s.mem (E.fs + nargsA) 4) ≤ F.n) →
      Runs E P gc f (pc + 1) z { A with s := A.s.clobber, slot := enterSlots A.up A.slot (copyN (readZ A.s.mem (E.fs + nargsA) 4)) }
        (fun v => K v || v == 2 || v == 5 || v == 6 || v == 16) r Kr →
      Runs E P gc f pc z A K r Kr

theorem Runs.fits {E : Env} {P : Prog} {gc : Bool} {f pc z : Nat} {A : Act} {K : Nat → Bool} {r : S}
    {Kr : Nat → Bool} (h : Runs E P gc f pc z A K r Kr) : ∃ F, P.fn f = some F ∧ Fits F.n A.stack.length z := by
  cases h <;> exact ⟨_, by assumption, by assumption⟩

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
  base ≤ T ∧ ∃ rest, code.drop (T - base) = consBitT ++ rest

/-- `sub p, 3`, `call p`, RAX loaded first for a spilled vreg. -/
def eCallReg (p : Nat) : List UInt8 := if p < 8 then [0xFF, modrm 3 2 p] else [0x41, 0xFF, modrm 3 2 p]
def callIndT (r : Nat) : List UInt8 :=
  (if spilled r then loadV r 0 else []) ++ eAluImm 5 0x2D (dest r) 3 ++ eCallReg (dest r)

/-- A no-op's code. -/
def skipT (one : Bool) : List UInt8 := if one then [0x90] else []

/-- `cmp qword [stopFlag], 0 ; je k`: over the clamp, `k` bytes, that runs when the flag is held -/
def yieldT (k : Int) : List UInt8 := [0x48, 0x83, 0x3C, 0x25, 0xC8, 0x0F, 0x00, 0x10, 0x00] ++ eJccTo 4 k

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
anywhere; the spec has no run through them. -/
def InsAt (code : List UInt8) (base : Nat) (gc : Bool) (ent obj adr : Nat → Nat) (a b : Nat) : Ins → Prop
  | .op .gcCheck => ∃ g, g.length = 5 ∧ HasAt code base a (gcCheckT g) b
  | .op (.gcCheckN n _) => ∃ g ge, g.length = 5 ∧ (∀ c, ge = some c → c.length = 5) ∧
      HasAt code base a (gcCheckNT n g ge) b
  | .op (.gcCheckR r kind _) => ∃ g ge, g.length = 5 ∧ (∀ c, ge = some c → c.length = 5) ∧
      HasAt code base a (gcCheckRT r kind g ge) b
  | .op o =>
    if gc = true ∧ o.marked = true then
      ∃ g k bytes, emitG g k o = some bytes ∧ HasAt code base a bytes b ∧
        match o with
        | .cons _ x y => rel32 k ∧ ∃ T, ((a + (consPreG x y).length + 5 : Nat) : Int) + k = (T : Nat) ∧ KindAt code base T
        | .allocCons _ => rel32 k ∧ ∃ T, ((a + (markT false 12).length + 5 : Nat) : Int) + k = (T : Nat) ∧ KindAt code base T
        | _ => True
    else HasAt code base a (emit o) b
  | .br o t => ∃ off, rel32 off ∧ (b : Int) + off = adr t ∧ HasAt code base a (brBytes o off) b
  | .fr o => HasAt code base a (emitF o) b
  | .call g => ∃ off, rel32 off ∧ (b : Int) + off = ent g ∧ HasAt code base a (eCallTo off) b
  | .callInd r => HasAt code base a (callIndT r) b
  | .ret => HasAt code base a retT b
  | .tail g => ∃ off, rel32 off ∧ (b : Int) + off = ent g ∧ HasAt code base a (teardownT ++ eJmpTo off) b
  | .skip one => HasAt code base a (skipT one) b
  | .tls o => HasAt code base a (emitT o) b
  | .fnAddr d g => ∃ k, rel32 k ∧ (a + 7 : Int) + k = obj g ∧ obj g % 4 = 0 ∧ HasAt code base a (fnAddrT d k) b
  | .chk ck d x y => ∃ (k : Int) (c e : Nat), rel32 k ∧ (c : Int) + k = e ∧
      HasAt code base a (chkPreT ck x y ++ eJccTo 1 k) c ∧ HasAt code base e (addPostT d) b
  | .yield => ∃ (k : Int) (c : Nat), rel32 k ∧ (c : Int) + k = b ∧ HasAt code base a (yieldT k) c
  | .setCenv q => HasAt code base a (setCenvT q) b
  | .getCenv d => HasAt code base a (getCenvT d) b
  | .copyArgs => HasAt code base a copyArgsT b
  | .other _ => True

/-- One 8-byte no-op of the call pad, with the four bytes the redefinition code looks for. -/
def padT (b : Nat → UInt8) : List UInt8 := [0x0F, 0x1F, 0x84, 0x00, b 0, b 1, b 2, b 3]

/-- The whole program is in memory.  Calls land on `ent f`.  In a built image that is the call
pad, two no-ops, and the function object's address `obj f` is the byte after them; code compiled
at run time has no pad and the two are one.  The prologue is at `obj f`, and instruction `i` at
`adr f i`. -/
structure Placed (P : Prog) (gc : Bool) (code : List UInt8) (base : Nat) (ent obj : Nat → Nat) (adr : Nat → Nat → Nat) : Prop where
  pad : ∀ f F, P.fn f = some F → ent f = obj f ∨ ∃ b b', HasAt code base (ent f) (padT b ++ padT b') (obj f)
  pro : ∀ f F, P.fn f = some F → F.n ≤ 504 ∧ HasAt code base (obj f) (prologueT F.n) (adr f 0)
  ins : ∀ f F pc i, P.fn f = some F → F.body[pc]? = some i →
    InsAt code base gc ent obj (adr f) (adr f pc) (adr f (pc + 1)) i
  low : ∀ f i, adr f i < 2 ^ 64
  ptr : ∀ w g, P.ptr w = some g → w.toNat = obj g + 3

end Mvmproof
