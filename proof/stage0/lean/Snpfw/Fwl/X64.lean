import Snpfw.Fwl.Syntax

/-!
# The x86-64 the compiler emits

Only the instructions the compiler uses, each as the AMD manual describes it.  A step is a
relation, not a function: where the manual leaves something undefined (flags after IMUL) or
where the model does not care (flags after arithmetic), and where a primitive call may clobber
caller-saved registers and the stack below RSP, every outcome is allowed.  So a theorem about
all runs is a theorem about the real one.

ASSUMPTIONS (docs/compiler.md):
* the stack is a memory of its own here, 8-byte words (`X.stk` beside `X.st`).  Every access to it is to a
  word of the ROM's stack pages (`InStk`); that the firmware's own accesses never are, and so that one memory
  holding both is this model, is proved of the ROM (`Proofs/OneMemory.lean`);
* `CALL fw_prim_fail` does not return (the firmware halts with the code in EDI);
* the tables are read-only memory, disjoint from the stack and the firmware's memory;
* `CALL fw_prim_*` (the others; RSP in the ROM's stack, aligned, with room: `Room`) returns with RBX, RBP, RSP, R12-R15 and the stack at and above RSP as they
  were, RAX the primitive's value if it has one, and the firmware state as `PrimOp.run` says;
  anything else may change.
-/

namespace Snpfw.Fwl

inductive Reg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- Preserved across a call by the SysV ABI. -/
def Reg.calleeSaved : Reg → Bool
  | .rbx | .rsp | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- SysV integer argument registers, in order. -/
def argRegs : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

inductive Instr where
  /-- `movabs d, n` -/
  | movImm (d : Reg) (n : UInt64)
  /-- `mov d, s` -/
  | mov (d s : Reg)
  /-- `mov d, [rbp + disp]` (disp as a two's-complement offset) -/
  | load (d : Reg) (disp : UInt64)
  /-- `mov [rbp + disp], s` -/
  | store (disp : UInt64) (s : Reg)
  | push (s : Reg)
  | pop (d : Reg)
  /-- `op rax, rcx` (`shl rax, cl` and `shr rax, cl` for the shifts) -/
  | alu (op : BinOp)
  | subRsp (n : UInt64)
  | addRsp (n : UInt64)
  /-- `call fw_prim_<p>` -/
  | callPrim (p : PrimOp)
  /-- `cmp rax, rcx` -/
  | cmp
  /-- `set<cc> al` then `movzx eax, al`: RAX is 1 if the condition holds, else 0 -/
  | setcc (cc : CmpOp)
  /-- `xor eax, 1` (a 32-bit operation: the upper half of RAX is cleared) -/
  | xor1
  /-- `test eax, eax` -/
  | test
  /-- `jz`/`jnz`/`jmp` to `off` instructions past the next one -/
  | jz (off : Int)
  | jnz (off : Int)
  | jmp (off : Int)
  /-- `jae`: jump if CF is clear -/
  | jae (off : Int)
  /-- `cmp rax, [rbp + disp]` -/
  | cmpMem (disp : UInt64)
  /-- `add qword ptr [rbp + disp], 1` -/
  | incMem (disp : UInt64)
  /-- `call` the procedure whose code starts at instruction `target` -/
  | callProc (target : Nat)
  /-- `ret` -/
  | ret
  /-- `call fw_prim_fail` (the code in EDI): it does not return, so no step leaves it -/
  | callFail
  /-- `cmp rax, n` (n below 2^31, so the immediate is exact) -/
  | cmpImm (n : UInt64)
  /-- `lea rcx, [rip + fwt_<name>]` then `mov rax, [rcx + rax*8]`: entry RAX of the table `t`.
  Only defined in range: there is no step otherwise. -/
  | loadTab (name : String) (t : List UInt64)
  deriving Repr

structure X where
  pc : Nat
  reg : Reg → UInt64
  zf : Bool
  cf : Bool
  /-- the stack: the 8-byte word at each address -/
  stk : UInt64 → UInt64
  /-- the firmware state, as in the semantics -/
  st : St

/-- The condition codes after `cmp a, b`: ZF and CF. -/
def CmpOp.flags : CmpOp → Bool → Bool → Bool
  | .eq, zf, _ => zf
  | .ne, zf, _ => !zf
  | .lt, _, cf => cf
  | .le, zf, cf => cf || zf
  | .gt, zf, cf => !cf && !zf
  | .ge, _, cf => !cf

/-- The instruction `off` past the next one. -/
def jumpTo (pc : Nat) (off : Int) : Nat := ((pc : Int) + 1 + off).toNat

def upd {α : Type} (f : Reg → α) (r : Reg) (v : α) : Reg → α := fun q => if q = r then v else f q

def updS (f : UInt64 → UInt64) (a v : UInt64) : UInt64 → UInt64 := fun b => if b = a then v else f b

/-- How code addresses are written as data: a `call` of instruction `t`'s callee pushes
`ra (t + 1)`, and `ret` goes to instruction `dec v` for the `v` it pops.  As instruction
indices (`AddrMap.idx`) or as the byte addresses of the instructions in the ROM
(`Snpfw/Fwl/Machine.lean`); the proofs need only `AddrMap.Ok`. -/
class AddrMap where
  ra : Nat → UInt64
  dec : UInt64 → Nat

/-- `ret` finds the instruction a `call` pushed, for code of `n` instructions. -/
def AddrMap.Ok [AddrMap] (n : Nat) : Prop := ∀ t, t ≤ n → AddrMap.dec (AddrMap.ra t) = t

/-- Code addresses as instruction indices. -/
def AddrMap.idx : AddrMap := ⟨UInt64.ofNat, UInt64.toNat⟩

theorem AddrMap.idx_ok (n : Nat) (h : n < 2 ^ 64) : @AddrMap.Ok AddrMap.idx n := fun t ht => by
  show (UInt64.ofNat t).toNat = t
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)

section
variable [AddrMap]

/-- `sp` is an aligned address of the ROM's stack with at least `k` quadwords below it.  The
stack's pages are `0x808000` to `0x810000`; the lowest `0x40` bytes are left to what a primitive
of `rom/handlers.S` pushes. -/
abbrev Room (k : Nat) (sp : UInt64) : Prop :=
  0x808040 + 8 * k ≤ sp.toNat ∧ sp.toNat % 8 = 0 ∧ sp.toNat ≤ 0x810000

/-- `a` is a word of the ROM's stack: 8-byte aligned, in its pages (`0x808000` to `0x810000`).  Every access the
compiled code makes to the stack is to such a word: the model has no step otherwise, and the compiler's proof
(`Fwl/Correct.lean`) shows each access is.  So the stack's words do not overlap each other or anything else. -/
abbrev InStk (a : UInt64) : Prop := 0x808000 ≤ a.toNat ∧ a.toNat < 0x810000 ∧ a.toNat % 8 = 0

/-- What one instruction does. -/
inductive IStep : Instr → X → X → Prop where
  | movImm {x d n} : IStep (.movImm d n) x { x with pc := x.pc + 1, reg := upd x.reg d n }
  | mov {x d s} : IStep (.mov d s) x { x with pc := x.pc + 1, reg := upd x.reg d (x.reg s) }
  | load {x d disp} : InStk (x.reg .rbp + disp) → IStep (.load d disp) x
      { x with pc := x.pc + 1, reg := upd x.reg d (x.stk (x.reg .rbp + disp)) }
  | store {x disp s} : InStk (x.reg .rbp + disp) → IStep (.store disp s) x
      { x with pc := x.pc + 1, stk := updS x.stk (x.reg .rbp + disp) (x.reg s) }
  | push {x s} : s ≠ .rsp → InStk (x.reg .rsp - 8) → IStep (.push s) x
      { x with pc := x.pc + 1, reg := upd x.reg .rsp (x.reg .rsp - 8),
               stk := updS x.stk (x.reg .rsp - 8) (x.reg s) }
  | pop {x d} : d ≠ .rsp → InStk (x.reg .rsp) → IStep (.pop d) x
      { x with pc := x.pc + 1, reg := upd (upd x.reg .rsp (x.reg .rsp + 8)) d (x.stk (x.reg .rsp)) }
  | alu {x op zf cf} : IStep (.alu op) x
      { x with pc := x.pc + 1, reg := upd x.reg .rax (op.eval (x.reg .rax) (x.reg .rcx)),
               zf := zf, cf := cf }
  | subRsp {x n zf cf} : IStep (.subRsp n) x
      { x with pc := x.pc + 1, reg := upd x.reg .rsp (x.reg .rsp - n), zf := zf, cf := cf }
  | addRsp {x n zf cf} : IStep (.addRsp n) x
      { x with pc := x.pc + 1, reg := upd x.reg .rsp (x.reg .rsp + n), zf := zf, cf := cf }
  | callPrim {x p v s' reg' stk' zf cf} :
      Room 1 (x.reg .rsp) →
      p.run (argRegs.map x.reg) x.st = .ok v s' →
      (∀ r, r.calleeSaved = true → reg' r = x.reg r) →
      (p.hasValue = true → reg' .rax = v) →
      (∀ a, (x.reg .rsp).toNat ≤ a.toNat → stk' a = x.stk a) →
      IStep (.callPrim p) x { pc := x.pc + 1, reg := reg', zf := zf, cf := cf, stk := stk', st := s' }

  | cmp {x} : IStep .cmp x
      { x with pc := x.pc + 1, zf := x.reg .rax == x.reg .rcx, cf := decide (x.reg .rax < x.reg .rcx) }
  | setcc {x cc} : IStep (.setcc cc) x
      { x with pc := x.pc + 1, reg := upd x.reg .rax (if cc.flags x.zf x.cf then 1 else 0) }
  | xor1 {x zf cf} : IStep .xor1 x
      { x with pc := x.pc + 1, reg := upd x.reg .rax ((x.reg .rax &&& 0xffffffff) ^^^ 1),
               zf := zf, cf := cf }
  | test {x} : IStep .test x
      { x with pc := x.pc + 1, zf := (x.reg .rax &&& 0xffffffff) == 0, cf := false }
  | jz {x off} : IStep (.jz off) x { x with pc := if x.zf then jumpTo x.pc off else x.pc + 1 }
  | jnz {x off} : IStep (.jnz off) x { x with pc := if x.zf then x.pc + 1 else jumpTo x.pc off }
  | jmp {x off} : IStep (.jmp off) x { x with pc := jumpTo x.pc off }
  | jae {x off} : IStep (.jae off) x { x with pc := if x.cf then x.pc + 1 else jumpTo x.pc off }
  | cmpMem {x disp} : InStk (x.reg .rbp + disp) → IStep (.cmpMem disp) x
      { x with pc := x.pc + 1, zf := x.reg .rax == x.stk (x.reg .rbp + disp),
               cf := decide (x.reg .rax < x.stk (x.reg .rbp + disp)) }
  | incMem {x disp zf cf} : InStk (x.reg .rbp + disp) → IStep (.incMem disp) x
      { x with pc := x.pc + 1,
               stk := updS x.stk (x.reg .rbp + disp) (x.stk (x.reg .rbp + disp) + 1), zf := zf, cf := cf }
  /-- The return address is the next instruction's address, `AddrMap.ra`. -/
  | callProc {x t} : InStk (x.reg .rsp - 8) → IStep (.callProc t) x
      { x with pc := t, reg := upd x.reg .rsp (x.reg .rsp - 8),
               stk := updS x.stk (x.reg .rsp - 8) (AddrMap.ra (x.pc + 1)) }
  | ret {x} : InStk (x.reg .rsp) → IStep .ret x
      { x with pc := AddrMap.dec (x.stk (x.reg .rsp)), reg := upd x.reg .rsp (x.reg .rsp + 8) }
  | cmpImm {x n} : IStep (.cmpImm n) x
      { x with pc := x.pc + 1, zf := x.reg .rax == n, cf := decide (x.reg .rax < n) }
  | loadTab {x name t w} : (x.reg .rax).toNat < t.length → IStep (.loadTab name t) x
      { x with pc := x.pc + 1, reg := upd (upd x.reg .rcx w) .rax (t.getD (x.reg .rax).toNat 0) }

/-- One step of the code `c`: the instruction at the program counter. -/
def Step (c : Array Instr) (x y : X) : Prop := ∃ i, c[x.pc]? = some i ∧ IStep i x y

/-- Every run from `x` reaches a state satisfying `P`: no run gets stuck or goes on forever
first. -/
inductive Reaches (c : Array Instr) (P : X → Prop) : X → Prop where
  | done {x} : P x → Reaches c P x
  | step {x} : (∃ y, Step c x y) → (∀ y, Step c x y → Reaches c P y) → Reaches c P x

/-- One instruction, then `P` from wherever it leads. -/
theorem Reaches.one {c : Array Instr} {P : X → Prop} {x : X} {i : Instr} (hc : c[x.pc]? = some i)
    (hex : ∃ y, IStep i x y) (h : ∀ y, IStep i x y → Reaches c P y) : Reaches c P x := by
  obtain ⟨y, hy⟩ := hex
  refine .step ⟨y, i, hc, hy⟩ fun y' ⟨i', hc', hy'⟩ => ?_
  rw [hc] at hc'; cases hc'
  exact h y' hy'

theorem Reaches.mono {c : Array Instr} {P Q : X → Prop} {x : X} (h : Reaches c P x)
    (hpq : ∀ y, P y → Q y) : Reaches c Q x := by
  induction h with
  | done hp => exact .done (hpq _ hp)
  | step he _ ih => exact .step he ih

theorem Reaches.trans {c : Array Instr} {P Q : X → Prop} {x : X} (h : Reaches c P x)
    (hq : ∀ y, P y → Reaches c Q y) : Reaches c Q x := by
  induction h with
  | done hp => exact hq _ hp
  | step he _ ih => exact .step he ih

end

end Snpfw.Fwl
