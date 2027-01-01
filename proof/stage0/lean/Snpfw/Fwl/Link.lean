import Snpfw.Fwl.Compile

/-!
# Linking and printing

A program is a list of procedures.  Each is laid out at an instruction index: the sum of the
code lengths before it.  `relink` fills every call's `addr` with its callee's index, including
the calls inside the callee bodies that call nodes carry, so `Expr.wf` can hold of the result.
The code does not depend on the addresses' values (a call is one instruction), so the layout
is computed once, before relinking.

`Program.asm` prints the code for GNU as (Intel syntax).  Instruction `i` gets the label
`.Lc<i>`; a procedure's first instruction also gets its global name.  The tables go in
`.rodata` as `fwt_<name>`.
-/

namespace Snpfw.Fwl

structure Proc where
  name : String
  params : List String
  hv : Bool
  body : Expr

mutual
def Expr.relink (a : String → Nat) : Expr → Expr
  | .lit n => .lit n
  | .var x => .var x
  | .bin op x y => .bin op (x.relink a) (y.relink a)
  | .letE x e b => .letE x (e.relink a) (b.relink a)
  | .seq x y => .seq (x.relink a) (y.relink a)
  | .prim p args => .prim p (args.relink a)
  | .ite c x y => .ite (c.relink a) (x.relink a) (y.relink a)
  | .when c b => .when (c.relink a) (b.relink a)
  | .forE v lo hi b => .forE v (lo.relink a) (hi.relink a) (b.relink a)
  | .foldE v lo hi xs inits s r => .foldE v (lo.relink a) (hi.relink a) xs (inits.relink a) (s.relink a) (r.relink a)
  | .call f ps b hv _ args => .call f ps (b.relink a) hv (a f) (args.relink a)
  | .tref nm t i => .tref nm t (i.relink a)
  | .fail c => .fail c
def Args.relink (a : String → Nat) : Args → Args
  | .nil => .nil
  | .cons e r => .cons (e.relink a) (r.relink a)
def Cond.relink (a : String → Nat) : Cond → Cond
  | .cmp op x y => .cmp op (x.relink a) (y.relink a)
  | .not c => .not (c.relink a)
  | .and x y => .and (x.relink a) (y.relink a)
  | .or x y => .or (x.relink a) (y.relink a)
def FStep.relink (a : String → Nat) : FStep → FStep
  | .next args => .next (args.relink a)
  | .seq e s => .seq (e.relink a) (s.relink a)
  | .letS x e s => .letS x (e.relink a) (s.relink a)
  | .ite c x y => .ite (c.relink a) (x.relink a) (y.relink a)
  | .foldS v lo hi xs inits s r => .foldS v (lo.relink a) (hi.relink a) xs (inits.relink a) (s.relink a) (r.relink a)
end

def Proc.code (p : Proc) : List Instr := compileProc p.params p.body p.hv

/-- Where each procedure starts, in order. -/
def layout : List Proc → Nat → List (String × Nat)
  | [], _ => []
  | p :: ps, at_ => (p.name, at_) :: layout ps (at_ + p.code.length)

def addrOf (l : List (String × Nat)) (f : String) : Nat := (l.lookup f).getD 0

/-- The linked procedures: every call's address filled. -/
def link (ps : List Proc) : List Proc :=
  let a := addrOf (layout ps 0)
  ps.map fun p => { p with body := p.body.relink a }

/-- The program's code: the procedures' code, end to end. -/
def Program.code (ps : List Proc) : List Instr := (link ps).flatMap Proc.code

/-! ## Printing -/

def Reg.asm : Reg → String
  | .rax => "rax" | .rcx => "rcx" | .rdx => "rdx" | .rbx => "rbx" | .rsp => "rsp" | .rbp => "rbp"
  | .rsi => "rsi" | .rdi => "rdi" | .r8 => "r8" | .r9 => "r9" | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

/-- `[rbp±n]` for a two's-complement displacement. -/
def dispAsm (d : UInt64) : String :=
  if d.toNat < 2 ^ 63 then s!"[rbp+{d.toNat}]" else s!"[rbp-{2 ^ 64 - d.toNat}]"

def PrimOp.asm : PrimOp → String
  | .vmgexitMsr => "fw_prim_vmgexit_msr" | .pvalidate => "fw_prim_pvalidate"
  | .load8 => "fw_prim_load8" | .load64 => "fw_prim_load64" | .store8 => "fw_prim_store8"
  | .store64 => "fw_prim_store64" | .ioOut => "fw_prim_io_out" | .ioIn => "fw_prim_io_in"
  | .handover => "fw_prim_handover"

def BinOp.asm : BinOp → String
  | .add => "add rax, rcx" | .sub => "sub rax, rcx" | .mul => "imul rax, rcx"
  | .and => "and rax, rcx" | .or => "or rax, rcx" | .xor => "xor rax, rcx"
  | .shl => "shl rax, cl" | .shr => "shr rax, cl"

/-- The unsigned condition codes `CmpOp.flags` describes. -/
def CmpOp.cc : CmpOp → String
  | .eq => "e" | .ne => "ne" | .lt => "b" | .le => "be" | .gt => "a" | .ge => "ae"

def label (i : Nat) : String := s!".Lc{i}"

/-- Instruction `i`'s text (lines, tab-indented). -/
def Instr.asm (i : Nat) (names : Nat → Option String) : Instr → List String
  | .movImm d n => [s!"movabs {d.asm}, {n.toNat}"]
  | .mov d s => [s!"mov {d.asm}, {s.asm}"]
  | .load d disp => [s!"mov {d.asm}, {dispAsm disp}"]
  | .store disp s => [s!"mov {dispAsm disp}, {s.asm}"]
  | .push s => [s!"push {s.asm}"]
  | .pop d => [s!"pop {d.asm}"]
  | .alu op => [op.asm]
  | .subRsp n => [s!"sub rsp, {n.toNat}"]
  | .addRsp n => [s!"add rsp, {n.toNat}"]
  | .callPrim p => [s!"call {p.asm}"]
  | .cmp => ["cmp rax, rcx"]
  | .setcc cc => [s!"set{cc.cc} al", "movzx eax, al"]
  | .xor1 => ["xor eax, 1"]
  | .test => ["test eax, eax"]
  | .jz off => [s!"jz {label (jumpTo i off)}"]
  | .jnz off => [s!"jnz {label (jumpTo i off)}"]
  | .jmp off => [s!"jmp {label (jumpTo i off)}"]
  | .jae off => [s!"jae {label (jumpTo i off)}"]
  | .cmpMem disp => [s!"cmp rax, qword ptr {dispAsm disp}"]
  | .incMem disp => [s!"add qword ptr {dispAsm disp}, 1"]
  | .callProc t => [s!"call {(names t).getD (label t)}"]
  | .ret => ["ret"]
  | .callFail => ["call fw_prim_fail"]
  | .cmpImm n => [s!"cmp rax, {n.toNat}"]
  | .loadTab name _ => [s!"lea rcx, [rip+fwt_{name}]", "mov rax, [rcx+rax*8]"]

/-- Every table the code reads, once. -/
def tables (code : List Instr) : List (String × List UInt64) :=
  code.foldl (fun acc i => match i with
    | .loadTab nm t => if acc.any (·.1 == nm) then acc else acc ++ [(nm, t)]
    | _ => acc) []

def Program.asm (ps : List Proc) : String := Id.run do
  let l := layout ps 0
  let names : Nat → Option String := fun t => (l.find? (·.2 == t)).map (·.1)
  let code := Program.code ps
  let mut out := "# GENERATED by the verified FWL compiler (lean/Snpfw/Fwl).  Do not edit.\n" ++
    "        .intel_syntax noprefix\n        .text\n"
  let mut i := 0
  for ins in code do
    if let some nm := names i then
      out := out ++ s!"        .globl {nm}\n{nm}:\n"
    out := out ++ s!"{label i}:\n"
    for line in ins.asm i names do
      out := out ++ "        " ++ line ++ "\n"
    i := i + 1
  out := out ++ "        .section .rodata\n        .balign 8\n"
  for (nm, t) in tables code do
    out := out ++ s!"fwt_{nm}:\n"
    for w in t do
      out := out ++ s!"        .quad {w.toNat}\n"
  out := out ++ "        .section .note.GNU-stack,\"\",@progbits\n"
  return out

end Snpfw.Fwl
