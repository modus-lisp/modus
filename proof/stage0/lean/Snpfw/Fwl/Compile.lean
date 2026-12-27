import Snpfw.Fwl.X64

/-!
# The compiler

The same scheme as `fwl.lisp`'s emitter: every variable lives in a frame slot below RBP, an
expression leaves its value in RAX, intermediates are pushed.  No register allocation: the
code is meant to be easy to prove, not fast.

`ctx` maps the variables in scope to their slot numbers; slot `k` is the word at `rbp - 8k`.
`n` is the number of slots in use, so a `let` takes slot `n + 1`.  `dep` is the number of 8-byte
pushes outstanding since the frame was set up, so a call can keep RSP 16-byte aligned.
-/

namespace Snpfw.Fwl

abbrev Ctx := List (String × Nat)

/-- RBP-relative displacement of slot `k`: `-8k`. -/
def slotDisp (k : Nat) : UInt64 := 0 - 8 * UInt64.ofNat k

/-- Pop the first `k` argument registers, last first. -/
def popArgs (k : Nat) : List Instr := ((argRegs.take k).reverse).map Instr.pop

/-- A call with RSP 16-byte aligned. -/
def alignedCall (dep : Nat) (i : Instr) : List Instr :=
  if dep % 2 = 1 then [.subRsp 8, i, .addRsp 8] else [i]

/-- Pop `k` pushed values into slots `n+k`, ..., `n+1` (the last pushed into the highest). -/
def popSlots (n : Nat) : Nat → List Instr
  | 0 => []
  | k + 1 => [.pop .rax, .store (slotDisp (n + 1 + k)) .rax] ++ popSlots n k

/-- Push slots `n+1+b+j-1`, ..., `n+1+b` (the highest first). -/
def pushSlots (n b : Nat) : Nat → List Instr
  | 0 => []
  | j + 1 => [.load .rax (slotDisp (n + 1 + b + j)), .push .rax] ++ pushSlots n b j

/-- Argument registers `i`, ..., `i+m-1` from slots `n+1+i`, .... -/
def loadRegs (n i : Nat) : Nat → List Instr
  | 0 => []
  | m + 1 => [.load (argRegs.getD i .rax) (slotDisp (n + 1 + i))] ++ loadRegs n (i + 1) m

/-- A procedure's parameter `i` into slot `i+1`: from its register, or (the 7th on) from the
caller's stack, above the return address and the saved RBP. -/
def storeParam (i : Nat) : List Instr :=
  if i < 6 then [.store (slotDisp (i + 1)) (argRegs.getD i .rax)]
  else [.load .rax (16 + 8 * UInt64.ofNat (i - 6)), .store (slotDisp (i + 1)) .rax]

def storeParams (i : Nat) : Nat → List Instr
  | 0 => []
  | m + 1 => storeParam i ++ storeParams (i + 1) m

/-- The names bound to slots `k`, `k+1`, ... (a later name wins, as in `Env.setMany`). -/
def bindCtx : List String → Nat → Ctx → Ctx
  | [], _, ctx => ctx
  | x :: xs, k, ctx => bindCtx xs (k + 1) ((x, k) :: ctx)

mutual
def compile (ctx : Ctx) (n dep : Nat) : Expr → List Instr
  | .lit v => [.movImm .rax v]
  | .var x => match ctx.lookup x with
    | some k => [.load .rax (slotDisp k)]
    | none => [.movImm .rax 0]
  | .bin op a b =>
      compile ctx n dep a ++ [.push .rax] ++ compile ctx n (dep + 1) b ++
        [.mov .rcx .rax, .pop .rax, .alu op]
  | .letE x e b =>
      compile ctx n dep e ++ [.store (slotDisp (n + 1)) .rax] ++ compile ((x, n + 1) :: ctx) (n + 1) dep b
  | .seq a b => compile ctx n dep a ++ compile ctx n dep b
  | .prim p args =>
      compileArgs ctx n dep args ++ popArgs args.length ++ alignedCall dep (.callPrim p) ++
        (if p.hasValue then [] else [.movImm .rax 0])
  | .ite c a b =>
      let A := compile ctx n dep a
      let B := compile ctx n dep b
      compileCond ctx n dep c ++ [.test, .jz (A.length + 1)] ++ A ++ [.jmp B.length] ++ B
  | .when c body =>
      let Bd := compile ctx n dep body
      compileCond ctx n dep c ++ [.test, .jz Bd.length] ++ Bd ++ [.movImm .rax 0]
  | .forE v lo hi body =>
      -- the index in slot n+1, the bound in slot n+2
      let Bd := compile ((v, n + 1) :: ctx) (n + 2) dep body
      compile ctx n dep lo ++ [.store (slotDisp (n + 1)) .rax] ++
        compile ctx (n + 1) dep hi ++ [.store (slotDisp (n + 2)) .rax] ++
        [.load .rax (slotDisp (n + 1)), .cmpMem (slotDisp (n + 2)), .jae (Bd.length + 2)] ++ Bd ++
        [.incMem (slotDisp (n + 1)), .jmp (-((Bd.length : Int) + 5))] ++ [.movImm .rax 0]
  | .call _ _ _ _ addr args =>
      -- SysV: the arguments into slots n+1.., left to right; the 7th on pushed, last first;
      -- the first six into registers; RSP 16-aligned at the call
      let k := args.length
      let ns := k - 6
      let pad := (dep + ns) % 2
      compileArgSlots ctx n dep args ++ (if pad = 1 then [.subRsp 8] else []) ++
        pushSlots n 6 ns ++ loadRegs n 0 (min k 6) ++
        [.callProc addr, .addRsp (8 * UInt64.ofNat (ns + pad))]
  | .tref name t idx =>
      -- out of range reads 0
      compile ctx n dep idx ++ [.cmpImm (UInt64.ofNat t.length), .jae 2, .loadTab name t, .jmp 1,
        .movImm .rax 0]
  | .fail code => [.movImm .rdi code] ++ alignedCall dep .callFail
  | .foldE v lo hi xs inits step rest =>
      -- the carried values in slots n+1..n+m, the index in n+m+1, the bound in n+m+2
      let m := xs.length
      let Sd := compileStep (bindCtx xs (n + 1) ((v, n + m + 1) :: ctx)) (n + m + 2) dep step
      compile ctx n dep lo ++ [.store (slotDisp (n + m + 1)) .rax] ++
        compile ctx (n + m + 1) dep hi ++ [.store (slotDisp (n + m + 2)) .rax] ++
        compileArgs ctx (n + m + 2) dep inits ++ popSlots n m ++
        [.load .rax (slotDisp (n + m + 1)), .cmpMem (slotDisp (n + m + 2)),
          .jae (Sd.length + 2 * m + 2)] ++ Sd ++ popSlots n m ++
        [.incMem (slotDisp (n + m + 1)), .jmp (-((Sd.length : Int) + 2 * m + 5))] ++
        compile (bindCtx xs (n + 1) ctx) (n + m) dep rest
/-- Each argument, then push it. -/
def compileArgs (ctx : Ctx) (n dep : Nat) : Args → List Instr
  | .nil => []
  | .cons e r => compile ctx n dep e ++ [.push .rax] ++ compileArgs ctx n (dep + 1) r
/-- Each argument into the next slot. -/
def compileArgSlots (ctx : Ctx) (n dep : Nat) : Args → List Instr
  | .nil => []
  | .cons e r => compile ctx n dep e ++ [.store (slotDisp (n + 1)) .rax] ++ compileArgSlots ctx (n + 1) dep r
/-- A condition leaves 1 (holds) or 0 in RAX. -/
def compileCond (ctx : Ctx) (n dep : Nat) : Cond → List Instr
  | .cmp op a b =>
      compile ctx n dep a ++ [.push .rax] ++ compile ctx n (dep + 1) b ++
        [.mov .rcx .rax, .pop .rax, .cmp, .setcc op]
  | .not c => compileCond ctx n dep c ++ [.xor1]
  | .and a b =>
      let B := compileCond ctx n dep b
      compileCond ctx n dep a ++ [.test, .jz B.length] ++ B
  | .or a b =>
      let B := compileCond ctx n dep b
      compileCond ctx n dep a ++ [.test, .jnz B.length] ++ B
/-- A step leaves its `next` values pushed, as arguments are. -/
def compileStep (ctx : Ctx) (n dep : Nat) : FStep → List Instr
  | .next args => compileArgs ctx n dep args
  | .seq e s => compile ctx n dep e ++ compileStep ctx n dep s
  | .letS x e s =>
      compile ctx n dep e ++ [.store (slotDisp (n + 1)) .rax] ++ compileStep ((x, n + 1) :: ctx) (n + 1) dep s
  | .ite c a b =>
      let A := compileStep ctx n dep a
      let B := compileStep ctx n dep b
      compileCond ctx n dep c ++ [.test, .jz (A.length + 1)] ++ A ++ [.jmp B.length] ++ B
  | .foldS v lo hi xs inits step rest =>
      -- as `foldE`, the rest a step
      let m := xs.length
      let Sd := compileStep (bindCtx xs (n + 1) ((v, n + m + 1) :: ctx)) (n + m + 2) dep step
      compile ctx n dep lo ++ [.store (slotDisp (n + m + 1)) .rax] ++
        compile ctx (n + m + 1) dep hi ++ [.store (slotDisp (n + m + 2)) .rax] ++
        compileArgs ctx (n + m + 2) dep inits ++ popSlots n m ++
        [.load .rax (slotDisp (n + m + 1)), .cmpMem (slotDisp (n + m + 2)),
          .jae (Sd.length + 2 * m + 2)] ++ Sd ++ popSlots n m ++
        [.incMem (slotDisp (n + m + 1)), .jmp (-((Sd.length : Int) + 2 * m + 5))] ++
        compileStep (bindCtx xs (n + 1) ctx) (n + m) dep rest
end

/-! ## What the proof needs to know about an expression's code -/

mutual
/-- Slots an expression's `let`s take. -/
def Expr.lets : Expr → Nat
  | .lit _ | .var _ => 0
  | .bin _ a b => max a.lets b.lets
  | .letE _ e b => max e.lets (b.lets + 1)
  | .seq a b => max a.lets b.lets
  | .prim _ args => args.lets
  | .ite c a b => max c.lets (max a.lets b.lets)
  | .when c b => max c.lets b.lets
  | .forE _ lo hi b => max lo.lets (max (hi.lets + 1) (b.lets + 2))
  | .foldE _ lo hi xs inits step rest =>
      max lo.lets (max (hi.lets + xs.length + 1) (max (inits.lets + xs.length + 2)
        (max (step.lets + xs.length + 2) (rest.lets + xs.length))))
  | .call _ _ _ _ _ args => args.length + args.lets
  | .tref _ _ idx => idx.lets
  | .fail _ => 0
def Args.lets : Args → Nat
  | .nil => 0
  | .cons e r => max e.lets r.lets
def Cond.lets : Cond → Nat
  | .cmp _ a b => max a.lets b.lets
  | .not c => c.lets
  | .and a b | .or a b => max a.lets b.lets
def FStep.lets : FStep → Nat
  | .next args => args.lets
  | .seq e s => max e.lets s.lets
  | .letS _ e s => max e.lets (s.lets + 1)
  | .ite c a b => max c.lets (max a.lets b.lets)
  | .foldS _ lo hi xs inits step rest =>
      max lo.lets (max (hi.lets + xs.length + 1) (max (inits.lets + xs.length + 2)
        (max (step.lets + xs.length + 2) (rest.lets + xs.length))))
end

/-- A procedure's frame: its parameters and `let`s, rounded up to keep RSP 16-aligned. -/
def frameSize (params : List String) (body : Expr) : Nat :=
  (params.length + body.lets) + (params.length + body.lets) % 2

/-- A procedure's code. -/
def compileProc (params : List String) (body : Expr) (hv : Bool) : List Instr :=
  [.push .rbp, .mov .rbp .rsp, .subRsp (8 * UInt64.ofNat (frameSize params body))] ++
    storeParams 0 params.length ++ compile (bindCtx params 1 []) params.length 0 body ++
    (if hv then [] else [.movImm .rax 0]) ++ [.mov .rsp .rbp, .pop .rbp, .ret]

mutual
/-- Words an expression's code pushes below RSP at most (and a call's alignment word). -/
def Expr.need : Expr → Nat
  | .lit _ | .var _ => 0
  | .bin _ a b => max a.need (b.need + 1)
  | .letE _ e b => max e.need b.need
  | .seq a b => max a.need b.need
  | .prim _ args => max args.need (args.length + 1)
  | .ite c a b => max c.need (max a.need b.need)
  | .when c b => max c.need b.need
  | .forE _ lo hi b => max lo.need (max hi.need b.need)
  | .foldE _ lo hi _ inits step rest =>
      max lo.need (max hi.need (max inits.need (max step.need rest.need)))
  -- the stack arguments and alignment word, the return address, the saved RBP, the frame
  | .call _ params body _ _ args => max args.need (args.length + 4 + frameSize params body + body.need)
  | .tref _ _ idx => idx.need
  | .fail _ => 1
def Args.need : Args → Nat
  | .nil => 0
  | .cons e r => max e.need (r.need + 1)
def Cond.need : Cond → Nat
  | .cmp _ a b => max a.need (b.need + 1)
  | .not c => c.need
  | .and a b | .or a b => max a.need b.need
def FStep.need : FStep → Nat
  | .next args => args.need
  | .seq e s => max e.need s.need
  | .letS _ e s => max e.need s.need
  | .ite c a b => max c.need (max a.need b.need)
  | .foldS _ lo hi _ inits step rest =>
      max lo.need (max hi.need (max inits.need (max step.need rest.need)))
end

end Snpfw.Fwl
