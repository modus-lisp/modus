import Snpfw.Fwl.Correct
import Snpfw.Fwl.Shallow

/-!
# The linked program is correct

`compile_ok`/`proc_ok` are about code that is well formed (`wf`): each call's address holds its
callee's code.  Here: the code `Program.code` lays out is well formed, for a program whose
calls name procedures in it (`okIn`, checked per program by `simp`) and whose names are
distinct.  So `program_ok`: calling any procedure of the linked program does what its `sem`
says, and with `Equiv`, what the generated shallow definition says.

First, relinking changes only call addresses, so nothing the proofs measure.
-/

set_option linter.unusedSimpArgs false

namespace Snpfw.Fwl

variable [AddrMap]
open Snpfw

mutual
theorem Args.relink_length (a : String → Nat) : ∀ e : Args, (e.relink a).length = e.length
  | .nil => by simp only [Args.relink, Args.length]
  | .cons x0 x1 => by simp only [Args.relink, Args.length, Args.relink_length a x1]
end

mutual
theorem Expr.relink_lets (a : String → Nat) : ∀ e : Expr, (e.relink a).lets = e.lets
  | .lit x0 => by simp only [Expr.relink, Expr.lets, Args.relink_length]
  | .var x0 => by simp only [Expr.relink, Expr.lets, Args.relink_length]
  | .bin x0 x1 x2 => by simp only [Expr.relink, Expr.lets, Args.relink_length, Expr.relink_lets a x1, Expr.relink_lets a x2]
  | .letE x0 x1 x2 => by simp only [Expr.relink, Expr.lets, Args.relink_length, Expr.relink_lets a x1, Expr.relink_lets a x2]
  | .seq x0 x1 => by simp only [Expr.relink, Expr.lets, Args.relink_length, Expr.relink_lets a x0, Expr.relink_lets a x1]
  | .prim x0 x1 => by simp only [Expr.relink, Expr.lets, Args.relink_length, Args.relink_lets a x1]
  | .ite x0 x1 x2 => by simp only [Expr.relink, Expr.lets, Args.relink_length, Cond.relink_lets a x0, Expr.relink_lets a x1, Expr.relink_lets a x2]
  | .when x0 x1 => by simp only [Expr.relink, Expr.lets, Args.relink_length, Cond.relink_lets a x0, Expr.relink_lets a x1]
  | .forE x0 x1 x2 x3 => by simp only [Expr.relink, Expr.lets, Args.relink_length, Expr.relink_lets a x1, Expr.relink_lets a x2, Expr.relink_lets a x3]
  | .foldE x0 x1 x2 x3 x4 x5 x6 => by simp only [Expr.relink, Expr.lets, Args.relink_length, Expr.relink_lets a x1, Expr.relink_lets a x2, Args.relink_lets a x4, FStep.relink_lets a x5, Expr.relink_lets a x6]
  | .call x0 x1 x2 x3 x4 x5 => by simp only [Expr.relink, Expr.lets, Args.relink_length, Expr.relink_lets a x2, Args.relink_lets a x5]
  | .tref x0 x1 x2 => by simp only [Expr.relink, Expr.lets, Args.relink_length, Expr.relink_lets a x2]
  | .fail x0 => by simp only [Expr.relink, Expr.lets, Args.relink_length]
theorem Args.relink_lets (a : String → Nat) : ∀ e : Args, (e.relink a).lets = e.lets
  | .nil => by simp only [Args.relink, Args.lets]
  | .cons x0 x1 => by simp only [Args.relink, Args.lets, Expr.relink_lets a x0, Args.relink_lets a x1]
theorem Cond.relink_lets (a : String → Nat) : ∀ e : Cond, (e.relink a).lets = e.lets
  | .cmp x0 x1 x2 => by simp only [Cond.relink, Cond.lets, Expr.relink_lets a x1, Expr.relink_lets a x2]
  | .not x0 => by simp only [Cond.relink, Cond.lets, Cond.relink_lets a x0]
  | .and x0 x1 => by simp only [Cond.relink, Cond.lets, Cond.relink_lets a x0, Cond.relink_lets a x1]
  | .or x0 x1 => by simp only [Cond.relink, Cond.lets, Cond.relink_lets a x0, Cond.relink_lets a x1]
theorem FStep.relink_lets (a : String → Nat) : ∀ e : FStep, (e.relink a).lets = e.lets
  | .next x0 => by simp only [FStep.relink, FStep.lets, Args.relink_lets a x0]
  | .seq x0 x1 => by simp only [FStep.relink, FStep.lets, Expr.relink_lets a x0, FStep.relink_lets a x1]
  | .letS x0 x1 x2 => by simp only [FStep.relink, FStep.lets, Expr.relink_lets a x1, FStep.relink_lets a x2]
  | .ite x0 x1 x2 => by simp only [FStep.relink, FStep.lets, Cond.relink_lets a x0, FStep.relink_lets a x1, FStep.relink_lets a x2]
  | .foldS x0 x1 x2 x3 x4 x5 x6 => by simp only [FStep.relink, FStep.lets, Expr.relink_lets a x1, Expr.relink_lets a x2, Args.relink_lets a x4, FStep.relink_lets a x5, FStep.relink_lets a x6]
end

mutual
theorem Expr.relink_need (a : String → Nat) : ∀ e : Expr, (e.relink a).need = e.need
  | .lit x0 => by simp only [Expr.relink, Expr.need, frameSize, Expr.relink_lets, Args.relink_length]
  | .var x0 => by simp only [Expr.relink, Expr.need, frameSize, Expr.relink_lets, Args.relink_length]
  | .bin x0 x1 x2 => by simp only [Expr.relink, Expr.need, frameSize, Expr.relink_lets, Args.relink_length, Expr.relink_need a x1, Expr.relink_need a x2]
  | .letE x0 x1 x2 => by simp only [Expr.relink, Expr.need, frameSize, Expr.relink_lets, Args.relink_length, Expr.relink_need a x1, Expr.relink_need a x2]
  | .seq x0 x1 => by simp only [Expr.relink, Expr.need, frameSize, Expr.relink_lets, Args.relink_length, Expr.relink_need a x0, Expr.relink_need a x1]
  | .prim x0 x1 => by simp only [Expr.relink, Expr.need, frameSize, Expr.relink_lets, Args.relink_length, Args.relink_need a x1]
  | .ite x0 x1 x2 => by simp only [Expr.relink, Expr.need, frameSize, Expr.relink_lets, Args.relink_length, Cond.relink_need a x0, Expr.relink_need a x1, Expr.relink_need a x2]
  | .when x0 x1 => by simp only [Expr.relink, Expr.need, frameSize, Expr.relink_lets, Args.relink_length, Cond.relink_need a x0, Expr.relink_need a x1]
  | .forE x0 x1 x2 x3 => by simp only [Expr.relink, Expr.need, frameSize, Expr.relink_lets, Args.relink_length, Expr.relink_need a x1, Expr.relink_need a x2, Expr.relink_need a x3]
  | .foldE x0 x1 x2 x3 x4 x5 x6 => by simp only [Expr.relink, Expr.need, frameSize, Expr.relink_lets, Args.relink_length, Expr.relink_need a x1, Expr.relink_need a x2, Args.relink_need a x4, FStep.relink_need a x5, Expr.relink_need a x6]
  | .call x0 x1 x2 x3 x4 x5 => by simp only [Expr.relink, Expr.need, frameSize, Expr.relink_lets, Args.relink_length, Expr.relink_need a x2, Args.relink_need a x5]
  | .tref x0 x1 x2 => by simp only [Expr.relink, Expr.need, frameSize, Expr.relink_lets, Args.relink_length, Expr.relink_need a x2]
  | .fail x0 => by simp only [Expr.relink, Expr.need, frameSize, Expr.relink_lets, Args.relink_length]
theorem Args.relink_need (a : String → Nat) : ∀ e : Args, (e.relink a).need = e.need
  | .nil => by simp only [Args.relink, Args.need, frameSize, Expr.relink_lets, Args.relink_length]
  | .cons x0 x1 => by simp only [Args.relink, Args.need, frameSize, Expr.relink_lets, Args.relink_length, Expr.relink_need a x0, Args.relink_need a x1]
theorem Cond.relink_need (a : String → Nat) : ∀ e : Cond, (e.relink a).need = e.need
  | .cmp x0 x1 x2 => by simp only [Cond.relink, Cond.need, frameSize, Expr.relink_lets, Args.relink_length, Expr.relink_need a x1, Expr.relink_need a x2]
  | .not x0 => by simp only [Cond.relink, Cond.need, frameSize, Expr.relink_lets, Args.relink_length, Cond.relink_need a x0]
  | .and x0 x1 => by simp only [Cond.relink, Cond.need, frameSize, Expr.relink_lets, Args.relink_length, Cond.relink_need a x0, Cond.relink_need a x1]
  | .or x0 x1 => by simp only [Cond.relink, Cond.need, frameSize, Expr.relink_lets, Args.relink_length, Cond.relink_need a x0, Cond.relink_need a x1]
theorem FStep.relink_need (a : String → Nat) : ∀ e : FStep, (e.relink a).need = e.need
  | .next x0 => by simp only [FStep.relink, FStep.need, frameSize, Expr.relink_lets, Args.relink_length, Args.relink_need a x0]
  | .seq x0 x1 => by simp only [FStep.relink, FStep.need, frameSize, Expr.relink_lets, Args.relink_length, Expr.relink_need a x0, FStep.relink_need a x1]
  | .letS x0 x1 x2 => by simp only [FStep.relink, FStep.need, frameSize, Expr.relink_lets, Args.relink_length, Expr.relink_need a x1, FStep.relink_need a x2]
  | .ite x0 x1 x2 => by simp only [FStep.relink, FStep.need, frameSize, Expr.relink_lets, Args.relink_length, Cond.relink_need a x0, FStep.relink_need a x1, FStep.relink_need a x2]
  | .foldS x0 x1 x2 x3 x4 x5 x6 => by simp only [FStep.relink, FStep.need, frameSize, Expr.relink_lets, Args.relink_length, Expr.relink_need a x1, Expr.relink_need a x2, Args.relink_need a x4, FStep.relink_need a x5, FStep.relink_need a x6]
end

mutual
theorem Expr.relink_eval (a : String → Nat) : ∀ e : Expr, ∀ ρ, (e.relink a).eval ρ = e.eval ρ
  | .lit x0 => by simp only [Expr.relink, Expr.eval, implies_true]
  | .var x0 => by simp only [Expr.relink, Expr.eval, implies_true]
  | .bin x0 x1 x2 => by simp only [Expr.relink, Expr.eval, implies_true, Expr.relink_eval a x1, Expr.relink_eval a x2]
  | .letE x0 x1 x2 => by simp only [Expr.relink, Expr.eval, implies_true, Expr.relink_eval a x1, Expr.relink_eval a x2]
  | .seq x0 x1 => by simp only [Expr.relink, Expr.eval, implies_true, Expr.relink_eval a x0, Expr.relink_eval a x1]
  | .prim x0 x1 => by simp only [Expr.relink, Expr.eval, implies_true, Args.relink_eval a x1]
  | .ite x0 x1 x2 => by simp only [Expr.relink, Expr.eval, implies_true, Cond.relink_eval a x0, Expr.relink_eval a x1, Expr.relink_eval a x2]
  | .when x0 x1 => by simp only [Expr.relink, Expr.eval, implies_true, Cond.relink_eval a x0, Expr.relink_eval a x1]
  | .forE x0 x1 x2 x3 => by simp only [Expr.relink, Expr.eval, implies_true, Expr.relink_eval a x1, Expr.relink_eval a x2, Expr.relink_eval a x3]
  | .foldE x0 x1 x2 x3 x4 x5 x6 => by simp only [Expr.relink, Expr.eval, implies_true, Expr.relink_eval a x1, Expr.relink_eval a x2, Args.relink_eval a x4, FStep.relink_eval a x5, Expr.relink_eval a x6]
  | .call x0 x1 x2 x3 x4 x5 => by simp only [Expr.relink, Expr.eval, implies_true, Expr.relink_eval a x2, Args.relink_eval a x5]
  | .tref x0 x1 x2 => by simp only [Expr.relink, Expr.eval, implies_true, Expr.relink_eval a x2]
  | .fail x0 => by simp only [Expr.relink, Expr.eval, implies_true]
theorem Args.relink_eval (a : String → Nat) : ∀ e : Args, ∀ ρ, (e.relink a).eval ρ = e.eval ρ
  | .nil => by simp only [Args.relink, Args.eval, implies_true]
  | .cons x0 x1 => by simp only [Args.relink, Args.eval, implies_true, Expr.relink_eval a x0, Args.relink_eval a x1]
theorem Cond.relink_eval (a : String → Nat) : ∀ e : Cond, ∀ ρ, (e.relink a).eval ρ = e.eval ρ
  | .cmp x0 x1 x2 => by simp only [Cond.relink, Cond.eval, implies_true, Expr.relink_eval a x1, Expr.relink_eval a x2]
  | .not x0 => by simp only [Cond.relink, Cond.eval, implies_true, Cond.relink_eval a x0]
  | .and x0 x1 => by simp only [Cond.relink, Cond.eval, implies_true, Cond.relink_eval a x0, Cond.relink_eval a x1]
  | .or x0 x1 => by simp only [Cond.relink, Cond.eval, implies_true, Cond.relink_eval a x0, Cond.relink_eval a x1]
theorem FStep.relink_eval (a : String → Nat) : ∀ e : FStep, ∀ ρ, (e.relink a).eval ρ = e.eval ρ
  | .next x0 => by simp only [FStep.relink, FStep.eval, implies_true, Args.relink_eval a x0]
  | .seq x0 x1 => by simp only [FStep.relink, FStep.eval, implies_true, Expr.relink_eval a x0, FStep.relink_eval a x1]
  | .letS x0 x1 x2 => by simp only [FStep.relink, FStep.eval, implies_true, Expr.relink_eval a x1, FStep.relink_eval a x2]
  | .ite x0 x1 x2 => by simp only [FStep.relink, FStep.eval, implies_true, Cond.relink_eval a x0, FStep.relink_eval a x1, FStep.relink_eval a x2]
  | .foldS x0 x1 x2 x3 x4 x5 x6 => by simp only [FStep.relink, FStep.eval, implies_true, Expr.relink_eval a x1, Expr.relink_eval a x2, Args.relink_eval a x4, FStep.relink_eval a x5, FStep.relink_eval a x6]
end

mutual
theorem Expr.relink_clen (a : String → Nat) : ∀ e : Expr, ∀ ctx n dep, (compile ctx n dep (e.relink a)).length = (compile ctx n dep e).length
  | .lit x0 => by simp only [Expr.relink, compile, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self]
  | .var x0 => by simp only [Expr.relink, compile, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self]
  | .bin x0 x1 x2 => by simp only [Expr.relink, compile, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Expr.relink_clen a x1, Expr.relink_clen a x2]
  | .letE x0 x1 x2 => by simp only [Expr.relink, compile, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Expr.relink_clen a x1, Expr.relink_clen a x2]
  | .seq x0 x1 => by simp only [Expr.relink, compile, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Expr.relink_clen a x0, Expr.relink_clen a x1]
  | .prim x0 x1 => by simp only [Expr.relink, compile, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Args.relink_clen a x1]
  | .ite x0 x1 x2 => by simp only [Expr.relink, compile, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Cond.relink_clen a x0, Expr.relink_clen a x1, Expr.relink_clen a x2]
  | .when x0 x1 => by simp only [Expr.relink, compile, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Cond.relink_clen a x0, Expr.relink_clen a x1]
  | .forE x0 x1 x2 x3 => by simp only [Expr.relink, compile, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Expr.relink_clen a x1, Expr.relink_clen a x2, Expr.relink_clen a x3]
  | .foldE x0 x1 x2 x3 x4 x5 x6 => by simp only [Expr.relink, compile, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Expr.relink_clen a x1, Expr.relink_clen a x2, Args.relink_clen a x4, FStep.relink_clen a x5, Expr.relink_clen a x6]
  | .call x0 x1 x2 x3 x4 x5 => by simp only [Expr.relink, compile, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Expr.relink_clen a x2, Args.relink_clen a x5]
  | .tref x0 x1 x2 => by simp only [Expr.relink, compile, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Expr.relink_clen a x2]
  | .fail x0 => by simp only [Expr.relink, compile, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self]
theorem Args.relink_clen (a : String → Nat) : ∀ e : Args, (∀ ctx n dep, (compileArgs ctx n dep (e.relink a)).length = (compileArgs ctx n dep e).length) ∧
    ∀ ctx n dep, (compileArgSlots ctx n dep (e.relink a)).length = (compileArgSlots ctx n dep e).length
  | .nil => by simp only [Args.relink, compileArgs, compileArgSlots, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self]
  | .cons x0 x1 => by simp only [Args.relink, compileArgs, compileArgSlots, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Expr.relink_clen a x0, Args.relink_clen a x1]
theorem Cond.relink_clen (a : String → Nat) : ∀ e : Cond, ∀ ctx n dep, (compileCond ctx n dep (e.relink a)).length = (compileCond ctx n dep e).length
  | .cmp x0 x1 x2 => by simp only [Cond.relink, compileCond, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Expr.relink_clen a x1, Expr.relink_clen a x2]
  | .not x0 => by simp only [Cond.relink, compileCond, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Cond.relink_clen a x0]
  | .and x0 x1 => by simp only [Cond.relink, compileCond, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Cond.relink_clen a x0, Cond.relink_clen a x1]
  | .or x0 x1 => by simp only [Cond.relink, compileCond, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Cond.relink_clen a x0, Cond.relink_clen a x1]
theorem FStep.relink_clen (a : String → Nat) : ∀ e : FStep, ∀ ctx n dep, (compileStep ctx n dep (e.relink a)).length = (compileStep ctx n dep e).length
  | .next x0 => by simp only [FStep.relink, compileStep, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Args.relink_clen a x0]
  | .seq x0 x1 => by simp only [FStep.relink, compileStep, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Expr.relink_clen a x0, FStep.relink_clen a x1]
  | .letS x0 x1 x2 => by simp only [FStep.relink, compileStep, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Expr.relink_clen a x1, FStep.relink_clen a x2]
  | .ite x0 x1 x2 => by simp only [FStep.relink, compileStep, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Cond.relink_clen a x0, FStep.relink_clen a x1, FStep.relink_clen a x2]
  | .foldS x0 x1 x2 x3 x4 x5 x6 => by simp only [FStep.relink, compileStep, List.length_append, List.length_cons, List.length_nil, Args.relink_length, implies_true, and_self, Expr.relink_clen a x1, Expr.relink_clen a x2, Args.relink_clen a x4, FStep.relink_clen a x5, FStep.relink_clen a x6]
end

/-! ## Layout: each procedure's code is where the linker says -/

def Proc.relinkP (a : String → Nat) (p : Proc) : Proc := { p with body := p.body.relink a }

theorem Proc.relinkP_code_length (a : String → Nat) (p : Proc) :
    (p.relinkP a).code.length = p.code.length := by
  simp only [Proc.code, Proc.relinkP, compileProc, frameSize, List.length_append,
    Expr.relink_lets, Expr.relink_clen]
  rfl

theorem seg_mid (pre l post : List Instr) : Seg (pre ++ l ++ post).toArray pre.length l := by
  intro i h
  rw [List.getElem?_toArray, List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left h, List.getElem?_eq_getElem h]

theorem layout_seg (a : String → Nat) (p : Proc) : ∀ (ps : List Proc) (pre post : List Instr) (at_ : Nat),
    p ∈ ps → (ps.map Proc.name).Nodup → (layout ps pre.length).lookup p.name = some at_ →
    Seg (pre ++ (ps.map (Proc.relinkP a)).flatMap Proc.code ++ post).toArray at_ (p.relinkP a).code
  | [], _, _, _, hp, _, _ => by simp at hp
  | q :: ps, pre, post, at_, hp, hnd, hl => by
    simp only [layout, List.lookup] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    by_cases e : p = q
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at hl
      subst hl
      simp only [List.map_cons, List.flatMap_cons, ← List.append_assoc]
      rw [List.append_assoc]; exact seg_mid _ _ _
    · have hp' : p ∈ ps := by simpa [e] using hp
      have hne : (p.name == q.name) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; exact hnd.1 ⟨p, hp', h⟩
      rw [hne] at hl
      have := layout_seg a p ps (pre ++ (q.relinkP a).code) post at_ hp' hnd.2
        (by rw [List.length_append, Proc.relinkP_code_length]; exact hl)
      simpa only [List.map_cons, List.flatMap_cons, List.append_assoc] using this

theorem layout_lookup (p : Proc) : ∀ (ps : List Proc) (at_ : Nat), p ∈ ps →
    ∃ b, (layout ps at_).lookup p.name = some b
  | [], _, hp => by simp at hp
  | q :: ps, at_, hp => by
    simp only [layout, List.lookup]
    by_cases h : (p.name == q.name) = true
    · rw [h]; exact ⟨_, rfl⟩
    · have hp' : p ∈ ps := by
        rcases List.mem_cons.mp hp with e | e
        · subst e; simp at h
        · exact e
      simp only [Bool.not_eq_true] at h; rw [h]; exact layout_lookup p ps _ hp'

/-- The linked code of a procedure of the program is at its address. -/
theorem seg_proc (ps : List Proc) (hnd : (ps.map Proc.name).Nodup) (p : Proc) (hp : p ∈ ps) :
    Seg (Program.code ps).toArray (addrOf (layout ps 0) p.name)
      (compileProc p.params (p.body.relink (addrOf (layout ps 0))) p.hv) := by
  obtain ⟨b, hb⟩ := layout_lookup p ps 0 hp
  have := layout_seg (addrOf (layout ps 0)) p ps [] [] b hp hnd hb
  simp only [List.nil_append, List.append_nil] at this
  simp only [addrOf, hb, Option.getD_some, Program.code, link]
  exact this

/-! ## Well formed: what a program must satisfy before linking -/

mutual
/-- `wf` but for addresses: every call names a procedure of `ps` (with the parameters and body
the node carries). -/
def Expr.okIn (ps : List Proc) : Expr → Prop
  | .lit _ | .var _ => True
  | .bin _ a b => a.okIn ps ∧ b.okIn ps
  | .letE _ e b => e.okIn ps ∧ b.okIn ps
  | .seq a b => a.okIn ps ∧ b.okIn ps
  | .prim p args => args.length = p.arity ∧ args.okIn ps
  | .ite c a b => c.okIn ps ∧ a.okIn ps ∧ b.okIn ps
  | .when c b => c.okIn ps ∧ b.okIn ps
  | .forE _ lo hi b => lo.okIn ps ∧ hi.okIn ps ∧ b.okIn ps
  | .foldE _ lo hi xs inits step rest =>
      lo.okIn ps ∧ hi.okIn ps ∧ inits.length = xs.length ∧ inits.okIn ps ∧ step.okIn ps xs.length ∧
        rest.okIn ps
  | .call f params body hv _ args =>
      ⟨f, params, hv, body⟩ ∈ ps ∧ params.length = args.length ∧ args.okIn ps
  | .tref _ t idx => t.length < 2 ^ 31 ∧ idx.okIn ps
  | .fail _ => True
def Args.okIn (ps : List Proc) : Args → Prop
  | .nil => True
  | .cons e r => e.okIn ps ∧ r.okIn ps
def Cond.okIn (ps : List Proc) : Cond → Prop
  | .cmp _ a b => a.okIn ps ∧ b.okIn ps
  | .not c => c.okIn ps
  | .and a b | .or a b => a.okIn ps ∧ b.okIn ps
def FStep.okIn (ps : List Proc) (m : Nat) : FStep → Prop
  | .next args => args.length = m ∧ args.okIn ps
  | .seq e s => e.okIn ps ∧ s.okIn ps m
  | .letS _ e s => e.okIn ps ∧ s.okIn ps m
  | .ite c a b => c.okIn ps ∧ a.okIn ps m ∧ b.okIn ps m
  | .foldS _ lo hi xs inits step rest =>
      lo.okIn ps ∧ hi.okIn ps ∧ inits.length = xs.length ∧ inits.okIn ps ∧ step.okIn ps xs.length ∧
        rest.okIn ps m
end

/-- A program fit to link: distinct names, every body `okIn` it, and the code addressable. -/
structure Program.Ok (ps : List Proc) : Prop where
  nodup : (ps.map Proc.name).Nodup
  bodies : ∀ p ∈ ps, p.body.okIn ps
  size : (Program.code ps).length < 2 ^ 64

mutual
theorem Expr.okIn_wf (ps : List Proc) (h : Program.Ok ps) (ham : AddrMap.Ok (Program.code ps).length) : ∀ e : Expr, e.okIn ps →
    (e.relink (addrOf (layout ps 0))).wf (Program.code ps).toArray
  | .lit _, _ | .var _, _ | .fail _, _ => trivial
  | .bin _ x y, hk | .letE _ x y, hk | .seq x y, hk =>
    ⟨Expr.okIn_wf ps h ham x hk.1, Expr.okIn_wf ps h ham y hk.2⟩
  | .prim _ args, hk => ⟨by rw [Args.relink_length]; exact hk.1, Args.okIn_wf ps h ham args hk.2⟩
  | .ite c x y, hk => ⟨Cond.okIn_wf ps h ham c hk.1, Expr.okIn_wf ps h ham x hk.2.1, Expr.okIn_wf ps h ham y hk.2.2⟩
  | .when c x, hk => ⟨Cond.okIn_wf ps h ham c hk.1, Expr.okIn_wf ps h ham x hk.2⟩
  | .forE _ lo hi b, hk =>
    ⟨Expr.okIn_wf ps h ham lo hk.1, Expr.okIn_wf ps h ham hi hk.2.1, Expr.okIn_wf ps h ham b hk.2.2⟩
  | .foldE _ lo hi xs inits step rest, hk =>
    ⟨Expr.okIn_wf ps h ham lo hk.1, Expr.okIn_wf ps h ham hi hk.2.1, by rw [Args.relink_length]; exact hk.2.2.1,
      Args.okIn_wf ps h ham inits hk.2.2.2.1, FStep.okIn_wf ps h ham _ step hk.2.2.2.2.1,
      Expr.okIn_wf ps h ham rest hk.2.2.2.2.2⟩
  | .call f params body hv _ args, hk =>
    ⟨by rw [Args.relink_length]; exact hk.2.1, seg_proc ps h.nodup ⟨f, params, hv, body⟩ hk.1,
      by simp only [List.size_toArray]; exact ham,
      Expr.okIn_wf ps h ham body (h.bodies _ hk.1), Args.okIn_wf ps h ham args hk.2.2⟩
  | .tref _ _ idx, hk => ⟨hk.1, Expr.okIn_wf ps h ham idx hk.2⟩
theorem Args.okIn_wf (ps : List Proc) (h : Program.Ok ps) (ham : AddrMap.Ok (Program.code ps).length) : ∀ e : Args, e.okIn ps →
    (e.relink (addrOf (layout ps 0))).wf (Program.code ps).toArray
  | .nil, _ => trivial
  | .cons x r, hk => ⟨Expr.okIn_wf ps h ham x hk.1, Args.okIn_wf ps h ham r hk.2⟩
theorem Cond.okIn_wf (ps : List Proc) (h : Program.Ok ps) (ham : AddrMap.Ok (Program.code ps).length) : ∀ e : Cond, e.okIn ps →
    (e.relink (addrOf (layout ps 0))).wf (Program.code ps).toArray
  | .cmp _ x y, hk => ⟨Expr.okIn_wf ps h ham x hk.1, Expr.okIn_wf ps h ham y hk.2⟩
  | .not c, hk => Cond.okIn_wf ps h ham c hk
  | .and x y, hk | .or x y, hk => ⟨Cond.okIn_wf ps h ham x hk.1, Cond.okIn_wf ps h ham y hk.2⟩
theorem FStep.okIn_wf (ps : List Proc) (h : Program.Ok ps) (ham : AddrMap.Ok (Program.code ps).length) : ∀ (m : Nat) (e : FStep), e.okIn ps m →
    (e.relink (addrOf (layout ps 0))).wf (Program.code ps).toArray m
  | _, .next args, hk => ⟨by rw [Args.relink_length]; exact hk.1, Args.okIn_wf ps h ham args hk.2⟩
  | m, .seq x s, hk | m, .letS _ x s, hk => ⟨Expr.okIn_wf ps h ham x hk.1, FStep.okIn_wf ps h ham m s hk.2⟩
  | m, .ite c x y, hk =>
    ⟨Cond.okIn_wf ps h ham c hk.1, FStep.okIn_wf ps h ham m x hk.2.1, FStep.okIn_wf ps h ham m y hk.2.2⟩
  | m, .foldS _ lo hi xs inits step rest, hk =>
    ⟨Expr.okIn_wf ps h ham lo hk.1, Expr.okIn_wf ps h ham hi hk.2.1, by rw [Args.relink_length]; exact hk.2.2.1,
      Args.okIn_wf ps h ham inits hk.2.2.2.1, FStep.okIn_wf ps h ham _ step hk.2.2.2.2.1,
      FStep.okIn_wf ps h ham m rest hk.2.2.2.2.2⟩
end

/-! ## The theorem -/

/-- What a call of a procedure does, as the code's caller sees it: on `.ok v s'`, it returns
(to the address on the stack) with `v` in RAX, the firmware in `s'`, RBP kept, the return
address popped and the caller's stack unchanged; on `.error e s'`, it halts at the call of
`fw_prim_fail` with `e` in RDI, in `s'`. -/
def Returns (c : Array Instr) (r : EStateM.Result UInt64 St UInt64) (y z : X) : Prop :=
  match r with
  | .ok v s' => z.pc = AddrMap.dec (y.stk (y.reg .rsp)) ∧ z.st = s' ∧ z.reg .rax = v ∧
      z.reg .rbp = y.reg .rbp ∧ z.reg .rsp = y.reg .rsp + 8 ∧
      ∀ a, (y.reg .rsp).toNat ≤ a.toNat → z.stk a = y.stk a
  | .error e s' => Halted c e s' z

/-- **The linked program is correct**: a SysV call of any procedure `p` of a program fit to
link (`Program.Ok`), entered at `p`'s address with the arguments in place and stack room for
its `need`, ends as `p.sem` says, on every path. -/
theorem program_ok (ps : List Proc) (h : Program.Ok ps) (ham : AddrMap.Ok (Program.code ps).length)
    (p : Proc) (hp : p ∈ ps)
    (vs : List UInt64) (y : X) (hpc : y.pc = addrOf (layout ps 0) p.name)
    (hlen : vs.length = p.params.length)
    (hR : Room (2 + frameSize p.params p.body + p.body.need) (y.reg .rsp)) (htop : (y.reg .rsp).toNat + 8 ≤ 0x810000)
    (hregs : ∀ t, t < p.params.length → t < 6 → y.reg (argRegs.getD t .rax) = vs.getD t 0)
    (hstk : ∀ t, t < p.params.length → 6 ≤ t →
      y.stk (y.reg .rsp + (8 + 8 * UInt64.ofNat (t - 6))) = vs.getD t 0 ∧
      (y.reg .rsp + (8 + 8 * UInt64.ofNat (t - 6))).toNat = (y.reg .rsp).toNat + 8 + 8 * (t - 6) ∧
      (y.reg .rsp).toNat + 8 + 8 * (t - 6) < 0x810000) :
    Reaches (Program.code ps).toArray (Returns (Program.code ps).toArray (p.sem vs y.st) y) y := by
  have hseg := (seg_proc ps h.nodup p hp).at hpc.symm
  have hwf := Expr.okIn_wf ps h ham p.body (h.bodies p hp)
  have hr := proc_ok p.params (p.body.relink (addrOf (layout ps 0))) p.hv vs y hseg hlen
    (by rw [frameSize, Expr.relink_lets, Expr.relink_need]; exact hR) htop hregs hstk
    (fun z hz hiz hnz => compile_ok _ _ _ _ 0 _ _ _ z hwf hz hiz
      (by unfold frameSize; omega) hnz)
  refine hr.mono fun z hz => ?_
  rw [Expr.relink_eval] at hz
  have e1 : p.sem vs y.st = match p.body.eval (Env.setMany (fun _ => 0) p.params vs) y.st with
      | .ok v s' => .ok (if p.hv then v else 0) s' | .error e s' => .error e s' := by
    simp only [Proc.sem, bind, EStateM.bind, pure, EStateM.pure]
    cases p.body.eval (Env.setMany (fun _ => 0) p.params vs) y.st <;> rfl
  rw [e1]
  cases he : p.body.eval (Env.setMany (fun _ => 0) p.params vs) y.st <;>
    simp only [he] at hz ⊢ <;> exact hz

end Snpfw.Fwl
