import Snpfw.Fwl.Link

/-!
# Shallow = deep: the machinery

`Proc.sem p vs` is what a call of `p` on `vs` means (the call node's semantics).  Each unit's
`Equiv/<Unit>.lean` proves, per procedure, that it is the generated shallow definition
(`Gen/<Unit>.lean`), the one the firmware proofs are about.  The lemmas here let `simp` take
the deep side apart: a call is its callee's `sem`, an `if` distributes over what follows, a
`throw` ends the rest, and a `fold` carrying a list is the shallow one carrying a tuple.
-/

namespace Snpfw.Fwl
open Snpfw

def Proc.sem (p : Proc) (vs : List UInt64) : M UInt64 := do
  let v ← p.body.eval (Env.setMany (fun _ => 0) p.params vs)
  pure (if p.hv then v else 0)

@[simp high] theorem eval_call_sem (p : Proc) (a : Nat) (args : Args) (ρ : Env) :
    (Expr.call p.name p.params p.body p.hv a args).eval ρ = args.eval ρ >>= p.sem := by
  simp only [Expr.eval, Proc.sem]; rfl

theorem ite_bind' {α β : Type} (c : Prop) [Decidable c] (a b : M α) (f : α → M β) :
    (if c then a else b) >>= f = if c then a >>= f else b >>= f := by
  split <;> rfl

theorem throw_bind' {α β : Type} (e : UInt64) (f : α → M β) :
    (throw e : M α) >>= f = throw e := rfl

theorem ite_pure' {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then (pure a : M α) else pure b) = pure (if c then a else b) := by
  split <;> rfl

theorem map_ite' {α β : Type} (c : Prop) [Decidable c] (a b : M α) (f : α → β) :
    f <$> (if c then a else b) = if c then f <$> a else f <$> b := by
  split <;> rfl

theorem map_throw' {α β : Type} (e : UInt64) (f : α → β) :
    f <$> (throw e : M α) = throw e := rfl

theorem fail_eq_throw {α : Type} (c : Nat) : (Prim.fail c : M α) = throw (UInt64.ofNat c) := rfl

theorem forFold_loop_enc {σ : Type} (enc : σ → List UInt64) (f : UInt64 → σ → M σ)
    (g : UInt64 → List UInt64 → M (List UInt64)) (h : ∀ i x, g i (enc x) = enc <$> f i x) :
    ∀ k i x, forFold.loop g k i (enc x) = enc <$> forFold.loop f k i x
  | 0, i, x => rfl
  | k + 1, i, x => by
    simp only [forFold.loop, h, map_eq_pure_bind, bind_assoc, pure_bind]
    exact congrArg _ (funext fun y => forFold_loop_enc enc f g h k (i + 1) y)

/-- A fold carrying a list (the deep one) is a fold carrying `σ` (the shallow one), when each
step is. -/
theorem forFold_enc {σ : Type} (enc : σ → List UInt64) (f : UInt64 → σ → M σ)
    (g : UInt64 → List UInt64 → M (List UInt64)) (h : ∀ i x, g i (enc x) = enc <$> f i x)
    (a b : UInt64) (x : σ) : forFold a b (enc x) g = enc <$> forFold a b x f :=
  forFold_loop_enc enc f g h _ a x

/-- How the shallow code's carried values (a `UInt64`, or a tuple of them) are the deep
code's list: `dec` reads a list the way `Env.setMany` binds it, whatever its length. -/
class Carry (σ : Type) where
  enc : σ → List UInt64
  dec : List UInt64 → σ
  dec_enc : ∀ x, dec (enc x) = x

instance : Carry UInt64 where
  enc x := [x]
  dec vs := vs.headD 0
  dec_enc _ := rfl

instance {σ : Type} [Carry σ] : Carry (UInt64 × σ) where
  enc p := p.1 :: Carry.enc p.2
  dec vs := (vs.headD 0, Carry.dec vs.tail)
  dec_enc p := by simp [Carry.dec_enc]

theorem forFold_loop_carry {σ : Type} [Carry σ] (f : UInt64 → σ → M σ) :
    ∀ k i x, forFold.loop f k i x =
      Carry.dec <$> forFold.loop (fun i vs => Carry.enc <$> f i (Carry.dec vs)) k i (Carry.enc x)
  | 0, i, x => by simp [forFold.loop, Carry.dec_enc]
  | k + 1, i, x => by
    have ih := fun y => forFold_loop_carry f k (i + 1) y
    simp only [forFold.loop, Carry.dec_enc, ih]
    rw [map_bind, bind_map_left]

/-- The shallow fold, as a fold over lists (as the deep one is). -/
theorem forFold_carry {σ : Type} [Carry σ] (a b : UInt64) (x : σ) (f : UInt64 → σ → M σ) :
    forFold a b x f =
      Carry.dec <$> forFold a b (Carry.enc x) (fun i vs => Carry.enc <$> f i (Carry.dec vs)) :=
  forFold_loop_carry f _ a x

@[simp] theorem carry_enc_u64 (x : UInt64) : Carry.enc x = [x] := rfl
@[simp] theorem carry_dec_u64 (vs : List UInt64) : (Carry.dec vs : UInt64) = vs.headD 0 := rfl
@[simp] theorem carry_enc_pair {σ : Type} [Carry σ] (a : UInt64) (r : σ) :
    Carry.enc (a, r) = a :: Carry.enc r := rfl
@[simp] theorem carry_dec_pair {σ : Type} [Carry σ] (vs : List UInt64) :
    (Carry.dec vs : UInt64 × σ) = (vs.headD 0, Carry.dec vs.tail) := rfl

theorem carry_dec_u64_fun : (Carry.dec : List UInt64 → UInt64) = fun vs => vs.headD 0 := rfl
theorem carry_dec_pair_fun {σ : Type} [Carry σ] :
    (Carry.dec : List UInt64 → UInt64 × σ) = fun vs => (vs.headD 0, Carry.dec vs.tail) := rfl
theorem carry_enc_u64_fun : (Carry.enc : UInt64 → List UInt64) = fun x => [x] := rfl
theorem carry_enc_pair_fun {σ : Type} [Carry σ] :
    (Carry.enc : UInt64 × σ → List UInt64) = fun p => p.1 :: Carry.enc p.2 := rfl

/-- An `if` between lists is a list of `if`s (so both sides reach the same form). -/
theorem ite_cons_cons {α : Type} (c : Prop) [Decidable c] (a b : α) (l l' : List α) :
    (if c then a :: l else b :: l') = (if c then a else b) :: (if c then l else l') := by
  split <;> rfl

theorem fst_ite' {α β : Type} (c : Prop) [Decidable c] (x y : α × β) :
    (if c then x else y).1 = if c then x.1 else y.1 := by split <;> rfl
theorem snd_ite' {α β : Type} (c : Prop) [Decidable c] (x y : α × β) :
    (if c then x else y).2 = if c then x.2 else y.2 := by split <;> rfl

/-- `deep_eq [defs]`: unfold the deep procedure (and the shallow one and its constants, in
`defs`) and normalize both sides.  The callees' `_eq` theorems go in `defs` too. -/
syntax "deep_eq" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| deep_eq [$ls,*]) => `(tactic| (
      unfold Proc.sem
      simp (maxSteps := 4000000) [Expr.eval, Args.eval, Cond.eval, FStep.eval, PrimOp.run, Env.setMany, Env.set,
        ↓eval_call_sem, BinOp.eval, CmpOp.eval, ite_bind', throw_bind', fail_eq_throw, forFold_carry, ite_pure', ite_cons_cons, carry_dec_u64_fun,
        carry_dec_pair_fun, carry_enc_u64_fun, carry_enc_pair_fun, map_bind, fst_ite', snd_ite', $ls,*]
      try simp only [map_ite', map_throw', map_pure, map_bind, fst_ite', snd_ite', ite_pure',
        ite_cons_cons, Function.comp_def, Functor.map_map, ite_self]
      -- a pure `if` on a comparison with a constant: simp leaves its `decide` alone
      try (congr <;> exact decide_eq_true_eq.symm; done)))

end Snpfw.Fwl
