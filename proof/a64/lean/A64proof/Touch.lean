import A64proof.Cx

/-!
# What code touches

Every byte that an instruction loads or stores, but not the words it is fetched from.  `I.touch` says it of the machine, `Cs.touch` of the run on symbols (`Cx.lean`).
-/
namespace A64proof
open Mvmproof

/-- The places an instruction loads from or stores to: address and number of bytes. -/
def I.touch (i : I) (m : A) : List (UInt64 × Nat) :=
  match i with
  | .strPre _ off => [(m.sp + UInt64.ofInt off, 8)]
  | .ldrPost _ _ => [(m.sp, 8)]
  | .ldur sz _ n off | .stur sz _ n off => [(m.rs n + UInt64.ofInt off, 2 ^ sz)]
  | .ldr _ n off | .str _ n off => [(m.rs n + UInt64.ofNat off, 8)]
  | .ldaxr _ n | .stlxr _ _ n => [(m.rs n, 8)]
  | .ldp _ _ n off | .stp _ _ n off | .stpPre _ _ n off => [(m.rs n + UInt64.ofInt off, 8), (m.rs n + UInt64.ofInt off + 8, 8)]
  | .ldpPost _ _ n _ | .stpPost _ _ n _ => [(m.rs n, 8), (m.rs n + 8, 8)]
  | .ldrw _ n off | .strw _ n off => [(m.rs n + UInt64.ofNat off, 4)]
  | .ldrb _ n off | .strb _ n off => [(m.rs n + UInt64.ofNat off, 1)]
  | .ldx sz _ n pre off | .stx sz _ n pre off => [(if pre then m.rs n + UInt64.ofInt off else m.rs n, 2 ^ sz)]
  | .ldrLit _ off => [(m.pc + UInt64.ofInt (4 * off), 8)]
  | _ => []

/-- What the step from `m` touches. -/
def mtouch (code : List UInt32) (base : Nat) (m : A) : List (UInt64 × Nat) :=
  match (fetch code base m.pc.toNat).bind fun w => decode w.toNat with
  | some i => i.touch m
  | none => []

/-- None of these bytes is one of `D`. -/
def Off (D : Nat → Prop) (l : List (UInt64 × Nat)) : Prop := ∀ p ∈ l, ∀ i : Nat, i < p.2 → ¬ D (p.1 + i.toUInt64).toNat

/-- `M`, but `g` on `D`. -/
noncomputable def lay (D : Nat → Prop) (g M : Nat → UInt8) : Nat → UInt8 := fun x => open Classical in if D x then g x else M x

namespace Gcr

/-- The same of an instruction on symbols. -/
def Cs.touch (s : Cs) : I → List (Ex × Nat)
  | .ldr _ n o | .str _ n o => [((s.gs n).add' (.k (UInt64.ofNat o)), 8)]
  | .ldrb _ n o | .strb _ n o => [((s.gs n).add' (.k (UInt64.ofNat o)), 1)]
  | .ldrw _ n o | .strw _ n o => [((s.gs n).add' (.k (UInt64.ofNat o)), 4)]
  | .ldur z _ n o => [((s.gs n).add' (.k (UInt64.ofInt o)), 2 ^ z)]
  | .ldp _ _ n o | .stp _ _ n o | .stpPre _ _ n o => [((s.gs n).add' (.k (UInt64.ofInt o)), 8), (((s.gs n).add' (.k (UInt64.ofInt o))).add' (.k 8), 8)]
  | .stpPost _ _ n _ | .ldpPost _ _ n _ => [(s.gs n, 8), ((s.gs n).add' (.k 8), 8)]
  | .ldaxr _ n | .stlxr _ _ n => [(s.gs n, 8)]
  | _ => []

/-- What a run touches (`Cs.run`), in order. -/
def Cs.runT (T : List I) (stop : List Nat) : Nat → Nat → Cs → List Bool → List (Ex × Nat)
  | 0, _, _, _ => []
  | n + 1, pc, s, or =>
    match Cs.step T pc s or with
    | none => []
    | some (pc', s', or', _) =>
      let l := match T[pc]? with | some i => s.touch i | none => []
      if stop.contains pc' then l else l ++ Cs.runT T stop n pc' s' or'
abbrev Cs.goesT (T : List I) (stop : List Nat) (pc : Nat) (s : Cs) (or : List Bool) : List (Ex × Nat) := Cs.runT T stop 2000 pc s or

section
open Lean Elab Term Meta
unsafe def evalTouU (e : Expr) : MetaM (List (Ex × Nat)) := evalExpr (List (Ex × Nat)) (mkApp (.const ``List [0]) (mkApp2 (.const ``Prod [0, 0]) (.const ``Ex []) (.const ``Nat []))) e
@[implemented_by evalTouU] opaque evalTou (e : Expr) : MetaM (List (Ex × Nat))
/-- The value of a closed `Cs.goesT`, as a literal. -/
elab "touch_lit% " t:term : term => do
  let e ← elabTerm t (mkApp (.const ``List [0]) (mkApp2 (.const ``Prod [0, 0]) (.const ``Ex []) (.const ``Nat [])))
  synthesizeSyntheticMVarsNoPostponing
  return toExpr (← evalTou (← instantiateMVars e))
end
end Gcr
end A64proof
