import Mvmproof.CollLoop
import Mvmproof.CollRoots

/-!
# The walk over objects, wherever it is

`emit-x64-flat-walk` is in the collector three times: over the copies (`loopT`), over the other threads' regions and over the lock arena (`rtB`).  The bytes differ in the register with the end,
in where the way out goes and in how far `scan_word` is.  `Walk`: a table has it at `O`, with the end in register `q`; all its runs, on symbols.
-/
namespace Mvmproof.Gcp
open Mvmproof

/-- Register 10 ends as `e`; no memory is written, nothing is left on the stack, and the registers that matter stay. -/
def _root_.Mvmproof.Cs.kr (s : Cs) (e : Ex) (st : List Ex) : Bool :=
  decide (s.m = .mem 0) && decide (s.st = st) && [1, 3, 5, 7, 11, 13, 15].all (fun p => decide (s.g p = .x p)) && decide (s.g 12 = .k 0) && decide (s.g 14 = .k 0) && decide (s.g 10 = e)
/-- The run from `pc` ends at `pc'`, on what `cs` says; more of the registers in `x`.  The table is `o` bytes into the collector. -/
def Wrun (o : Option Nat) (t : Rt) (cap : Nat) (s : List Nat) (pc : Nat) (or : List Bool) (pc' : Nat) (cs : List Cn) (x : List (Nat × Ex) := []) (e : Ex := .x 10) (st : List Ex := []) : Prop :=
  ∃ s', Goes o t cap s pc (Cs.at0 0) or (pc', s', cs) ∧ s'.kr e st = true ∧ (x.all fun y => decide (s'.g y.1 = y.2)) = true
open Lean Elab Tactic Meta in
/-- The state at the end is worked out. -/
elab "chk_ok" : tactic => do
  let g ← instantiateMVars (← getMainTarget)
  let a := g.getAppArgs
  let some (_, s', _) ← evalGoes (← mkAppM ``Cs.goes #[a[1]!, a[2]!, a[3]!, a[4]!, ← mkAppM ``Cs.at0 #[mkNatLit 0], a[5]!]) | throwError "no such offset"
  let l ← Term.exprToSyntax (toExpr s')
  evalTactic (← `(tactic| exact ⟨$l, by goes_ok, by kernel_rfl, by kernel_rfl⟩))

/-- The number of `a`'s 16 bytes, as the collector works it out; the words of the bitmaps with its bits. -/
abbrev xg (a : Ex) : Ex := .shr (.sub a (.ld (.mem 0) (.k 268439040) 8)) 4
abbrev xa (a : Ex) : Ex := .add (.ld (.mem 0) (.k 268439064) 8) (.shl (.sar (xg a) 6) 3)
abbrev xb (a : Ex) : Ex := .add (.add (.ld (.mem 0) (.k 268439064) 8) (.ld (.mem 0) (.k 268439448) 8)) (.shl (.sar (xg a) 6) 3)
/-- What is asked for the object's mark, and then for the cons's. -/
def csA (a : Ex) (b : Bool) : List Cn := [.off (.k 268439040) 8, .off (.k 268439064) 8, .off (xa a) 8, .q (.bit (.ld (.mem 0) (xa a) 8) (xg a)) b]
def csB (b : Bool) : List Cn := [.off (.k 268439448) 8, .off (xb (.x 10)) 8, .q (.bit (.ld (.mem 0) (xb (.x 10)) 8) (xg (.x 10))) b]
/-- The kinds of plain bytes, in the order in which they are asked for; `w`: what has the kind. -/
def lvs : List UInt64 := [16, 17, 18, 19, 20, 21, 22, 23, 24, 49, 96, 100, 101, 102]
def no (w : Ex) (l : List UInt64) : List Cn := l.map fun v => .q (.eq w (.k v)) false
abbrev xh : Ex := .ld (.mem 0) (.x 10) 8
/-- The kinds with a size of their own. -/
def zvs : List UInt64 := [17, 19, 18, 21, 23]
def zE (i : Nat) : Ex :=
  if i < 2 then .and (.add (.shr (.x 6) 8) (.k 31)) (.k 18446744073709551600)
  else if i < 5 then .and (.add (.shl (.shr (.x 6) 8) 2) (.k 31)) (.k 18446744073709551600)
  else .and (.add (.shl (.add (.shr (.x 6) 8) (.k 2)) 3) (.k 15)) (.k 18446744073709551600)
abbrev xe : Ex := .add (.x 10) (.x 9)

/-- **The walk is at `O` in `t`**, the end in register `q`; `scan_word` is at `cl` as `t` counts.  `t` is `of` bytes into the collector. -/
structure Walk (of : Option Nat) (t : Rt) (cap O q cl : Nat) : Prop where
  hq : q = 11 ∨ q = 13
  -- is there a word; is it at a multiple of 16; does an object start there; is it a cons?
  e : Wrun of t cap [O + 401, O + 384, O + 73] O [true] (O + 401) [.q (.lt (.x 10) (.x q)) false]
  a : Wrun of t cap [O + 401, O + 384, O + 73] O [false, true] (O + 384) [.q (.lt (.x 10) (.x q)) true, .q (.eq (.and (.x 10) (.k 15)) (.k 0)) false]
  b : Wrun of t cap [O + 401, O + 384, O + 73] O [false, false, true] (O + 384) (.q (.lt (.x 10) (.x q)) true :: .q (.eq (.and (.x 10) (.k 15)) (.k 0)) true :: csA (.x 10) false)
  c : ∀ b, Wrun of t cap [O + 401, O + 384, O + 73] O [false, false, false, b] (O + if b then 384 else 73) (.q (.lt (.x 10) (.x q)) true :: .q (.eq (.and (.x 10) (.k 15)) (.k 0)) true :: (csA (.x 10) true ++ csB b))
  -- its first word: plain bytes?
  l : ∀ i, i < 14 → Wrun of t cap [O + 384, O + 231] (O + 73) (List.replicate i false ++ [true]) (O + 231) (.off (.x 10) 8 :: (no (.and xh (.k 255)) (lvs.take i) ++ [.q (.eq (.and xh (.k 255)) (.k (lvs.getD i 0))) true]))
    [(6, xh), (8, .and xh (.k 255))]
  n : Wrun of t cap [O + 384, O + 231] (O + 73) (List.replicate 14 false) (O + 384) (.off (.x 10) 8 :: no (.and xh (.k 255)) lvs)
  -- the size
  z : ∀ i, i < 5 → Wrun of t cap [O + 325] (O + 231) (List.replicate i false ++ [true]) (O + 325) (no (.x 8) (zvs.take i) ++ [.q (.eq (.x 8) (.k (zvs.getD i 0))) true]) [(9, zE i)]
  z' : Wrun of t cap [O + 325] (O + 231) (List.replicate 5 false) (O + 325) (no (.x 8) zvs) [(9, zE 5)]
  -- over it: it is the last, or another object starts behind it; else it is no such object
  o : Wrun of t cap [O, O + 384] (O + 325) [true] O [.q (.eq xe (.x q)) true] [] xe
  m : ∀ b, Wrun of t cap [O, O + 384] (O + 325) [false, false, b] (if b then O + 384 else O) (.q (.eq xe (.x q)) false :: .q (.le xe (.x q)) true :: csA xe (!b)) [] (if b then .x 10 else xe)
  m' : Wrun of t cap [O, O + 384] (O + 325) [false, true] (O + 384) [.q (.eq xe (.x q)) false, .q (.le xe (.x q)) false]
  -- to `scan_word`, and from there on
  s : Wrun of t cap [O] (O + 384) [] cl [] [(0, .x 10)] (.x 10) [.x (4096 + (O + 392))]
  r : Wrun of t cap [O] (O + 392) [] O [] [] (.add (.x 10) (.k 8))

open Lean Elab Tactic in
/-- `∀ i, i < n → …`, one by one. -/
elab "all_lt " n:num t:tactic : tactic => do
  evalTactic (← `(tactic| intro i hi))
  for _ in [0:n.getNat] do
    evalTactic (← `(tactic| rcases i with _ | i))
    evalTactic (← `(tactic| · $t:tactic))
  evalTactic (← `(tactic| exact absurd hi (by omega)))

theorem walk_loop : Walk (some oLoop) loopT 8 0 13 4074 where
  hq := .inr rfl
  e := by chk_ok
  a := by chk_ok
  b := by chk_ok
  c := fun | true => by chk_ok | false => by chk_ok
  l := by all_lt 14 chk_ok
  n := by chk_ok
  z := by all_lt 5 chk_ok
  z' := by chk_ok
  o := by chk_ok
  m := fun | true => by chk_ok | false => by chk_ok
  m' := by chk_ok
  s := by chk_ok
  r := by chk_ok
/-- Over a region of another thread. -/
theorem walk_reg : Walk none rtB 15 521 11 7729 where
  hq := .inl rfl
  e := by chk_ok
  a := by chk_ok
  b := by chk_ok
  c := fun | true => by chk_ok | false => by chk_ok
  l := by all_lt 14 chk_ok
  n := by chk_ok
  z := by all_lt 5 chk_ok
  z' := by chk_ok
  o := by chk_ok
  m := fun | true => by chk_ok | false => by chk_ok
  m' := by chk_ok
  s := by chk_ok
  r := by chk_ok
/-- Over the lock arena. -/
theorem walk_arena : Walk none rtB 15 973 11 7729 where
  hq := .inl rfl
  e := by chk_ok
  a := by chk_ok
  b := by chk_ok
  c := fun | true => by chk_ok | false => by chk_ok
  l := by all_lt 14 chk_ok
  n := by chk_ok
  z := by all_lt 5 chk_ok
  z' := by chk_ok
  o := by chk_ok
  m := fun | true => by chk_ok | false => by chk_ok
  m' := by chk_ok
  s := by chk_ok
  r := by chk_ok
end Mvmproof.Gcp
