import Mvmproof.Check
import Mvmproof.Proofs.Opt

/-!
# An image and what the translator left out

`I` has the instructions of the bytecode; `I.opt` has the ones the translator makes code of (`optB`).  When the
check holds of `I.opt`, the code is `optP I.prog`'s (`opt_placed`), so by `Runs.opt` the theorems about it are
about the runs of `I.prog`, the bytecode's.
-/
namespace Mvmproof
variable [Gca]

/-- The instructions the translator makes code of. -/
def Img.opt (I : Img) : Img := { I with fns := I.fns.map fun F => { F with body := (optB F.body.toList).toArray } }

theorem optB_length (b : List Ins) : (optB b).length = b.length := optGo_nil _ _ _

theorem optIns_save (lab : Nat → Bool) (pc : Nat) (x : Fs) (r : List Ins) (i : Ins) :
    optIns lab pc x r i = i ∨ ((∀ q, optIns lab pc x r i ≠ .saveCtx q) ∧ ∀ q, i ≠ .saveCtx q) := by
  cases i with
  | op o => right; refine ⟨fun q => ?_, nofun⟩; cases o <;> first | (intro h; cases h; done) | (simp only [optIns]; split <;> (intro h; cases h))
  | fr o => right; refine ⟨fun q => ?_, nofun⟩; cases o <;> first | (intro h; cases h; done) | (simp only [optIns]; split <;> (intro h; cases h))
  | _ => exact .inl rfl

/-- A `save-ctx` stays, and none comes. -/
theorem optB_save (b : List Ins) (p : Nat) {α : Type} (g : Nat → Option α) :
    (match (optB b)[p]? with | some (Ins.saveCtx q) => g q | _ => none) =
    (match b[p]? with | some (Ins.saveCtx q) => g q | _ => none) := by
  cases hi : b[p]? with
  | none =>
    rw [List.getElem?_eq_none_iff.mpr (by rw [optB_length]; exact List.getElem?_eq_none_iff.mp hi)]
  | some i =>
    obtain ⟨x, hx⟩ := At.ex ⟨0, b⟩ p
    rw [(hx.step hi).1]
    rcases optIns_save (labOf ⟨0, b⟩) p (x.at (labOf ⟨0, b⟩) p) (b.drop (p + 1)) i with e | ⟨h1, h2⟩
    · rw [e]
    · have none : ∀ {j : Ins}, (∀ q, j ≠ .saveCtx q) → (match some j with | some (Ins.saveCtx q) => g q | _ => none) = none := fun h => by
        split
        · rename_i e; cases e; exact absurd rfl (h _)
        · rfl
      rw [none h1, none h2]

theorem findSome_congr {α β : Type _} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.findSome?_cons, List.findSome?_cons, h a (.head _), findSome_congr fun b hb => h b (.tail _ hb)]

theorem opt_get (I : Img) (f : Nat) : I.opt.fns[f]? = I.fns[f]?.map fun F => { F with body := (optB F.body.toList).toArray } :=
  Array.getElem?_map

theorem opt_adr (I : Img) (f : Nat) : (I.opt.fns[f]?.map (·.adr)) = I.fns[f]?.map (·.adr) := by
  rw [opt_get, Option.map_map]; rfl

theorem opt_prog (I : Img) : I.opt.prog = optP I.prog := by
  have h1 : I.opt.prog.fn = (optP I.prog).fn := by
    funext f
    show Option.map _ I.opt.fns[f]? = Option.map _ (Option.map _ I.fns[f]?)
    rw [opt_get, Option.map_map, Option.map_map]; rfl
  have h2 : I.opt.prog.ptr = I.prog.ptr := by
    funext w
    show (I.fns.map _).findIdx? _ = I.fns.findIdx? _
    rw [Array.findIdx?_map]; rfl
  have h3 : I.opt.prog.lab = I.prog.lab := by
    funext w
    show (List.range (I.fns.map _).size).findSome? _ = (List.range I.fns.size).findSome? _
    rw [Array.size_map]
    refine findSome_congr fun f _ => ?_
    rw [opt_get]
    cases I.fns[f]? with
    | none => rfl
    | some F =>
      show (List.range (optB F.body.toList).toArray.size).findSome? _ = (List.range F.body.size).findSome? _
      rw [List.size_toArray, optB_length, Array.length_toList]
      refine findSome_congr fun p _ => ?_
      have := optB_save F.body.toList p fun q => if w.toNat = F.adr.getD p 0 + contOff q then some (f, p) else none
      rw [List.getElem?_toArray, ← Array.getElem?_toList (xs := F.body)]; exact this
  have h4 : I.opt.prog.sig = I.prog.sig := by
    funext f p
    show (_, _) = (_, _)
    rw [opt_adr]
  show (⟨I.opt.prog.fn, I.opt.prog.ptr, I.opt.prog.lab, I.opt.prog.sig⟩ : Prog) = ⟨(optP I.prog).fn, I.prog.ptr, I.prog.lab, I.prog.sig⟩
  rw [h1, h2, h3, h4]

/-- **The check on what the translator makes code of, and the bytecode's program.** -/
theorem opt_placed {I : Img} (h : I.opt.placedB = true) :
    Placed (optP I.prog) I.gc I.code.toList I.base I.ent I.obj I.adr := by
  have := Img.placedB_sound h
  rw [opt_prog] at this
  have e1 : I.opt.ent = I.ent := by
    funext f; show (Option.map _ I.opt.fns[f]?).getD 0 = _; rw [opt_get, Option.map_map]; rfl
  have e2 : I.opt.obj = I.obj := by
    funext f; show (Option.map _ I.opt.fns[f]?).getD 0 = _; rw [opt_get, Option.map_map]; rfl
  have e3 : I.opt.adr = I.adr := by
    funext f i; show ((Option.map _ I.opt.fns[f]?).getD #[]).getD i 0 = _; rw [opt_adr]; rfl
  rw [e1, e2, e3] at this
  exact this

end Mvmproof
