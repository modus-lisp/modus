import A64proof.Check
import A64proof.Sym

/-!
# Is a table of `Sym` a part of an image?

`hasB`: each instruction of the table is where it says in the image, and no function of the table had its pad patched.
-/
namespace A64proof
open Mvmproof

deriving instance DecidableEq for XOp
deriving instance DecidableEq for FOp

namespace Sym

/-- The same, of the kinds that `run` knows. -/
def insEq : Ins → Ins → Bool
  | .op a, .op b => a == b
  | .br a t, .br b u => a == b && t == u
  | .bchk x d a t, .bchk x' d' a' t' => x == x' && d == d' && a == a' && t == t'
  | .fr a, .fr b => a == b
  | .x a, .x b => a == b
  | .call a, .call b => a == b
  | .ret, .ret => true
  | _, _ => false

theorem insEq_sound {a b : Ins} (h : insEq a b = true) : a = b := by
  unfold insEq at h; split at h <;> simp_all

def hasB (I : Img) (T : Tbl) : Bool :=
  T.all fun (f, n, l) => !I.reds.contains f && match I.fns[f]? with
    | some F => F.n == n && l.all fun (_, p) => p.all fun (pc, i) => match F.body[pc]? with
      | some j => insEq j i
      | none => false
    | none => false

theorem insP_mem {l : List (Nat × Ins)} {pc : Nat} {i : Ins} (h : insP l pc = some i) : (pc, i) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨q, j⟩ := p
    simp only [insP] at h; split at h
    · rename_i e; cases h; cases Nat.eq_of_beq_eq_true e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)
theorem ins_mem {l : List (Nat × List (Nat × Ins))} {pc : Nat} {i : Ins} (h : ins l pc = some i) : ∃ p ∈ l, (pc, i) ∈ p.2 := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    simp only [ins] at h; split at h
    · exact ⟨p, List.mem_cons_self .., insP_mem h⟩
    · obtain ⟨p, a, b⟩ := ih h; exact ⟨p, List.mem_cons_of_mem _ a, b⟩

theorem at_mem {T : Tbl} {f pc n : Nat} {i : Ins} (h : T.at f pc = some (n, i)) : ∃ l, (f, n, l) ∈ T ∧ ∃ p ∈ l, (pc, i) ∈ p.2 := by
  induction T with
  | nil => cases h
  | cons t T ih =>
    obtain ⟨g, m, l⟩ := t
    simp only [Tbl.at] at h; split at h
    · rename_i e; cases Nat.eq_of_beq_eq_true e
      obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.mp h
      cases e; exact ⟨l, List.mem_cons_self .., ins_mem hj⟩
    · obtain ⟨l', a, b⟩ := ih h; exact ⟨l', List.mem_cons_of_mem _ a, b⟩

/-- The program has the table's instructions. -/
def Has (P : Prog) (T : Tbl) : Prop := ∀ f pc n i, T.at f pc = some (n, i) → ∃ Fn, P.fn f = some Fn ∧ Fn.n = n ∧ P.pad f = none ∧ Fn.body[pc]? = some i

theorem hasB_sound {I : Img} {T : Tbl} (h : hasB I T = true) : Has I.prog T := by
  intro f pc n i hat
  obtain ⟨l, h1, p, h2, h3⟩ := at_mem hat
  have := List.all_eq_true.mp h _ h1
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  obtain ⟨hr, this⟩ := this
  cases hF : I.fns[f]? with
  | none => rw [hF] at this; cases this
  | some F =>
    rw [hF] at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    have hb := List.all_eq_true.mp (List.all_eq_true.mp this.2 _ h2) _ h3
    simp only at hb
    split at hb
    · rename_i j hj
      refine ⟨⟨F.n, F.body.toList⟩, by simp [Img.prog, hF], this.1, by simp only [Img.prog, hF, Option.bind_some, hr]; rfl, ?_⟩
      rw [← insEq_sound hb]; simpa using hj
    · cases hb

end Sym
end A64proof
