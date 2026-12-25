import Mvmproof.Proofs.CoInv
import Mvmproof.Proofs.Path

/-!
# What the program counts on when the collector has run

The collector moves objects.  `Moved` says, of a collection at which the program knew the words `r` in its registers and on its stack: what it makes of a word
(`a.mv`), which words it rewrites, where the objects are after it, and where new ones go.  Of the objects it speaks of those that can be reached (`Live`) from
those words and from the three roots the code here reads; and of a reached word with a pointer's tag it takes for granted that it is a pointer, to an object that is there.
That the collector does what is said here is not proved.
-/
namespace Mvmproof.Co
variable [Gca]
open Mvmproof

/-- The words in low memory that point to objects: the globals table, the globals cache, the vector of constants. -/
def Rts : List UInt64 := [268435584, 268439456, 268439472]

section
variable (H : UInt64 → Prop)

/-- `w` points into the bytes `H`, where objects live, with the tag of a cons or of an object. -/
def PtrC (w : UInt64) : Prop := w &&& 15 = 1 ∧ H (w - 1)
def PtrO (w : UInt64) : Prop := w &&& 15 = 9 ∧ H (w - 9)

/-- Objects of tagged words: vectors, symbols, closures. -/
def boxed (hd : UInt64) : Prop := hd &&& 255 = 50 ∨ hd &&& 255 = 80 ∨ hd &&& 255 = 82

variable (r : Roots) (M : Nat → UInt8)

/-- The words that can be reached. -/
inductive Live : UInt64 → Prop
  | reg {i w} : r.reg i = some w → Live w
  | stk {w} : r.stk w → Live w
  | root {a} : a ∈ Rts → Live (readZ M a 8)
  | car {w} : Live w → PtrC H w → Live (readZ M (w - 1) 8)
  | cdr {w} : Live w → PtrC H w → Live (readZ M (w + 7) 8)
  | el {w} {i : Nat} : Live w → PtrO H w → boxed (readZ M (w - 9) 8) → i < (readZ M (w - 9) 8).toNat / 256 → Live (readZ M (w + 7 + UInt64.ofNat (8 * i)) 8)

variable (ρ : UInt64 → UInt64)

/-- The word at `p`, of a reached object, is at `p'` after the collection. -/
inductive Slot : UInt64 → UInt64 → Prop
  | car {w} : Live H r M w → PtrC H w → Slot (w - 1) (ρ w - 1)
  | cdr {w} : Live H r M w → PtrC H w → Slot (w + 7) (ρ w + 7)
  | hd {w} : Live H r M w → PtrO H w → boxed (readZ M (w - 9) 8) → Slot (w - 9) (ρ w - 9)
  | el {w} {i : Nat} : Live H r M w → PtrO H w → boxed (readZ M (w - 9) 8) → i < (readZ M (w - 9) 8).toNat / 256 → Slot (w + 7 + UInt64.ofNat (8 * i)) (ρ w + 7 + UInt64.ofNat (8 * i))
end

/-- **What is asked of a collection.**  `Y`: whose stacks and windows are where.  `H`: the bytes objects live in.  `Ch`: the program's bytes elsewhere that the collector
may write, its own words, the values on the binding stacks and the like.  `M` is memory before, `a.oput M` after, off the stacks; `h1` where the free part of the new space ends. -/
structure Moved {ι : Type} (Y : Lay ι) (H Ch : UInt64 → Prop) (r : Roots) (M : Nat → UInt8) (a : Ans) (h1 : Nat) : Prop where
  /-- a word that points to no object stays -/
  fix : ∀ w, ¬ PtrC H w → ¬ PtrO H w → a.mv w = w
  /-- a pointer keeps its tag -/
  tag : ∀ w, Live H r M w → PtrC H w ∨ PtrO H w → a.mv w &&& 15 = w &&& 15 ∧ a.mv w ≠ nilWord
  /-- each word of a reached object is there, and is what the collection made of the word it was; it is not in the free part -/
  slot : ∀ p p', Slot H r M a.mv p p' → (∀ i : Nat, i < 8 → H (p' + i.toUInt64) ∧ ¬ ((a.reg 12).toNat ≤ (p' + i.toUInt64).toNat ∧ (p' + i.toUInt64).toNat < h1)) ∧ readZ (a.oput M) p' 8 = a.mv (readZ M p 8)
  /-- no two at one place -/
  inj : ∀ p q p', Slot H r M a.mv p p' → Slot H r M a.mv q p' → p = q
  root : ∀ b ∈ Rts, readZ (a.oput M) b 8 = a.mv (readZ M b 8)
  /-- the rest of memory is as it was (`Ch` has the bytes of the roots, too) -/
  rest : ∀ y : UInt64, Y.O y → (∀ k, ¬ CcW (Y.fs k) y) → ¬ H y → ¬ Ch y → a.oput M y.toNat = M y.toNat
  /-- the free part: the allocation pointer is there, below the limit, which leaves room for what a passed check allows; both in the region the collector's words describe -/
  free : ∀ y : UInt64, (a.reg 12).toNat ≤ y.toNat → y.toNat < h1 → H y
  al : (a.reg 12).toNat % 16 = 0
  room : (a.reg 12).toNat < (a.reg 14).toNat
  top : (a.reg 14).toNat + 4096 ≤ h1
  lo : (readZ (a.oput M) 268435520 8).toNat ≤ (a.reg 12).toNat
  hi : (a.reg 14).toNat + 4096 ≤ (readZ (a.oput M) 268435520 8).toNat + (readZ (a.oput M) 268435536 8).toNat ∧ (readZ (a.oput M) 268435520 8).toNat + (readZ (a.oput M) 268435536 8).toNat < 2 ^ 61

section
variable {ι : Type} {Y : Lay ι} {H Ch : UInt64 → Prop} {r : Roots} {M : Nat → UInt8} {a : Ans} {h1 : Nat}

theorem ptr_low {w : UInt64} (h : w &&& 7 ≠ 1) : ¬ PtrC H w ∧ ¬ PtrO H w := by
  have k : w &&& 7 = w &&& 15 &&& 7 := by rw [UInt64.and_assoc]; rfl
  constructor <;> rintro ⟨e, -⟩ <;> rw [k, e] at h <;> exact h rfl

theorem Moved.even (h : Moved Y H Ch r M a h1) {w : UInt64} (e : w.toNat % 2 = 0) : a.mv w = w := by
  have : w &&& 7 ≠ 1 := fun q => by
    have q := congrArg UInt64.toNat q
    rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at q
    have : (1 : UInt64).toNat = 1 := rfl
    omega
  exact h.fix w (ptr_low this).1 (ptr_low this).2
theorem Moved.low (h : Moved Y H Ch r M a h1) {w : UInt64} (e : w &&& 7 ≠ 1) : a.mv w = w := h.fix w (ptr_low e).1 (ptr_low e).2

/-- A reached word of memory that has moved. -/
theorem Moved.rd (h : Moved Y H Ch r M a h1) {p p' v : UInt64} (s : Slot H r M a.mv p p') (e : readZ M p 8 = v) : readZ (a.oput M) p' 8 = a.mv v := by rw [(h.slot p p' s).2, e]
end
end Mvmproof.Co
