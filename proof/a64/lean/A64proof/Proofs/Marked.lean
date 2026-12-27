import A64proof.Proofs.BarrierOps

/-!
# Slice 4: the slot's own card is among those marked
-/

namespace A64proof
open Mvmproof

variable [Loc]

/-! ## The slot's card is marked -/

/-- An op's pointers have the usual tags: a cons 1, an object 9, in 16 bytes. -/
def Tagged (s : S) : Op → Prop
  | .setcar d _ | .setcdr d _ => (s.reg d).toNat % 16 = 1
  | _ => True

/-- The address of the card byte of `x`. -/
def cardAt (g : Nat → UInt8) (x : UInt64) : UInt64 := tbl g + UInt64.ofNat (card g x)

theorem off_add (x a k : UInt64) (hx : (x - a).toNat < 2 ^ 60) (hk : k.toNat < 2 ^ 60) :
    (x + k - a).toNat = (x - a).toNat + k.toNat := by
  have : x + k - a = (x - a) + k := by
    rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc, UInt64.add_comm k, ← UInt64.add_assoc]
  rw [this, toNat_add]; omega

theorem off_sub (x a : UInt64) (ha : a.toNat % 16 = 0) (hx : x.toNat % 16 = 1) :
    (x - 1 - a).toNat / 512 = (x - a).toNat / 512 ∧ (x + 7 - a).toNat / 512 = (x - a).toNat / 512 := by
  have h1 : x - 1 - a = (x - a) - 1 := by
    simp only [UInt64.sub_eq_add_neg]; rw [UInt64.add_assoc, UInt64.add_comm (-1), ← UInt64.add_assoc]
  have h2 : x + 7 - a = (x - a) + 7 := by
    rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc, UInt64.add_comm 7, ← UInt64.add_assoc]
  have hy : (x - a).toNat % 16 = 1 := by
    rw [toNat_sub]; have := x.toNat_lt; have := a.toNat_lt; omega
  have hl := (x - a).toNat_lt
  rw [h1, h2, toNat_sub, toNat_add]
  generalize (x - a).toNat = y at *
  rw [show (1 : UInt64).toNat = 1 from rfl, show (7 : UInt64).toNat = 7 from rfl]
  constructor <;> omega

/-- With the table on, an area whose start is 16-byte aligned, and the object (or cons) in the area with
its slot, the card of the slot is one of those marked. -/
theorem slot_marked {o : Op} (hin : InBarrier o = true) (hok : o.ok) {s : S} {g : Nat → UInt8} (ht : tbl g ≠ 0)
    (hn : (ncard g).toNat < 2 ^ 50) (ha : (area g).toNat % 16 = 0) (htag : Tagged s o)
    (h1 : card g (marks s o).1 < (ncard g).toNat) (h2 : card g (slotOf s o) < (ncard g).toNat) :
    Marked g (marks s o).1 (marks s o).2 (cardAt g (slotOf s o)) := by
  have key : card g (marks s o).1 ≤ card g (slotOf s o) ∧
      (card g (slotOf s o) = card g (marks s o).1 ∨ card g (slotOf s o) ≤ card g (marks s o).2) := by
    cases o with
    | setcar d r =>
      have e := off_sub (s.reg d) (area g) ha htag
      simp only [marks, slotOf, card] at *
      rw [e.1]; omega
    | setcdr d r =>
      have e := off_sub (s.reg d) (area g) ha htag
      simp only [marks, slotOf, card] at *
      rw [e.2]; omega
    | aset o i r => exact ⟨Nat.le_refl _, .inl rfl⟩
    | objSet o idx r =>
      by_cases hs : 8 * idx + 7 ≤ 255
      · simp only [marks, slotOf, card, if_pos hs] at *
        have hx : (s.reg o - area g).toNat < 2 ^ 60 := by omega
        have e : (UInt64.ofNat (8 * idx + 7)).toNat = 8 * idx + 7 := by rw [UInt64.toNat_ofNat']; omega
        have e1 := off_add (s.reg o) (area g) (UInt64.ofNat (8 * idx + 7)) hx (by omega)
        have e2 := off_add (s.reg o) (area g) 263 hx (by decide)
        rw [e1, e2, e, show (263 : UInt64).toNat = 263 from rfl]; omega
      · simp only [marks, slotOf, if_neg hs]; exact ⟨Nat.le_refl _, .inl trivial⟩
    | _ => cases hin
  have ek : (cardAt g (slotOf s o) - tbl g).toNat = card g (slotOf s o) := by
    unfold cardAt; rw [add_sub_left', UInt64.toNat_ofNat']; omega
  unfold Marked
  rw [ek]
  exact ⟨ht, h1, h2, key⟩

end A64proof
