import Keyproof.Proof.Mov

/-! # What COUNT counts: the places of the scan, row by row -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false

/-- A row's places. -/
def rowP (r : Nat × Nat × Nat) : List Nat := (List.range ((r.2.1 - r.1 + r.2.2 - 1) / r.2.2)).map fun j => r.1 + r.2.2 * j

theorem places_eq : places = scanTable.flatMap rowP := rfl

/-- How many of the places in `l` hold `v`. -/
def cntL (m : UInt64 → UInt8) (l : List Nat) (v : V) : Nat := (l.filter fun q => decide (window m q = v)).length

theorem cntL_append (m : UInt64 → UInt8) (l1 l2 : List Nat) (v : V) : cntL m (l1 ++ l2) v = cntL m l1 v + cntL m l2 v := by
  simp [cntL, List.filter_append]

theorem cntL_single (m : UInt64 → UInt8) (q : Nat) (v : V) : cntL m [q] v = if window m q = v then 1 else 0 := by
  simp only [cntL, List.filter_cons, List.filter_nil]
  split <;> simp_all

/-- Row `r` of the scan's table. -/
def row (r : Nat) : Nat × Nat × Nat := scanTable.getD r (0, 0, 0)
def rlen (r : Nat) : Nat := ((row r).2.1 - (row r).1 + (row r).2.2 - 1) / (row r).2.2

/-- The places before place `i` of row `r`. -/
def pre (r i : Nat) : List Nat := (scanTable.take r).flatMap rowP ++ (List.range i).map fun j => (row r).1 + (row r).2.2 * j

theorem pre_succ (r i : Nat) : pre r (i + 1) = pre r i ++ [(row r).1 + (row r).2.2 * i] := by
  simp [pre, List.range_succ]

theorem pre_next (r : Nat) (hr : r < 5) : pre r (rlen r) = pre (r + 1) 0 := by
  simp only [pre, List.range_zero, List.map_nil, List.append_nil]
  rw [List.take_succ]
  have : scanTable[r]? = some (row r) := by
    simp only [row]; rw [List.getD_eq_getElem?_getD]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [this]; simp [rowP, rlen, List.flatMap_append]

theorem pre_all : pre 5 0 = places := by
  simp [pre, places_eq, scanTable]

/-- The rows' numbers, for each of the five. -/
theorem row_cases (r : Nat) (hr : r < 5) :
    (r = 0 ∧ row r = (0, 0x1BFF4, 4)) ∨ (r = 1 ∧ row r = (0x1C000, 0x1D000, 16)) ∨ (r = 2 ∧ row r = (0x1D000, 0x9FFF4, 4)) ∨
    (r = 3 ∧ row r = (0x100000, 0xBFFFFF4, 4)) ∨ (r = 4 ∧ row r = (0xC200000, 0xA7FFFFF4, 4)) := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> simp [row, scanTable]

/-- A place of a row, and the 16 bytes at it, are private RAM, and it is the last iff the next is past the end. -/
theorem row_facts (r i : Nat) (hr : r < 5) (hi : i < rlen r) :
    (∀ k < 16, InRam ((row r).1 + (row r).2.2 * i + k)) ∧ 0 < (row r).2.2 ∧ (row r).2.2 ≤ 16 ∧
    (row r).2.1 < 2 ^ 32 ∧ (row r).1 + (row r).2.2 * i < (row r).2.1 ∧
    ((row r).1 + (row r).2.2 * (i + 1) < (row r).2.1 ↔ i + 1 < rlen r) := by
  unfold rlen at *
  rcases row_cases r hr with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] at hi ⊢ <;>
    simp only at hi ⊢ <;> exact ⟨fun k hk => by unfold InRam; omega, by omega, by omega, by omega, by omega, by omega⟩

theorem rlen_pos (r : Nat) (hr : r < 5) : 0 < rlen r := by
  unfold rlen
  rcases row_cases r hr with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> decide

/-- The window an XMM load reads. -/
theorem rd_window (m : UInt64 → UInt8) (a : UInt64) : BitVec.ofNat 128 (rd m a 16) = window m a.toNat := by
  unfold window V.ofBytes rd
  congr 1

theorem xor_zero_iff (p w : V) : (p ^^^ w) = 0 ↔ w = p := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (fun x => x.getLsbD i) h
    simp at this
    cases hp : p.getLsbD i <;> cases hw : w.getLsbD i <;> simp_all
  · intro h; subst h; exact bv_xor_self _

end Keyproof.Proof
