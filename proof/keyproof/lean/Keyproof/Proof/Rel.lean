import Keyproof.Proof.Good

/-! # One step of two twins: if the first's state is `G`, they stay twins, and the host sees the same of the step -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false

theorem foldr_congr_mem {α β : Type} (l : List α) (F : α → β → β) (G' : α → β → β) (z : β)
    (h : ∀ i ∈ l, ∀ b, F i b = G' i b) : l.foldr F z = l.foldr G' z := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldr_cons]
    rw [ih (fun i hi b => h i (List.mem_cons_of_mem _ hi) b)]
    exact h x List.mem_cons_self _

theorem ld_eq {c1 c2 : C} (hok : c1.ok = c2.ok) (a : UInt64) (n : Nat)
    (hm : ∀ i < n, c1.mem (a + .ofNat i) = c2.mem (a + .ofNat i)) : c1.ld a n = c2.ld a n := by
  unfold C.ld
  rw [hok, foldr_congr_mem (List.range n) _ (fun i acc => (c2.mem (a + .ofNat i)).toNat + 256 * acc) 0
    (fun i hi b => by rw [hm i (List.mem_range.mp hi)])]

theorem ld_shape {c1 c2 : C} (hok : c1.ok = c2.ok) (a : UInt64) (n : Nat) {v1 : Nat} {e : List Acc}
    (h : c1.ld a n = some (v1, e)) : ∃ v2, c2.ld a n = some (v2, e) := by
  unfold C.ld at h ⊢
  split at h
  · rename_i hall
    have hall2 : ((List.range n).all fun i => c2.ok (a + .ofNat i)) = true := by rw [← hok]; exact hall
    rw [if_pos hall2]
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨_, by rw [← h.2]⟩
  · exact absurd h (by simp)

/-- A store of possibly different values at the same place: the same accesses but for the values, and what is not stored to stays. -/
theorem st_shape {c1 c2 : C} (hok : c1.ok = c2.ok) (a : UInt64) (n v1 v2 : Nat) {c1' : C} {e1 : List Acc}
    (h : c1.st a n v1 = some (c1', e1)) :
    ∃ c2' e2, c2.st a n v2 = some (c2', e2) ∧ e1.map (fun x => { x with val := 0 }) = e2.map (fun x => { x with val := 0 }) ∧
      c1' = { c1 with mem := fun x => if (x - a).toNat < n then UInt8.ofNat (v1 / 256 ^ (x - a).toNat) else c1.mem x } ∧
      c2' = { c2 with mem := fun x => if (x - a).toNat < n then UInt8.ofNat (v2 / 256 ^ (x - a).toNat) else c2.mem x } ∧
      (v1 = v2 → e1 = e2) := by
  unfold C.st at h ⊢
  split at h
  · rename_i hall
    have hall2 : ((List.range n).all fun i => c2.ok (a + .ofNat i) &&
        !(decide (codePage ≤ (a + .ofNat i).toNat) && decide ((a + .ofNat i).toNat < codePage + 0x1000))) = true := by
      rw [← hok]; exact hall
    rw [if_pos hall2]
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, _, rfl, ?_, rfl, rfl, fun hv => by rw [hv]⟩
    simp [List.map_map, Function.comp_def]
  · exact absurd h (by simp)

theorem rb_with_rip {c1 c2 : C} (h : Rb c1 c2) (r : UInt64) : Rb { c1 with rip := r } { c2 with rip := r } :=
  ⟨rfl, h.reg, h.fl, h.ok, h.mem⟩

theorem rb_set {c1 c2 : C} (h : Rb c1 c2) (q : Nat) (v : UInt64) : Rb (c1.set q v) (c2.set q v) :=
  ⟨h.rip, by simp [C.set, h.reg], h.fl, h.ok, h.mem⟩

theorem rb_setX {c1 c2 : C} (h : Rb c1 c2) (q : Nat) (v1 v2 : V) : Rb (c1.setX q v1) (c2.setX q v2) :=
  ⟨h.rip, h.reg, h.fl, h.ok, h.mem⟩

theorem rb_flags {c1 c2 : C} (h : Rb c1 c2) (f : Flags) : Rb (c1.flags f) (c2.flags f) :=
  ⟨h.rip, h.reg, rfl, h.ok, h.mem⟩

theorem rb_rip {c1 c2 : C} (h : Rb c1 c2) (r : UInt64) : Rb { c1 with rip := r } { c2 with rip := r } := rb_with_rip h r

/-- Same values stored: still twins. -/
theorem st_rel {c1 c2 : C} (h : Rb c1 c2) (a : UInt64) (n v : Nat) {c1' : C} {e : List Acc} (h1 : c1.st a n v = some (c1', e)) :
    ∃ c2', c2.st a n v = some (c2', e) ∧ Rb c1' c2' ∧ c1'.xmm = c1.xmm ∧ c2'.xmm = c2.xmm := by
  obtain ⟨c2', e2, h2, -, rfl, rfl, he⟩ := st_shape h.ok a n v v h1
  rw [← he rfl] at h2
  refine ⟨_, h2, ⟨h.rip, h.reg, h.fl, h.ok, fun x hx => ?_⟩, rfl, rfl⟩
  simp only
  split
  · rfl
  · exact h.mem x hx

/-- Different values stored, at `Sec` bytes only: still twins. -/
theorem st_rel_sec {c1 c2 : C} (h : Rb c1 c2) (a : UInt64) (n v1 v2 : Nat) {c1' : C} {e1 : List Acc}
    (hs : ∀ x : UInt64, (x - a).toNat < n → Sec x.toNat) (h1 : c1.st a n v1 = some (c1', e1)) :
    ∃ c2' e2, c2.st a n v2 = some (c2', e2) ∧ e1.map (fun x => { x with val := 0 }) = e2.map (fun x => { x with val := 0 }) ∧
      Rb c1' c2' ∧ c1'.xmm = c1.xmm ∧ c2'.xmm = c2.xmm := by
  obtain ⟨c2', e2, h2, hm, rfl, rfl, -⟩ := st_shape h.ok a n v1 v2 h1
  refine ⟨_, _, h2, hm, ⟨h.rip, h.reg, h.fl, h.ok, fun x hx => ?_⟩, rfl, rfl⟩
  simp only
  split
  · exact absurd (hs x ‹_›) hx
  · exact h.mem x hx

theorem ea_eq {c1 c2 : C} (h : Rb c1 c2) (next : UInt64) (a : Addr) : c1.ea next a = c2.ea next a := by
  simp [C.ea, h.reg]

theorem get_eq {c1 c2 : C} (h : Rb c1 c2) (next : UInt64) (w : W) (s : Opd) (hp : PubOpd c1 next w s) :
    c1.get next w s = c2.get next w s := by
  cases s with
  | reg r => simp [C.get, h.reg]
  | imm v => simp [C.get]
  | mem a =>
    simp only [C.get]
    rw [ea_eq h next a]
    apply ld_eq h.ok
    intro i hi
    apply h.mem
    have := hp i hi
    rwa [ea_eq h next a] at this

theorem put_rel {c1 c2 : C} (h : Rb c1 c2) (next : UInt64) (w : W) (d : Opd) (v : Nat) {c1' : C} {e : List Acc}
    (h1 : c1.put next w d v = some (c1', e)) :
    ∃ c2', c2.put next w d v = some (c2', e) ∧ Rb c1' c2' ∧ c1'.xmm = c1.xmm ∧ c2'.xmm = c2.xmm := by
  cases d with
  | reg r =>
    simp only [C.put, Option.some.injEq, Prod.mk.injEq] at h1 ⊢
    obtain ⟨rfl, rfl⟩ := h1
    refine ⟨_, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · split
      · rw [h.reg]; exact rb_set h _ _
      · exact rb_set h _ _
    · split <;> rfl
    · split <;> rfl
  | imm _ => simp [C.put] at h1
  | mem a =>
    simp only [C.put] at h1 ⊢
    rw [← ea_eq h next a]
    exact st_rel h _ _ _ h1

end Keyproof.Proof
