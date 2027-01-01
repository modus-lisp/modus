import Keyproof.Cpu

/-!
# C: keyproof's instructions, run on two memories that agree but on a set `X`

If what an instruction loads avoids `X`, it does the same on either memory: the same accesses, the same registers, flags and
XMM registers; and what it stores leaves the two memories agreeing but on `X`.  (Keyproof's `exec_rel`, for any set and with the
XMM registers equal.)
-/

namespace Shim.Proof.C
open Keyproof

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- Two memories agree but on `X`. -/
def Agr (X : Nat → Prop) (m1 m2 : UInt64 → UInt8) : Prop := ∀ a : UInt64, ¬ X a.toNat → m1 a = m2 a

/-- The loads of `e` avoid `X`. -/
def LdOK (X : Nat → Prop) (e : List Acc) : Prop := ∀ a ∈ e, a.write = false → ¬ X a.addr.toNat

theorem LdOK.left {X : Nat → Prop} {e1 e2 : List Acc} (h : LdOK X (e1 ++ e2)) : LdOK X e1 :=
  fun a ha hw => h a (List.mem_append_left _ ha) hw
theorem LdOK.right {X : Nat → Prop} {e1 e2 : List Acc} (h : LdOK X (e1 ++ e2)) : LdOK X e2 :=
  fun a ha hw => h a (List.mem_append_right _ ha) hw

variable {X : Nat → Prop}

theorem obind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} (h : x.bind f = some b) :
    ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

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

theorem ld_kw {c : C} {m2 : UInt64 → UInt8} (hm : Agr X c.mem m2) {a : UInt64} {n v : Nat} {e : List Acc}
    (h : c.ld a n = some (v, e)) (hl : LdOK X e) : ({ c with mem := m2 } : C).ld a n = some (v, e) := by
  have he : e = (List.range n).map fun i => (⟨a + .ofNat i, false, 0⟩ : Acc) := by
    unfold C.ld at h; split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
    · simp at h
  have hm' : ∀ i < n, ({ c with mem := m2 } : C).mem (a + .ofNat i) = c.mem (a + .ofNat i) := by
    intro i hi
    exact (hm _ (hl ⟨a + .ofNat i, false, 0⟩ (by rw [he]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩) rfl)).symm
  rw [ld_eq (c1 := ({ c with mem := m2 } : C)) (c2 := c) rfl a n hm', h]

theorem st_kw {c : C} {m2 : UInt64 → UInt8} (hm : Agr X c.mem m2) {a : UInt64} {n v : Nat} {c' : C} {e : List Acc}
    (h : c.st a n v = some (c', e)) :
    ∃ m', ({ c with mem := m2 } : C).st a n v = some ({ c' with mem := m' }, e) ∧ Agr X c'.mem m' := by
  unfold C.st at h ⊢
  split at h
  · rename_i hall
    rw [if_pos hall]
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, rfl, fun x hx => ?_⟩
    simp only
    split
    · rfl
    · exact hm x hx
  · simp at h

theorem get_kw {c : C} {m2 : UInt64 → UInt8} (hm : Agr X c.mem m2) (next : UInt64) (w : W) (s : Opd) {v : Nat} {e : List Acc}
    (h : c.get next w s = some (v, e)) (hl : LdOK X e) : ({ c with mem := m2 } : C).get next w s = some (v, e) := by
  cases s with
  | reg r => exact h
  | imm i => exact h
  | mem a => exact ld_kw hm h hl

theorem put_kw {c : C} {m2 : UInt64 → UInt8} (hm : Agr X c.mem m2) (next : UInt64) (w : W) (d : Opd) (v : Nat) {c' : C}
    {e : List Acc} (h : c.put next w d v = some (c', e)) :
    ∃ m', ({ c with mem := m2 } : C).put next w d v = some ({ c' with mem := m' }, e) ∧ Agr X c'.mem m' := by
  cases d with
  | reg r =>
    simp only [C.put, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [C.put]
    split <;> exact ⟨m2, rfl, hm⟩
  | imm i => simp [C.put] at h
  | mem a => exact st_kw hm h

/-- **One of keyproof's instructions, on memory that agrees but on `X`**, its loads avoiding `X`. -/
theorem exec_kw (H : Hw) {c : C} {m2 : UInt64 → UInt8} (hm : Agr X c.mem m2) (next : UInt64) (ins : I) {c' : C}
    {e : List Acc} (h : exec H next c ins = some (c', e)) (hl : LdOK X e) :
    ∃ m', exec H next ({ c with mem := m2 } : C) ins = some ({ c' with mem := m' }, e) ∧ Agr X c'.mem m' := by
  have hm0 : Agr X ({ c with rip := next } : C).mem m2 := hm
  cases ins with
  | mov w d s =>
    simp only [exec] at h ⊢
    obtain ⟨⟨v, e1⟩, hg, h⟩ := obind_some h
    obtain ⟨⟨c3, e2⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨m', hq', ha⟩ := put_kw hm0 next w d v hq
    refine ⟨m', ?_, ha⟩
    rw [get_kw hm0 next w s hg hl.left]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hq']; rfl
  | lea d a =>
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨m2, rfl, hm⟩
  | alu k w d s =>
    simp only [exec] at h ⊢
    obtain ⟨⟨a, ea⟩, hga, h⟩ := obind_some h
    obtain ⟨⟨b, eb⟩, hgb, h⟩ := obind_some h
    simp only [hga, hgb, Option.bind_eq_bind, Option.bind_some] at h ⊢
    have hl1 : LdOK X ea := fun x hx => hl x (by
      revert h; generalize aluVal k w a b (H.undef undefAluAf (.ofNat a) (.ofNat b)) = av; obtain ⟨ov, f⟩ := av
      cases ov with
      | none => intro h; simp only [pure, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact List.mem_append_left _ hx
      | some v =>
        intro h; obtain ⟨⟨c3, ec⟩, -, h⟩ := obind_some h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]
        exact List.mem_append_left _ (List.mem_append_left _ hx))
    have hl2 : LdOK X eb := fun x hx => hl x (by
      revert h; generalize aluVal k w a b (H.undef undefAluAf (.ofNat a) (.ofNat b)) = av; obtain ⟨ov, f⟩ := av
      cases ov with
      | none => intro h; simp only [pure, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact List.mem_append_right _ hx
      | some v =>
        intro h; obtain ⟨⟨c3, ec⟩, -, h⟩ := obind_some h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]
        exact List.mem_append_left _ (List.mem_append_right _ hx))
    rw [get_kw hm0 next w d hga hl1, get_kw hm0 next w s hgb hl2]
    simp only [Option.bind_some]
    generalize aluVal k w a b (H.undef undefAluAf (.ofNat a) (.ofNat b)) = av at h ⊢
    obtain ⟨ov, f⟩ := av
    cases ov with
    | none =>
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨m2, rfl, hm⟩
    | some v =>
      simp only at h ⊢
      obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨m', hq', ha⟩ := put_kw hm0 next w d v hq
      refine ⟨m', ?_, ha⟩
      rw [hq']; rfl
  | shift k w d n =>
    simp only [exec] at h ⊢
    obtain ⟨⟨a, ea⟩, hga, h⟩ := obind_some h
    simp only [hga, Option.bind_eq_bind, Option.bind_some] at h ⊢
    have hl1 : LdOK X ea := fun x hx => hl x (by
      revert h
      cases w <;> simp only [reduceCtorEq, if_false, if_true] <;>
      · split
        · intro h; obtain ⟨⟨c3, ec⟩, -, h⟩ := obind_some h
          simp only [pure, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact List.mem_append_left _ hx
        · intro h; obtain ⟨⟨c3, ec⟩, -, h⟩ := obind_some h
          simp only [pure, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact List.mem_append_left _ hx)
    rw [get_kw hm0 next w d hga hl1]
    simp only [Option.bind_some]
    cases w <;> simp only [reduceCtorEq, if_false, if_true] at h ⊢ <;>
    · split at h
      · rename_i hz
        obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨m', hq', ha⟩ := put_kw hm0 next _ d a hq
        refine ⟨m', ?_, ha⟩
        simp only [hz, if_true, hq']; rfl
      · rename_i hz
        obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨m', hq', ha⟩ := put_kw hm0 next _ d _ hq
        refine ⟨m', ?_, ha⟩
        simp only [hz, if_false, hq']; rfl
  | incdec inc w d =>
    simp only [exec] at h ⊢
    obtain ⟨⟨a, ea⟩, hga, h⟩ := obind_some h
    simp only [hga, Option.bind_eq_bind, Option.bind_some] at h ⊢
    obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [get_kw hm0 next w d hga hl.left]
    obtain ⟨m', hq', ha⟩ := put_kw hm0 next w d _ hq
    refine ⟨m', ?_, ha⟩
    simp only [Option.bind_some, hq']; rfl
  | push s =>
    simp only [exec] at h ⊢
    obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨m', hq', ha⟩ := st_kw hm0 hq
    refine ⟨m', ?_, ha⟩
    simp only [Option.bind_eq_bind, hq', Option.bind_some]; rfl
  | pop d =>
    simp only [exec] at h ⊢
    obtain ⟨⟨v, ev⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨m2, ?_, hm⟩
    simp only [Option.bind_eq_bind, ld_kw hm0 hq hl, Option.bind_some]; rfl
  | call t =>
    simp only [exec] at h ⊢
    obtain ⟨⟨c3, ec⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨m', hq', ha⟩ := st_kw hm0 hq
    refine ⟨m', ?_, ha⟩
    simp only [Option.bind_eq_bind, hq', Option.bind_some]; rfl
  | ret =>
    simp only [exec] at h ⊢
    obtain ⟨⟨v, ev⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨m2, ?_, hm⟩
    simp only [Option.bind_eq_bind, ld_kw hm0 hq hl, Option.bind_some]; rfl
  | jmp t =>
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨m2, rfl, hm⟩
  | jcc cc t =>
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨m2, rfl, hm⟩
  | setcc cc d =>
    simp only [exec] at h ⊢
    exact put_kw hm0 next _ _ _ h
  | movdquLd d a =>
    simp only [exec, C.ea] at h ⊢
    obtain ⟨⟨v, ev⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨m2, ?_, hm⟩
    simp only [Option.bind_eq_bind, ld_kw hm0 hq hl, Option.bind_some]; rfl
  | movdquSt a s =>
    simp only [exec] at h ⊢
    exact st_kw hm0 h
  | movqLd d a =>
    simp only [exec, C.ea] at h ⊢
    obtain ⟨⟨v, ev⟩, hq, h⟩ := obind_some h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨m2, ?_, hm⟩
    simp only [Option.bind_eq_bind, ld_kw hm0 hq hl, Option.bind_some]; rfl
  | xop k d s imm =>
    cases k <;>
    · simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨m2, rfl, hm⟩
  | pslldq d n =>
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨m2, rfl, hm⟩
  | pmovmskb d s =>
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨m2, rfl, hm⟩

end Shim.Proof.C
