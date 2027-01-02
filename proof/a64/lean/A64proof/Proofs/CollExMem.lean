import A64proof.Proofs.CollExBase

/-!
# The example's memory is as `coll_call` asks
-/
namespace A64proof.Gcr.Use
open Mvmproof A64proof A64proof.Gcr
attribute [local instance] anyLoc
variable [Md]

theorem ok : G.Ok where
  bm := ⟨by decide, by decide, by decide, by decide⟩
  cov y h := by simp only [Geo.H, G] at h ⊢; omega
  heap y h := by simp only [Geo.H, Low, Bm.In, Bm.len, G] at h ⊢; omega
  low y h := by simp only [Low, Bm.In, Bm.len, G] at h ⊢; omega
  ft := by dk
  fl := by dk
  tl := by dk
  al := by dk
  ne := by dk
  lim := by dk

theorem kw {a : UInt64} (h : ∃ p ∈ kl, p.1 ≤ a.toNat ∧ a.toNat + 8 ≤ p.1 + p.2) : C.Kw a := by
  obtain ⟨p, hp, h1, h2⟩ := h
  have := (by dk : ∀ p ∈ kl, p.1 + p.2 < 2 ^ 63) p hp
  intro i hi
  have e := an (a := a.toNat) (i := i) (by omega)
  rw [UInt64.ofNat_toNat] at e
  exact ⟨p, hp, by rw [e]; omega, by rw [e]; omega⟩

/-! ## The heap -/

theorem nzb {l : List (Nat × Nat)} {a j : Nat} (h : (mm l a).toNat.testBit j = true) : ∃ p ∈ l, p.1 ≤ a ∧ a < p.1 + 8 := by
  unfold mm at h
  split at h
  · rename_i p e
    exact ⟨p, List.mem_of_find?_eq_some e, of_decide_eq_true (List.find?_some (p := fun p : Nat × Nat => decide (p.1 ≤ a ∧ a < p.1 + 8)) e)⟩
  · exfalso; revert h; show Nat.testBit 0 j = true → False; simp
/-- The words among the marks. -/
theorem wsb : ∀ p ∈ nw ++ ws, p.1 + 8 ≤ 0x2071071000 ∨ 0x2073000000 + 0x100000 ≤ p.1 ∨ p.1 = 0x2071071018 ∨ p.1 = 0x2072055018 := by dk

theorem sta {x : Nat} {k : Bool} (h : Sta G M x k) : (x = 0x2000001000 ∧ k = true) ∨ (x = 0x2000001010 ∧ k = false) ∨ (x = 0x2000001030 ∧ k = false) := by
  have src : 0x2000000400 ≤ x ∧ x < 0x2071000000 := by
    have := h.src; unfold Geo.F at this; simp only [G] at this; omega
  have al := h.al
  have s : (M (0x2071071000 + (x - 0x2000000400) / 16 / 8)).toNat.testBit ((x - 0x2000000400) / 16 % 8) = true := h.start
  have e : 0x2071071018 ≤ 0x2071071000 + (x - 0x2000000400) / 16 / 8 ∧ 0x2071071000 + (x - 0x2000000400) / 16 / 8 < 0x2071071020 := by
    obtain ⟨p, hp, q⟩ := nzb s
    have := wsb p hp; omega
  have t : ∀ j, j < 8 → ∀ b, b < 8 → (M (0x2071071018 + j)).toNat.testBit b = true → j = 0 ∧ (b = 0 ∨ b = 1 ∨ b = 3) := by dk
  have := t ((x - 0x2000000400) / 16 / 8 - 0x18) (by omega) ((x - 0x2000000400) / 16 % 8) (by omega) (by rw [show 0x2071071018 + ((x - 0x2000000400) / 16 / 8 - 0x18) = 0x2071071000 + (x - 0x2000000400) / 16 / 8 by omega]; exact s)
  have hx : x = 0x2000001000 ∨ x = 0x2000001010 ∨ x = 0x2000001030 := by omega
  have hk := h.kind
  rcases hx with rfl | rfl | rfl
  · exact .inl ⟨rfl, hk.symm.trans (by dk)⟩
  · exact .inr (.inl ⟨rfl, hk.symm.trans (by dk)⟩)
  · exact .inr (.inr ⟨rfl, hk.symm.trans (by dk)⟩)

theorem z1 : szs M 0x2000001000 true = 16 := by dk
theorem z2 : szs M 0x2000001010 false = 32 := by dk
theorem z3 : szs M 0x2000001030 false = 32 := by dk

theorem wf : Wf G M 0x2000001050 where
  obj x k h := by
    rcases sta h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [z1]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
    · rw [z2]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
    · rw [z3]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
  dj x k y j h h' ne := by
    rcases sta h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases sta h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [z1, z2, z3] <;> omega
  fw x k h e := by
    rcases sta h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd e (by dk)
  clr k z h1 h2 := by
    simp only [G] at h1 h2
    cases e : bitAt M (G.base k) G.pb z with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨p, hp, q⟩ := nzb (show (M (G.base k + (z - 0x2000000400) / 16 / 8)).toNat.testBit ((z - 0x2000000400) / 16 % 8) = true from e)
      have hb : G.base k = 0x2071071000 ∨ G.base k = 0x2072055000 := by cases k; exact .inl rfl; exact .inr rfl
      have := wsb p hp; omega
  hi := by dk
  room := .inl (by dk)
  lt := by dk
  cls _ _ _ _ _ _ _ _ _ _ := trivial

/-! ## Which the roots are -/

theorem dL {c : Nat} (h : C.D c) : c ∈ dl := by
  rcases h with ⟨i, rfl, h2⟩ | h | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have e : C0.st = sp := by dk
    rw [e] at h2 ⊢
    have h2 : sp + 8 * i < 0x7FFC736FC140 := h2
    have : i < 40 := by unfold sp at h2; omega
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr this, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · rw [show C0.xn = 1 by dk] at hi
    cases Nat.lt_one_iff.mp hi; dk
  · rw [show C0.hn = 1 by dk] at hi
    cases Nat.lt_one_iff.mp hi; dk
theorem dst {i : Nat} (h : i < 40) : C.D (sp + 8 * i) := .inl ⟨i, by rw [show C0.st = sp by dk], by show sp + 8 * i < 0x7FFC736FC140; unfold sp; omega⟩

theorem klr : ∀ p ∈ kl, (p.1 + p.2 ≤ 0x2000000400 ∨ 0x2073100000 ≤ p.1) ∧ p.1 + p.2 < 2 ^ 63 ∧ (p.1 + p.2 ≤ sp - 16 ∨ sp ≤ p.1) := by dk
theorem dlr : ∀ c ∈ dl, c % 8 = 0 ∧ (c + 8 ≤ 0x2000000400 ∨ 0x2073100000 ≤ c) ∧ c + 8 < 2 ^ 63 ∧ (c + 8 ≤ sp - 16 ∨ sp ≤ c) := by dk
theorem dkl : ∀ c ∈ dl, ∀ p ∈ kl, c + 8 ≤ p.1 ∨ p.1 + p.2 ≤ c := by dk
theorem out {a : Nat} (h : a < 0x2000000400 ∨ 0x2073100000 ≤ a) : ¬ G.H a ∧ ¬ G.In a := by
  constructor <;> intro q
  · simp only [Geo.H, G] at q; omega
  · simp only [Bm.In, Bm.len, G] at q; omega

/-! ## What the theorem asks -/

theorem ar0 : arW M = UInt64.ofNat (daN + 0x13080) := by dk
theorem da_le : daN ≤ 0x30000000 := by dk
theorem ari : ∀ i : Nat, i < 16 → (arW M + i.toUInt64).toNat = daN + 0x13080 + i := by rw [ar0]; dk

theorem stk : G.Stk M sp where
  fit := by dk
  lt := by dk
  heap y h := by
    unfold SB sp at h
    have o := out (a := y) (by omega)
    exact ⟨o.1, o.2, by unfold Low; omega⟩
  arw i hi := by have := da_le; rw [ari i hi]; unfold SB sp; omega

theorem at_ : G.At M where
  ar := by rw [ite_eq_left (by dk)]; rfl
  arw i hi := by rw [ari i hi]; have := da_le; exact out (.inl (by omega))

theorem cok : C.Ok where
  ok := ok
  wf := wf
  stk := stk
  kp a h := by
    obtain ⟨p, hp, h1, h2⟩ := h
    have := klr p hp
    have o := out (a := a) (by omega)
    exact ⟨o.1, o.2, fun q => by have q : sp - 16 ≤ a ∧ a < sp := q; omega⟩
  rt c h := by
    have h := dL h
    have := dlr c h
    refine ⟨this.1, by omega, fun i hi => ?_⟩
    have o := out (a := c + i) (by omega)
    exact ⟨o.1, o.2, fun ⟨p, hp, q⟩ => by have := dkl c h p hp; omega, fun q => by have q : sp - 16 ≤ c + i ∧ c + i < sp := q; omega⟩
  k1 := kw (by dk)
  k2 := .inl (kw (by dk))
  k3 i hi := by
    show C.K (arW M + i.toUInt64).toNat
    rw [ari i hi]; exact ⟨(daN + 0x13080, 16), by dk, by omega, by omega⟩
  lv _ _ _ _ _ := trivial

/-- Which block the space's is. -/
theorem lk : C.Look M := by
  by_cases h : Md.th
  · exact .inr ⟨by revert h; dk, by revert h; dk, by revert h; dk, by revert h; dk, by dk⟩
  · exact .inl ⟨by revert h; dk, by revert h; dk, by revert h; dk⟩
theorem kth : C.rb ≠ 0x10000040 → ∀ j, j < 3 → ∃ p ∈ kl, p.1 ≤ (C.xa j).toNat ∧ (C.xa j).toNat + 8 ≤ p.1 + p.2 := by dk
theorem gate1 : C.rb = 0x10000040 → readZ C.M0 0x10000FF8 4 = 0 := by dk
/-- Who calls. -/
theorem who : C.Who m := by
  by_cases h : Md.th
  · exact .inr ⟨⟨by revert h; dk, by revert h; dk, by revert h; dk, by revert h; dk, by dk⟩, by revert h; dk, by revert h; dk, by revert h; dk, by revert h; dk, by dk, by unfold Ap; dk⟩
  · exact .inl ⟨⟨by revert h; dk, by revert h; dk, by revert h; dk⟩, by revert h; dk⟩

theorem all : C.All where
  ok := cok
  look := lk
  kg i hi := by
    have := kw (a := 0x10000FF8) (by dk) i (by omega); exact this
  kr := kw (by dk)
  kt e j hj := kw (kth (fun q => e.gate (gate1 q)) j hj)
  ks := kw (by dk)
  kz := .inr ⟨dst (i := 2) (by dk), id⟩
  dx _ h := ⟨.inr (.inl h), id⟩
  z0 := by dk
  nw _ := id
  kx := kw (by dk)
  kd _ := kw (by dk)
  kc _ := kw (by dk)
  ke _ := kw (by dk)
  ko := kw (by dk)
  old _ := by dk
  rt _ := Iff.rfl

theorem loc : C.Loc := ⟨by dk, by unfold Ap; dk⟩
theorem eas : ∀ i, i < 52 → (C.ea i).toNat + 8 ≤ 0x2000000400 ∨ 0x2073100000 ≤ (C.ea i).toNat := by dk

theorem fin_ : C.Fin where
  loc := loc
  off i hi y h := by have := eas i hi; unfold Bw at h; exact (out (by omega)).2
  kw i h1 h2 h3 := kw ((by dk : ∀ i, i < 52 → 29 ≤ i → i ≠ 50 → ∃ p ∈ kl, p.1 ≤ (C.ea i).toNat ∧ (C.ea i).toNat + 8 ≤ p.1 + p.2) i h2 h1 h3)
  col := by dk
  od _ := by dk
  c88 _ := by dk
  c := by dk
  sz := by dk
  te := by dk
  cv := by dk
  b7 := by dk

theorem pg : C.Pg where
  fr i hi := by
    have : ∀ i, i < 28 → ∃ j, j < 40 ∧ (C.ea i).toNat = sp + 8 * j := by dk
    obtain ⟨j, h1, h2⟩ := this i hi
    rw [h2]; exact ⟨dst h1, id⟩
  al := by dk

theorem ent : Ent C m 1000 where
  loc := loc
  em := by
    refine ⟨fun a h => ?_, by dk⟩
    show mm (nw ++ ws) a = mm ws a
    unfold mm
    rw [List.find?_append, show nw.find? (fun p => decide (p.1 ≤ a ∧ a < p.1 + 8)) = none from List.find?_eq_none.mpr fun p hp q => ?_]
    · rfl
    · have q := of_decide_eq_true q
      obtain ⟨i, h1, h2⟩ := (by dk : ∀ p ∈ nw, ∃ i, i < 40 ∧ (C.ea i).toNat = p.1) p hp
      exact h i h1 (by unfold Bw; omega)
  sp := rfl
  lt := by dk
  x18 := rfl
  fx := rfl
  who := who
  cnt := by dk
  sn := by dk
  ft := by dk
  old _ := by dk
  lo := by dk
  ts := by dk
  hi := by dk
  te := by dk
  sb := by dk
  pb := by dk
  b := by dk
  c := by dk
  own := by dk

end A64proof.Gcr.Use
