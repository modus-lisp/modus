import A64proof.Proofs.CollExBase

/-!
# The example's memory is as `coll_call` asks
-/
namespace A64proof.Gcr.Use
open Mvmproof A64proof A64proof.Gcr
attribute [local instance] anyLoc

theorem ok : G.Ok where
  bm := ⟨by decide, by decide, by decide, by decide⟩
  cov y h := by simp only [Geo.H, G] at h ⊢; omega
  heap y h := by simp only [Geo.H, Low, Bm.In, Bm.len, G] at h ⊢; omega
  low y h := by simp only [Low, Bm.In, Bm.len, G] at h ⊢; omega
  ft := by decide
  fl := by decide
  tl := by decide
  al := by decide
  ne := by decide
  lim := by decide

theorem kw {a : UInt64} (h : ∃ p ∈ kl, p.1 ≤ a.toNat ∧ a.toNat + 8 ≤ p.1 + p.2) : C.Kw a := by
  obtain ⟨p, hp, h1, h2⟩ := h
  have := (by decide : ∀ p ∈ kl, p.1 + p.2 < 2 ^ 63) p hp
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
theorem wsb : ∀ p ∈ nw ++ ws, p.1 + 8 ≤ 0x2071071000 ∨ 0x2073000000 + 0x100000 ≤ p.1 ∨ p.1 = 0x2071071018 ∨ p.1 = 0x2072055018 := by decide +kernel

theorem sta {x : Nat} {k : Bool} (h : Sta G M x k) : (x = 0x2000001000 ∧ k = true) ∨ (x = 0x2000001010 ∧ k = false) ∨ (x = 0x2000001030 ∧ k = false) := by
  have src : 0x2000000400 ≤ x ∧ x < 0x2071000000 := by
    have := h.src; unfold Geo.F at this; simp only [G] at this; omega
  have al := h.al
  have s : (M (0x2071071000 + (x - 0x2000000400) / 16 / 8)).toNat.testBit ((x - 0x2000000400) / 16 % 8) = true := h.start
  have e : 0x2071071018 ≤ 0x2071071000 + (x - 0x2000000400) / 16 / 8 ∧ 0x2071071000 + (x - 0x2000000400) / 16 / 8 < 0x2071071020 := by
    obtain ⟨p, hp, q⟩ := nzb s
    have := wsb p hp; omega
  have t : ∀ j, j < 8 → ∀ b, b < 8 → (M (0x2071071018 + j)).toNat.testBit b = true → j = 0 ∧ (b = 0 ∨ b = 1 ∨ b = 3) := by decide +kernel
  have := t ((x - 0x2000000400) / 16 / 8 - 0x18) (by omega) ((x - 0x2000000400) / 16 % 8) (by omega) (by rw [show 0x2071071018 + ((x - 0x2000000400) / 16 / 8 - 0x18) = 0x2071071000 + (x - 0x2000000400) / 16 / 8 by omega]; exact s)
  have hx : x = 0x2000001000 ∨ x = 0x2000001010 ∨ x = 0x2000001030 := by omega
  have hk := h.kind
  rcases hx with rfl | rfl | rfl
  · exact .inl ⟨rfl, hk.symm.trans (by decide +kernel)⟩
  · exact .inr (.inl ⟨rfl, hk.symm.trans (by decide +kernel)⟩)
  · exact .inr (.inr ⟨rfl, hk.symm.trans (by decide +kernel)⟩)

theorem z1 : szs M 0x2000001000 true = 16 := by decide +kernel
theorem z2 : szs M 0x2000001010 false = 32 := by decide +kernel
theorem z3 : szs M 0x2000001030 false = 32 := by decide +kernel

theorem wf : Wf G M 0x2000001050 where
  obj x k h := by
    rcases sta h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [z1]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
    · rw [z2]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
    · rw [z3]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
  dj x k y j h h' ne := by
    rcases sta h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases sta h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [z1, z2, z3] <;> omega
  fw x k h e := by
    rcases sta h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd e (by decide +kernel)
  clr k z h1 h2 := by
    simp only [G] at h1 h2
    cases e : bitAt M (G.base k) G.pb z with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨p, hp, q⟩ := nzb (show (M (G.base k + (z - 0x2000000400) / 16 / 8)).toNat.testBit ((z - 0x2000000400) / 16 % 8) = true from e)
      have hb : G.base k = 0x2071071000 ∨ G.base k = 0x2072055000 := by cases k; exact .inl rfl; exact .inr rfl
      have := wsb p hp; omega
  hi := by decide
  room := by decide
  lt := by decide

/-! ## Which the roots are -/

theorem dL {c : Nat} (h : C.D c) : c ∈ dl := by
  rcases h with ⟨i, rfl, h2⟩ | h | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have e : C0.st = sp := by decide +kernel
    rw [e] at h2 ⊢
    have h2 : sp + 8 * i < 0x7FFC736FC140 := h2
    have : i < 40 := by unfold sp at h2; omega
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr this, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · rw [show C0.xn = 1 by decide +kernel] at hi
    cases Nat.lt_one_iff.mp hi; decide +kernel
  · rw [show C0.hn = 1 by decide +kernel] at hi
    cases Nat.lt_one_iff.mp hi; decide +kernel
theorem dst {i : Nat} (h : i < 40) : C.D (sp + 8 * i) := .inl ⟨i, by rw [show C0.st = sp by decide +kernel], by show sp + 8 * i < 0x7FFC736FC140; unfold sp; omega⟩

theorem klr : ∀ p ∈ kl, (p.1 + p.2 ≤ 0x2000000400 ∨ 0x2073100000 ≤ p.1) ∧ p.1 + p.2 < 2 ^ 63 ∧ (p.1 + p.2 ≤ sp - 16 ∨ sp ≤ p.1) := by decide +kernel
theorem dlr : ∀ c ∈ dl, c % 8 = 0 ∧ (c + 8 ≤ 0x2000000400 ∨ 0x2073100000 ≤ c) ∧ c + 8 < 2 ^ 63 ∧ (c + 8 ≤ sp - 16 ∨ sp ≤ c) := by decide +kernel
theorem dkl : ∀ c ∈ dl, ∀ p ∈ kl, c + 8 ≤ p.1 ∨ p.1 + p.2 ≤ c := by decide +kernel
theorem out {a : Nat} (h : a < 0x2000000400 ∨ 0x2073100000 ≤ a) : ¬ G.H a ∧ ¬ G.In a := by
  constructor <;> intro q
  · simp only [Geo.H, G] at q; omega
  · simp only [Bm.In, Bm.len, G] at q; omega

/-! ## What the theorem asks -/

theorem ar0 : arW M = 0x13080 := by decide +kernel
theorem ari : ∀ i : Nat, i < 16 → (arW M + i.toUInt64).toNat = 0x13080 + i := by rw [ar0]; decide

theorem stk : G.Stk M sp where
  fit := by decide
  lt := by decide
  heap y h := by
    unfold SB sp at h
    have o := out (a := y) (by omega)
    exact ⟨o.1, o.2, by unfold Low; omega⟩
  arw i hi := by rw [ari i hi]; unfold SB sp; omega

theorem at_ : G.At M where
  ar := by rw [ite_eq_left (by decide +kernel)]; rfl
  arw i hi := by rw [ari i hi]; exact out (.inl (by omega))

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
  k1 := kw (by decide +kernel)
  k2 := kw (by decide +kernel)
  k3 i hi := by
    show C.K (arW M + i.toUInt64).toNat
    rw [ari i hi]; exact ⟨(0x13080, 16), by decide, by omega, by omega⟩

theorem all : C.All where
  ok := cok
  gate := by decide +kernel
  kg i hi := by
    have := kw (a := 0x10000FF8) (by decide +kernel) i (by omega); exact this
  kr := kw (by decide +kernel)
  ks := kw (by decide +kernel)
  kz := .inr (dst (i := 2) (by decide))
  z0 := by decide +kernel
  kx := kw (by decide +kernel)
  kd _ := kw (by decide +kernel)
  kc _ := kw (by decide +kernel)
  ke _ := kw (by decide +kernel)
  ko := kw (by decide +kernel)
  old := by decide +kernel
  rt _ := Iff.rfl

theorem loc : C.Loc := ⟨by decide +kernel, by unfold Ap; decide +kernel⟩
theorem eas : ∀ i, i < 52 → (C.ea i).toNat + 8 ≤ 0x2000000400 ∨ 0x2073100000 ≤ (C.ea i).toNat := by decide +kernel

theorem fin_ : C.Fin where
  loc := loc
  off i hi y h := by have := eas i hi; unfold Bw at h; exact (out (by omega)).2
  kw i h1 h2 h3 := kw ((by decide +kernel : ∀ i, i < 52 → 29 ≤ i → i ≠ 50 → ∃ p ∈ kl, p.1 ≤ (C.ea i).toNat ∧ (C.ea i).toNat + 8 ≤ p.1 + p.2) i h2 h1 h3)
  col := by decide +kernel
  reg := by decide +kernel
  od := by decide +kernel
  c88 := by decide +kernel
  c := by decide +kernel
  sz := by decide
  te := by decide
  cv := by decide
  b7 := by decide

theorem pg : C.Pg where
  fr i hi := by
    have : ∀ i, i < 28 → ∃ j, j < 40 ∧ (C.ea i).toNat = sp + 8 * j := by decide +kernel
    obtain ⟨j, h1, h2⟩ := this i hi
    rw [h2]; exact dst h1
  al := by decide

theorem ent : Ent C m 1000 where
  loc := loc
  em := by
    refine ⟨fun a h => ?_, by decide +kernel⟩
    show mm (nw ++ ws) a = mm ws a
    unfold mm
    rw [List.find?_append, show nw.find? (fun p => decide (p.1 ≤ a ∧ a < p.1 + 8)) = none from List.find?_eq_none.mpr fun p hp q => ?_]
    · rfl
    · have q := of_decide_eq_true q
      obtain ⟨i, h1, h2⟩ := (by decide +kernel : ∀ p ∈ nw, ∃ i, i < 40 ∧ (C.ea i).toNat = p.1) p hp
      exact h i h1 (by unfold Bw; omega)
  sp := rfl
  lt := by decide
  x18 := rfl
  fx := rfl
  da := by decide +kernel
  cnt := by decide +kernel
  sn := by decide +kernel
  gate := by decide +kernel
  reg := by decide +kernel
  ft := by decide +kernel
  old := by decide +kernel
  lo := by decide +kernel
  ts := by decide +kernel
  hi := by decide +kernel
  te := by decide +kernel
  sb := by decide +kernel
  pb := by decide +kernel
  b := by decide +kernel
  c := by decide +kernel

end A64proof.Gcr.Use
