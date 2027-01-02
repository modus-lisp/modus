import A64proof.Proofs.ParkExBase

/-!
# A whole run in which another thread's cons moves, 2: the second thread's call

What is asked of a call of the collector by the second thread (`Cll.OkO`, `Cll.OkV`) can be had: `X1`, `okO`, `okV`; and `env1`, what its program sees.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoWt
open DemoAm (farw off_of byt apl apl_ok)
open DemoSt (at_n trC)
attribute [local instance] anyLoc

/-! ## What the program sees -/

/-- The second thread's window is at 0x200000, and its stack is its own. -/
def env1 : Env := { DemoSt.env with lo := 0x24F00000, hi := 0x25000010, T := fun x => Cfg x ∨ Hw 0x200000 x ∨ Hs 0x200000 x, fs := 0x200000 }
/-- The system's addresses are in these. -/
def TR1 : List (Nat × Nat) := DemoSt.TR.take 5 ++ [(0x10200180, 0x10200198), (0x10210000, 0x10210FF8), (0x1020FFF0, 0x1020FFF8), (0x10200C10, 0x10200C28)]
theorem trH {x : UInt64} (h : Hw 0x200000 x) : ∃ r ∈ [(0x10200180, 0x10200198), (0x10210000, 0x10210FF8)], r.1 ≤ x.toNat ∧ x.toNat < r.2 := by
  rcases h with h | h
  · exact ⟨(0x10200180, 0x10200198), by decide, at_n h (by decide)⟩
  · exact ⟨(0x10210000, 0x10210FF8), by decide, at_n h (by decide)⟩
theorem trS {x : UInt64} (h : Hs 0x200000 x) : ∃ r ∈ [(0x1020FFF0, 0x1020FFF8), (0x10200C10, 0x10200C28)], r.1 ≤ x.toNat ∧ x.toNat < r.2 := by
  rcases h with h | h
  · exact ⟨(0x1020FFF0, 0x1020FFF8), by decide, at_n h (by decide)⟩
  · exact ⟨(0x10200C10, 0x10200C28), by decide, at_n h (by decide)⟩
theorem trW {x : UInt64} (h : Hw 0x200000 x ∨ Hs 0x200000 x) : ∃ r ∈ TR1.drop 5, r.1 ≤ x.toNat ∧ x.toNat < r.2 := by
  rcases h with h | h
  · obtain ⟨r, a, b⟩ := trH h; exact ⟨r, (by decide : ∀ r ∈ [(0x10200180, 0x10200198), (0x10210000, 0x10210FF8)], r ∈ TR1.drop 5) r a, b⟩
  · obtain ⟨r, a, b⟩ := trS h; exact ⟨r, (by decide : ∀ r ∈ [(0x1020FFF0, 0x1020FFF8), (0x10200C10, 0x10200C28)], r ∈ TR1.drop 5) r a, b⟩
theorem trT {x : UInt64} (h : env1.T x) : ∃ r ∈ TR1, r.1 ≤ x.toNat ∧ x.toNat < r.2 :=
  h.elim (fun h => let ⟨r, a, b⟩ := trC h; ⟨r, (by decide : ∀ r ∈ DemoSt.TR.take 5, r ∈ TR1) r a, b⟩) fun h => let ⟨r, a, b⟩ := trW h; ⟨r, List.mem_of_mem_drop a, b⟩
theorem trF : ∀ r ∈ TR1, 0x10000000 ≤ r.1 ∧ r.2 ≤ 0x10211000 := by decide
theorem trA : ∀ r ∈ DemoSt.TR.take 5, ∀ q ∈ TR1.drop 5, r.2 ≤ q.1 ∨ q.2 ≤ r.1 := by decide
theorem env_ok : env1.Ok where
  hi := by decide
  cfg _ h := .inl h
  apart x h := by
    obtain ⟨r, hr, h⟩ := trT h
    have := trF r hr; exact .inl (show x.toNat < 0x24F00000 by omega)
  tab h := absurd (show tbl DemoSt.g = 0 by decide +kernel) h
  bitsT _ h := h.elim
  hT x h := ⟨.inr h, fun h' => by
    obtain ⟨r, hr, a⟩ := trC h'; obtain ⟨q, hq, b⟩ := trW h
    have := trA r hr q hq; omega⟩
  bits _ _ _ _ h := h.elim

/-! ## Who writes what -/

/-- All but the second one's stack. -/
def EL : List Lc := (List.range 3).map Lc.fix ++ (List.range 7).map Lc.sh ++ (List.range 2).map Lc.r0 ++ (List.range 16).flatMap (fun j => [.fi j 0, .fi j 1, .fi j 2, .fr j, .st j, .mi j 0, .mi j 1]) ++ (.sk 0 :: ((List.range 16).drop 2).map Lc.sk)
def DL : List Lc := (List.range 7).map Lc.sh ++ [.fr 1] ++ (0 :: (List.range 16).drop 2).flatMap (fun j => [.fr j, .st j, .mi j 0, .mi j 1, .sk j])
/-- With the words that all who collect use. -/
def DS : List (Nat × Nat) := DL.map L.iv ++ [(0x10000EE0, 0x10000EF0), (0x1000FF00, 0x1000FF30)]
theorem inE {y : Nat} (h : L.wE 1 y) : ∃ r ∈ EL.map L.iv, r.1 ≤ y ∧ y < r.2 := by
  obtain ⟨a, ha, n, h⟩ := h
  refine ⟨_, List.mem_map_of_mem ?_, Wl.has_iv h⟩
  cases a with
  | fix k => exact (by decide : ∀ k, k < 3 → Lc.fix k ∈ EL) k ha
  | fi j k => exact (by decide +kernel : ∀ j, j < 16 → ∀ k, k < 3 → Lc.fi j k ∈ EL) j ha.1 k ha.2
  | sh k => exact (by decide : ∀ k, k < 7 → Lc.sh k ∈ EL) k ha
  | r0 k => exact (by decide : ∀ k, k < 2 → Lc.r0 k ∈ EL) k ha
  | fr j => exact (by decide +kernel : ∀ k, k < 16 → Lc.fr k ∈ EL) j ha
  | st j => exact (by decide +kernel : ∀ k, k < 16 → Lc.st k ∈ EL) j ha
  | mi j k => exact (by decide +kernel : ∀ j, j < 16 → ∀ k, k < 2 → Lc.mi j k ∈ EL) j ha.1 k ha.2
  | sk j => exact (by decide +kernel : ∀ k, k < 16 → k ≠ 1 → Lc.sk k ∈ EL) j ha fun e => n (e ▸ rfl)
theorem inD0 {y : Nat} (h : L.wD 1 y) : ∃ r ∈ DL.map L.iv, r.1 ≤ y ∧ y < r.2 := by
  obtain ⟨j, p, a, hj, n, np, ha, w, h⟩ := h
  refine ⟨_, List.mem_map_of_mem ?_, Wl.has_iv h⟩
  cases a with
  | fix k => exact w.elim
  | fi j k => exact w.elim
  | sh k => exact (by decide : ∀ k, k < 7 → Lc.sh k ∈ DL) k ha
  | r0 k => exact absurd w.1 np
  | fr k => exact (by decide +kernel : ∀ k, k < 16 → Lc.fr k ∈ DL) k ha
  | st k => obtain rfl : k = j := w; exact (by decide +kernel : ∀ k, k < 16 → k ≠ 1 → Lc.st k ∈ DL) k ha n
  | mi k i => obtain rfl : k = j := w; exact (by decide +kernel : ∀ j, j < 16 → j ≠ 1 → ∀ k, k < 2 → Lc.mi j k ∈ DL) k hj n i ha.2
  | sk k => obtain rfl : k = j := w; exact (by decide +kernel : ∀ k, k < 16 → k ≠ 1 → Lc.sk k ∈ DL) k ha n
theorem inS {y : Nat} (h : L.wS 1 y) : ∃ r ∈ DS, r.1 ≤ y ∧ y < r.2 := by
  rcases h with h | h | h
  · obtain ⟨r, a, b⟩ := inD0 h; exact ⟨r, List.mem_append_left _ a, b⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), h⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h⟩
/-- None of the handshake's words is one of those. -/
theorem nsh {y : Nat} (h : L.wE 1 y) : ¬ Shd y := fun q => by
  obtain ⟨r, hr, a, b⟩ := inE h
  have := (by decide +kernel : ∀ r ∈ EL.map L.iv, (r.2 ≤ 0x10000EE0 ∨ 0x10000EF0 ≤ r.1) ∧ (r.2 ≤ 0x1000FF00 ∨ 0x1000FF30 ≤ r.1)) r hr
  unfold Shd at q; omega
theorem aps : Aps L (L.wS 1) (L.wE 1) 1 := aps_least fun _ => nsh

/-! ## The call -/

/-- The frame is below the function's; the second thread's CPU, its number and its region. -/
def C1 : Rcx := { DemoAm.C with code := code, base := 0x400000, A := 0x400404, sp := 0x24FFFDF0, z := (0x200000, DemoAm.mc.q), sb := 0x25000010, x18 := 0x10000000, rb := 0x26001000, cb := 0x21001000, cpu := 2, da := 0x23000000 }
/-- Where what the program sees is, from its SP at the call on. -/
def VL : List (Nat × Nat) := (0x24FFFF20, 0x25000010) :: TR1.take 7
theorem inV {y : Nat} (h : Vs env1 0x24FFFF20 y) : ∃ r ∈ VL, r.1 ≤ y ∧ y < r.2 := by
  rcases h with h | ⟨x, h | h, rfl⟩
  · exact ⟨_, List.mem_cons_self, h⟩
  · obtain ⟨r, a, b⟩ := trC h; exact ⟨r, List.mem_cons_of_mem _ ((by decide : ∀ r ∈ DemoSt.TR.take 5, r ∈ TR1.take 7) r a), b⟩
  · obtain ⟨r, a, b⟩ := trH h; exact ⟨r, List.mem_cons_of_mem _ ((by decide : ∀ r ∈ [(0x10200180, 0x10200198), (0x10210000, 0x10210FF8)], r ∈ TR1.take 7) r a), b⟩
def E1 (y : Nat) : Prop := L.wE 1 y ∨ Vs env1 0x24FFFF20 y
theorem inE1 {y : Nat} (h : E1 y) : ∃ r ∈ EL.map L.iv ++ VL, r.1 ≤ y ∧ y < r.2 := by
  rcases h with h | h
  · obtain ⟨r, a, b⟩ := inE h; exact ⟨r, List.mem_append_left _ a, b⟩
  · obtain ⟨r, a, b⟩ := inV h; exact ⟨r, List.mem_append_right _ a, b⟩
/-- What others write while the call is on: the words of the handshake that are theirs, and the first thread, when it gives the flag back, its region's words, and the one that says that it collects. -/
def DS1 : List (Nat × Nat) := (0x10000060, 0x10000080) :: (0x10005628, 0x10005630) :: DS
def D1 (y : Nat) : Prop := ∃ r ∈ DS1, r.1 ≤ y ∧ y < r.2
theorem inD1 {y : Nat} (h : D1 y) : ∃ r ∈ DS1, r.1 ≤ y ∧ y < r.2 := h
theorem wSD {y : Nat} (h : L.wS 1 y) : D1 y := by
  obtain ⟨r, a, b⟩ := inS h; exact ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a), b⟩
def X1 : Cll := ⟨C1, D1, E1⟩
theorem od : ∀ i, i < 28 → ∀ j : Nat, j < 8 → ¬ D1 (C1.ea i + j.toUInt64).toNat := fun i hi _ hj => off_of inD1 ((by decide +kernel : ∀ i, i < 28 → farw DS1 (C1.ea i) = true) i hi) hj
theorem un : ∀ i, i < 28 → ∀ j : Nat, j < 8 → ¬ E1 (C1.ea i + j.toUInt64).toNat := fun i hi _ hj => off_of inE1 ((by decide +kernel : ∀ i, i < 28 → farw (EL.map L.iv ++ VL) (C1.ea i) = true) i hi) hj
theorem loc1 : C1.Loc := ⟨by decide +kernel, by unfold Ap; decide +kernel⟩
/-- The handshake's piece at the entry. -/
theorem kok : (X1.kc 1 fun _ => 0).Cok := by
  obtain ⟨⟨a, b⟩, c, d⟩ := Sf.lies_on (C := X1.kc 1 fun _ => 0) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨⟨a, b, by decide, by decide +kernel, by unfold Ap; decide +kernel, by decide, by decide⟩, rfl, c, d⟩
theorem bak : C1.BakC := ⟨⟨⟨by decide, by decide, by decide +kernel, by decide, bak_dec⟩, by decide⟩, (coll.all C1 rfl rfl rfl).2.2.1.f⟩
/-- **What is asked of it can be had.** -/
theorem okO : X1.OkO L 1 where
  c0 := by decide
  c16 := by decide
  code := rfl
  base := rfl
  da := rfl
  tp := by decide +kernel
  cb := by decide +kernel
  cpu := by decide +kernel
  rb := by decide +kernel
  a := by decide +kernel
  b4 := ⟨256, by decide +kernel⟩
  lt := by decide +kernel
  lo := by decide +kernel
  hi := by decide +kernel
  top := by decide +kernel
  kk := kok
  ent := (coll.all C1 rfl rfl rfl).1
  bak := bak
  i1 := ⟨loc1, od, un, by unfold Ap; decide +kernel⟩
  i2 := @Rcx.I2.mk ⟨D1, E1, True⟩ C1 (by decide +kernel) (by unfold Ap; decide +kernel)
    (fun i hi _ hj => off_of inD1 ((by decide +kernel : ∀ i, i < 9 → farw DS1 (C1.i2 i) = true) i hi) hj)
    (fun i hi _ hj => off_of inE1 ((by decide +kernel : ∀ i, i < 2 → farw (EL.map L.iv ++ VL) (C1.i2 i) = true) i hi) hj) fun _ h => wSD (.inr h)
  i4 := @Rcx.I4.mk ⟨D1, E1, True⟩ C1 loc1 od (fun _ hj => un 16 (by decide) _ hj) (fun _ hj => off_of inD1 (by decide +kernel) hj) (by unfold Ap; decide +kernel)
  aps := ⟨fun a ha n y h => ⟨(aps.s a ha n y h).1.imp wSD .inl, (aps.s a ha n y h).2⟩, fun j hj n p a np ha w y h => wSD (aps.d j hj n p a np ha w y h), fun y h => wSD (aps.sh y h)⟩
  ex := ⟨0x10000FC8, .inl ⟨.sh 0, (by decide : 0 < 7), nofun, (by decide +kernel : (0x10000FC8 : Nat) ≤ 0x10000FC8 ∧ (0x10000FC8 : Nat) < 0x10000FC8 + 8)⟩⟩
  apk := by unfold Ap; decide +kernel
/-- **What the program sees is neither the others' to write nor the way's.** -/
theorem okV : X1.OkV 1 env1 where
  lo := by decide +kernel
  hi := by decide +kernel
  hh := by decide
  al := by decide +kernel
  nD y h := by
    have v := inV h
    refine ⟨fun q => apl_ok (by decide +kernel : apl VL DS1 = true) v (inD1 q), .inr h, fun q => ?_⟩
    obtain ⟨r, hr, a, b⟩ := v
    have := (by decide +kernel : ∀ r ∈ VL, (r.2 ≤ 0x10000EE0 ∨ 0x10000EF0 ≤ r.1) ∧ (r.2 ≤ 0x1000FF00 ∨ 0x1000FF30 ≤ r.1)) r hr
    unfold Shd at q; omega
  nk y h i hi wk n b := by
    obtain ⟨r, hr, a, c⟩ := inV h
    have f := (by decide +kernel : ∀ i, i < 26 → (i < 8 ∨ 14 ≤ i) → i ≠ 16 → farw VL ((X1.kc 1 fun _ => 0).w i) = true) i hi wk n
    obtain ⟨-, h2⟩ := Bool.and_eq_true_iff.mp f
    have := of_decide_eq_true (List.all_eq_true.mp h2 r hr); unfold Bw at b; omega
end DemoWt
end A64proof
