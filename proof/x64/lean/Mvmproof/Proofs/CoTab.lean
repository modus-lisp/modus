import Mvmproof.Proofs.CoWords

/-!
# The collector's table after a switch

The entry of the one that leaves has its window and no region; that of the one entered is free.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof

variable {G : Gc} {p : Gp} {x y v sp bp ip : UInt64} {M : Nat → UInt8}

theorem left_wn (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G p.c2) (hx : IdOk x) (hy : IdOk y) (hn : y ≠ x) :
    readZ (left G p x y v sp bp ip M) (shrW (G.scan x + 48) 1) 8 = shrW (G.dlt x) 1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := cpAt hc hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have x2 := hx.2; have y2 := hy.2; have c3 := hc.2.2; have ne := id_ne hx hy hn
  refine wrs_set (l := (trA G p x y v sp bp ip).take 8) (l' := (trA G p x y v sp bp ip).drop 9 ++ trB G y) ?_
  simp only [trA, trB, List.drop, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨a12.dj a11 (by omega), a8.dj a11 (by omega),
    hf.at c3 (by simp) a11 (by omega), hf.at c3 (by simp) a11 (by omega), hf.at c3 (by simp) a11 (by omega), a7.dj a11 (by omega), b8.dj a11 (by omega), hf.at c3 (by simp) a11 (by omega)⟩
theorem left_rg (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G p.c2) (hx : IdOk x) (hy : IdOk y) (hn : y ≠ x) :
    readZ (left G p x y v sp bp ip M) (shrW (G.scan x + 64) 1) 8 = 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := cpAt hc hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have x2 := hx.2; have y2 := hy.2; have c3 := hc.2.2; have ne := id_ne hx hy hn
  refine wrs_set (l := (trA G p x y v sp bp ip).take 9) (l' := (trA G p x y v sp bp ip).drop 10 ++ trB G y) ?_
  simp only [trA, trB, List.drop, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨a8.dj a12 (by omega),
    hf.at c3 (by simp) a12 (by omega), hf.at c3 (by simp) a12 (by omega), hf.at c3 (by simp) a12 (by omega), a7.dj a12 (by omega), b8.dj a12 (by omega), hf.at c3 (by simp) a12 (by omega)⟩
/-- The entry of the one entered is free. -/
theorem trB_fl (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) {c2 : UInt64} (hf : Clr G c2) (hy : IdOk y) : readZ (wrs (trB G y) M) (shrW (G.scan y) 1) 8 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, b8, -⟩ := cpAt hc hy
  have y2 := hy.2; have c3 := hc.2.2
  refine wrs_set (l := (trB G y).take 4) (l' := (trB G y).drop 5) ?_
  simp only [trB, List.drop, List.mem_singleton, forall_eq]
  exact hf.at c3 (by simp) b8 (by omega)
theorem left_fl0 (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G p.c2) (hy : IdOk y) : readZ (left G p x y v sp bp ip M) (shrW (G.scan y) 1) 8 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, b8, -⟩ := cpAt hc hy
  have y2 := hy.2; have c3 := hc.2.2
  refine wrs_set (l := trA G p x y v sp bp ip ++ (trB G y).take 4) (l' := (trB G y).drop 5) ?_
  simp only [trB, List.drop, List.mem_singleton, forall_eq]
  exact hf.at c3 (by simp) b8 (by omega)
end Mvmproof.Co
