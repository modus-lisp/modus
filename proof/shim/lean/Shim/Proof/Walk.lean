import Shim.Proof.Mem

/-!
# The page tables walk to the identity

Stage 0's (`Stage0.Tables`, at 0x800000), until the shim's CR3; the shim's (`ShimTables`, at 0x10000), after.  The first three
lemmas are stage 0's proof's (`Stage0/Proofs/Memory.lean`), which this library does not import.
-/

namespace Shim.Proof
open Shim Snpfw Stage0

set_option autoImplicit false

/-- The shim's tables: a PML4 entry, four PDPT entries, 2048 entries of 2 MB, all with the C-bit but the two shared regions'. -/
structure ShimTables (cpos : Nat) (m : UInt64 → UInt8) : Prop where
  l4 : word m 0x10000 = 0x11023 + 2 ^ cpos
  l3 : ∀ i < 4, word m (0x11000 + 8 * i) = 0x12023 + 0x1000 * i + 2 ^ cpos
  l2 : ∀ k < 2048, word m (0x12000 + 8 * k) = 0xE3 + 0x200000 * k + if SharedRegion (0x200000 * k) then 0 else 2 ^ cpos

/-- What `walk` takes from an entry with the C-bit: the address, the bit, the flags. -/
theorem entry_c {cpos l : Nat} (h1 : 32 ≤ cpos) (hl : l < 2 ^ 32) :
    (l + 2 ^ cpos) % 2 ^ cpos = l ∧ ((l + 2 ^ cpos) / 2 ^ cpos % 2 == 1) = true ∧ (plain cpos (l + 2 ^ cpos) ↔ l % 32 = 3) ∧ (l + 2 ^ cpos) / 128 % 2 = l / 128 % 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, cpos = 32 + d := ⟨cpos - 32, by omega⟩
  have hp : 0 < 2 ^ d := Nat.pow_pos (by decide)
  have e : 2 ^ (32 + d) = 4294967296 * 2 ^ d := Nat.pow_add 2 32 d
  have hlt : l < 2 ^ (32 + d) := by rw [e]; omega
  refine ⟨by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt], ?_, ?_, by rw [e]; omega⟩
  · rw [Nat.add_div_right _ (by omega), Nat.div_eq_of_lt hlt]; rfl
  · unfold plain; rw [Nat.pow_succ, e]; omega

theorem entry_s {cpos l : Nat} (h1 : 32 ≤ cpos) (hl : l < 2 ^ 32) :
    l % 2 ^ cpos = l ∧ (l / 2 ^ cpos % 2 == 1) = false ∧ (plain cpos l ↔ l % 32 = 3) := by
  have : 2 ^ 32 ≤ 2 ^ cpos := Nat.pow_le_pow_right (by decide) h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]; exact ⟨rfl, rfl, by unfold plain; rw [Nat.pow_succ]; omega⟩

set_option maxRecDepth 16384 in
theorem walk_stage0 {cpos : Nat} {m : UInt64 → UInt8} (h1 : 32 ≤ cpos) (t : Stage0.Tables cpos m) {va : Nat} (hv : va < 2 ^ 32) :
    walk cpos m 0x800000 va = some (va, !decide (0x600000 ≤ va ∧ va < 0x800000)) := by
  have c0 : (0x800000 : UInt32).toNat / 4096 * 4096 + 8 * (va / 2 ^ 39 % 512) = 0x800000 := by
    have : (0x800000 : UInt32).toNat = 0x800000 := rfl
    omega
  have hi : va / 2 ^ 30 % 512 < 4 := by omega
  have hk : va / 2 ^ 21 < 2048 := by omega
  obtain ⟨a, -, c, d⟩ := entry_c (l := 0x801023) h1 (by omega)
  obtain ⟨a', -, c', d'⟩ := entry_c (l := 0x802023 + 0x1000 * (va / 2 ^ 30 % 512)) h1 (by omega)
  have c1 : 0x801023 / 4096 * 4096 + 8 * (va / 2 ^ 30 % 512) = 0x801000 + 8 * (va / 2 ^ 30 % 512) := by omega
  have c2 : (0x802023 + 0x1000 * (va / 2 ^ 30 % 512)) / 4096 * 4096 + 8 * (va / 2 ^ 21 % 512) = 0x802000 + 8 * (va / 2 ^ 21) := by omega
  have f0 : ¬ 0x801023 / 128 % 2 = 1 := by omega
  have f1 : 0x801023 % 32 = 3 := by omega
  have f2 : (0x802023 + 0x1000 * (va / 2 ^ 30 % 512)) % 32 = 3 := by omega
  have f3 : ¬ (0x802023 + 0x1000 * (va / 2 ^ 30 % 512)) / 128 % 2 = 1 := by omega
  have f4 : (0xE3 + 0x200000 * (va / 2 ^ 21)) % 32 = 3 := by omega
  have f5 : (0xE3 + 0x200000 * (va / 2 ^ 21)) / 128 % 2 = 1 := by omega
  have f6 : (0xE3 + 0x200000 * (va / 2 ^ 21)) / 4096 * 4096 % 2 ^ 21 = 0 := by omega
  have f7 : (0xE3 + 0x200000 * (va / 2 ^ 21)) / 4096 * 4096 + va % 2 ^ 21 = va := by omega
  have hl : 0xE3 + 0x200000 * (va / 2 ^ 21) < 2 ^ 32 := by omega
  have t3 := t.l3 _ hi
  have t2 := t.l2 _ hk
  unfold walk
  simp only [c0, t.l4, a, c, d, c1, f0, f1, t3, a', c', d', c2, f2, f3, ite_false, not_true_eq_false, or_false]
  by_cases h3 : va / 2 ^ 21 = 3
  · obtain ⟨p, q, r⟩ := entry_s h1 hl
    rw [ite_eq_left h3, Nat.add_zero] at t2
    have g : (0x600000 ≤ va ∧ va < 0x800000) := by omega
    simp only [t2, p, q, r, f4, f5, f6, f7, ite_false, ite_true, not_true_eq_false, decide_eq_true g, Bool.not_true]
  · obtain ⟨p, q, r, s⟩ := entry_c h1 hl
    rw [ite_eq_right h3] at t2
    have g : ¬ (0x600000 ≤ va ∧ va < 0x800000) := by omega
    simp only [t2, p, q, r, s, f4, f5, f6, f7, ite_false, ite_true, not_true_eq_false, decide_eq_false g, Bool.not_false]


set_option maxRecDepth 16384 in
theorem walk_shim {cpos : Nat} {m : UInt64 → UInt8} (h1 : 32 ≤ cpos) (t : ShimTables cpos m) {va : Nat} (hv : va < 2 ^ 32) :
    walk cpos m 0x10000 va = some (va, !decide (SharedRegion va)) := by
  have c0 : (0x10000 : UInt32).toNat / 4096 * 4096 + 8 * (va / 2 ^ 39 % 512) = 0x10000 := by
    have : (0x10000 : UInt32).toNat = 0x10000 := rfl
    omega
  have hi : va / 2 ^ 30 % 512 < 4 := by omega
  have hk : va / 2 ^ 21 < 2048 := by omega
  obtain ⟨a, -, c, d⟩ := entry_c (l := 0x11023) h1 (by omega)
  obtain ⟨a', -, c', d'⟩ := entry_c (l := 0x12023 + 0x1000 * (va / 2 ^ 30 % 512)) h1 (by omega)
  have c1 : 0x11023 / 4096 * 4096 + 8 * (va / 2 ^ 30 % 512) = 0x11000 + 8 * (va / 2 ^ 30 % 512) := by omega
  have c2 : (0x12023 + 0x1000 * (va / 2 ^ 30 % 512)) / 4096 * 4096 + 8 * (va / 2 ^ 21 % 512) = 0x12000 + 8 * (va / 2 ^ 21) := by omega
  have f0 : ¬ 0x11023 / 128 % 2 = 1 := by omega
  have f1 : 0x11023 % 32 = 3 := by omega
  have f2 : (0x12023 + 0x1000 * (va / 2 ^ 30 % 512)) % 32 = 3 := by omega
  have f3 : ¬ (0x12023 + 0x1000 * (va / 2 ^ 30 % 512)) / 128 % 2 = 1 := by omega
  have f4 : (0xE3 + 0x200000 * (va / 2 ^ 21)) % 32 = 3 := by omega
  have f5 : (0xE3 + 0x200000 * (va / 2 ^ 21)) / 128 % 2 = 1 := by omega
  have f6 : (0xE3 + 0x200000 * (va / 2 ^ 21)) / 4096 * 4096 % 2 ^ 21 = 0 := by omega
  have f7 : (0xE3 + 0x200000 * (va / 2 ^ 21)) / 4096 * 4096 + va % 2 ^ 21 = va := by omega
  have hl : 0xE3 + 0x200000 * (va / 2 ^ 21) < 2 ^ 32 := by omega
  have t3 := t.l3 _ hi
  have t2 := t.l2 _ hk
  unfold walk
  simp only [c0, t.l4, a, c, d, c1, f0, f1, t3, a', c', d', c2, f2, f3, ite_false, not_true_eq_false, or_false]
  by_cases h3 : SharedRegion (0x200000 * (va / 2 ^ 21))
  · obtain ⟨p, q, r⟩ := entry_s h1 hl
    rw [if_pos h3, Nat.add_zero] at t2
    have g : SharedRegion va := by unfold SharedRegion ramEnd at *; omega
    simp only [t2, p, q, r, f4, f5, f6, f7, ite_false, ite_true, not_true_eq_false, decide_eq_true g, Bool.not_true]
  · obtain ⟨p, q, r, s⟩ := entry_c h1 hl
    rw [if_neg h3] at t2
    have g : ¬ SharedRegion va := by unfold SharedRegion ramEnd at *; omega
    simp only [t2, p, q, r, s, f4, f5, f6, f7, ite_false, ite_true, not_true_eq_false, decide_eq_false g, Bool.not_false]


/-- Eight bytes that are those of `v`, read as a word. -/
theorem word_wb {m : UInt64 → UInt8} {a v : Nat} (hv : v < 2 ^ 64) (h : ∀ i < 8, m (.ofNat (a + i)) = wb v i) :
    word m a = v := by
  unfold word
  simp only [List.range, List.range.loop, List.foldr, h _ (by decide : 0 < 8), h _ (by decide : 1 < 8), h _ (by decide : 2 < 8),
    h _ (by decide : 3 < 8), h _ (by decide : 4 < 8), h _ (by decide : 5 < 8), h _ (by decide : 6 < 8), h _ (by decide : 7 < 8),
    wb, UInt8.toNat_ofNat']
  omega

end Shim.Proof
