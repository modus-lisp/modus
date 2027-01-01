import Shim.Statement

/-!
# The shim's page tables, as `walk` reads them

`Armed` says the bytes at 0x10000..0x16000 are `tableByte` and that the tables in force say what the model takes them to
(`Mapped`).  Here: the C-bit's place is between 32 and 63 (from `Mapped` alone), the tables then map as `Armed` needs whatever
the rest of memory holds (`walk_shim`), and so `Mapped` is kept by every change of memory outside the tables (`mapped_keep`).
(General lemmas about the model, meant for the shared library.)
-/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false

theorem word_def (m : UInt64 → UInt8) (a : Nat) : word m a = (m (.ofNat (a + 0))).toNat + 256 * ((m (.ofNat (a + 1))).toNat + 256 * ((m (.ofNat (a + 2))).toNat +
    256 * ((m (.ofNat (a + 3))).toNat + 256 * ((m (.ofNat (a + 4))).toNat + 256 * ((m (.ofNat (a + 5))).toNat + 256 * ((m (.ofNat (a + 6))).toNat +
    256 * ((m (.ofNat (a + 7))).toNat + 256 * 0))))))) := by
  simp [word, List.range, List.range.loop]

theorem word_lt (m : UInt64 → UInt8) (a : Nat) : word m a < 2 ^ 64 := by
  rw [word_def]
  have := fun x : UInt64 => (m x).toNat_lt
  have h0 := this (.ofNat (a + 0)); have h1 := this (.ofNat (a + 1)); have h2 := this (.ofNat (a + 2)); have h3 := this (.ofNat (a + 3))
  have h4 := this (.ofNat (a + 4)); have h5 := this (.ofNat (a + 5)); have h6 := this (.ofNat (a + 6)); have h7 := this (.ofNat (a + 7))
  omega

theorem word_congr {m m' : UInt64 → UInt8} {a : Nat} (h : ∀ i < 8, m (.ofNat (a + i)) = m' (.ofNat (a + i))) : word m a = word m' a := by
  rw [word_def, word_def]
  simp only [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide),
    h 7 (by decide)]

/-- The word whose bytes are those of `W`. -/
theorem word_of_bytes {m : UInt64 → UInt8} {a W : Nat} (h : ∀ i < 8, m (.ofNat (a + i)) = UInt8.ofNat (W / 256 ^ i)) :
    word m a = W % 2 ^ 64 := by
  rw [word_def]
  simp only [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide),
    h 7 (by decide), UInt8.toNat_ofNat', Nat.reducePow, Nat.pow_zero, Nat.div_one]
  omega

/-! ## What `walk` can answer -/

theorem walk_some {cpos : Nat} {m : UInt64 → UInt8} {cr3 : UInt32} {va p : Nat} {c : Bool} (h : walk cpos m cr3 va = some (p, c)) :
    p < 2 ^ cpos + 2 ^ 30 ∧ (c = true → cpos < 64) := by
  have hp : 0 < 2 ^ cpos := Nat.pow_pos (by decide)
  have big : ∀ e : Nat, e < 2 ^ 64 → (e / 2 ^ cpos % 2 == 1) = true → cpos < 64 := by
    intro e he hc
    apply Nat.lt_of_not_le; intro hn
    have : e < 2 ^ cpos := Nat.lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) hn)
    rw [Nat.div_eq_of_lt this] at hc; exact absurd hc (by decide)
  have ad : ∀ e : Nat, e % 2 ^ cpos / 4096 * 4096 < 2 ^ cpos := fun e =>
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) (Nat.mod_lt _ hp)
  have key : ∀ (e k : Nat), k ≤ 30 → p = e % 2 ^ cpos / 4096 * 4096 + va % 2 ^ k → c = (e / 2 ^ cpos % 2 == 1) → e < 2 ^ 64 →
      p < 2 ^ cpos + 2 ^ 30 ∧ (c = true → cpos < 64) := by
    intro e k hk hpe hce he
    have h1 := ad e; have h2 := Nat.mod_lt va (Nat.pow_pos (n := k) (show 0 < 2 by decide))
    have h3 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk
    exact ⟨by omega, fun hc => big e he (hce ▸ hc)⟩
  unfold walk at h
  dsimp only at h
  split at h; · exact absurd h (by simp)
  split at h; · exact absurd h (by simp)
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact key _ 30 (by decide) h.1.symm h.2.symm (word_lt _ _)
    · exact absurd h (by simp)
  split at h; · exact absurd h (by simp)
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact key _ 21 (by decide) h.1.symm h.2.symm (word_lt _ _)
    · exact absurd h (by simp)
  split at h; · exact absurd h (by simp)
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact key _ 12 (by decide) h.1.symm h.2.symm (word_lt _ _)

/-- `Mapped` bounds the C-bit's place: it maps the top of the low 4 GB (so 32 or more), and with the C-bit (so below 64). -/
theorem cpos_of {H : Hw} {s : S} (h : Armed H s) : 32 ≤ H.cpos ∧ H.cpos < 64 := by
  have h1 := h.mapped (.ofNat (2 ^ 32 - 1)) (by decide)
  have h0 := h.mapped 0 (by decide)
  have hs0 : s.st.shared 0 = false := by
    rw [Bool.eq_false_iff]; intro e; exact absurd ((h.shared 0).mp e) (by decide)
  rw [hs0] at h0
  have a := (walk_some h1).1
  have b := (walk_some h0).2 rfl
  refine ⟨?_, b⟩
  apply Nat.le_of_not_lt; intro hn
  have : 2 ^ H.cpos ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [UInt64.toNat_ofNat', Nat.reducePow, Nat.reduceSub, Nat.reduceMod] at a
  omega

/-! ## The shim's tables, entry by entry -/

theorem table_word {cpos : Nat} (hc : cpos < 64) {m : UInt64 → UInt8} (ht : ∀ x, 0x10000 ≤ x → x < 0x16000 → m (.ofNat x) = tableByte cpos x)
    {a : Nat} (h1 : 0x10000 ≤ a) (h2 : a + 8 ≤ 0x16000) (h3 : a % 8 = 0) : word m a = tableWord cpos a := by
  have hlt : tableWord cpos a < 2 ^ 64 := by
    have : 2 ^ cpos ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [tableWord]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  rw [word_of_bytes (W := tableWord cpos a), Nat.mod_eq_of_lt hlt]
  intro i hi
  rw [ht _ (by omega) (by omega), tableByte]
  rw [show (a + i) / 8 * 8 = a by omega, show (a + i) % 8 = i by omega]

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
/-- **The shim's tables map the low 4 GB onto itself, private but the two shared regions**, whatever else memory holds. -/
theorem walk_shim {cpos : Nat} (h1 : 32 ≤ cpos) (h2 : cpos < 64) {m : UInt64 → UInt8}
    (ht : ∀ x, 0x10000 ≤ x → x < 0x16000 → m (.ofNat x) = tableByte cpos x) {va : Nat} (hv : va < 2 ^ 32) :
    walk cpos m (.ofNat ((UInt64.ofNat (0x10000 + 2 ^ cpos)).toNat % 2 ^ cpos)) va = some (va, !decide (SharedRegion va)) := by
  have hpc : 2 ^ cpos ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hp32 : 2 ^ 32 ≤ 2 ^ cpos := Nat.pow_le_pow_right (by decide) h1
  have c0 : (UInt32.ofNat ((UInt64.ofNat (0x10000 + 2 ^ cpos)).toNat % 2 ^ cpos)).toNat / 4096 * 4096 + 8 * (va / 2 ^ 39 % 512) = 0x10000 := by
    have e1 : (0x10000 + 2 ^ cpos) % 2 ^ 64 = 0x10000 + 2 ^ cpos := Nat.mod_eq_of_lt (by omega)
    have e2 : 0x10000 % 2 ^ cpos = 0x10000 := Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_ofNat', e1, Nat.add_mod_right, e2, UInt32.toNat_ofNat']; omega
  have hi : va / 2 ^ 30 % 512 < 4 := by omega
  have hk : va / 2 ^ 21 < 2048 := by omega
  have w4 : word m 0x10000 = 0x11023 + 2 ^ cpos := by rw [table_word h2 ht (by decide) (by decide) (by decide)]; rfl
  have w3 : word m (0x11000 + 8 * (va / 2 ^ 30 % 512)) = 0x12023 + 0x1000 * (va / 2 ^ 30 % 512) + 2 ^ cpos := by
    rw [table_word h2 ht (by omega) (by omega) (by omega)]; unfold tableWord
    rw [if_neg (by omega), if_pos (by omega)]; congr 2; omega
  have w2 : word m (0x12000 + 8 * (va / 2 ^ 21)) = 0xE3 + 0x200000 * (va / 2 ^ 21) +
      (if SharedRegion (0x200000 * (va / 2 ^ 21)) then 0 else 2 ^ cpos) := by
    rw [table_word h2 ht (by omega) (by omega) (by omega)]; unfold tableWord
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp only [show (0x12000 + 8 * (va / 2 ^ 21) - 0x12000) / 8 = va / 2 ^ 21 by omega]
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
  have hsr : SharedRegion (0x200000 * (va / 2 ^ 21)) ↔ SharedRegion va := by unfold SharedRegion ramEnd; omega
  unfold walk
  simp only [c0, w4, a, c, d, c1, f0, f1, w3, a', c', d', c2, f2, f3, ite_false, not_true_eq_false, or_false]
  by_cases h3 : SharedRegion va
  · obtain ⟨p, q, r⟩ := entry_s h1 hl
    rw [if_pos (hsr.mpr h3), Nat.add_zero] at w2
    simp only [w2, p, q, r, f4, f5, f6, f7, ite_false, ite_true, not_true_eq_false, decide_eq_true h3, Bool.not_true]
  · obtain ⟨p, q, r, s⟩ := entry_c h1 hl
    rw [if_neg (fun e => h3 (hsr.mp e))] at w2
    simp only [w2, p, q, r, s, f4, f5, f6, f7, ite_false, ite_true, not_true_eq_false, decide_eq_false h3, Bool.not_false]

end Shim.Stop
