import Shim.Proof.Basic

/-!
# A2's library: the page tables in force, kept by stores outside them

Stage 0's tables (at 0x800000, in force until the shim's MOV CR3) and the shim's (at 0x10000, after it): what `Stage0.walk` makes
of each, from the words they hold (as stage 0's `walk_ok`), so that a store outside them keeps `Mapped`.
-/

namespace Shim.Proof.A2
open Shim Snpfw Stage0

set_option autoImplicit false

theorem word_congr {m m' : UInt64 → UInt8} {a : Nat} (h : ∀ i < 8, m' (.ofNat (a + i)) = m (.ofNat (a + i))) :
    word m' a = word m a := by
  simp only [word, List.range, List.range.loop, List.foldr]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide),
    h 7 (by decide)]

/-- The word of the bytes of `v`. -/
theorem word_of {m : UInt64 → UInt8} {a v : Nat} (hv : v < 2 ^ 64) (h : ∀ i < 8, m (.ofNat (a + i)) = .ofNat (v / 256 ^ i)) :
    word m a = v := by
  simp only [word, List.range, List.range.loop, List.foldr]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide),
    h 7 (by decide)]
  simp only [UInt8.toNat_ofNat', Nat.pow_zero, Nat.div_one]
  omega

/-- What `walk` takes from an entry with the C-bit: the address, the bit, the flags (stage 0's `entry_c`). -/
theorem entry_c {cpos l : Nat} (h1 : 32 ≤ cpos) (hl : l < 2 ^ 32) :
    (l + 2 ^ cpos) % 2 ^ cpos = l ∧ ((l + 2 ^ cpos) / 2 ^ cpos % 2 == 1) = true ∧ (plain cpos (l + 2 ^ cpos) ↔ l % 32 = 3) ∧
      (l + 2 ^ cpos) / 128 % 2 = l / 128 % 2 := by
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
/-- **Stage 0's tables** (stage 0's `walk_ok`). -/
theorem walk0 {cpos : Nat} {m : UInt64 → UInt8} (h1 : 32 ≤ cpos) (t : Stage0.Tables cpos m) {va : Nat} (hv : va < 2 ^ 32) :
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

theorem tables_congr {cpos : Nat} {m m' : UInt64 → UInt8} (t : Stage0.Tables cpos m)
    (h : ∀ x : UInt64, 0x800000 ≤ x.toNat → x.toNat < 0x806000 → m' x = m x) : Stage0.Tables cpos m' := by
  have e : ∀ a, 0x800000 ≤ a → a + 8 ≤ 0x806000 → word m' a = word m a := fun a h1 h2 =>
    word_congr fun i hi => h _ (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega)
  exact ⟨by rw [e _ (by decide) (by decide)]; exact t.l4, fun i hi => by rw [e _ (by omega) (by omega)]; exact t.l3 i hi,
    fun k hk => by rw [e _ (by omega) (by omega)]; exact t.l2 k hk⟩

/-- **The shim's tables**, as step 4 leaves them (`tableWord`). -/
structure ShimTab (cpos : Nat) (m : UInt64 → UInt8) : Prop where
  l4 : word m 0x10000 = 0x11023 + 2 ^ cpos
  l3 : ∀ i < 4, word m (0x11000 + 8 * i) = 0x12023 + 0x1000 * i + 2 ^ cpos
  l2 : ∀ k < 2048, word m (0x12000 + 8 * k) = 0xE3 + 0x200000 * k + if SharedRegion (0x200000 * k) then 0 else 2 ^ cpos

set_option maxRecDepth 16384 in
theorem walkS {cpos : Nat} {m : UInt64 → UInt8} (h1 : 32 ≤ cpos) (t : ShimTab cpos m) {va : Nat} (hv : va < 2 ^ 32) :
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
  have hs : SharedRegion (0x200000 * (va / 2 ^ 21)) ↔ SharedRegion va := by unfold SharedRegion ramEnd; omega
  unfold walk
  simp only [c0, t.l4, a, c, d, c1, f0, f1, t3, a', c', d', c2, f2, f3, ite_false, not_true_eq_false, or_false]
  by_cases h3 : SharedRegion va
  · obtain ⟨p, q, r⟩ := entry_s h1 hl
    rw [ite_eq_left (hs.mpr h3), Nat.add_zero] at t2
    simp only [t2, p, q, r, f4, f5, f6, f7, ite_false, ite_true, not_true_eq_false, decide_eq_true h3, Bool.not_true]
  · obtain ⟨p, q, r, s⟩ := entry_c h1 hl
    rw [ite_eq_right (fun h => h3 (hs.mp h))] at t2
    simp only [t2, p, q, r, s, f4, f5, f6, f7, ite_false, ite_true, not_true_eq_false, decide_eq_false h3, Bool.not_false]

theorem shimTab_congr {cpos : Nat} {m m' : UInt64 → UInt8} (t : ShimTab cpos m)
    (h : ∀ x : UInt64, 0x10000 ≤ x.toNat → x.toNat < 0x16000 → m' x = m x) : ShimTab cpos m' := by
  have e : ∀ a, 0x10000 ≤ a → a + 8 ≤ 0x16000 → word m' a = word m a := fun a h1 h2 =>
    word_congr fun i hi => h _ (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega)
  exact ⟨by rw [e _ (by decide) (by decide)]; exact t.l4, fun i hi => by rw [e _ (by omega) (by omega)]; exact t.l3 i hi,
    fun k hk => by rw [e _ (by omega) (by omega)]; exact t.l2 k hk⟩

open Shim.Proof

/-! ## Memory after an instruction's stores -/

/-- The records of a store of the `n` low bytes of `v` at `a` (`S.wr`'s, and keyproof's `C.st`'s). -/
def wrE (a : UInt64) (n v : Nat) : List Keyproof.Acc := (List.range n).map fun i => ⟨a + .ofNat i, true, UInt8.ofNat (v / 256 ^ i)⟩

theorem after_mem_in {s : S} {e : List Keyproof.Acc} {x : UInt64} {b : UInt8}
    (hex : ∃ a ∈ e, a.write = true ∧ a.addr = x) (hall : ∀ a ∈ e, a.write = true → a.addr = x → a.val = b) :
    (s.after e).st.mem x = b := by
  unfold S.after
  simp only
  split
  · rename_i a ha
    have hm := List.mem_of_find?_eq_some ha
    have hx := List.find?_some ha
    simp only [beq_iff_eq] at hx
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp (List.mem_reverse.mp hm)
    exact hall a hm1 (by simpa using hm2) hx
  · rename_i hn
    obtain ⟨a, ha, hw, hx⟩ := hex
    have := List.find?_eq_none.mp hn a (List.mem_reverse.mpr (List.mem_filter.mpr ⟨ha, by simp [hw]⟩))
    simp [hx] at this

theorem toNat_add_of {a : UInt64} {i : Nat} (h : a.toNat + i < 2 ^ 64) : (a + .ofNat i).toNat = a.toNat + i := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt h]

/-- Memory after loads `l` and a store of `n` bytes at `a`. -/
theorem after_wr {s : S} {l : List Keyproof.Acc} (hl : ∀ r ∈ l, r.write = false) {a : UInt64} {n v : Nat}
    (ha : a.toNat + n < 2 ^ 64) (x : UInt64) :
    (s.after (l ++ wrE a n v)).st.mem x =
      if a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n then .ofNat (v / 256 ^ (x.toNat - a.toNat)) else s.st.mem x := by
  split
  · rename_i hx
    apply after_mem_in
    · refine ⟨⟨a + .ofNat (x.toNat - a.toNat), true, UInt8.ofNat (v / 256 ^ (x.toNat - a.toNat))⟩,
        List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (by omega), rfl⟩), rfl, ?_⟩
      apply UInt64.toNat_inj.mp; rw [toNat_add_of (by omega)]; omega
    · intro r hr hw hx'
      rcases List.mem_append.mp hr with h | h
      · rw [hl r h] at hw; cases hw
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        have hi' := List.mem_range.mp hi
        have : (a + UInt64.ofNat i).toNat = x.toNat := by rw [← hx']
        rw [toNat_add_of (by omega)] at this
        simp only
        rw [show i = x.toNat - a.toNat by omega]
  · rename_i hx
    apply S.after_mem_off
    intro r hr hw
    rcases List.mem_append.mp hr with h | h
    · rw [hl r h] at hw; cases hw
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hi' := List.mem_range.mp hi
      intro hx'
      have : (a + UInt64.ofNat i).toNat = x.toNat := by rw [← hx']
      rw [toNat_add_of (by omega)] at this
      omega

theorem after_wr0 {s : S} {a : UInt64} {n v : Nat} (ha : a.toNat + n < 2 ^ 64) (x : UInt64) :
    (s.after (wrE a n v)).st.mem x =
      if a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n then .ofNat (v / 256 ^ (x.toNat - a.toNat)) else s.st.mem x := by
  have := after_wr (s := s) (l := []) (by simp) ha (v := v) x
  simpa using this

/-- A little-endian load of the bytes of `w`. -/
theorem foldr8 {f : Nat → UInt8} {w : Nat} (hw : w < 2 ^ 64) (h : ∀ i < 8, f i = .ofNat (w / 256 ^ i)) :
    (List.range 8).foldr (fun i acc => (f i).toNat + 256 * acc) 0 = w := by
  simp only [List.range, List.range.loop, List.foldr]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide),
    h 7 (by decide)]
  simp only [UInt8.toNat_ofNat', Nat.pow_zero, Nat.div_one]
  omega

end Shim.Proof.A2
