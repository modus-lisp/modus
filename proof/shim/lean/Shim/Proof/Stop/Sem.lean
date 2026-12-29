import Shim.Proof.Stop.Base

/-!
# What each form of instruction STOP has does, on any state

One lemma per form: `exec` gives this state.  Loads and stores are stated for bytes the CPU can get at.
-/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false

/-! ## Loads and stores -/

/-- Memory `m` with the `n` low bytes of `v` stored at `a`. -/
def wrM (m : UInt64 → UInt8) (a : UInt64) (n v : Nat) : UInt64 → UInt8 :=
  fun x => if (x - a).toNat < n then UInt8.ofNat (v / 256 ^ (x - a).toNat) else m x

/-- The `n` bytes at `a` as `m` gives them, little-endian. -/
def rdM (m : UInt64 → UInt8) (a : UInt64) (n : Nat) : Nat := (List.range n).foldr (fun i acc => (m (a + .ofNat i)).toNat + 256 * acc) 0

def ldE (a : UInt64) (n : Nat) : List Keyproof.Acc := (List.range n).map fun i => ⟨a + .ofNat i, false, 0⟩
def stE (a : UInt64) (n v : Nat) : List Keyproof.Acc := (List.range n).map fun i => ⟨a + .ofNat i, true, UInt8.ofNat (v / 256 ^ i)⟩

def NotCode (x : UInt64) : Prop := ¬ (Keyproof.codePage ≤ x.toNat ∧ x.toNat < Keyproof.codePage + 0x1000)

theorem kld_ok {c : Keyproof.C} {a : UInt64} {n : Nat} (h : ∀ i < n, c.ok (a + .ofNat i) = true) :
    c.ld a n = some (rdM c.mem a n, ldE a n) := by
  unfold Keyproof.C.ld; rw [if_pos (List.all_eq_true.mpr fun i hi => h i (List.mem_range.mp hi))]; rfl

theorem kst_ok {c : Keyproof.C} {a : UInt64} {n v : Nat} (h : ∀ i < n, c.ok (a + .ofNat i) = true ∧ NotCode (a + .ofNat i)) :
    c.st a n v = some ({ c with mem := wrM c.mem a n v }, stE a n v) := by
  unfold Keyproof.C.st
  rw [if_pos (List.all_eq_true.mpr fun i hi => by
    have := h i (List.mem_range.mp hi); unfold NotCode at this; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨this.1, by simpa using this.2⟩)]
  rfl

theorem sld_ok {s : S} {a : UInt64} {n : Nat} (h : ∀ i < n, s.ok (a + .ofNat i) = true) : s.ld a n = some (rdM s.see a n, ldE a n) :=
  kld_ok h

theorem swr_ok {s : S} {a : UInt64} {n v : Nat} (h : ∀ i < n, s.ok (a + .ofNat i) = true) : s.wr a n v = some (stE a n v) := by
  unfold S.wr; rw [if_pos (List.all_eq_true.mpr fun i hi => h i (List.mem_range.mp hi))]; rfl

theorem toNat_add_sub (a : UInt64) (i : Nat) (h : i < 2 ^ 64) : (a + .ofNat i - a).toNat = i := by
  have : a + .ofNat i - a = .ofNat i := by rw [UInt64.add_comm, UInt64.add_sub_cancel]
  rw [this, u64_toNat_ofNat_lt h]

/-- The memory after loads `e1` and the stores of `stE`. -/
theorem after_st (s : S) (e1 : List Keyproof.Acc) (h1 : ∀ x ∈ e1, x.write = false) (a : UInt64) (n v : Nat) (hn : n < 2 ^ 64) :
    (s.after (e1 ++ stE a n v)).st.mem = wrM s.st.mem a n v := by
  funext x
  unfold wrM
  split
  · rename_i hx
    simp only [S.after]
    split
    · rename_i y hy
      have hm := List.mem_of_find?_eq_some hy
      have hxa := List.find?_some hy
      rw [List.mem_reverse, List.mem_filter, List.mem_append] at hm
      rcases hm.1 with h | h
      · rw [h1 y h] at hm; exact absurd hm.2 (by decide)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        simp only [beq_iff_eq] at hxa
        rw [← hxa, toNat_add_sub _ _ (by have := List.mem_range.mp hi; omega)]
    · rename_i hy
      exfalso
      have := List.find?_eq_none.mp hy ⟨x, true, UInt8.ofNat (v / 256 ^ (x - a).toNat)⟩
      apply this
      · rw [List.mem_reverse, List.mem_filter, List.mem_append]
        refine ⟨.inr (List.mem_map.mpr ⟨(x - a).toNat, List.mem_range.mpr hx, ?_⟩), rfl⟩
        rw [UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]
      · simp
  · rename_i hx
    rcases after_mem s _ x with h | ⟨y, hy, hw, hya, -⟩
    · exact h
    · exfalso
      rcases List.mem_append.mp hy with h | h
      · rw [h1 y h] at hw; exact absurd hw (by decide)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        apply hx; simp only at hya; rw [← hya, toNat_add_sub _ _ (by have := List.mem_range.mp hi; omega)]
        exact List.mem_range.mp hi

theorem ldE_read (a : UInt64) (n : Nat) : ∀ x ∈ ldE a n, x.write = false := by
  intro x hx; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; rfl

end Shim.Stop
