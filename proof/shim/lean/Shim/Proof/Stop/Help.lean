import Shim.Proof.Stop.Sem2

/-!
# Helpers for the steps: the stack, stores, and the tactic that begins each step
-/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false

variable {H : Hw} {s0 s s' : S}

theorem rd_word (s : S) (A : Nat) (h : ∀ i < 8, s.see (.ofNat (A + i)) = s.st.mem (.ofNat (A + i))) :
    rdM s.see (.ofNat A) 8 = word s.st.mem A := by
  simp only [rdM, word, List.range, List.range.loop, List.foldr, u64_ofNat_add]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide),
    h 7 (by decide)]

theorem rd_low (hA : Armed H s) {A : Nat} (h : A + 8 ≤ 0xA0000) : rdM s.see (.ofNat A) 8 = word s.st.mem A :=
  rd_word s A fun i hi => hA.see_low (by rw [u64_toNat_ofNat_lt (by omega)]; omega)

theorem wrM_out (m : UInt64 → UInt8) (a n v y : Nat) (ha : a + n < 2 ^ 64) (hy : y < 2 ^ 64) (h : y < a ∨ a + n ≤ y) :
    wrM m (.ofNat a) n v (.ofNat y) = m (.ofNat y) := by
  unfold wrM
  rw [if_neg]
  rw [UInt64.toNat_sub, u64_toNat_ofNat_lt hy, u64_toNat_ofNat_lt (by omega)]
  omega

theorem wrM_in (m : UInt64 → UInt8) (a n v i : Nat) (ha : a + n < 2 ^ 64) (hi : i < n) :
    wrM m (.ofNat a) n v (.ofNat (a + i)) = UInt8.ofNat (v / 256 ^ i) := by
  unfold wrM
  have : (UInt64.ofNat (a + i) - UInt64.ofNat a).toNat = i := by
    rw [UInt64.toNat_sub, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]; omega
  rw [this, if_pos hi]

theorem word_wrM (m : UInt64 → UInt8) (a v : Nat) (ha : a + 8 < 2 ^ 64) (hv : v < 2 ^ 64) : word (wrM m (.ofNat a) 8 v) a = v := by
  rw [word_of_bytes (W := v) (fun i hi => wrM_in m a 8 v i ha hi), Nat.mod_eq_of_lt hv]

theorem word_wrM_out (m : UInt64 → UInt8) (a n v y : Nat) (ha : a + n < 2 ^ 64) (hy : y + 8 < 2 ^ 64) (h : y + 8 ≤ a ∨ a + n ≤ y) :
    word (wrM m (.ofNat a) n v) y = word m y :=
  word_congr fun i hi => wrM_out m a n v (y + i) ha (by omega) (by omega)

/-! ## Stores and `SafeW` -/

theorem stE_mem {a : UInt64} {n v : Nat} {x : Keyproof.Acc} (hx : x ∈ stE a n v) : ∃ i < n, x.addr = a + .ofNat i ∧ x.val = UInt8.ofNat (v / 256 ^ i) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact ⟨i, List.mem_range.mp hi, rfl, rfl⟩

/-- A store of `n` bytes at `a` in private memory that `Armed` does not protect. -/
theorem safe_priv (hA : Armed H s) {e1 : List Keyproof.Acc} (h1 : ∀ x ∈ e1, x.write = false) {a n v : Nat} (ha : a + n < 2 ^ 32)
    (hn : ∀ i < n, ¬ Prot (wipeEnd s) (a + i) ∧ ¬ SharedRegion (a + i)) : SafeW (wipeEnd s) s (e1 ++ stE (.ofNat a) n v) := by
  intro x hx hw
  rcases List.mem_append.mp hx with hx | hx
  · rw [h1 x hx] at hw; exact absurd hw (by decide)
  obtain ⟨i, hi, he, -⟩ := stE_mem hx
  have ht : x.addr.toNat = a + i := by rw [he, u64_ofNat_add, u64_toNat_ofNat_lt (by omega)]
  refine ⟨by rw [ht]; exact (hn i hi).1, fun hs => ?_⟩
  rw [hA.unshared (by rw [ht]; exact (hn i hi).2)] at hs; exact absurd hs (by decide)

/-- A store in the GHCB. -/
theorem safe_ghcb {e1 : List Keyproof.Acc} (h1 : ∀ x ∈ e1, x.write = false) {a n v : Nat} (h2 : ghcb ≤ a) (h3 : a + n ≤ ghcb + 0x1000)
    {we : Nat} : SafeW we s (e1 ++ stE (.ofNat a) n v) := by
  intro x hx hw
  rcases List.mem_append.mp hx with hx | hx
  · rw [h1 x hx] at hw; exact absurd hw (by decide)
  obtain ⟨i, hi, he, -⟩ := stE_mem hx
  have ht : x.addr.toNat = a + i := by rw [he, u64_ofNat_add, u64_toNat_ofNat_lt (by unfold ghcb at h3; omega)]
  refine ⟨?_, fun _ => .inl ?_⟩
  · rw [ht]; unfold Prot CodeR Secret0 stoppingAt wipeEndAt low ghcb at *; omega
  · unfold GhcbPage; rw [ht]; omega

/-! ## The stack -/

theorem stk_rsp {l : List Nat} (h : Stk s l) : ∃ b, (b = 0x1FFD8 ∨ b = 0x1FFD0) ∧ s.reg 4 = .ofNat (b - 8 * l.length) :=
  let ⟨b, hb, hr, _⟩ := h; ⟨b, hb, hr⟩

theorem stk_ok (hA : Armed H s) {l : List Nat} (h : Stk s l) (hl : l.length ≤ 3) {k : Nat} (hk : k ≤ 24) (j : Nat) (hj : j + k ≤ 40) :
    ∀ i < 8, s.ok (s.reg 4 - .ofNat k + .ofNat (j + i)) = true ∧ NotCode (s.reg 4 - .ofNat k + .ofNat (j + i)) := by
  obtain ⟨b, hb, hr⟩ := stk_rsp h
  intro i hi
  have : (s.reg 4 - .ofNat k + .ofNat (j + i)).toNat = b - 8 * l.length - k + j + i := by
    rw [hr, UInt64.toNat_add, UInt64.toNat_sub_of_le, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega),
      u64_toNat_ofNat_lt (by omega)]
    · omega
    · rw [UInt64.le_iff_toNat_le, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]; omega
  refine ⟨hA.ok_low (by rw [this]; omega), ?_⟩
  unfold NotCode Keyproof.codePage; rw [this]; omega

theorem stk_nh {l : List Nat} (h : Stk s l) (hl : l.length ≤ 3) {k : Nat} (hk : k ≤ 24) (j : Nat) (hj : j + k ≤ 40) {n : Nat} (hn : n ≤ 8) :
    SafeL (ldE (s.reg 4 - .ofNat k + .ofNat j) n) := by
  obtain ⟨b, hb, hr⟩ := stk_rsp h
  refine safeL_ld fun i hi => ?_
  have : (s.reg 4 - .ofNat k + .ofNat j + .ofNat i).toNat = b - 8 * l.length - k + j + i := by
    rw [UInt64.add_assoc, u64_ofNat_add, hr, UInt64.toNat_add, UInt64.toNat_sub_of_le, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega),
      u64_toNat_ofNat_lt (by omega)]
    · omega
    · rw [UInt64.le_iff_toNat_le, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]; omega
  rw [this]; unfold Hidden Secret0 CopyPage; omega

/-- A call: the return address pushed. -/
theorem stk_call {l : List Nat} (h : Stk s l) (hl : l.length ≤ 2) {v : Nat} (hv : v < 2 ^ 64)
    (h4 : s'.reg 4 = s.reg 4 - 8) (hm : s'.st.mem = wrM s.st.mem (s.reg 4 - 8) 8 v) : Stk s' (v :: l) := by
  obtain ⟨b, hb, hr, hw⟩ := h
  have e : s.reg 4 - 8 = .ofNat (b - 8 * (v :: l).length) := by
    rw [hr]; apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le, u64_toNat_ofNat_lt (by simp; omega), u64_toNat_ofNat_lt (by omega)]
    · simp; omega
    · rw [UInt64.le_iff_toNat_le, u64_toNat_ofNat_lt (by omega)]; simp; omega
  refine ⟨b, hb, h4.trans e, fun i hi => ?_⟩
  rw [hm, e]
  simp only [List.length_cons] at hi ⊢
  cases i with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]; rw [ word_wrM _ _ _ (by omega) hv]; rfl
  | succ i =>
    rw [word_wrM_out _ _ _ _ _ (by omega) (by omega) (by omega)]
    rw [show b - 8 * (l.length + 1) + 8 * (i + 1) = b - 8 * l.length + 8 * i by omega]
    exact hw i (by omega)

/-- A return: the address popped. -/
theorem stk_ret (hA : Armed H s) {r : Nat} {l : List Nat} (h : Stk s (r :: l)) (hl : l.length ≤ 2) :
    rdM s.see (s.reg 4) 8 = r ∧ ∀ s' : S, s'.reg 4 = s.reg 4 + 8 → s'.st.mem = s.st.mem → Stk s' l := by
  obtain ⟨b, hb, hr, hw⟩ := h
  simp only [List.length_cons] at hr hw
  refine ⟨?_, fun s' h4 hm => ⟨b, hb, ?_, fun i hi => ?_⟩⟩
  · rw [hr, rd_low hA (by omega)]
    have := hw 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at this; rw [this]; rfl
  · rw [h4, hr, show (8 : UInt64) = .ofNat 8 from rfl, u64_ofNat_add]; congr 1; omega
  · rw [hm]; have := hw (i + 1) (by omega)
    rw [show b - 8 * (l.length + 1) + 8 * (i + 1) = b - 8 * l.length + 8 * i by omega] at this
    rw [this]; rfl

/-- The beginning of each step: decoding (the shared library's) and the rule. -/
syntax "enter " ident ident : tactic
set_option hygiene false in
macro_rules
  | `(tactic| enter $c $d) => `(tactic| refine next_atS hb hr (by decide) (by decide) (by decide) $c $d (by decide) (by simp) trivial ?_)

/-- The same with this file's decoding, for the last instructions before STOPPING. -/
syntax "enterT " ident ident : tactic
set_option hygiene false in
macro_rules
  | `(tactic| enterT $c $d) => `(tactic| refine next_at hb hr (by decide) (by decide) $c $d (by decide) (by simp) trivial ?_)

/-- The `exec` of a form `simp` can compute. -/
syntax "xsimp" : tactic
macro_rules
  | `(tactic| xsimp) => `(tactic| (simp [exec, Keyproof.exec, isSse, S.sseOn, Keyproof.C.get, Keyproof.C.put, Keyproof.C.set,
      Keyproof.C.flags, S.kc, S.set, Keyproof.mask, Keyproof.W.bits, Keyproof.aluVal, Keyproof.szp, Keyproof.C.ea] <;> rfl))

end Shim.Stop
