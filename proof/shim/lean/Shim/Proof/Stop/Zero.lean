import Shim.Proof.Stop.StepZ

/-!
# Stores of zeros, and REP STOSQ as a loop: one element a step, by its invariant
-/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false

variable {H : Hw} {s0 s : S}

theorem wrM_zero (m : UInt64 → UInt8) (A : UInt64) (n : Nat) (x : UInt64) (h : m x = 0) : wrM m A n 0 x = 0 := by
  unfold wrM; split
  · simp
  · exact h

theorem pz_keep0 {m : UInt64 → UInt8} {a n : Nat} (h : PZ m a n) (A : UInt64) (k : Nat) : PZ (wrM m A k 0) a n :=
  fun i hi => wrM_zero _ _ _ _ (h i hi)

theorem kz_keep0 {m : UInt64 → UInt8} (h : KZ m) (A : UInt64) (k : Nat) : KZ (wrM m A k 0) :=
  fun i hi => wrM_zero _ _ _ _ (h i hi)

theorem pz_grow0 {m : UInt64 → UInt8} {a n : Nat} (h : PZ m a n) (k : Nat) (hk : a + n + k < 2 ^ 64) :
    PZ (wrM m (.ofNat (a + n)) k 0) a (n + k) := by
  intro i hi
  by_cases e : i < n
  · exact wrM_zero _ _ _ _ (h i e)
  · rw [show a + i = a + n + (i - n) by omega, wrM_in _ _ _ _ _ hk (by omega)]; simp

/-- A store of zeros at `[a, a + n)`: none of it protected; to a shared byte it is a zero, which `Stops` allows. -/
theorem safe_zero {we : Nat} {e1 : List Keyproof.Acc} (h1 : ∀ x ∈ e1, x.write = false) {a n v : Nat} (hv : v = 0) (ha : a + n < 2 ^ 32)
    (hn : ∀ i < n, ¬ Prot we (a + i)) : SafeW we s (e1 ++ stE (.ofNat a) n v) := by
  intro x hx hw
  rcases List.mem_append.mp hx with hx | hx
  · rw [h1 x hx] at hw; exact absurd hw (by decide)
  obtain ⟨i, hi, he, hval⟩ := stE_mem hx
  have ht : x.addr.toNat = a + i := by rw [he, u64_ofNat_add, u64_toNat_ofNat_lt (by omega)]
  refine ⟨by rw [ht]; exact hn i hi, fun _ => .inr ?_⟩
  rw [hval, hv]; simp

theorem notProt_low {we x : Nat} (h1 : 0x1C000 ≤ x) (h2 : x < 0x20000) : ¬ Prot we x := by
  unfold Prot CodeR Secret0 stoppingAt wipeEndAt low; omega

theorem notProt_msg {we x : Nat} (h1 : 0x22000 ≤ x) (h2 : x < 0x23000) : ¬ Prot we x := by
  unfold Prot CodeR Secret0 stoppingAt wipeEndAt low; omega

theorem notProt_high {we x : Nat} (h0 : we ≠ 0) (h1 : kernelAt ≤ x) : ¬ Prot we x := by
  unfold Prot CodeR Secret0 stoppingAt wipeEndAt low kernelAt at *; omega

/-! ## REP STOSQ -/

/-- The state an element of REP STOSQ makes, as `x_rep` gives it. -/
abbrev repS (s : S) : S :=
  (((s.after (stE (s.reg 7) 8 ((s.reg 0).toNat % 256 ^ 8))).set 1 (s.reg 1 - 1)).set 7 (s.reg 7 + 8)).set 6 (s.reg 6)

theorem repS_mem (s : S) : (repS s).st.mem = wrM s.st.mem (s.reg 7) 8 ((s.reg 0).toNat % 256 ^ 8) := by
  have := after_st s [] (fun _ h => nomatch h) (s.reg 7) 8 ((s.reg 0).toNat % 256 ^ 8) (by decide)
  rw [List.nil_append] at this; exact this

theorem repS_reg (s : S) (r : Nat) : (repS s).reg r = if r = 6 then s.reg 6 else if r = 7 then s.reg 7 + 8 else if r = 1 then s.reg 1 - 1 else s.reg r := by
  simp only [repS, S.set, after_reg]

theorem base_rep {k N B : Nat} (hb : Base H s0 s) (h0 : s.reg 0 = 0) (hdi : s.reg 7 = .ofNat (B + 8 * k)) (hk : k < N)
    (hB : B + 8 * N < 2 ^ 32) (hp : ∀ i < 8, ¬ Prot (wipeEnd s) (B + 8 * k + i)) : Base H s0 (repS s) := by
  refine base_after (e := stE (s.reg 7) 8 ((s.reg 0).toNat % 256 ^ 8)) hb ?_ (safeL_st _ _ _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  have := safe_zero (s := s) (we := wipeEnd s) (e1 := []) (fun _ h => nomatch h) (a := B + 8 * k) (n := 8)
    (v := (s.reg 0).toNat % 256 ^ 8) (by rw [h0]; rfl) (by omega) hp
  rw [List.nil_append, ← hdi] at this; exact this

/-- One element, or the end: from `k` elements done to `k + 1`, or to the next instruction once all `N` are. -/
theorem rep_cnt {k N : Nat} (hN : N < 2 ^ 40) (hk : k < N) (h : s.reg 1 = .ofNat (N - k)) :
    s.reg 1 ≠ 0 ∧ s.reg 1 - 1 = .ofNat (N - (k + 1)) := by
  rw [h]; constructor
  · intro e; have := congrArg UInt64.toNat e; rw [u64_toNat_ofNat_lt (by omega)] at this; simp at this; omega
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
    · rfl
    · rw [UInt64.le_iff_toNat_le, u64_toNat_ofNat_lt (by omega)]; show 1 ≤ _; omega

theorem rep_di {B k : Nat} (hB : B + 8 * (k + 1) < 2 ^ 64) : (UInt64.ofNat (B + 8 * k)) + 8 = .ofNat (B + 8 * (k + 1)) := by
  rw [show (8 : UInt64) = .ofNat 8 from rfl, u64_ofNat_add]; congr 1

theorem rep_stk {l : List Nat} {B k : Nat} (hk : Stk s l) (hl : l.length ≤ 3) (hdi : s.reg 7 = .ofNat (B + 8 * k))
    (hout : B + 8 * k + 8 ≤ 0x1FF00 ∨ 0x20000 ≤ B + 8 * k) (hB : B + 8 * k + 8 < 2 ^ 64) : Stk (repS s) l :=
  stk_keep hk (by rw [repS_reg]; simp) (by omega) fun y hy => by
    rw [repS_mem, hdi, wrM_out _ _ _ _ _ hB (by unfold StackR at hy; omega) (by unfold StackR at hy; omega)]

theorem rep_rip (s : S) : (repS s).rip = s.rip := rfl
theorem rep_df (s : S) : (repS s).df = s.df := rfl
theorem rep_xmm (s : S) : (repS s).xmm = s.xmm := rfl

end Shim.Stop
