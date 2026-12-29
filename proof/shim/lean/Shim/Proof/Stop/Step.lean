import Shim.Proof.Stop.Inv

/-!
# One step of STOP

`Next`: from `s` the model has a rule (so `Step.wild` cannot be taken), and every step it has a rule for keeps `Good`.
`next_at` reduces that to the instruction's decoding (generated, `Decoded.lean`) and the state `exec` gives.
-/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false

variable {H : Hw} {s0 s s' : S}

def Next (H : Hw) (s0 s : S) : Prop :=
  (∃ w, Known H (.run s) w) ∧ ∀ w, Known H (.run s) w → ∃ s', w = .run s' ∧ Good H s0 s'

theorem next_at {pc n len : Nat} {ins : I} {L : List UInt8} (hb : Base H s0 s) (hr : s.rip = .ofNat pc)
    (h1 : 0x18000 ≤ pc) (h2 : pc + n ≤ stoppingAt) (hL : codeL pc n = L)
    (hd : ∀ f, decode (.ofNat pc) (ov f L) = some (ins, len)) (hpl : pc + len ≤ 0xA0000)
    (hc : ∀ q, ins ≠ .wrcr 3 q) (hf : Fresh s ins)
    (hx : ∃ s', exec H (.ofNat (pc + len)) s ins = some s' ∧ Good H s0 s') : Next H s0 s := by
  obtain ⟨s', hx, hg⟩ := hx
  have hA := hb.armed
  have hdec : decode s.rip s.fetch = some (ins, len) := by
    rw [fetch_ov hA hr h1 h2, hL, hr]; exact hd _
  rw [← u64_ofNat_add, ← hr] at hx
  obtain ⟨k1, k2⟩ := known_eq hA.mapped hdec (fetch_priv hA hr hpl) hc hf hx
  exact ⟨⟨_, k1⟩, fun w hw => ⟨s', k2 w hw, hg⟩⟩

/-- The same, with the shared library's decoding of the 16 bytes at offset `o` of the listing (`Shim/Proof/Decoded.lean`). -/
theorem next_atS {pc o len : Nat} {ins : I} {L : List UInt8} (hb : Base H s0 s) (hr : s.rip = .ofNat pc) (ho : pc = 0x17000 + o)
    (h1 : 0x18000 ≤ pc) (h2 : pc + 16 ≤ stoppingAt) (hL : Shim.Proof.codeAt o = L)
    (hd : ∀ f, decode (.ofNat pc) (Keyproof.Proof.ov f L) = some (ins, len)) (hpl : pc + len ≤ 0xA0000)
    (hc : ∀ q, ins ≠ .wrcr 3 q) (hf : Fresh s ins)
    (hx : ∃ s', exec H (.ofNat (pc + len)) s ins = some s' ∧ Good H s0 s') : Next H s0 s := by
  have hl : L.length = 16 := by rw [← hL]; simp [Shim.Proof.codeAt]
  have e : ∀ f, Keyproof.Proof.ov f L = ov f (codeL pc 16) := by
    intro f; funext i; unfold Keyproof.Proof.ov ov
    rw [show (codeL pc 16).length = 16 by simp [codeL]]
    split
    · rename_i hi; rw [← hL, codeL_getD hi]
      unfold Shim.Proof.codeAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
      unfold codeAt; rw [show pc + i - 0x17000 = o + i by omega]
    · rfl
  exact next_at hb hr h1 h2 rfl (fun f => by rw [← e]; exact hd f) hpl hc hf hx

theorem good_of {pc : Nat} {l : List Nat} (hb : Base H s0 s') (hk : Stk s' l) (hl : l.length ≤ 3) (hr : s'.rip = .ofNat pc)
    (hp : 0x19700 ≤ pc ∧ pc < 2 ^ 64) (ha : AtM pc l s') : Good H s0 s' := by
  refine ⟨hb, l, hk, hl, ?_⟩
  rw [hr, u64_toNat_ofNat_lt hp.2, At, if_neg (by omega)]; exact ha

/-! ## `Base` for the forms of step -/

/-- A step of keyproof's: its loads and stores `e`, then its registers. -/
theorem base_k {e : List Keyproof.Acc} (hb : Base H s0 s) (hw : SafeW (wipeEnd s) s e) (hr0 : SafeL e) (r : UInt64) (g : Nat → UInt64)
    (x : Nat → Keyproof.V) (f : Keyproof.Flags) : Base H s0 { s.after e with rip := r, reg := g, xmm := x, fl := f } :=
  base_after hb hw hr0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl

theorem safe_nil (s : S) (we : Nat) : SafeW we s [] := fun _ h => nomatch h

theorem safe_ld (s : S) (we : Nat) (a : UInt64) (n : Nat) : SafeW we s (ldE a n) :=
  fun x hx hw => by rw [ldE_read a n x hx] at hw; exact absurd hw (by decide)

theorem safeL_nil : SafeL [] := fun _ h => nomatch h

theorem safeL_ld {a : UInt64} {n : Nat} (h : ∀ i < n, ¬ Hidden (a + .ofNat i).toNat) : SafeL (ldE a n) := by
  intro x hx _; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact h i (List.mem_range.mp hi)

theorem safeL_st (a : UInt64) (n v : Nat) : SafeL (stE a n v) := by
  intro x hx hw; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; simp at hw

theorem safeL_app {e1 e2 : List Keyproof.Acc} (h1 : SafeL e1) (h2 : SafeL e2) : SafeL (e1 ++ e2) := by
  intro x hx; rcases List.mem_append.mp hx with h | h
  · exact h1 x h
  · exact h2 x h

/-- A load of fixed low bytes outside the two secret pages. -/
theorem safeL_at {a n : Nat} (ha : a + n < 2 ^ 64) (h : a + n ≤ 0x1C000 ∨ 0x1D000 ≤ a ∧ a + n ≤ 0x811000 ∨ 0x812000 ≤ a) :
    SafeL (ldE (.ofNat a) n) :=
  safeL_ld fun i hi => by rw [u64_ofNat_add, u64_toNat_ofNat_lt (by omega)]; unfold Hidden Secret0 CopyPage; omega

/-- A step that changes no memory: only registers, flags, RIP, the MSR, and what says how many loads came before. -/
theorem base_quiet (hb : Base H s0 s) (hc : SameCtl s s') (hm : s'.st.mem = s.st.mem) (ht : s'.st.trace = s.st.trace)
    (hl : s'.log = s.log) : Base H s0 s' := by
  refine ⟨armed_keep hb.armed hc fun x _ _ => by rw [hm], by rw [ht]; exact hb.trace, ?_⟩
  rw [hl]; exact hb.log

@[simp] theorem after_rip (s : S) (e : List Keyproof.Acc) : (s.after e).rip = s.rip := rfl
@[simp] theorem after_reg (s : S) (e : List Keyproof.Acc) : (s.after e).reg = s.reg := rfl
@[simp] theorem after_xmm (s : S) (e : List Keyproof.Acc) : (s.after e).xmm = s.xmm := rfl
@[simp] theorem after_fl (s : S) (e : List Keyproof.Acc) : (s.after e).fl = s.fl := rfl
@[simp] theorem after_df (s : S) (e : List Keyproof.Acc) : (s.after e).df = s.df := rfl
@[simp] theorem after_msr (s : S) (e : List Keyproof.Acc) : (s.after e).msr = s.msr := rfl
@[simp] theorem after_trace (s : S) (e : List Keyproof.Acc) : (s.after e).st.trace = s.st.trace := rfl
@[simp] theorem after_nil_mem (s : S) : (s.after []).st.mem = s.st.mem := after_mem_nw s [] fun _ h => nomatch h
@[simp] theorem after_ld_mem (s : S) (a : UInt64) (n : Nat) : (s.after (ldE a n)).st.mem = s.st.mem := after_mem_nw s _ (ldE_read a n)

end Shim.Stop
