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

theorem good_of {pc : Nat} {l : List Nat} (hb : Base H s0 s') (hk : Stk s' l) (hl : l.length ≤ 3) (hr : s'.rip = .ofNat pc)
    (hp : 0x19700 ≤ pc ∧ pc < 2 ^ 64) (ha : AtM pc l s') : Good H s0 s' := by
  refine ⟨hb, l, hk, hl, ?_⟩
  rw [hr, u64_toNat_ofNat_lt hp.2, At, if_neg (by omega)]; exact ha

/-! ## `Base` for the forms of step -/

/-- A step of keyproof's: its loads and stores `e`, then its registers. -/
theorem base_k {e : List Keyproof.Acc} (hb : Base H s0 s) (hw : SafeW (wipeEnd s) s e) (r : UInt64) (g : Nat → UInt64)
    (x : Nat → Keyproof.V) (f : Keyproof.Flags) : Base H s0 { s.after e with rip := r, reg := g, xmm := x, fl := f } :=
  base_after hb hw ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl

theorem safe_nil (s : S) (we : Nat) : SafeW we s [] := fun _ h => nomatch h

theorem safe_ld (s : S) (we : Nat) (a : UInt64) (n : Nat) : SafeW we s (ldE a n) :=
  fun x hx hw => by rw [ldE_read a n x hx] at hw; exact absurd hw (by decide)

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
