import Shim.Statement
import Keyproof.Proof.Basic

/-!
# The proof's library: basics

Shared by the proofs of all five parts (proof/shim/README.md, "The proof").  What the decoder reads of an instruction (`ov`, from
keyproof's library), the shim's bytes at an offset (`codeAt`), and the state's functions after `S.set`.
-/

namespace Shim.Proof
open Shim Snpfw

export Keyproof.Proof (ov ov_eq le_one le_four)

theorem le_two (f : Nat → UInt8) (i : Nat) : Keyproof.le f i 2 = (f i).toNat + 256 * (f (i+1)).toNat := by
  simp [Keyproof.le, List.range, List.range.loop]

/-- The 16 bytes of the shim at offset `o` of the blob. -/
def codeAt (o : Nat) : List UInt8 := (List.range 16).map fun i => Bytes.byte (o + i)

/-- The CPU fetches the shim's bytes at `o`: the decoder sees them. -/
theorem fetch_ov {s : S} {o : Nat} (h : ∀ i < 16, s.st.mem (s.rip + .ofNat i) = Bytes.byte (o + i)) :
    s.fetch = ov s.fetch (codeAt o) :=
  (ov_eq _ _ fun i hi => by simp [S.fetch, codeAt, h i hi, List.getD_eq_getElem?_getD, hi]).symm

/-- With the shim's bytes at RIP, the decoder reads what `Decoded.lean`'s `dec_b_O` / `dec_l_O` say of the instruction at `o`. -/
theorem decode_at {s : S} {o : Nat} (h : ∀ i < 16, s.st.mem (s.rip + .ofNat i) = Bytes.byte (o + i)) :
    decode s.rip s.fetch = decode s.rip (ov s.fetch (codeAt o)) := by
  rw [← fetch_ov h]

/-- The rule for an ordinary instruction, from its pieces. -/
theorem known_of {H : Hw} {s s' : S} {i : I} {len : Nat} (hm : Mapped H s) (hd : decode s.rip s.fetch = some (i, len))
    (hc : ∀ k < len, s.priv (s.rip + .ofNat k) = true) (hf : Fresh s i) (he : exec H (s.rip + .ofNat len) s i = some s') :
    Known H (.run s) (.run s') := .step hm hd hc hf he

@[simp] theorem S.set_reg_same (s : S) (r : Nat) (v : UInt64) : (s.set r v).reg r = v := by simp [S.set]
@[simp] theorem S.set_reg_other (s : S) {r q : Nat} (v : UInt64) (h : q ≠ r) : (s.set r v).reg q = s.reg q := by simp [S.set, h]
@[simp] theorem S.set_st (s : S) (r : Nat) (v : UInt64) : (s.set r v).st = s.st := rfl
@[simp] theorem S.set_rip (s : S) (r : Nat) (v : UInt64) : (s.set r v).rip = s.rip := rfl
@[simp] theorem S.set_log (s : S) (r : Nat) (v : UInt64) : (s.set r v).log = s.log := rfl

/-- After an instruction's loads and stores: what is not stored is as it was; the pages, the shared bytes, the requests, the
registers are as they were. -/
theorem S.after_mem_off {s : S} {e : List Keyproof.Acc} {x : UInt64} (h : ∀ a ∈ e, a.write = true → a.addr ≠ x) :
    (s.after e).st.mem x = s.st.mem x := by
  unfold S.after
  simp only
  split
  · rename_i a ha
    have hm := List.mem_of_find?_eq_some ha
    have hx := of_decide_eq_true (by simpa using List.find?_some ha)
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp (List.mem_reverse.mp hm)
    exact absurd hx (h a hm1 (by simpa using hm2))
  · rfl

@[simp] theorem S.after_rmp (s : S) (e : List Keyproof.Acc) : (s.after e).st.rmp = s.st.rmp := rfl
@[simp] theorem S.after_shared (s : S) (e : List Keyproof.Acc) : (s.after e).st.shared = s.st.shared := rfl
@[simp] theorem S.after_trace (s : S) (e : List Keyproof.Acc) : (s.after e).st.trace = s.st.trace := rfl
@[simp] theorem S.after_reg (s : S) (e : List Keyproof.Acc) : (s.after e).reg = s.reg := rfl
@[simp] theorem S.after_rip (s : S) (e : List Keyproof.Acc) : (s.after e).rip = s.rip := rfl

end Shim.Proof
