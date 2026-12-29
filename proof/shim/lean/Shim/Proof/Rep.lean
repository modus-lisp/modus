import Shim.Proof.Store

/-!
# REP: one element of a string instruction

`exec_rep`: with DF clear, RCX not 0 and the bytes the CPU can get at, one element of REP MOVSB / MOVSQ / STOSB / STOSQ is a load
(of the source, for MOVS), a store, and RSI / RDI / RCX moved on; `exec_rep_done`: RCX 0, the next instruction.  The memory after
it: `after_loads` and `after_store1` / `after_store8`.
-/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

/-- What a load of private bytes gives, as `exec_rep` has it. -/
def ldVal (s : S) (a : UInt64) (n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => (s.st.mem (a + .ofNat i)).toNat + 256 * acc) 0
def ldAcc (a : UInt64) (n : Nat) : List Keyproof.Acc := (List.range n).map fun i => ⟨a + .ofNat i, false, 0⟩
def stAcc (a : UInt64) (n v : Nat) : List Keyproof.Acc := (List.range n).map fun i => ⟨a + .ofNat i, true, UInt8.ofNat (v / 256 ^ i)⟩

/-- The value an element moves or stores, and what it loads. -/
def repVal (s : S) (k : Str) : Nat × List Keyproof.Acc :=
  if k.moves then (ldVal s (s.reg 6) k.size, ldAcc (s.reg 6) k.size) else ((s.reg 0).toNat % 256 ^ k.size, [])

def repNext (s : S) (k : Str) : S :=
  let (v, e1) := repVal s k
  (((s.after (e1 ++ stAcc (s.reg 7) k.size v)).set 1 (s.reg 1 - 1)).set 7 (s.reg 7 + .ofNat k.size)).set 6
    (if k.moves then s.reg 6 + .ofNat k.size else s.reg 6)

theorem exec_rep {H : Hw} {s : S} {k : Str} (next : UInt64) (hdf : s.df = false) (h1 : s.reg 1 ≠ 0)
    (hld : k.moves = true → ∀ j < k.size, s.priv (s.reg 6 + .ofNat j) = true)
    (hst : ∀ j < k.size, s.priv (s.reg 7 + .ofNat j) = true) :
    exec H next s (.rep k) = some (repNext s k) := by
  have hwr : s.wr (s.reg 7) k.size (repVal s k).1 = some (stAcc (s.reg 7) k.size (repVal s k).1) := by
    unfold S.wr; rw [if_pos (List.all_eq_true.mpr fun j hj => ok_priv (hst j (List.mem_range.mp hj)))]; rfl
  have hval : (if k.moves then s.ld (s.reg 6) k.size else some ((s.reg 0).toNat % 256 ^ k.size, [])) = some (repVal s k) := by
    unfold repVal
    split
    · rename_i hm
      unfold S.ld; rw [ld_priv rfl rfl (hld hm)]; rfl
    · rfl
  simp only [exec, hdf, Bool.false_eq_true, if_false, h1]
  rw [hval]
  simp only
  rw [hwr]
  rfl

theorem exec_rep_done {H : Hw} {s : S} {k : Str} (next : UInt64) (hdf : s.df = false) (h1 : s.reg 1 = 0) :
    exec H next s (.rep k) = some { s with rip := next } := by
  simp only [exec, hdf, Bool.false_eq_true, if_false, h1, if_true]

theorem after_loads {s : S} {l e : List Keyproof.Acc} (h : ∀ a ∈ l, a.write = false) :
    (s.after (l ++ e)).st.mem = (s.after e).st.mem := by
  unfold S.after
  have : l.filter (·.write) = [] := List.filter_eq_nil_iff.mpr fun a ha => by simp [h a ha]
  simp only [List.filter_append, this, List.nil_append]

theorem ldAcc_reads (a : UInt64) (n : Nat) : ∀ x ∈ ldAcc a n, x.write = false := by
  intro x hx; unfold ldAcc at hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; rfl

theorem after_store1 (s : S) (a : UInt64) (v : Nat) (x : UInt64) :
    (s.after (stAcc a 1 v)).st.mem x = if x = a then UInt8.ofNat v else s.st.mem x := by
  unfold S.after stAcc
  simp only [List.range, List.range.loop, List.map, List.filter, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.find?]
  by_cases h : x = a
  · subst h; simp
  · have : (a == x) = false := by simp; intro e; exact h e.symm
    simp [this, h]

end Shim.Proof
