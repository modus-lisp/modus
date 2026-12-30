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

/-- After step 1's TAKE, low RAM is all validated. -/
theorem vAt_low {p : Pt} (hv : p.valid = true) (h : 0x2B < posOf p) : vAt p .low = 0xA0000 := by
  induction p with
  | main o => simp only [posOf] at h; simp only [vAt, TakeC.rank, TakeC.hi, TakeC.lo]; repeat' split <;> try omega
  | take t k o | pv t k o _ | zpage t k o =>
    cases t <;> simp [posOf, TakeC.at] at h <;> simp [vAt, TakeC.rank, TakeC.hi, TakeC.lo]
  | psc cc k o =>
    cases cc with
    | take t => cases t <;> simp [posOf, TakeC.at] at h <;> simp [vAt, TakeC.rank, TakeC.hi, TakeC.lo]
    | share c => simp [vAt, TakeC.rank, TakeC.hi, TakeC.lo]
  | msr cc k o =>
    cases cc with
    | psc cc =>
      cases cc with
      | take t => cases t <;> simp [posOf, TakeC.at] at h <;> simp [vAt, TakeC.rank, TakeC.hi, TakeC.lo]
      | share c => simp [vAt, TakeC.rank, TakeC.hi, TakeC.lo]
    | ghcb => simp [vAt, TakeC.rank, TakeC.hi, TakeC.lo]
  | refuse q cd o ih =>
    simp only [Pt.valid, Bool.and_eq_true] at hv
    simp only [vAt]; exact ih hv.1.1 h
  | _ => simp [vAt, TakeC.rank, TakeC.hi, TakeC.lo]

/-- Low RAM is the guest's alone from step 1 on. -/
theorem priv_low {H : Hw} {s0 s : S} {p : Pt} (hs : SF H s0) (hI : Inv H s0 p s) (hp : 0x2B < posOf p) {x : UInt64}
    (hx : x.toNat < 0xA0000) : s.priv x = true := by
  unfold S.priv
  have hsh : s.st.shared x = false := by
    rw [hI.shared]; unfold sharedAt
    split
    · simp only [decide_eq_false_iff_not]; unfold SharedRegion ramEnd; omega
    · rw [Bool.eq_false_iff]; intro e; have := (hs.shared x (by omega)).mp e; omega
  have hrmp : s.st.rmp (pageOf x) = true := by
    rw [hI.rmp]; unfold rmpAt
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq]
    refine .inr ⟨by rw [pageOf_toNat]; omega, .low, by simp [takes], ?_⟩
    rw [vAt_low hI.valid hp, pageOf_toNat]; simp [TakeC.lo]; omega
  simp [hsh, hrmp]; omega


/-! ## Comparing memory at two points -/

theorem stkOv_out (w : Nat × Nat × Nat) (m : UInt64 → UInt8) {x : UInt64} (hx : x.toNat < stkTop - 24 ∨ stkTop ≤ x.toNat) :
    stkOv w m x = m x := by
  unfold stkOv ovl; unfold stkTop at hx
  rw [if_neg (by unfold stkTop; omega), if_neg (by unfold stkTop; omega), if_neg (by unfold stkTop; omega)]

theorem stkOv_in (w : Nat × Nat × Nat) (m m' : UInt64 → UInt8) {x : UInt64} (hx : stkTop - 24 ≤ x.toNat ∧ x.toNat < stkTop) :
    stkOv w m x = stkOv w m' x := by
  unfold stkOv ovl; unfold stkTop at hx
  by_cases h1 : stkTop - 24 ≤ x.toNat ∧ x.toNat < stkTop - 24 + 8
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : stkTop - 16 ≤ x.toNat ∧ x.toNat < stkTop - 16 + 8
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2, if_neg h2, if_pos (by unfold stkTop at *; omega), if_pos (by unfold stkTop at *; omega)]

/-- Two points with the same stack words: memory the same but where their phases differ. -/
theorem memAt_cmp {c : Nat} {m0 : UInt64 → UInt8} {p p' : Pt} (h1 : posOf p ≤ 0x1DA) (h2 : posOf p' ≤ 0x1DA)
    (hw : stkAt p' = stkAt p) {x : UInt64} (hx : x.toNat < stkTop - 24 ∨ stkTop ≤ x.toNat → phaseMem c m0 p' x = phaseMem c m0 p x) :
    memAt c p' m0 x = memAt c p m0 x := by
  rw [memAt_of h1, memAt_of h2, hw]
  by_cases g : x.toNat < stkTop - 24 ∨ stkTop ≤ x.toNat
  · rw [stkOv_out _ _ g, stkOv_out _ _ g]; exact hx g
  · exact stkOv_in _ _ _ (by omega)

/-- The bytes of a load of eight. -/
theorem ldVal_byte (s : S) (a : UInt64) {j : Nat} (hj : j < 8) : UInt8.ofNat (ldVal s a 8 / 256 ^ j) = s.st.mem (a + .ofNat j) := by
  unfold ldVal
  simp only [List.range, List.range.loop, List.foldr]
  have := fun k => (s.st.mem (a + UInt64.ofNat k)).toNat_lt
  have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3; have h4 := this 4; have h5 := this 5
  have h6 := this 6; have h7 := this 7
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat']
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow] <;> omega

end Shim.Proof
