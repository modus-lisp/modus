import Shim.Proof.Points

/-!
# The run's points, by part

What `Reaches` is proved from, split as proof/shim/README.md has it: A1 (steps 0 to 4, to LIDT), A2 (the routines, for any of
their calls), A3 (step 5 after LIDT, the last step, `AtKernel`).  Here only the split itself (`Pt.isA1`, `Pt.isA2`, `Pt.isA3`);
the closure lemmas (each `*_next`: at a point of its part, the step the model has a rule for goes to another point), `inv_known`,
`inv_noGate`, `inv_armed`, `inv_going` and the run's induction (`inv_step`, `reaches`) are stated and proved in `Reaches.lean`,
which imports every part.
-/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

/-- The points of A1: steps 0 to 4, up to and with LIDT, the straight-line code and its loops. -/
def Pt.isA1 : Pt → Bool
  | .main o => o ≤ 0x170
  | .low _ | .sec _ | .zsec _ | .cpuid _ | .pd _ _ | .zap _ _ => true
  | _ => false

/-- The points of A2: inside a routine, or in TERMINATE. -/
def Pt.isA2 : Pt → Bool
  | .take .. | .pv .. | .zpage .. | .share .. | .psc .. | .msr .. | .puts .. | .putc .. | .io .. | .exit .. | .refuse .. => true
  | _ => false

/-- The points of A3: step 5 after LIDT, the last step. -/
def Pt.isA3 : Pt → Bool
  | .main o => 0x170 < o
  | .tail _ | .kmov _ | .kzero _ => true
  | _ => false

theorem Pt.parts (p : Pt) : p.isA1 = true ∨ p.isA2 = true ∨ p.isA3 = true := by
  cases p <;> simp [Pt.isA1, Pt.isA2, Pt.isA3] <;> omega

theorem deliver_guard {s : S} {v : Nat} {fr : List UInt64} {s1 : S} (h : deliver s v fr = some s1) :
    v < 256 ∧ (fr.length = 5 ∨ fr.length = 6) := by
  unfold deliver at h
  by_cases hc : v < 256 ∧ (fr.length = 5 ∨ fr.length = 6) ∧ s.cs.2 = true ∧ s.idtr.limit ≥ 16 * v + 15
  · exact ⟨hc.1, hc.2.1⟩
  · rw [if_pos hc] at h; simp at h

end Shim.Proof
