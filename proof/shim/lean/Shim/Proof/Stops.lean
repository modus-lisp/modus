import Shim.Proof.Stop.Inv

/-!
# `Stops`: STOP, from any state with it armed

`StopInv H s s'`: `s'` is a state of STOP's run after an event delivered in `s`, where STOP was armed (`Armed H s`).  It is what
the other parts cite: delivery from an armed state goes there (`stopInv_start`) and never fails (`armed_deliver`), it is closed under
every step the model has, wild and lost ones included (`stopInv_step`), and it says what `Stops`, `Reaches` and `SecretLoads` need
(`stopInv_facts`).
-/

namespace Shim.Stop
open Snpfw Snpfw.Fwl Stage0

set_option autoImplicit false

variable {H : Hw} {s s' s1 : S}

/-- **STOP's invariant**, `s` being the state the event was delivered in. -/
def StopInv (H : Hw) (s s' : S) : Prop := Good H s s'

/-- From a state with STOP armed, delivery of any event with a frame of five or six words has a rule. -/
theorem armed_deliver (h : Armed H s) {v : Nat} {fr : List UInt64} (hv : v < 256) (hf : fr.length = 5 ∨ fr.length = 6) :
    deliver s v fr ≠ none := by
  sorry

/-- An event delivered from a state with STOP armed starts STOP. -/
theorem stopInv_start (h : Armed H s) {v : Nat} {fr : List UInt64} (hg : Go H (.event v fr) (.run s) (.run s1)) : StopInv H s s1 := by
  sorry

/-- Every step from STOP, whatever the host does. -/
theorem stopInv_step {w : W} (h : StopInv H s s') (hs : Step H (.run s') w) : w = .off ∨ ∃ s'', w = .run s'' ∧ StopInv H s s'' := by
  sorry

/-- What it says: in STOP (so in the shim) with a rule for the instruction; `Armed`; what it erases; its requests characters and
the end; its stores to shared memory in the GHCB or zeros; its loads not of the secrets page nor of its copy. -/
theorem stopInv_facts (h : StopInv H s s') :
    InStop s' ∧ InShim (.run s') ∧ (∃ w, Known H (.run s') w) ∧ Armed H s' ∧ Erased s' ∧
    (∃ t, s'.st.trace = s.st.trace ++ t ∧ ∀ e ∈ t, StopRequest e) ∧
    (∃ l, s'.log = s.log ++ l ∧ ∀ r ∈ l, (r.write = true → r.shared = true → GhcbPage r.addr ∨ r.val = 0) ∧
      (r.write = false → ¬ Hidden r.addr.toNat)) := by
  sorry

/-- **Part 2 of the claim.** -/
theorem stops : Stops := by
  intro H s v fr s1 ha hg w hr
  have key : ∀ w, Reach H (.run s1) w → w = .off ∨ ∃ s', w = .run s' ∧ StopInv H s s' := by
    intro w hr
    induction hr with
    | refl => exact .inr ⟨s1, rfl, stopInv_start ha hg⟩
    | step _ hs ih =>
      rcases ih with rfl | ⟨s', rfl, hi⟩
      · cases hs with
        | go hgo => cases hgo with
          | step hk => cases hk
          | off => exact .inl rfl
      · exact stopInv_step hi hs
  rcases key w hr with rfl | ⟨s', rfl, hi⟩
  · exact .inl rfl
  · obtain ⟨hin, -, -, -, he, ht, l, hl, hl2⟩ := stopInv_facts hi
    refine .inr ⟨s', rfl, hin, he, ht, fun r hr => ?_⟩
    rw [hl, List.drop_left] at hr
    exact (hl2 r hr).1

end Shim.Stop
