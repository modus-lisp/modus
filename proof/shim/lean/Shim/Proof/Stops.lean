import Shim.Proof.Stop.Dispatch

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
  rw [deliver_eq h hv hf]; simp

/-- An event delivered from a state with STOP armed starts STOP. -/
theorem stopInv_start (h : Armed H s) {v : Nat} {fr : List UInt64} (hg : Go H (.event v fr) (.run s) (.run s1)) : StopInv H s s1 := by
  have hb : Base H s s := ⟨h, ⟨[], by simp, by simp⟩, ⟨[], by simp, by simp [LogOK]⟩⟩
  cases hg with
  | event _ hd => exact good_deliver hb hd

/-- Every step from STOP, whatever the host does. -/
theorem stopInv_step {w : W} (h : StopInv H s s') (hs : Step H (.run s') w) : w = .off ∨ ∃ s'', w = .run s'' ∧ StopInv H s s'' := by
  have hn := good_next h
  cases hs with
  | go hg =>
    cases hg with
    | step hk => obtain ⟨s'', rfl, hg'⟩ := hn.2 _ hk; exact .inr ⟨_, rfl, hg'⟩
    | event _ hd => exact .inr ⟨_, rfl, good_deliver h.1 hd⟩
    | off => exact .inl rfl
  | wild hno => obtain ⟨w1, hk⟩ := hn.1; exact absurd hk (hno w1)
  | lost hv hf _ hd => rw [deliver_eq h.1.armed hv hf] at hd; exact absurd hd (by simp)

theorem stub_starts : ∀ v < 256, (0x2000 + 7 * v) ∈ Bytes.starts ∧ (0x2002 + 7 * v) ∈ Bytes.starts := by decide +kernel
theorem pcs_starts : ∀ p ∈ stopPcs, (p - 0x17000) ∈ Bytes.starts ∧ 0x2000 ≤ p - 0x17000 ∧ p - 0x17000 < 0x2A10 ∧ 0x17000 ≤ p := by
  decide +kernel

theorem in_stop {l : List Nat} (h : At s'.rip.toNat l s') : InStop s' := by
  unfold InStop
  rw [List.mem_map]
  unfold At at h
  split at h
  · obtain ⟨⟨v, hv, e | e⟩, -⟩ := h
    · exact ⟨0x2000 + 7 * v, List.mem_filter.mpr ⟨(stub_starts v hv).1, by simp; omega⟩, by rw [e]; unfold low; omega⟩
    · exact ⟨0x2002 + 7 * v, List.mem_filter.mpr ⟨(stub_starts v hv).2, by simp; omega⟩, by rw [e]; unfold low; omega⟩
  · obtain ⟨p1, p2, p3, p4⟩ := pcs_starts _ (good_pcs h)
    exact ⟨_, List.mem_filter.mpr ⟨p1, by simp; omega⟩, by unfold low; omega⟩

theorem inShim_of (h : InStop s') : InShim (.run s') := by
  unfold InStop at h; unfold InShim shimAddrs
  obtain ⟨o, ho, e⟩ := List.mem_map.mp h
  obtain ⟨h1, h2⟩ := List.mem_filter.mp ho
  simp only [decide_eq_true_eq] at h2
  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨h1, by simp; omega⟩, e⟩))

/-- What it says: in STOP (so in the shim) with a rule for the instruction; `Armed`; what it erases; its requests characters and
the end; its stores to shared memory in the GHCB or zeros; its loads not of the secrets page nor of its copy. -/
theorem stopInv_facts (h : StopInv H s s') :
    InStop s' ∧ InShim (.run s') ∧ (∃ w, Known H (.run s') w) ∧ Armed H s' ∧ Erased s' ∧
    (∃ t, s'.st.trace = s.st.trace ++ t ∧ ∀ e ∈ t, StopRequest e) ∧
    (∃ l, s'.log = s.log ++ l ∧ ∀ r ∈ l, (r.write = true → r.shared = true → GhcbPage r.addr ∨ r.val = 0) ∧
      (r.write = false → ¬ Hidden r.addr.toNat)) := by
  have hn := good_next h
  obtain ⟨hb, l, hk, hl, ha⟩ := h
  have hin : InStop s' := in_stop ha
  refine ⟨hin, inShim_of hin, hn.1, hb.armed, ⟨fun hr hst => ?_, fun hr => ?_⟩, hb.trace, hb.log⟩
  · have e : s'.rip.toNat = 0x19850 := by rw [hr]; rfl
    rw [e] at ha
    have ha' : AtM 0x19850 l s' := ha
    obtain ⟨-, h2, -⟩ := ha'
    rcases h2 with h2 | h2
    · exact absurd hst (by unfold stopping; omega)
    · exact h2
  · have e : s'.rip.toNat = 0x197C8 := by rw [hr]; rfl
    rw [e] at ha
    have ha' : AtM 0x197C8 l s' := ha
    obtain ⟨-, ⟨p1, p2, p3, p4, p5, p6⟩, -⟩ := ha'
    exact ⟨fun i hi => ⟨p1 i hi, p2 i hi, p3 i hi⟩, p4, p5, p6⟩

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
