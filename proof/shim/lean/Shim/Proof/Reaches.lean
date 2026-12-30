import Shim.Proof.Known
import Shim.Proof.Stops

/-!
# `Reaches`: the run's invariant is closed, and the run

The statements `Closure.lean` used to make with `sorry`, each proved here from its part: A1 (`A1.a1_next`, `inv_start'`), A2
(`A2.take_next'` and the other ten), A3 (`A3.a3_next`, `A3.inv_armed`), and `inv_known` (`Known.lean`: at every point the model
has a rule).  Then one step from a point (`inv_step`), and the run (`reaches`): by induction on `Run`, every state is off, at a
point, at the kernel as `AtKernel` says, or in STOP after an event delivered at a point after LIDT (STOP's invariant, `StopInv`,
from `Stops.lean`).
-/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

/-! ## The start -/

/-- **A1, the start**: the start is the point `main 0`. -/
theorem inv_start {H : Hw} {s0 : S} (h : Start H s0) : Inv H s0 (.main 0) s0 := inv_start' h

/-! ## The steps -/

/-- A1: steps 0 to 4.  At LIDT (`main 0x170`) the next point is `main 0x178`; the calls go to TAKE and SHARE's and GHCB-MSR's
first points, and come back from their returns; a refusal goes to TERMINATE (`refuse`). -/
theorem a1_next {H : Hw} {s0 s s' : S} {p : Pt} (hS : Start H s0) (hp : p.isA1 = true) (hI : Inv H s0 p s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := A1.a1_next hS hp hI hk

/-- A2: TAKE, for any of its calls (its range, and where it returns), with its PAGE-STATE, GHCB-MSR, and PVALIDATE's refusals. -/
theorem take_next {H : Hw} {s0 s s' : S} {t : TakeC} {k o : Nat} (hS : Start H s0) (hI : Inv H s0 (.take t k o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := A2.take_next' hS hI hk
theorem pv_next {H : Hw} {s0 s s' : S} {t : TakeC} {k o : Nat} {ok : Bool} (hS : Start H s0) (hI : Inv H s0 (.pv t k o ok) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := A2.pv_next' hS hI hk
theorem zpage_next {H : Hw} {s0 s s' : S} {t : TakeC} {k i : Nat} (hS : Start H s0) (hI : Inv H s0 (.zpage t k i) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := A2.zpage_next' hS hI hk
/-- A2: SHARE, for either range. -/
theorem share_next {H : Hw} {s0 s s' : S} {c : ShareC} {k o : Nat} (hS : Start H s0) (hI : Inv H s0 (.share c k o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := A2.share_next' hS hI hk
/-- A2: PAGE-STATE, for TAKE or SHARE: its request, and its two refusals (TERMINATE 7). -/
theorem psc_next {H : Hw} {s0 s s' : S} {c : PscC} {k o : Nat} (hS : Start H s0) (hI : Inv H s0 (.psc c k o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := A2.psc_next' hS hI hk
/-- A2: GHCB-MSR: WRMSR, VMGEXIT (the request), RDMSR, whatever the host answers. -/
theorem msr_next {H : Hw} {s0 s s' : S} {c : MsrC} {k o : Nat} (hS : Start H s0) (hI : Inv H s0 (.msr c k o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := A2.msr_next' hS hI hk
/-- A2: step 5's message: PUTS, PUTC, IO-INFO (its stores to the GHCB, its refusal: TERMINATE 9), the GHCB exit. -/
theorem puts_next {H : Hw} {s0 s s' : S} {n o : Nat} (hS : Start H s0) (hI : Inv H s0 (.puts n o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := A2.puts_next' hS hI hk
theorem putc_next {H : Hw} {s0 s s' : S} {n o : Nat} (hS : Start H s0) (hI : Inv H s0 (.putc n o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := A2.putc_next' hS hI hk
theorem io_next {H : Hw} {s0 s s' : S} {n o : Nat} (hS : Start H s0) (hI : Inv H s0 (.io n o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := A2.io_next' hS hI hk
theorem exit_next {H : Hw} {s0 s s' : S} {n o : Nat} (hS : Start H s0) (hI : Inv H s0 (.exit n o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := A2.exit_next' hS hI hk
/-- A2: TERMINATE, its request, and the HLT loop after it, for ever. -/
theorem refuse_next {H : Hw} {s0 s s' : S} {q : Pt} {c o : Nat} (hS : Start H s0) (hI : Inv H s0 (.refuse q c o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := A2.refuse_next' hS hI hk

/-- A3: step 5 after LIDT and the last step; its last instruction, JMP RAX, goes to the kernel as `AtKernel` says. -/
theorem a3_next {H : Hw} {s0 s s' : S} {p : Pt} (hS : Start H s0) (hp : p.isA3 = true) (hI : Inv H s0 p s)
    (hk : Known H (.run s) (.run s')) : (∃ p', Inv H s0 p' s') ∨ AtKernel H s0 s' := A3.a3_next hS hp hI hk

/-! ## Rules and events -/

/-- At every point the model has a rule (so `Step.wild` never happens). -/
theorem inv_known {H : Hw} {s0 s : S} {p : Pt} (hS : Start H s0) (hI : Inv H s0 p s) : ∃ w, Known H (.run s) w :=
  Kn.known hS hI

/-- Before LIDT there is no gate: an event has no rule but `Step`'s "nothing changes" (stage 0's empty table). -/
theorem inv_noGate {H : Hw} {s0 s : S} {p : Pt} (hS : Start H s0) (hI : Inv H s0 p s) (hp : posOf p ≤ 0x170) :
    ¬ Stage0.GateFor s.idtr s.st.rmp := by
  have hs := sf_of_start hS
  have hi : s.idtr = s0.idtr := by rw [hI.idtr, if_neg (by omega)]
  rintro ⟨v, -, n, hn, hl, -⟩
  rw [hi, hs.idt] at hl
  omega

/-- After LIDT, STOP is armed. -/
theorem inv_armed {H : Hw} {s0 s : S} {p : Pt} (hS : Start H s0) (hI : Inv H s0 p s) (hp : 0x170 < posOf p) : Armed H s :=
  A3.inv_armed hS hI hp

/-- A refusal's request to end the guest is one of STOP's requests. -/
theorem extraAt_stop (p : Pt) (hv : p.valid = true) : ∀ e ∈ extraAt p, StopRequest e := by
  intro e he
  cases p with
  | refuse q c o =>
    simp only [extraAt] at he
    split at he
    · simp only [List.mem_singleton] at he
      subst he
      have hc : c ≤ 9 := by
        simp only [Pt.valid, Bool.and_eq_true] at hv
        have h := hv.1.2
        cases q <;> simp [RefuseFrom] at h <;> omega
      exact .inr ⟨.ofNat c, by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; show c < 256; omega, rfl⟩
    · simp at he
  | _ => simp [extraAt] at he

/-- Where a point's instruction is: one of the listing's, in the blob or (the last step) in low RAM. -/
theorem inShim_of_inv {H : Hw} {s0 s : S} {p : Pt} (hI : Inv H s0 p s) : InShim (.run s) := by
  have hr := hI.rip
  have hv := hI.valid
  show s.rip.toNat ∈ shimAddrs
  rw [hr, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (addrOf_lt hv)]
  exact addrOf_shim hv

/-- The invariant says what `Going` asks. -/
theorem inv_going {H : Hw} {s0 s : S} {p : Pt} (hS : Start H s0) (hI : Inv H s0 p s) : Going H s0 s := by
  refine ⟨inShim_of_inv hI, inv_known hS hI, ?_, ⟨kOf p, extraAt p, by rw [hI.trace], extraAt_stop p hI.valid⟩, hI.shStores,
    hI.secrets⟩
  by_cases hp : posOf p ≤ 0x170
  · exact .inl (by rw [hI.idtr, if_neg (by omega)])
  · exact .inr (inv_armed hS hI (by omega))

/-! ## One step -/

/-- **One step from a point**: the host stops the CPU, or it goes to a point, or to the kernel, or an event comes after LIDT
(where STOP's invariant takes over: `Stops`). -/
theorem inv_step {H : Hw} {s0 s : S} {p : Pt} {w' : W} (hS : Start H s0) (hI : Inv H s0 p s) (hs : Step H (.run s) w') :
    w' = .off ∨ (∃ p' s', w' = .run s' ∧ Inv H s0 p' s') ∨ (∃ s', w' = .run s' ∧ AtKernel H s0 s') ∨
      (Armed H s ∧ EventAt s w') := by
  have next : ∀ s', Known H (.run s) (.run s') → (∃ p', Inv H s0 p' s') ∨ AtKernel H s0 s' := fun s' hk => by
    rcases Pt.parts p with h | h | h
    · exact .inl (a1_next hS h hI hk)
    · cases p <;> simp [Pt.isA2] at h
      · exact .inl (take_next hS hI hk)
      · exact .inl (pv_next hS hI hk)
      · exact .inl (zpage_next hS hI hk)
      · exact .inl (share_next hS hI hk)
      · exact .inl (psc_next hS hI hk)
      · exact .inl (msr_next hS hI hk)
      · exact .inl (puts_next hS hI hk)
      · exact .inl (putc_next hS hI hk)
      · exact .inl (io_next hS hI hk)
      · exact .inl (exit_next hS hI hk)
      · exact .inl (refuse_next hS hI hk)
    · exact a3_next hS h hI hk
  have known : ∀ w, Known H (.run s) w → (∃ p' s', w = .run s' ∧ Inv H s0 p' s') ∨ (∃ s', w = .run s' ∧ AtKernel H s0 s') :=
    fun w hk => by
      cases w with
      | off => cases hk
      | run s' =>
        rcases next s' hk with ⟨p', h⟩ | h
        · exact .inl ⟨p', s', rfl, h⟩
        · exact .inr ⟨s', rfl, h⟩
  have gate : Stage0.GateFor s.idtr s.st.rmp → Armed H s := fun g =>
    if hp : posOf p ≤ 0x170 then absurd g (inv_noGate hS hI hp) else inv_armed hS hI (by omega)
  cases hs with
  | go hg =>
    cases hg with
    | step hk => exact (known _ hk).elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h)))
    | event g hd =>
      obtain ⟨hv, hl⟩ := deliver_guard hd
      exact .inr (.inr (.inr ⟨gate g, _, _, hv, hl, g, .inr ⟨_, hd, rfl⟩⟩))
    | off => exact .inl rfl
  | wild hn => exact absurd (inv_known hS hI) (fun ⟨w, hw⟩ => hn w hw)
  | lost hv hl g hd => exact .inr (.inr (.inr ⟨gate g, _, _, hv, hl, g, .inl hd⟩))

/-! ## The run -/

/-- Where a run from the start can be: stopped; at a point; at the kernel; or in STOP, after an event delivered at a point
after LIDT. -/
def Where (H : Hw) (s0 : S) (w : W) : Prop :=
  w = .off ∨ (∃ p s, w = .run s ∧ Inv H s0 p s) ∨ (∃ s, w = .run s ∧ AtKernel H s0 s) ∨
    ∃ p sa s, w = .run s ∧ Inv H s0 p sa ∧ 0x170 < posOf p ∧ Shim.Stop.StopInv H sa s

/-- The kernel's first instruction is not the shim's. -/
theorem kernel_not_shim {H : Hw} {s0 s : S} (h : AtKernel H s0 s) : ¬ InShim (.run s) := by
  show ¬ s.rip.toNat ∈ shimAddrs
  rw [h.rip, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold kernelAt; omega)]
  exact kernelAt_not_shim

theorem where_step {H : Hw} {s0 : S} (hS : Start H s0) {w w' : W} (h : Where H s0 w) (hin : InShim w) (hs : Step H w w') :
    Where H s0 w' := by
  rcases h with rfl | ⟨p, s, rfl, hI⟩ | ⟨s, rfl, hK⟩ | ⟨p, sa, s, rfl, hI, hp, hst⟩
  · cases hs with
    | go hg =>
      cases hg with
      | step hk => cases hk
      | off => exact .inl rfl
  · rcases inv_step hS hI hs with h | ⟨p', s', rfl, h⟩ | ⟨s', rfl, h⟩ | ⟨hA, v, fr, hv, hl, g, hd | ⟨s1, hd, rfl⟩⟩
    · exact .inl h
    · exact .inr (.inl ⟨p', s', rfl, h⟩)
    · exact .inr (.inr (.inl ⟨s', rfl, h⟩))
    · exact absurd hd (Shim.Stop.armed_deliver hA hv hl)
    · have hp : 0x170 < posOf p := Nat.lt_of_not_le fun hp => inv_noGate hS hI hp g
      exact .inr (.inr (.inr ⟨p, s, s1, rfl, hI, hp, Shim.Stop.stopInv_start hA (.event g hd)⟩))
  · exact absurd hin (kernel_not_shim hK)
  · rcases Shim.Stop.stopInv_step hst hs with h | ⟨s'', rfl, h⟩
    · exact .inl h
    · exact .inr (.inr (.inr ⟨p, sa, s'', rfl, hI, hp, h⟩))

/-- In STOP after an event at a point: what `Going` asks. -/
theorem going_stop {H : Hw} {s0 sa s : S} {p : Pt} (hS : Start H s0) (hI : Inv H s0 p sa) (hp : 0x170 < posOf p)
    (hst : Shim.Stop.StopInv H sa s) : Going H s0 s := by
  obtain ⟨-, hin, hk, hA, -, ⟨t, ht, htr⟩, ⟨l, hl, hlog⟩⟩ := Shim.Stop.stopInv_facts hst
  refine ⟨hin, hk, .inr hA, ⟨kOf p, extraAt p ++ t, ?_, ?_⟩, ?_, ?_⟩
  · rw [ht, hI.trace]; simp
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact extraAt_stop p hI.valid e h
    · exact htr e h
  · intro r hr hw hsh
    rw [hl] at hr
    rcases List.mem_append.mp hr with h | h
    · exact hI.shStores r h hw hsh
    · exact (hlog r h).1 hw hsh
  · obtain ⟨g1, g2, g3⟩ := hI.secrets
    have hf : l.filter (fun r => !r.write && decide (Secret0 r.addr.toNat)) = [] :=
      List.filter_eq_nil_iff.mpr (fun r h => by
        cases hw : r.write
        · have := (hlog r h).2 hw; unfold Hidden at this; simp only [hw, Bool.not_false, Bool.true_and,
            decide_eq_true_eq]; exact fun h' => this (.inl h')
        · simp)
    refine ⟨fun r hr hw hs => ?_, fun r hr hw hs => ?_, ?_⟩
    · rw [hl] at hr
      rcases List.mem_append.mp hr with h | h
      · exact g1 r h hw hs
      · exact absurd (.inl hs) ((hlog r h).2 hw)
    · rw [hl] at hr
      rcases List.mem_append.mp hr with h | h
      · exact g2 r h hw hs
      · exact absurd (.inr hs) ((hlog r h).2 hw)
    · rw [hl, List.filter_append, hf, List.append_nil]; exact g3

/-- **Part 1 of the claim.** -/
theorem reaches : Reaches := by
  intro H s0 hS w hr
  have key : Where H s0 w := by
    induction hr with
    | refl => exact .inr (.inl ⟨.main 0, s0, rfl, inv_start hS⟩)
    | step _ hin hs ih => exact where_step hS ih hin hs
  rcases key with rfl | ⟨p, s, rfl, hI⟩ | ⟨s, rfl, hK⟩ | ⟨p, sa, s, rfl, hI, hp, hst⟩
  · exact .inl rfl
  · exact .inr ⟨s, rfl, .inl (inv_going hS hI)⟩
  · exact .inr ⟨s, rfl, .inr hK⟩
  · exact .inr ⟨s, rfl, .inl (going_stop hS hI hp hst)⟩

end Shim.Proof
