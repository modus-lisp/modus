import Shim.Proof.Points

/-!
# The run's invariant is closed: the statements

What `Reaches` is proved from, split as proof/shim/README.md has it: A1 (steps 0 to 4, to LIDT), A2 (the routines, for any of
their calls), A3 (step 5 after LIDT, the last step, `AtKernel`).  Each `*_next` lemma: at a point of its part, the step the model
has a rule for (`Known`) goes to another point.  The run's induction (`inv_step`, then `Reaches` with STOP's invariant) uses
them with `inv_known` (no point is without a rule) and `inv_noGate` / `inv_armed` (events).

Stated here, proved in `Entry.lean` (A1), `Routines.lean` (A2), `Kernel.lean` (A3).  Each lemma that is not yet proved says
`sorry`.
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

/-! ## The start -/

/-- **A1, the start**: the start is the point `main 0`. -/
theorem inv_start {H : Hw} {s0 : S} (h : Start H s0) : Inv H s0 (.main 0) s0 := sorry

/-! ## The steps -/

/-- A1: steps 0 to 4.  At LIDT (`main 0x170`) the next point is `main 0x178`; the calls go to TAKE and SHARE's and GHCB-MSR's
first points, and come back from their returns; a refusal goes to TERMINATE (`refuse`). -/
theorem a1_next {H : Hw} {s0 s s' : S} {p : Pt} (hS : Start H s0) (hp : p.isA1 = true) (hI : Inv H s0 p s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := sorry

/-- A2: TAKE, for any of its calls (its range, and where it returns), with its PAGE-STATE, GHCB-MSR, and PVALIDATE's refusals. -/
theorem take_next {H : Hw} {s0 s s' : S} {t : TakeC} {k o : Nat} (hS : Start H s0) (hI : Inv H s0 (.take t k o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := sorry
theorem pv_next {H : Hw} {s0 s s' : S} {t : TakeC} {k o : Nat} {ok : Bool} (hS : Start H s0) (hI : Inv H s0 (.pv t k o ok) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := sorry
theorem zpage_next {H : Hw} {s0 s s' : S} {t : TakeC} {k i : Nat} (hS : Start H s0) (hI : Inv H s0 (.zpage t k i) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := sorry
/-- A2: SHARE, for either range. -/
theorem share_next {H : Hw} {s0 s s' : S} {c : ShareC} {k o : Nat} (hS : Start H s0) (hI : Inv H s0 (.share c k o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := sorry
/-- A2: PAGE-STATE, for TAKE or SHARE: its request, and its two refusals (TERMINATE 7). -/
theorem psc_next {H : Hw} {s0 s s' : S} {c : PscC} {k o : Nat} (hS : Start H s0) (hI : Inv H s0 (.psc c k o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := sorry
/-- A2: GHCB-MSR: WRMSR, VMGEXIT (the request), RDMSR, whatever the host answers. -/
theorem msr_next {H : Hw} {s0 s s' : S} {c : MsrC} {k o : Nat} (hS : Start H s0) (hI : Inv H s0 (.msr c k o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := sorry
/-- A2: step 5's message: PUTS, PUTC, IO-INFO (its stores to the GHCB, its refusal: TERMINATE 9), the GHCB exit. -/
theorem puts_next {H : Hw} {s0 s s' : S} {n o : Nat} (hS : Start H s0) (hI : Inv H s0 (.puts n o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := sorry
theorem putc_next {H : Hw} {s0 s s' : S} {n o : Nat} (hS : Start H s0) (hI : Inv H s0 (.putc n o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := sorry
theorem io_next {H : Hw} {s0 s s' : S} {n o : Nat} (hS : Start H s0) (hI : Inv H s0 (.io n o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := sorry
theorem exit_next {H : Hw} {s0 s s' : S} {n o : Nat} (hS : Start H s0) (hI : Inv H s0 (.exit n o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := sorry
/-- A2: TERMINATE, its request, and the HLT loop after it, for ever. -/
theorem refuse_next {H : Hw} {s0 s s' : S} {q : Pt} {c o : Nat} (hS : Start H s0) (hI : Inv H s0 (.refuse q c o) s)
    (hk : Known H (.run s) (.run s')) : ∃ p', Inv H s0 p' s' := sorry

/-- A3: step 5 after LIDT and the last step; its last instruction, JMP RAX, goes to the kernel as `AtKernel` says. -/
theorem a3_next {H : Hw} {s0 s s' : S} {p : Pt} (hS : Start H s0) (hp : p.isA3 = true) (hI : Inv H s0 p s)
    (hk : Known H (.run s) (.run s')) : (∃ p', Inv H s0 p' s') ∨ AtKernel H s0 s' := sorry

/-! ## Rules and events -/

/-- At every point the model has a rule (so `Step.wild` never happens). -/
theorem inv_known {H : Hw} {s0 s : S} {p : Pt} (hS : Start H s0) (hI : Inv H s0 p s) : ∃ w, Known H (.run s) w := sorry

/-- Before LIDT there is no gate: an event has no rule but `Step`'s "nothing changes" (stage 0's empty table). -/
theorem inv_noGate {H : Hw} {s0 s : S} {p : Pt} (hS : Start H s0) (hI : Inv H s0 p s) (hp : posOf p ≤ 0x170) :
    ¬ Stage0.GateFor s.idtr s.st.rmp := sorry

/-- After LIDT, STOP is armed. -/
theorem inv_armed {H : Hw} {s0 s : S} {p : Pt} (hS : Start H s0) (hI : Inv H s0 p s) (hp : 0x170 < posOf p) : Armed H s := sorry

/-- The invariant says what `Going` asks. -/
theorem inv_going {H : Hw} {s0 s : S} {p : Pt} (hS : Start H s0) (hI : Inv H s0 p s) : Going H s0 s := sorry

/-! ## One step -/

theorem deliver_guard {s : S} {v : Nat} {fr : List UInt64} {s1 : S} (h : deliver s v fr = some s1) :
    v < 256 ∧ (fr.length = 5 ∨ fr.length = 6) := by
  unfold deliver at h
  by_cases hc : v < 256 ∧ (fr.length = 5 ∨ fr.length = 6) ∧ s.cs.2 = true ∧ s.idtr.limit ≥ 16 * v + 15
  · exact ⟨hc.1, hc.2.1⟩
  · rw [if_pos hc] at h; simp at h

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

end Shim.Proof
