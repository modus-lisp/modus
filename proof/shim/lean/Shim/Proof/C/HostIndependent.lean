import Shim.Proof.C.HDisp

/-!
# C: claim 4, `HostIndependent`

Two runs from host twins, the second's host answering otherwise and failing PVALIDATE otherwise, as the host does the same:
step by step the first is at a point of A's invariant, in STOP or at the kernel, and the two are twins (`Ag`) with RAX, RDX and
the flags as the kind of the first's instruction asks (`Goal`).  A step from each is `HDisp.lean`'s; an event is delivered to
both alike, to a stub, where nothing is asked of RAX, RDX and the flags.  Twins are the same (`same_of`).
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false

variable {H : Hw} {pv : Nat → UInt64} {s0 sa t1 t2 t1' t2' : S}

/-- Where the first run is. -/
def Where (H : Hw) (s0 t : S) : Prop := (∃ p, Inv H s0 p t) ∨ (∃ sa, Shim.Stop.StopInv H sa t) ∨ AtKernel H s0 t

def RelH (H : Hw) (s0 t1 t2 : S) : Prop := Where H s0 t1 ∧ Goal t1 t2

theorem step_S (hst : Shim.Stop.StopInv H sa t1) (c : Ctx H pv t1 t2 t1' t2') (hn0 : ¬ End0 t1) : Goal t1' t2' := by
  have hst' := hst
  obtain ⟨hb, l, hk, hl, ha⟩ := hst'
  unfold Shim.Stop.At at ha
  generalize hpc : t1.rip.toNat = pc at ha
  have hr : t1.rip = .ofNat pc := by rw [← hpc, UInt64.ofNat_toNat]
  split at ha
  · obtain ⟨⟨v, hv, e | e⟩, -⟩ := ha
    · subst e; exact s_st0 hb.armed hr hv c
    · subst e; exact s_st1 hb.armed hr hv c
  · exact hstep_S0 hst (Shim.Stop.good_pcs ha) hr c hn0

theorem step_P (hS : Start H s0) {p : Pt} (hI : Inv H s0 p t1) (c : Ctx H pv t1 t2 t1' t2') (hn0 : ¬ End0 t1) :
    Goal t1' t2' := by
  cases ht : p.isTail
  · exact hstep_A (sf_of_start hS) hI ht c hn0
  · exact hstep_T (sf_of_start hS) hI ht c hn0

theorem not_kernel (hK : AtKernel H s0 t1) (hin : InShim (.run t1)) : False := by
  have hr := hK.rip
  change t1.rip.toNat ∈ shimAddrs at hin
  rw [hr, UInt64.toNat_ofNat'] at hin
  revert hin
  unfold kernelAt
  decide +kernel

/-- An event delivered with STOP armed: to a stub, of kind `x`. -/
theorem goal_event (hA : Armed H t1) {v : Nat} {fr : List UInt64} (hag : Ag t1 t2) (h1 : deliver t1 v fr = some t1')
    (h2 : deliver t2 v fr = some t2') : Goal t1' t2' := by
  refine ⟨ag_deliver hag h1 h2, ?_⟩
  obtain ⟨hv, hf⟩ := Shim.Stop.deliver_cond h1
  rw [Shim.Stop.deliver_eq hA hv hf, Option.some.injEq] at h1
  subst h1
  show (kindAt (UInt64.ofNat (0x19000 + 7 * v)).toNat).holds _ _
  rw [tn (by omega), kind_stub0 v hv]
  trivial

/-- **One step of both runs.** -/
theorem go_rel (hS : Start H s0) (hR : RelH H s0 t1 t2) (hin : InShim (.run t1)) (hn0 : ¬ End0 t1) {l : Lab}
    (g1 : Go H l (.run t1) (.run t1')) (g2 : Go (H.pv pv) l (.run t2) (.run t2')) (n1 : ¬ End0 t1') (n2 : ¬ End0 t2') :
    RelH H s0 t1' t2' := by
  obtain ⟨hw, hag, hk⟩ := hR
  have hs := sf_of_start hS
  cases g1 with
  | step hk1 =>
    cases g2 with
    | step hk2 =>
      have c : Ctx H pv t1 t2 t1' t2' := ⟨hag, hk, hk1, hk2, n1, n2⟩
      rcases hw with ⟨p, hI⟩ | ⟨sa, hst⟩ | hK
      · refine ⟨?_, step_P hS hI c hn0⟩
        rcases inv_next hS hI hk1 with h | h
        · exact .inl h
        · exact .inr (.inr h)
      · refine ⟨?_, step_S hst c hn0⟩
        rcases Shim.Stop.stopInv_step hst (.go (.step hk1)) with e | ⟨s1', e, hst'⟩
        · cases e
        · cases e; exact .inr (.inl ⟨sa, hst'⟩)
      · exact (not_kernel hK hin).elim
  | event g hd =>
    cases g2 with
    | event _ hd2 =>
      rcases hw with ⟨p, hI⟩ | ⟨sa, hst⟩ | hK
      · have hp : 0x170 < posOf p := Classical.byContradiction fun hp => noGate_A hs hI (by omega) g
        have hA := A3.inv_armed hS hI hp
        exact ⟨.inr (.inl ⟨t1, Shim.Stop.stopInv_start hA (.event g hd)⟩), goal_event hA hag hd hd2⟩
      · rcases Shim.Stop.stopInv_step hst (.go (.event g hd)) with e | ⟨s1', e, hst'⟩
        · cases e
        · cases e; exact ⟨.inr (.inl ⟨sa, hst'⟩), goal_event hst.1.armed hag hd hd2⟩
      · exact (not_kernel hK hin).elim

theorem head_not {H : Hw} {E : S → Prop} {s : S} {ls : List Lab} {w : W} (h : GoUntil H E (.run s) ls w) : ¬ E s := by
  cases h with
  | nil h => exact h
  | cons h _ _ _ => exact h

theorem goUntil_off {H : Hw} {E : S → Prop} {ls : List Lab} {w : W} (h : GoUntil H E .off ls w) : False := by
  cases h

/-- **The runs.** -/
theorem run_relH (hS : Start H s0) {E1 E2 : S → Prop} (hE1 : ∀ s, ¬ E1 s → ¬ End0 s) (hE2 : ∀ s, ¬ E2 s → ¬ End0 s) :
    ∀ (ls : List Lab) {t1 t2 u1 u2 : S}, RelH H s0 t1 t2 → GoUntil H E1 (.run t1) ls (.run u1) →
      GoUntil (H.pv pv) E2 (.run t2) ls (.run u2) → RelH H s0 u1 u2
  | [], _, _, _, _, hR, h1, h2 => by
    cases h1; cases h2; exact hR
  | _ :: ls, _, _, _, _, hR, h1, h2 => by
    cases h1 with
    | @cons _ w1 _ _ _ hn hin g1 r1 =>
      cases h2 with
      | @cons _ w2 _ _ _ hn2 _ g2 r2 =>
        cases w1 with
        | off => exact (goUntil_off r1).elim
        | run t1' =>
          cases w2 with
          | off => exact (goUntil_off r2).elim
          | run t2' =>
            exact run_relH hS hE1 hE2 ls (go_rel hS hR hin (hE1 _ hn) g1 g2 (hE1 _ (head_not r1)) (hE2 _ (head_not r2))) r1 r2

/-- **Claim 4, `HostIndependent`.** -/
theorem hostIndependent : Shim.HostIndependent := by
  intro H1 H2 s1 s2 ls t1 t2 hS hH ht r1 r2
  have e : H2 = H1.pv H2.pvalidate := hH
  rw [e] at r2
  have hI := inv_start' hS
  have hag : Ag s1 s2 :=
    ⟨(congrArg (fun s : S => s.rip) ht).symm, fun r _ _ => congrFun (congrArg (fun s : S => s.reg) ht).symm r,
      (congrArg (fun s : S => s.xmm) ht).symm, (congrArg (fun s : S => s.intr) ht).symm, (congrArg (fun s : S => s.df) ht).symm,
      (congrArg (fun s : S => s.tf) ht).symm, (congrArg (fun s : S => s.cr0) ht).symm, (congrArg (fun s : S => s.cr2) ht).symm,
      (congrArg (fun s : S => s.cr3) ht).symm, (congrArg (fun s : S => s.cr4) ht).symm, (congrArg (fun s : S => s.efer) ht).symm,
      (congrArg (fun s : S => s.cs) ht).symm, (congrArg (fun s : S => s.gdtr) ht).symm, (congrArg (fun s : S => s.idtr) ht).symm,
      (congrArg (fun s : S => s.tr) ht).symm, (congrArg (fun s : S => s.st.nexit) ht).symm,
      (congrArg (fun s : S => s.st.rmp) ht).symm, (congrArg (fun s : S => s.st.trace) ht).symm,
      (congrArg (fun s : S => s.st.mem) ht).symm, (congrArg (fun s : S => s.st.shared) ht).symm,
      (congrArg (fun s : S => s.st.nload) ht).symm, (congrArg (fun s : S => s.st.seen) ht).symm,
      (congrArg (fun s : S => s.log) ht).symm, (congrArg (fun s : S => s.npv) ht).symm⟩
  have hk : (kindAt s1.rip.toNat).holds s1 s2 := by
    rw [kind_at hI, show kindAt (addrOf (.main 0)) = .eq by decide]
    exact ⟨congrFun (congrArg (fun s : S => s.reg) ht).symm 0, congrFun (congrArg (fun s : S => s.reg) ht).symm 2,
      (congrArg (fun s : S => s.fl) ht).symm⟩
  exact same_of (run_relH hS (fun _ h => end0_of h) (fun _ h => end0_of h) ls ⟨.inl ⟨_, hI⟩, hag, hk⟩ r1 r2).2.1

end Shim.Proof.C
