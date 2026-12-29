import Shim.Proof.C.SFacts
import Shim.Proof.C.Copy
import Shim.Proof.A1i
import Shim.Proof.A3g
import Shim.Proof.Routines

/-!
# C: `KeysStay`

Two starts that differ only in the secrets page run in lockstep, as twins: equal but in the hidden bytes (the secrets page and its
copy) and in what the record says was stored there.  Until step 3's copy, they agree on the copy's page too (step 1's TAKE reads
two bytes of it).  The relation (`Rel`): at a point of A's invariant, in STOP (STOP's invariant), or at the kernel.
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false

variable {H : Hw} {s0 s s' : S}

/-! ## The copy's loads, and the secrets page's record -/

theorem rep_load {next : UInt64} (h : exec H next s (.rep .movsq) = some s') (h1 : s.reg 1 ≠ 0) :
    ∃ r ∈ s'.log, r.write = false ∧ r.addr = s.reg 6 + .ofNat 0 := by
  by_cases hdf : s.df = true
  · simp only [exec, hdf, if_true] at h; simp at h
  simp only [exec, hdf, h1, if_false, Bool.false_eq_true, Str.moves, Str.size, if_true] at h
  split at h
  · rename_i v e1 hv
    obtain ⟨e2, -, rfl⟩ := Option.map_eq_some_iff.mp h
    have he1 : e1 = (List.range 8).map fun i => (⟨s.reg 6 + .ofNat i, false, 0⟩ : Keyproof.Acc) := by
      unfold S.ld Keyproof.C.ld at hv; split at hv
      · simp only [Option.some.injEq, Prod.mk.injEq] at hv; exact hv.2.symm
      · simp at hv
    refine ⟨⟨s.rip, s.reg 6 + .ofNat 0, false, 0, s.st.shared (s.reg 6 + .ofNat 0)⟩, ?_, rfl, rfl⟩
    show _ ∈ s.log ++ recs s (e1 ++ e2)
    refine List.mem_append_right _ (List.mem_map.mpr ⟨⟨s.reg 6 + .ofNat 0, false, 0⟩, ?_, rfl⟩)
    rw [he1]; exact List.mem_append_left _ (List.mem_map.mpr ⟨0, by simp, rfl⟩)
  · simp at h

theorem secL_ne {s : S} (h : ∃ r ∈ s.log, r.write = false ∧ Secret0 r.addr.toNat) : secLoaded s ≠ [] := by
  obtain ⟨r, hr, hw, hx⟩ := h
  unfold secLoaded
  have : r ∈ s.log.filter fun r => !r.write && decide (Secret0 r.addr.toNat) := List.mem_filter.mpr ⟨hr, by simp [hw, hx]⟩
  exact List.ne_nil_of_mem (List.mem_map_of_mem (f := fun r : Rec => r.addr) this)

theorem secL_ex {s : S} (h : secLoaded s ≠ []) : ∃ r ∈ s.log, r.write = false ∧ Secret0 r.addr.toNat := by
  unfold secLoaded at h
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨r, hr, -⟩ := List.mem_map.mp ha
  obtain ⟨hr1, hr2⟩ := List.mem_filter.mp hr
  simp at hr2
  exact ⟨r, hr1, hr2.1, hr2.2⟩

theorem secL_ext {s s' : S} (he : Ext s s') (h : secLoaded s ≠ []) : secLoaded s' ≠ [] := by
  obtain ⟨r, hr, hw, hx⟩ := secL_ex h
  obtain ⟨t, ht⟩ := he
  exact secL_ne ⟨r, by rw [ht]; exact List.mem_append_left _ hr, hw, hx⟩

/-! ## A's steps, all together -/

theorem inv_next (hS : Start H s0) {p : Pt} (hI : Inv H s0 p s) (hk : Known H (.run s) (.run s')) :
    (∃ p', Inv H s0 p' s') ∨ AtKernel H s0 s' := by
  rcases Pt.parts p with h | h | h
  · exact .inl (A1.a1_next hS h hI hk)
  · cases p <;> simp [Pt.isA2] at h
    · exact .inl (A2.take_next' hS hI hk)
    · exact .inl (A2.pv_next' hS hI hk)
    · exact .inl (A2.zpage_next' hS hI hk)
    · exact .inl (A2.share_next' hS hI hk)
    · exact .inl (A2.psc_next' hS hI hk)
    · exact .inl (A2.msr_next' hS hI hk)
    · exact .inl (A2.puts_next' hS hI hk)
    · exact .inl (A2.putc_next' hS hI hk)
    · exact .inl (A2.io_next' hS hI hk)
    · exact .inl (A2.exit_next' hS hI hk)
    · exact .inl (A2.refuse_next' hS hI hk)
  · exact A3.a3_next hS h hI hk

/-! ## The relation -/

/-- The twins, and where the first is: at a point of A's invariant (and, until the copy is begun, twins on the copy's page
too), in STOP, or at the kernel. -/
def Rel (H : Hw) (s0 s1 s2 : S) : Prop :=
  (∃ p, Inv H s0 p s1 ∧ Tw Hidden s1 s2 ∧ (secLoaded s1 = [] → Tw Secret0 s1 s2)) ∨
  (∃ sa, Shim.Stop.StopInv H sa s1 ∧ Tw Hidden s1 s2) ∨
  (AtKernel H s0 s1 ∧ Tw Hidden s1 s2)

theorem rel_of_next (hS : Start H s0) {s1' s2' : S} (h : (∃ p', Inv H s0 p' s1') ∨ AtKernel H s0 s1')
    (ht : Tw Hidden s1' s2') (h0 : secLoaded s1' = [] → Tw Secret0 s1' s2') : Rel H s0 s1' s2' := by
  rcases h with ⟨p', hI'⟩ | hK
  · exact .inl ⟨p', hI', ht, h0⟩
  · exact .inr (.inr ⟨hK, ht⟩)

theorem secrets_of (h : (∃ p', Inv H s0 p' s') ∨ AtKernel H s0 s') : SecretLoads s' := by
  rcases h with ⟨p', hI'⟩ | hK
  · exact hI'.secrets
  · exact hK.secrets

/-- What a step from a twin leaves. -/
def Next (H : Hw) (s0 : S) (w1 w2 : W) : Prop := (w1 = .off ∧ w2 = .off) ∨ ∃ t1 t2, w1 = .run t1 ∧ w2 = .run t2 ∧ Rel H s0 t1 t2

/-! ## One step -/

/-- A step with a rule from a point. -/
theorem step_A (hS : Start H s0) {p : Pt} (hI : Inv H s0 p s) {s2 s1' : S} (ht : Tw Hidden s s2)
    (h0 : secLoaded s = [] → Tw Secret0 s s2) (hk : Known H (.run s) (.run s1')) :
    ∃ s2', Known H (.run s2) (.run s2') ∧ Rel H s0 s1' s2' := by
  have hs := sf_of_start hS
  have hok := stepOK_A hs hI
  have hn := inv_next hS hI hk
  obtain ⟨m, l, rfl, hm, hl⟩ := ht
  by_cases hsec : ∃ i, p = .sec i
  · obtain ⟨i, rfl⟩ := hsec
    have hreg := hI.regs
    simp only [RegsAt] at hreg
    have hiv : i ≤ 512 := by have := hI.valid; simpa [Pt.valid] using this
    have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_0093]; exact dec_b_0093 f)
    have he := known_exec hd (by intro q; simp) hk
    obtain ⟨m', l', hk2, ha, hl', hx⟩ := known_gen hm hl hok hk fun ins len hd' he' => by
      rw [hd] at hd'; simp only [Option.some.injEq, Prod.mk.injEq] at hd'; obtain ⟨rfl, rfl⟩ := hd'
      refine rep_copy_tw H _ hm hl he' fun h1 j hj => ?_
      have hi : i < 512 := by
        rcases Nat.lt_or_ge i 512 with h | h
        · exact h
        · exact absurd (by rw [hreg.2.2, show 512 - i = 0 by omega]; rfl) h1
      rw [hreg.2.1, u64_ofNat_add, UInt64.toNat_ofNat']; unfold Hidden CopyPage; omega
    refine ⟨_, hk2, rel_of_next hS hn ⟨m', l', rfl, ha, hl'⟩ fun e => absurd e ?_⟩
    rcases Nat.lt_or_ge i 512 with hi | hi
    · have h1 : s.reg 1 ≠ 0 := by
        rw [hreg.2.2]; intro e
        have := congrArg UInt64.toNat e
        rw [UInt64.toNat_ofNat'] at this; simp at this; omega
      obtain ⟨r, hr, hw, hra⟩ := rep_load he h1
      refine secL_ne ⟨r, hr, hw, ?_⟩
      rw [hra, hreg.1, u64_ofNat_add, UInt64.toNat_ofNat']; unfold Secret0; omega
    · apply secL_ext hx
      rw [hI.secLoads]; simp [secAt]; omega
  · have hns : ∀ i, p ≠ .sec i := fun i e => hsec ⟨i, e⟩
    obtain ⟨hld0, hldH⟩ := ldNew_A hs hI (secrets_of hn) hk hns
    by_cases h00 : secLoaded s = []
    · obtain ⟨m2, l2, e2, ha2, hl2⟩ := h0 h00
      have e2' : S.wm s m l = S.wm s m2 l2 := e2
      rw [e2']
      obtain ⟨m', l', hk2, ha, hl', -⟩ := known_tw ha2 hl2 (hok.mono secret_hidden) hk hld0
      exact ⟨_, hk2, rel_of_next hS hn (Tw.mono secret_hidden ⟨m', l', rfl, ha, hl'⟩) fun _ => ⟨m', l', rfl, ha, hl'⟩⟩
    · have hp : 0x93 ≤ posOf p := by
        have e := hI.secLoads
        rw [e] at h00
        cases p <;> simp_all [secAt] <;> omega
      obtain ⟨m', l', hk2, ha, hl', hx⟩ := known_tw hm hl hok hk (hldH hp)
      exact ⟨_, hk2, rel_of_next hS hn ⟨m', l', rfl, ha, hl'⟩ fun e => absurd e (secL_ext hx h00)⟩

/-- **One step of twins.** -/
theorem step_rel (hS : Start H s0) {s1 s2 : S} (hR : Rel H s0 s1 s2) (hin : InShim (.run s1)) {lab : Lab} {w1 : W}
    (hg : Go H lab (.run s1) w1) : ∃ w2, Go H lab (.run s2) w2 ∧ Next H s0 w1 w2 := by
  have hs := sf_of_start hS
  rcases hR with ⟨p, hI, ht, h0⟩ | ⟨sa, hst, ht⟩ | ⟨hK, ht⟩
  · cases hg with
    | step hk =>
      cases hk with
      | step a b c d e =>
        obtain ⟨s2', hk2, hr⟩ := step_A hS hI ht h0 (.step a b c d e)
        exact ⟨_, .step hk2, .inr ⟨_, _, rfl, rfl, hr⟩⟩
      | cr3 a b c d =>
        obtain ⟨s2', hk2, hr⟩ := step_A hS hI ht h0 (.cr3 a b c d)
        exact ⟨_, .step hk2, .inr ⟨_, _, rfl, rfl, hr⟩⟩
    | event g hd =>
      have hp : 0x170 < posOf p := Classical.byContradiction fun hp => noGate_A hs hI (by omega) g
      have hA := A3.inv_armed hS hI hp
      obtain ⟨m, l, rfl, hm, hl⟩ := ht
      obtain ⟨m', l', hd2, ha, hl', -⟩ := deliver_tw hm hl (delOK_armed hA) hd
      exact ⟨_, .event g hd2, .inr ⟨_, _, rfl, rfl,
        .inr (.inl ⟨s1, Shim.Stop.stopInv_start hA (.event g hd), m', l', rfl, ha, hl'⟩)⟩⟩
    | off => exact ⟨_, .off, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨m, l, rfl, hm, hl⟩ := ht
    cases hg with
    | step hk =>
      rcases Shim.Stop.stopInv_step hst (.go (.step hk)) with e | ⟨s1', e, hst'⟩
      · cases e; cases hk
      · cases e
        obtain ⟨m', l', hk2, ha, hl', -⟩ := known_tw hm hl (stepOK_S hs.cpos hst) hk (ldNew_S hst hst')
        exact ⟨_, .step hk2, .inr ⟨_, _, rfl, rfl, .inr (.inl ⟨sa, hst', m', l', rfl, ha, hl'⟩)⟩⟩
    | event g hd =>
      rcases Shim.Stop.stopInv_step hst (.go (.event g hd)) with e | ⟨s1', e, hst'⟩
      · cases e
      · cases e
        obtain ⟨m', l', hd2, ha, hl', -⟩ := deliver_tw hm hl (delOK_armed hst.1.armed) hd
        exact ⟨_, .event g hd2, .inr ⟨_, _, rfl, rfl, .inr (.inl ⟨sa, hst', m', l', rfl, ha, hl'⟩)⟩⟩
    | off => exact ⟨_, .off, .inl ⟨rfl, rfl⟩⟩
  · exfalso
    have hr := hK.rip
    change s1.rip.toNat ∈ shimAddrs at hin
    rw [hr, UInt64.toNat_ofNat'] at hin
    revert hin
    unfold kernelAt
    decide +kernel

/-! ## The run -/

theorem goRun_off : ∀ {ls : List Lab} {w : W}, GoRun H .off ls w → w = .off
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by
    cases h with
    | cons _ hg hr =>
      cases hg with
      | step hk => cases hk
      | off => exact goRun_off hr

theorem blank_tw {s1 s2 : S} (h : Tw Hidden s1 s2) : blank s1 = blank s2 := by
  obtain ⟨m, l, rfl, hm, hl⟩ := h
  unfold blank
  simp only [S.wm]
  congr 1
  · congr 1; funext a; split
    · rfl
    · exact hm a ‹_›

theorem inShim_tw {s1 s2 : S} (h : Tw Hidden s1 s2) (hin : InShim (.run s1)) : InShim (.run s2) := by
  obtain ⟨m, l, rfl, -, -⟩ := h; exact hin

theorem run_rel (hS : Start H s0) {w : W} {ls : List Lab} {w1 : W} (h : GoRun H w ls w1) :
    ∀ s1 s2, w = .run s1 → Rel H s0 s1 s2 → ∃ w2, GoRun H (.run s2) ls w2 ∧ w1.blank = w2.blank := by
  induction h with
  | nil =>
    intro s1 s2 e hR
    subst e
    have ht : Tw Hidden s1 s2 := by
      rcases hR with ⟨_, _, ht, _⟩ | ⟨_, _, ht⟩ | ⟨_, ht⟩ <;> exact ht
    exact ⟨_, .nil, by simp only [W.blank]; rw [blank_tw ht]⟩
  | cons hin hg hrest ih =>
    intro s1 s2 e hR
    subst e
    have ht : Tw Hidden s1 s2 := by
      rcases hR with ⟨_, _, ht, _⟩ | ⟨_, _, ht⟩ | ⟨_, ht⟩ <;> exact ht
    obtain ⟨w2, hg2, hn⟩ := step_rel hS hR hin hg
    rcases hn with ⟨rfl, rfl⟩ | ⟨t1, t2, rfl, rfl, hR'⟩
    · exact ⟨_, .cons (inShim_tw ht hin) hg2 hrest, rfl⟩
    · obtain ⟨w3, hr3, hb⟩ := ih t1 t2 rfl hR'
      exact ⟨w3, .cons (inShim_tw ht hin) hg2 hr3, hb⟩

/-- **Claim 3, `KeysStay`.** -/
theorem keysStay : Shim.KeysStay := by
  intro H s1 s2 ls w1 hS hb hr
  have hI := inv_start' hS
  have hl : s2.log = s1.log := (congrArg S.log hb).symm
  have e2 : s2 = S.wm s1 s2.st.mem s2.log := by
    have := congrArg (fun s => S.wm s s2.st.mem s2.log) hb
    exact this.symm
  have hm : Agr Secret0 s1.st.mem s2.st.mem := fun a ha => by
    have := congrFun (congrArg (fun s => s.st.mem) hb) a
    simp only [blank0, if_neg ha] at this
    exact this
  have ht0 : Tw Secret0 s1 s2 := ⟨_, _, e2, hm, by rw [hl]; rfl⟩
  exact run_rel hS hr s1 s2 rfl (.inl ⟨_, hI, ht0.mono secret_hidden, fun _ => ht0⟩)

end Shim.Proof.C
