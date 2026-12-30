import Shim.Proof.C.LdA
import Shim.Proof.Stops

/-!
# C: in STOP, and at events, what a step reads avoids the hidden bytes
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false

variable {H : Hw} {s0 s s' sa : S}

theorem fetch_getD {L : List UInt8} (hf : s.fetch = Shim.Stop.ov s.fetch L) {i : Nat} (hi : i < L.length) :
    s.fetch i = L.getD i 0 := by
  have := congrFun hf i; rw [this]; unfold Shim.Stop.ov; simp [hi]

/-- The instruction in STOP or a stub: its bytes, outside the hidden bytes, and what the decoder makes of them. -/
theorem code_S (h : Shim.Stop.StopInv H sa s) :
    ∃ L r, L.length ≤ 16 ∧ (∀ i < L.length, s.fetch i = L.getD i 0) ∧ DecL s.rip L r ∧ spec r = false ∧
      (∀ i < 16, ¬ Hidden (s.rip + .ofNat i).toNat) := by
  obtain ⟨hb, l, hk, hl, ha⟩ := h
  have hA := hb.armed
  have nh : ∀ pc, 0x19000 ≤ pc → pc < 0x19A10 → s.rip = .ofNat pc → ∀ i < 16, ¬ Hidden (s.rip + .ofNat i).toNat :=
    fun pc h1 h2 e i hi => by
      rw [e, Shim.Stop.u64_ofNat_add, UInt64.toNat_ofNat']; unfold Hidden Secret0 CopyPage; omega
  unfold Shim.Stop.At at ha
  generalize hpc : s.rip.toNat = pc at ha
  have hr : s.rip = .ofNat pc := by rw [← hpc, UInt64.ofNat_toNat]
  split at ha
  · obtain ⟨⟨v, hv, e | e⟩, -⟩ := ha
    · rw [e] at hr
      have hf := Shim.Stop.fetch_ov hA hr (by omega) (by unfold stoppingAt low; omega) (n := 2)
      refine ⟨_, some (.movR8 0 (UInt8.ofNat v), 2), by simp [Shim.Stop.codeL], fun i hi => fetch_getD hf hi, ?_, rfl,
        nh _ (by omega) (by omega) hr⟩
      rw [hr, Shim.Stop.codeL_stub0 hv]; exact Shim.Stop.dec_stub0 v
    · rw [e] at hr
      have hf := Shim.Stop.fetch_ov hA hr (by omega) (by unfold stoppingAt low; omega) (n := 5)
      refine ⟨_, some (.k (.jmp 0x19700), 5), by simp [Shim.Stop.codeL], fun i hi => fetch_getD hf hi, ?_, rfl,
        nh _ (by omega) (by omega) hr⟩
      rw [hr, Shim.Stop.codeL_stub1 hv]; exact Shim.Stop.dec_stub1 hv
  · have hp := Shim.Stop.good_pcs ha
    obtain ⟨n, r, hn, hn2, hd, hsp⟩ := pcsS_all _ hp
    have hb2 := (show ∀ x ∈ pcsSL, 0x19700 ≤ x ∧ x < 0x19A10 by decide +kernel) _ hp
    have hf := Shim.Stop.fetch_ov hA hr (by omega) hn2
    refine ⟨_, r, by simpa [Shim.Stop.codeL] using hn, fun i hi => fetch_getD hf hi, by rw [hr]; exact hd, hsp,
      nh _ (by omega) (by omega) hr⟩

theorem walk_S (hc : 32 ≤ H.cpos ∧ H.cpos < 52) (hA : Armed H s) : WalkOK Hidden H s.st.mem s.cr3 := by
  rw [hA.cr3]; exact walkOK_shim hc hA.tables

/-- **In STOP, a step reads nothing hidden outside its record.** -/
theorem stepOK_S (hc : 32 ≤ H.cpos ∧ H.cpos < 52) (h : Shim.Stop.StopInv H sa s) : StepOK Hidden H s := by
  obtain ⟨L, r, hn, hf, hd, hsp, hnh⟩ := code_S h
  obtain ⟨hdec, hdr⟩ := dec_of hn hf hd
  refine ⟨hnh, hdec, walk_S hc h.1.armed, fun q len e => ?_, fun q len e => ?_⟩
  · rw [hdr] at e; exact absurd e (spec_wrcr hsp q len)
  · rw [hdr] at e; exact absurd e (spec_ltr hsp q len)

/-- **In STOP, a step's loads avoid the hidden bytes.** -/
theorem ldNew_S (h : Shim.Stop.StopInv H sa s) (h' : Shim.Stop.StopInv H sa s') : LdNew Hidden s s' := by
  obtain ⟨-, -, -, -, -, -, L, hL, -⟩ := Shim.Stop.stopInv_facts h
  obtain ⟨-, -, -, -, -, -, L', hL', hok⟩ := Shim.Stop.stopInv_facts h'
  intro e he a ha hw
  rw [hL', hL, List.append_assoc] at he
  have he2 := List.append_cancel_left he
  have hm : (⟨s.rip, a.addr, a.write, a.val, s.st.shared a.addr⟩ : Rec) ∈ L' := by
    rw [he2]; exact List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  exact (hok _ hm).2 hw

/-- With STOP armed, an event's delivery reads nothing hidden. -/
theorem delOK_armed (hA : Armed H s) : DelOK Hidden s := by
  rw [show s = s from rfl]
  have hi := hA.idtr; have hg := hA.gdtr; have ht := hA.tr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hi, hg, ht]; decide
  · intro x h1 h2; rw [hi] at h1 h2; simp at h1 h2; unfold Hidden Secret0 CopyPage; omega
  · intro x h1 h2; rw [hg] at h1 h2; simp at h1 h2; unfold Hidden Secret0 CopyPage; omega
  · intro x h1 h2; rw [ht] at h1 h2; simp at h1 h2; unfold Hidden Secret0 CopyPage; omega

/-- Before LIDT, no gate. -/
theorem noGate_A (hs : SF H s0) {p : Pt} (hI : Inv H s0 p s) (hp : posOf p ≤ 0x170) : ¬ Stage0.GateFor s.idtr s.st.rmp := by
  rintro ⟨v, -, n, hn, hl, -⟩
  have e := hI.idtr; rw [if_neg (by omega)] at e
  rw [e, hs.idt] at hl
  omega

end Shim.Proof.C
