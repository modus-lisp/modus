import Shim.Proof.C.HTab
import Shim.Proof.C.HForms
import Shim.Proof.C.SFacts

/-!
# C: the instruction at a point, or in STOP, with what `HCls.lean` says of it
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false

variable {H : Hw} {s0 s sa : S}

/-- At a point of steps 0 to 5: its offset, and the decoding. -/
theorem decA (hs : SF H s0) {p : Pt} (hI : Inv H s0 p s) (ht : p.isTail = false) :
    ∃ o ∈ offsAL, s.rip = .ofNat (blobAt + o) ∧ addrOf p = blobAt + o ∧ ∃ r, decode s.rip s.fetch = r ∧ clsA o r = true := by
  have hv := hI.valid
  obtain ⟨o, ho, ha⟩ := pt_offs hv ht
  have hb : o + 16 ≤ 0xFFE8 := (show ∀ x ∈ offsAL, x + 16 ≤ 0xFFE8 by decide +kernel) o ho
  have hr : s.rip = .ofNat (blobAt + o) := by rw [hI.rip, ha]
  obtain ⟨r, hd, hc⟩ := htabA o ho
  have hf := fetch_at hs hI (posOf_le hv (by simp [ht])) hr hb
  have hd' := (dec_of (s := s) (L := codeAt o) (by simp [codeAt]) (fun i hi => by
    have hi' : i < 16 := by simpa [codeAt] using hi
    rw [codeAt_getD o hi']; exact hf i hi') (by rw [hr]; exact hd)).2
  exact ⟨o, ho, hr, ha, r, hd', hc⟩

/-- At a point of the last step. -/
theorem decT (hs : SF H s0) {p : Pt} (hI : Inv H s0 p s) (ht : p.isTail = true) :
    ∃ o ∈ offsTL, s.rip = .ofNat (low o) ∧ addrOf p = low o ∧ ∃ r, decode s.rip s.fetch = r ∧ clsT o r = true := by
  have hv := hI.valid
  obtain ⟨o, ho, ha⟩ := pt_offsT hv ht
  have hr : s.rip = .ofNat (low o) := by rw [hI.rip, ha]
  obtain ⟨r, hd, hc⟩ := htabT o ho
  have hx' : ∀ i < 16, (UInt64.ofNat (low o + i)).toNat = low o + i := fun i hi => by
    have := (show ∀ x ∈ offsTL, 0x9000 ≤ x ∧ x + 16 ≤ 0xB000 by decide) o ho
    rw [UInt64.toNat_ofNat']; unfold low; omega
  have hd' := (dec_of (s := s) (L := codeAt o) (by simp [codeAt]) (fun i hi => by
    have hi' : i < 16 := by simpa [codeAt] using hi
    have := (show ∀ x ∈ offsTL, 0x9000 ≤ x ∧ x + 16 ≤ 0xB000 by decide) o ho
    show s.st.mem (s.rip + .ofNat i) = _
    rw [codeAt_getD o hi', hr, u64_ofNat_add, hI.mem _ (ghcb_out (by rw [hx' i hi']; unfold ghcb low; omega)),
      memAt_code ht (by rw [hx' i hi']; unfold low; omega) (by rw [hx' i hi']; unfold low; omega), hx' i hi',
      show low o + i - 0x17000 = o + i by unfold low; omega]) (by rw [hr]; exact hd)).2
  exact ⟨o, ho, hr, ha, r, hd', hc⟩

/-- In STOP or a stub. -/
theorem decS (h : Shim.Stop.StopInv H sa s) :
    (∃ v < 256, s.rip = .ofNat (0x19000 + 7 * v) ∧ decode s.rip s.fetch = some (.movR8 0 (UInt8.ofNat v), 2)) ∨
    (∃ v < 256, s.rip = .ofNat (0x19002 + 7 * v) ∧ decode s.rip s.fetch = some (.k (.jmp 0x19700), 5)) ∨
    ∃ x ∈ pcsSL, s.rip = .ofNat x ∧ ∃ r, decode s.rip s.fetch = r ∧ clsS x r = true := by
  obtain ⟨hb, l, hk, hl, ha⟩ := h
  have hA := hb.armed
  unfold Shim.Stop.At at ha
  generalize hpc : s.rip.toNat = pc at ha
  have hr : s.rip = .ofNat pc := by rw [← hpc, UInt64.ofNat_toNat]
  split at ha
  · obtain ⟨⟨v, hv, e | e⟩, -⟩ := ha
    · rw [e] at hr
      have hf := Shim.Stop.fetch_ov hA hr (by omega) (by unfold stoppingAt low; omega) (n := 2)
      refine .inl ⟨v, hv, hr, (dec_of (s := s) (L := Shim.Stop.codeL (0x19000 + 7 * v) 2) (by simp [Shim.Stop.codeL])
        (fun i hi => fetch_getD hf hi) ?_).2⟩
      rw [hr, Shim.Stop.codeL_stub0 hv]; exact Shim.Stop.dec_stub0 v
    · rw [e] at hr
      have hf := Shim.Stop.fetch_ov hA hr (by omega) (by unfold stoppingAt low; omega) (n := 5)
      refine .inr (.inl ⟨v, hv, hr, (dec_of (s := s) (L := Shim.Stop.codeL (0x19002 + 7 * v) 5) (by simp [Shim.Stop.codeL])
        (fun i hi => fetch_getD hf hi) ?_).2⟩)
      rw [hr, Shim.Stop.codeL_stub1 hv]; exact Shim.Stop.dec_stub1 hv
  · have hp := Shim.Stop.good_pcs ha
    obtain ⟨n, r, hn, hn2, hd, hc⟩ := htabS _ hp
    have hb2 := (show ∀ x ∈ pcsSL, 0x19700 ≤ x ∧ x < 0x19A10 by decide +kernel) _ hp
    have hf := Shim.Stop.fetch_ov hA hr (by omega) hn2
    exact .inr (.inr ⟨pc, hp, hr, r, (dec_of (s := s) (L := Shim.Stop.codeL pc n) (by simpa [Shim.Stop.codeL] using hn)
      (fun i hi => fetch_getD hf hi) (by rw [hr]; exact hd)).2, hc⟩)

end Shim.Proof.C
