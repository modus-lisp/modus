import Shim.Proof.C.Walks

/-!
# C: at a point of the shim's run (A's invariant), what a step reads outside its record avoids the hidden bytes
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false

variable {H : Hw} {s0 s : S}

theorem codeAt_getD (o : Nat) {i : Nat} (hi : i < 16) : (codeAt o).getD i 0 = Bytes.byte (o + i) := by
  simp [codeAt, List.getD_eq_getElem?_getD, hi]

/-- After step 4 the tables are the shim's. -/
theorem tb_A (hs : SF H s0) {p : Pt} (hI : Inv H s0 p s) (hp : 0x15D < posOf p) :
    ∀ x, 0x10000 ≤ x → x < 0x16000 → s.st.mem (.ofNat x) = tableByte H.cpos x := by
  have hv := hI.valid
  intro x h1 h2
  have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
  rw [hI.mem _ (ghcb_out (by rw [e]; unfold ghcb; omega))]
  by_cases ht : p.isTail = true
  · rw [memAt_t_tail ht (by rw [e]; omega), e]
    unfold tableByte wb; rw [tbWord_done _ _ (by omega) (by omega)]
  · rw [memAt_t ⟨by rw [e]; omega, by rw [e]; omega⟩ hv (by omega) (posOf_le hv ht), e]
    unfold tableByte wb; rw [tbWord_done _ _ (by omega) (by omega)]

/-- At step 4's MOV CR3 the tables are done. -/
theorem tb_15D (hs : SF H s0) (hI : Inv H s0 (.main 0x15D) s) :
    ∀ x, 0x10000 ≤ x → x < 0x16000 → s.st.mem (.ofNat x) = tableByte H.cpos x := by
  intro x h1 h2
  have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
  have h : 0x10000 ≤ (UInt64.ofNat x).toNat ∧ (UInt64.ofNat x).toNat < 0x16000 := by rw [e]; omega
  rw [hI.mem _ (ghcb_out (by rw [e]; unfold ghcb; omega)), memAt_of (by decide), stkOv_t h,
    show phaseMem H.cpos s0.st.mem (.main 0x15D) = mTb H.cpos s0.st.mem tbDone from rfl, mTbD_t h, e]
  unfold tableByte wb; rw [tbWord_done _ _ (by omega) (by omega)]

theorem walk_A (hs : SF H s0) {p : Pt} (hI : Inv H s0 p s) : WalkOK Hidden H s.st.mem s.cr3 := by
  by_cases hp : 0x15D < posOf p
  · have e : s.cr3 = .ofNat (0x10000 + 2 ^ H.cpos) := by rw [hI.cr3, if_pos hp]; exact cr3_eq hs.cpos
    rw [e]; exact walkOK_shim hs.cpos (tb_A hs hI hp)
  · have e := hI.cr3; rw [if_neg hp] at e; rw [e]
    exact walkOK_s0 hs fun x h1 h2 => by
      rw [hI.mem x (ghcb_out (by unfold ghcb; omega)), memAt_q (by unfold Quiet; omega) hI.valid (by omega)]

/-- The instruction at a point: its bytes, outside the hidden bytes, and what the decoder makes of them. -/
theorem code_A (hs : SF H s0) {p : Pt} (hI : Inv H s0 p s) :
    ∃ L r, L.length ≤ 16 ∧ (∀ i < L.length, s.fetch i = L.getD i 0) ∧ DecL s.rip L r ∧
      (spec r = false ∨ p = .main 0x15D ∨ p = .main 0x16D) ∧ (∀ i < 16, ¬ Hidden (s.rip + .ofNat i).toNat) := by
  have hv := hI.valid
  by_cases ht : p.isTail = true
  · obtain ⟨o, ho, ha⟩ := pt_offsT hv ht
    have hb : 0x9000 ≤ o ∧ o + 16 ≤ 0xB000 := (show ∀ x ∈ offsTL, 0x9000 ≤ x ∧ x + 16 ≤ 0xB000 by decide) o ho
    have hr : s.rip = .ofNat (low o) := by rw [hI.rip, ha]
    obtain ⟨r, hd, hsp⟩ := offsT_all o ho
    have hx : ∀ i < 16, (s.rip + .ofNat i).toNat = low o + i := fun i hi => by
      rw [hr, u64_ofNat_add, UInt64.toNat_ofNat']; unfold low; omega
    refine ⟨codeAt o, r, by simp [codeAt], fun i hi => ?_, by rw [hr]; exact hd, .inl hsp, fun i hi => by
      rw [hx i hi]; unfold Hidden Secret0 CopyPage low; omega⟩
    have hi' : i < 16 := by simpa [codeAt] using hi
    have hx' : (UInt64.ofNat (low o + i)).toNat = low o + i := by rw [UInt64.toNat_ofNat']; unfold low; omega
    show s.st.mem (s.rip + .ofNat i) = _
    rw [codeAt_getD o hi', hr, u64_ofNat_add, hI.mem _ (ghcb_out (by rw [hx']; unfold ghcb low; omega)),
      memAt_code ht (by rw [hx']; unfold low; omega) (by rw [hx']; unfold low; omega), hx',
      show low o + i - 0x17000 = o + i by unfold low; omega]
  · have ht' : p.isTail = false := by simpa using ht
    obtain ⟨o, ho, ha⟩ := pt_offs hv ht'
    have hb : o + 16 ≤ 0xFFE8 := (show ∀ x ∈ offsAL, x + 16 ≤ 0xFFE8 by decide +kernel) o ho
    have hr : s.rip = .ofNat (blobAt + o) := by rw [hI.rip, ha]
    obtain ⟨r, hd, hsp⟩ := offsA_all o ho
    have hf := fetch_at hs hI (posOf_le hv ht) hr hb
    refine ⟨codeAt o, r, by simp [codeAt], fun i hi => ?_, by rw [hr]; exact hd, ?_, fun i hi => ?_⟩
    · have hi' : i < 16 := by simpa [codeAt] using hi
      rw [codeAt_getD o hi']; exact hf i hi'
    · rcases hsp with h | h | h
      · exact .inl h
      · exact .inr (.inl (h ▸ pt_spec hv ha (.inl h)))
      · exact .inr (.inr (h ▸ pt_spec hv ha (.inr h)))
    · rw [hr, u64_ofNat_add, UInt64.toNat_ofNat']; unfold Hidden Secret0 CopyPage blobAt; omega

/-- **At a point, a step reads nothing hidden outside its record.** -/
theorem stepOK_A (hs : SF H s0) {p : Pt} (hI : Inv H s0 p s) : StepOK Hidden H s := by
  obtain ⟨L, r, hn, hf, hd, hsp, hnh⟩ := code_A hs hI
  obtain ⟨hdec, hdr⟩ := dec_of hn hf hd
  refine ⟨hnh, hdec, walk_A hs hI, ?_, ?_⟩
  · intro q len h
    rcases hsp with hsp | rfl | rfl
    · rw [hdr] at h; exact absurd h (spec_wrcr hsp q len)
    · have hd2 := decode_main hs hI (by decide) hI.rip (by decide) (fun f => by rw [code_015D]; exact dec_b_015D f)
      rw [hd2] at h; simp only [Option.some.injEq, Prod.mk.injEq, I.wrcr.injEq, true_and] at h
      obtain ⟨rfl, -⟩ := h
      have h0 : s.reg 0 = 0x10000 ||| cbit H.cpos := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
      rw [h0, cr3_eq hs.cpos]; exact walkOK_shim hs.cpos (tb_15D hs hI)
    · have hd2 := decode_main hs hI (by decide) hI.rip (by decide) (fun f => by rw [code_016D]; exact dec_b_016D f)
      rw [hd2] at h; simp at h
  · intro q len h
    rcases hsp with hsp | rfl | rfl
    · rw [hdr] at h; exact absurd h (spec_ltr hsp q len)
    · have hd2 := decode_main hs hI (by decide) hI.rip (by decide) (fun f => by rw [code_015D]; exact dec_b_015D f)
      rw [hd2] at h; simp at h
    · have hg : s.gdtr = ⟨0x1A200, 47⟩ := by have := hI.gdtr; simp [posOf] at this; exact this
      rw [GdtOK, hg]; exact ⟨by decide, fun x h1 h2 => by unfold Hidden Secret0 CopyPage; simp at h1 h2; omega⟩

end Shim.Proof.C
