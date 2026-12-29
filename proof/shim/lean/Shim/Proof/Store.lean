import Shim.Proof.Mapped

/-! # A step that stores: the next point, with `Mapped` from the memory -/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

/-- A step that changes registers, flags and memory (not the tables, which `hmem` and `mapped_of` see to), and records stores
to private bytes only. -/
theorem inv_store {H : Hw} {s0 s s' : S} {p p' : Pt} (hs : SF H s0) (hI : Inv H s0 p s)
    (hmem : ∀ x : UInt64, ¬ GhcbPage x → s'.st.mem x = memAt H.cpos p' s0.st.mem x) (hp2 : posOf p' ≤ 0x1DA)
    (hst : s'.st.rmp = s.st.rmp ∧ s'.st.shared = s.st.shared ∧ s'.st.trace = s.st.trace ∧
      s'.st.host = s.st.host ∧ s'.st.hostMem = s.st.hostMem)
    (hctl : s'.cr0 = s.cr0 ∧ s'.cr4 = s.cr4 ∧ s'.cr3 = s.cr3 ∧ s'.gdtr = s.gdtr ∧ s'.tr = s.tr ∧ s'.idtr = s.idtr ∧
      s'.cs = s.cs ∧ s'.efer = s.efer ∧ s'.tf = s.tf ∧ s'.cr2 = s.cr2 ∧ s'.xmm = s.xmm)
    (hlog : ∃ l, s'.log = s.log ++ l ∧ ∀ r ∈ l, (r.write = true → r.shared = false) ∧ (r.write = false → ¬ Secret0 r.addr.toNat ∧ ¬ CopyPage r.addr.toNat))
    (hv : p'.valid = true) (hrip : s'.rip = .ofNat (addrOf p'))
    (hrsp : p' ≠ .main 0 → s'.reg 4 = .ofNat (stkTop - 8 * depthOf p'))
    (hr15 : 0x7 < posOf p' → posOf p' ≤ 0x1DA → s'.reg 15 = cbit H.cpos)
    (hregs : RegsAt H s0 p' s')
    (hr : rmpAt p' s0.st.rmp = rmpAt p s0.st.rmp)
    (hsh : sharedAt p' s0.st.shared = sharedAt p s0.st.shared)
    (hk : kOf p' = kOf p) (he : extraAt p' = extraAt p) (hsec : secAt p' = secAt p)
    (hintr : s'.intr = if 0x5 < posOf p' then false else s0.intr) (hdf : s'.df = if 0x6 < posOf p' then false else s0.df)
    (hpos : ∀ b ∈ [0x14, 0x1F, 0x15D, 0x160, 0x16D, 0x170], b < posOf p' ↔ b < posOf p) : Inv H s0 p' s' := by
  obtain ⟨m2, m3, m4, m5, m6⟩ := hst
  obtain ⟨c1, c2, c3, c4, c5, c6, c9, c10, c11, c12, c13⟩ := hctl
  have t : ∀ b ∈ [0x14, 0x1F, 0x15D, 0x160, 0x16D, 0x170], ∀ {α : Type} (u v : α),
      (if b < posOf p' then u else v) = (if b < posOf p then u else v) := fun b hb _ u v => by
    by_cases h1 : b < posOf p <;> simp [h1, (hpos b hb)]
  refine ⟨hv, hrip, hrsp, hr15, hregs, hmem, by rw [m2, hr]; exact hI.rmp,
    by rw [m3, hsh]; exact hI.shared, by rw [m4, hk, he]; exact hI.trace, by rw [m5, m6]; exact hI.host, ?_,
    by rw [c1, t _ (by simp)]; exact hI.cr0, by rw [c2, t _ (by simp)]; exact hI.cr4, by rw [c3, t _ (by simp)]; exact hI.cr3,
    by rw [c4, t _ (by simp)]; exact hI.gdtr, by rw [c5, t _ (by simp)]; exact hI.tr, by rw [c6, t _ (by simp)]; exact hI.idtr,
    hintr, hdf,
    by rw [c9, c10, c11, c12, c13]; exact hI.same, ?_, ?_, ?_⟩
  · refine mapped_of hs hv hp2 hmem (by rw [m3, hsh]; exact hI.shared) ?_
    rw [c3, t _ (by simp)]; exact hI.cr3
  · obtain ⟨l, e, hl⟩ := hlog
    intro r hr hw hsr
    rw [e] at hr
    rcases List.mem_append.mp hr with h | h
    · exact hI.shStores r h hw hsr
    · rw [(hl r h).1 hw] at hsr; cases hsr
  · obtain ⟨l, e, hl⟩ := hlog
    obtain ⟨g1, g2, g3⟩ := hI.secrets
    refine ⟨fun r hr hw hs => ?_, fun r hr hw hs => ?_, ?_⟩
    · rw [e] at hr
      rcases List.mem_append.mp hr with h | h
      · exact g1 r h hw hs
      · exact absurd hs ((hl r h).2 hw).1
    · rw [e] at hr
      rcases List.mem_append.mp hr with h | h
      · exact g2 r h hw hs
      · exact absurd hs ((hl r h).2 hw).2
    · have hf : l.filter (fun r => !r.write && decide (Secret0 r.addr.toNat)) = [] :=
        List.filter_eq_nil_iff.mpr (fun r h => by cases hw : r.write with | false => simp [((hl r h).2 hw).1] | true => simp [hw])
      rw [e, List.filter_append, hf, List.append_nil]; exact g3
  · obtain ⟨l, e, hl⟩ := hlog
    unfold secLoaded
    have hf : l.filter (fun r => !r.write && decide (Secret0 r.addr.toNat)) = [] :=
      List.filter_eq_nil_iff.mpr (fun r h => by cases hw : r.write with | false => simp [((hl r h).2 hw).1] | true => simp [hw])
    rw [e, List.filter_append, hf, List.append_nil, hsec]
    exact hI.secLoads

end Shim.Proof
