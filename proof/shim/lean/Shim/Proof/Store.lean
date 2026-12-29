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

/-- The same, with the record's facts given: for step 3's copy, which loads the secrets page. -/
theorem inv_secret {H : Hw} {s0 s s' : S} {p p' : Pt} (hs : SF H s0) (hI : Inv H s0 p s)
    (hmem : ∀ x : UInt64, ¬ GhcbPage x → s'.st.mem x = memAt H.cpos p' s0.st.mem x) (hp2 : posOf p' ≤ 0x1DA)
    (hst : s'.st.rmp = s.st.rmp ∧ s'.st.shared = s.st.shared ∧ s'.st.trace = s.st.trace ∧
      s'.st.host = s.st.host ∧ s'.st.hostMem = s.st.hostMem)
    (hctl : s'.cr0 = s.cr0 ∧ s'.cr4 = s.cr4 ∧ s'.cr3 = s.cr3 ∧ s'.gdtr = s.gdtr ∧ s'.tr = s.tr ∧ s'.idtr = s.idtr ∧
      s'.cs = s.cs ∧ s'.efer = s.efer ∧ s'.tf = s.tf ∧ s'.cr2 = s.cr2 ∧ s'.xmm = s.xmm)
    (hshs : SharedStores s') (hsl : SecretLoads s') (hsec' : secLoaded s' = secAt p')
    (hv : p'.valid = true) (hrip : s'.rip = .ofNat (addrOf p'))
    (hrsp : p' ≠ .main 0 → s'.reg 4 = .ofNat (stkTop - 8 * depthOf p'))
    (hr15 : 0x7 < posOf p' → posOf p' ≤ 0x1DA → s'.reg 15 = cbit H.cpos)
    (hregs : RegsAt H s0 p' s')
    (hr : rmpAt p' s0.st.rmp = rmpAt p s0.st.rmp)
    (hsh : sharedAt p' s0.st.shared = sharedAt p s0.st.shared)
    (hk : kOf p' = kOf p) (he : extraAt p' = extraAt p)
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
    by rw [c9, c10, c11, c12, c13]; exact hI.same, hshs, hsl, hsec'⟩
  refine mapped_of hs hv hp2 hmem (by rw [m3, hsh]; exact hI.shared) ?_
  rw [c3, t _ (by simp)]; exact hI.cr3


/-! ## Stores: what keyproof's store and `S.after` make of memory -/

theorem sub_toNat_lt {x a : UInt64} {n : Nat} (ha : a.toNat + n ≤ 2 ^ 64) :
    (x - a).toNat < n ↔ a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  have := x.toNat_lt
  rw [UInt64.toNat_sub]
  constructor
  · intro h
    by_cases g : a.toNat ≤ x.toNat
    · rw [show 2 ^ 64 - a.toNat + x.toNat = (x.toNat - a.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · intro ⟨h1, h2⟩
    rw [show 2 ^ 64 - a.toNat + x.toNat = (x.toNat - a.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega

theorem sub_toNat_eq {x a : UInt64} (h : a.toNat ≤ x.toNat) : (x - a).toNat = x.toNat - a.toNat :=
  UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact h)

/-- Keyproof's store of `n` bytes the CPU can get at, not on the crypto block's page. -/
theorem st_some {c : Keyproof.C} {a : UInt64} {n v : Nat}
    (h : ∀ i < n, c.ok (a + .ofNat i) = true ∧ ¬ (Keyproof.codePage ≤ (a + .ofNat i).toNat ∧ (a + .ofNat i).toNat < Keyproof.codePage + 0x1000)) :
    c.st a n v = some ({ c with mem := fun x => if (x - a).toNat < n then UInt8.ofNat (v / 256 ^ (x - a).toNat) else c.mem x },
      (List.range n).map fun i => ⟨a + .ofNat i, true, UInt8.ofNat (v / 256 ^ i)⟩) := by
  unfold Keyproof.C.st
  rw [if_pos (List.all_eq_true.mpr fun i hi => by
    obtain ⟨h1, h2⟩ := h i (List.mem_range.mp hi); simp only [UInt64.toNat_add, UInt64.toNat_ofNat'] at h2; simp [h1]; omega)]

/-- Memory after an instruction's eight stores at `a`. -/
theorem after_store8 (s : S) (a : UInt64) (w : Nat → UInt8) (x : UInt64) :
    (s.after ((List.range 8).map fun i => (⟨a + .ofNat i, true, w i⟩ : Keyproof.Acc))).st.mem x =
      if (x - a).toNat < 8 then w (x - a).toNat else s.st.mem x := by
  unfold S.after
  simp only [List.range, List.range.loop, List.map, List.filter, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.find?]
  have e : ∀ i : Nat, i < 8 → (a + UInt64.ofNat i = x ↔ (x - a).toNat = i) := fun i hi => by
    constructor
    · rintro rfl
      have := a.toNat_lt
      rw [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
      omega
    · intro h
      have := a.toNat_lt; have := x.toNat_lt
      rw [UInt64.toNat_sub] at h
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
      omega
  have f : ∀ i : Nat, i < 8 → ((a + UInt64.ofNat i == x) = ((x - a).toNat == i)) := fun i hi => by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact e i hi
  have f0 : (a == x) = ((x - a).toNat == 0) := by rw [← f 0 (by decide)]; simp
  have f1 : (a + 1 == x) = ((x - a).toNat == 1) := f 1 (by decide)
  have f2 : (a + 2 == x) = ((x - a).toNat == 2) := f 2 (by decide)
  have f3 : (a + 3 == x) = ((x - a).toNat == 3) := f 3 (by decide)
  have f4 : (a + 4 == x) = ((x - a).toNat == 4) := f 4 (by decide)
  have f5 : (a + 5 == x) = ((x - a).toNat == 5) := f 5 (by decide)
  have f6 : (a + 6 == x) = ((x - a).toNat == 6) := f 6 (by decide)
  have f7 : (a + 7 == x) = ((x - a).toNat == 7) := f 7 (by decide)
  by_cases h0 : (x - a).toNat < 8
  · rw [if_pos h0]
    have : (x - a).toNat = 0 ∨ (x - a).toNat = 1 ∨ (x - a).toNat = 2 ∨ (x - a).toNat = 3 ∨ (x - a).toNat = 4 ∨
      (x - a).toNat = 5 ∨ (x - a).toNat = 6 ∨ (x - a).toNat = 7 := by omega
    rcases this with g | g | g | g | g | g | g | g <;> simp [f0, f1, f2, f3, f4, f5, f6, f7, g]
  · rw [if_neg h0]
    have g0 : ((x - a).toNat == 0) = false := by simp; omega
    have g1 : ((x - a).toNat == 1) = false := by simp; omega
    have g2 : ((x - a).toNat == 2) = false := by simp; omega
    have g3 : ((x - a).toNat == 3) = false := by simp; omega
    have g4 : ((x - a).toNat == 4) = false := by simp; omega
    have g5 : ((x - a).toNat == 5) = false := by simp; omega
    have g6 : ((x - a).toNat == 6) = false := by simp; omega
    have g7 : ((x - a).toNat == 7) = false := by simp; omega
    simp [f0, f1, f2, f3, f4, f5, f6, f7, g0, g1, g2, g3, g4, g5, g6, g7]


/-- The stack words, the top one changed. -/
theorem stkOv_w1 (w1 w1' w2 w3 : Nat) (m : UInt64 → UInt8) (x : UInt64) :
    stkOv (w1', w2, w3) m x = if (x - .ofNat (stkTop - 8)).toNat < 8 then wb w1' (x - .ofNat (stkTop - 8)).toNat else stkOv (w1, w2, w3) m x := by
  have ha : (UInt64.ofNat (stkTop - 8)).toNat = stkTop - 8 := by unfold stkTop; rfl
  have hb : (UInt64.ofNat (stkTop - 8)).toNat + 8 ≤ 2 ^ 64 := by rw [ha]; unfold stkTop; omega
  by_cases h : (x - UInt64.ofNat (stkTop - 8)).toNat < 8
  · rw [if_pos h]
    have h' := (sub_toNat_lt hb).mp h
    rw [ha] at h'
    rw [sub_toNat_eq (by rw [ha]; omega), ha]
    simp only [stkOv, ovl]
    unfold stkTop at *
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · rw [if_neg h]
    have h' : ¬ (stkTop - 8 ≤ x.toNat ∧ x.toNat < stkTop - 8 + 8) := by rw [← ha]; exact fun g => h ((sub_toNat_lt hb).mpr g)
    simp only [stkOv, ovl, if_neg h']

end Shim.Proof
