import Shim.Proof.C.AFacts

/-!
# C: at a point of the shim's run, a step's loads avoid the hidden bytes

But step 3's copy, and TAKE's two reads of the page it has just validated, which in step 1 may be the copy's page (`ldNew_A`).
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false

variable {H : Hw} {s0 s s' : S}

theorem pt_93 {p : Pt} (hv : p.valid = true) (ho : addrOf p = blobAt + 0x93) : ∃ i, p = .sec i := by
  have hne : ∀ (l : List Nat), (∀ x ∈ l, x ≠ 0x93) → ∀ o', l.contains o' = true → o' = 0x93 → False := fun l hl o' hc he =>
    hl o' (mem_of_contains hc) he
  cases p with
  | sec i => exact ⟨i, rfl⟩
  | main o' => simp only [addrOf] at ho; exact (hne mainOffs (by decide) o' (by simpa [Pt.valid] using hv) (by omega)).elim
  | low i | zsec i | cpuid i | zpage t k i => simp only [addrOf, blobAt] at ho; omega
  | pd j o' | zap j o' | psc _ j o' | putc j o' | io j o' | exit j o' | pv _ j o' _ =>
    simp only [addrOf] at ho
    simp only [Pt.valid, Bool.and_eq_true] at hv
    exact (hne _ (by decide) o' hv.2 (by omega)).elim
  | msr c k o' =>
    simp only [addrOf] at ho
    cases c <;> simp only [Pt.valid, Bool.and_eq_true] at hv <;> exact (hne _ (by decide) o' hv.2 (by omega)).elim
  | refuse q c o' =>
    simp only [Pt.valid, Bool.and_eq_true] at hv; simp only [addrOf] at ho
    exact (hne _ (by decide) o' hv.2 (by omega)).elim
  | take t k o' | share t k o' | puts k o' =>
    simp only [addrOf] at ho
    have e : o' = 0x93 := by omega
    subst e
    simp [Pt.valid] at hv
  | tail o' =>
    have hb : o' < 0x10000 := (show ∀ x ∈ tailOffs, x < 0x10000 by decide) o' (mem_of_contains (by simpa [Pt.valid] using hv))
    (revert ho; simp [addrOf, low, blobAt]) <;> omega
  | kmov o' | kzero o' => (revert ho; simp [addrOf, low, blobAt]) <;> omega

theorem pt_tr {p : Pt} (hv : p.valid = true) {o : Nat} (ho : addrOf p = blobAt + o) (h : o = 0x204 ∨ o = 0x209) :
    ∃ t k, p = .take t k o := by
  have hne : ∀ (l : List Nat), (∀ x ∈ l, x ≠ 0x204 ∧ x ≠ 0x209) → l.contains o = true → False := fun l hl hc =>
    by have := hl o (mem_of_contains hc); omega
  cases p with
  | take t k o' => simp only [addrOf] at ho; exact ⟨t, k, by rw [show o' = o by omega]⟩
  | main o' => simp only [addrOf] at ho; obtain rfl : o' = o := (by omega); exact (hne mainOffs (by decide) (by simpa [Pt.valid] using hv)).elim
  | low i | sec i | zsec i | cpuid i | zpage t k i => simp only [addrOf, blobAt] at ho; omega
  | pd j o' | zap j o' | psc _ j o' | putc j o' | io j o' | exit j o' | pv _ j o' _ =>
    simp only [addrOf] at ho
    obtain rfl : o' = o := (by omega)
    simp only [Pt.valid, Bool.and_eq_true] at hv
    exact (hne _ (by decide) hv.2).elim
  | msr c k o' =>
    simp only [addrOf] at ho
    obtain rfl : o' = o := (by omega)
    cases c <;> simp only [Pt.valid, Bool.and_eq_true] at hv <;> exact (hne _ (by decide) hv.2).elim
  | refuse q c o' =>
    simp only [Pt.valid, Bool.and_eq_true] at hv; simp only [addrOf] at ho
    obtain rfl : o' = o := (by omega)
    exact (hne _ (by decide) hv.2).elim
  | share t k o' | puts k o' =>
    simp only [addrOf] at ho
    obtain rfl : o' = o := (by omega)
    rcases h with rfl | rfl <;> simp [Pt.valid] at hv
  | tail o' =>
    have hb : o' < 0x10000 := (show ∀ x ∈ tailOffs, x < 0x10000 by decide) o' (mem_of_contains (by simpa [Pt.valid] using hv))
    (revert ho; simp [addrOf, low, blobAt]) <;> omega
  | kmov o' | kzero o' => (revert ho; simp [addrOf, low, blobAt]) <;> omega

theorem addrOf_lt {p : Pt} (hv : p.valid = true) : addrOf p < 2 ^ 32 := by
  by_cases ht : p.isTail = true
  · obtain ⟨o, ho, ha⟩ := pt_offsT hv ht
    have := (show ∀ x ∈ offsTL, x < 0x10000 by decide) o ho
    rw [ha]; unfold low; omega
  · obtain ⟨o, ho, ha⟩ := pt_offs hv (by simpa using ht)
    have := (show ∀ x ∈ offsAL, x < 0x10000 by decide +kernel) o ho
    rw [ha]; unfold blobAt; omega

theorem rip_eq {p : Pt} (hI : Inv H s0 p s) {a : Nat} (ha : a < 2 ^ 64) (h : s.rip = .ofNat a) : addrOf p = a := by
  have h1 := hI.rip; rw [h] at h1
  have := congrArg UInt64.toNat h1
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by have := addrOf_lt hI.valid; omega)] at this
  exact this.symm

/-- A load of the step's: its record is in the record after it. -/
theorem rec_mem {e : List Keyproof.Acc} (he : s'.log = s.log ++ recs s e) {a : Keyproof.Acc} (ha : a ∈ e) :
    (⟨s.rip, a.addr, a.write, a.val, s.st.shared a.addr⟩ : Rec) ∈ s'.log := by
  rw [he]; exact List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩)

/-- **The loads of a step from a point but step 3's copy**: not of the secrets page; and after step 3 not of its copy. -/
theorem ldNew_A (hs : SF H s0) {p p' : Pt} (hI : Inv H s0 p s) (hI' : Inv H s0 p' s') (hk : Known H (.run s) (.run s'))
    (hns : ∀ i, p ≠ .sec i) : LdNew Secret0 s s' ∧ (0x93 ≤ posOf p → LdNew Hidden s s') := by
  have sec0 : ∀ e, s'.log = s.log ++ recs s e → ∀ a ∈ e, a.write = false → ¬ Secret0 a.addr.toNat := by
    intro e he a ha hw hx
    have := hI'.secrets.1 _ (rec_mem he ha) (by simpa using hw) hx
    obtain ⟨i, rfl⟩ := pt_93 hI.valid (rip_eq hI (by unfold blobAt; omega) this)
    exact hns i rfl
  refine ⟨sec0, fun hp e he a ha hw hx => ?_⟩
  rcases hx with hx | hx
  · exact sec0 e he a ha hw hx
  · have hr := hI'.secrets.2.1 _ (rec_mem he ha) (by simpa using hw) hx
    simp only at hr
    obtain ⟨t, k, o, rfl, ho⟩ : ∃ t k o, p = .take t k o ∧ (o = 0x204 ∨ o = 0x209) := by
      rcases hr with hr | hr
      · obtain ⟨t, k, e⟩ := pt_tr hI.valid (rip_eq hI (by unfold blobAt; omega) hr) (.inl rfl)
        exact ⟨t, k, _, e, .inl rfl⟩
      · obtain ⟨t, k, e⟩ := pt_tr hI.valid (rip_eq hI (by unfold blobAt; omega) hr) (.inr rfl)
        exact ⟨t, k, _, e, .inr rfl⟩
    have htl : t ≠ .low := by rintro rfl; simp [posOf, TakeC.at] at hp
    have hreg := hI.regs
    simp only [RegsAt] at hreg
    have hkv : k < t.pages := by
      have hv := hI.valid
      rcases ho with rfl | rfl <;> simp [Pt.valid] at hv <;> omega
    have hlo : 0x100000 ≤ t.lo ∧ t.hi ≤ 0xA8000000 := by cases t <;> simp_all [TakeC.lo, TakeC.hi, validEnd_eq, kernelAt, blobAt]
    have hpg := pages_size t
    rcases ho with rfl | rfl
    · have hd := decode_main hs hI (by simp [posOf]; cases t <;> simp [TakeC.at]) hI.rip (by decide)
        (fun f => by rw [code_0204]; exact dec_b_0204 f)
      have hx' := known_exec hd (by intro q; simp) hk
      simp only [exec] at hx'
      obtain ⟨⟨v, E⟩, hl, hE⟩ := Option.map_eq_some_iff.mp hx'
      have hlog : s'.log = s.log ++ recs s E := by rw [← hE]; rfl
      rw [hlog] at he
      have hr := List.append_cancel_left he
      have hE' : E = (List.range 1).map fun i => (⟨s.kc.ea (s.rip + .ofNat 5) ⟨some 12, none, 0, false⟩ + .ofNat i, false, 0⟩ : Keyproof.Acc) := by
        unfold S.ld Keyproof.C.ld at hl; split at hl
        · simp only [Option.some.injEq, Prod.mk.injEq] at hl; exact hl.2.symm
        · simp at hl
      have hm : (⟨s.rip, a.addr, a.write, a.val, s.st.shared a.addr⟩ : Rec) ∈ recs s e := List.mem_map.mpr ⟨a, ha, rfl⟩
      rw [← hr, recs, hE'] at hm
      simp only [List.map_map, List.mem_map, List.mem_range] at hm
      obtain ⟨i, hi, he2⟩ := hm
      have ha' : a.addr = s.reg 12 := by
        have := congrArg Rec.addr he2; simp [Keyproof.C.ea, S.kc, show i = 0 by omega] at this; exact this.symm
      rw [ha', hreg.1, UInt64.toNat_ofNat'] at hx
      unfold CopyPage at hx; omega
    · have hd := decode_main hs hI (by simp [posOf]; cases t <;> simp [TakeC.at]) hI.rip (by decide)
        (fun f => by rw [code_0209]; exact dec_b_0209 f)
      have hx' := known_exec hd (by intro q; simp) hk
      simp only [exec] at hx'
      obtain ⟨⟨v, E⟩, hl, hE⟩ := Option.map_eq_some_iff.mp hx'
      have hlog : s'.log = s.log ++ recs s E := by rw [← hE]; rfl
      rw [hlog] at he
      have hr := List.append_cancel_left he
      have hE' : E = (List.range 1).map fun i => (⟨s.kc.ea (s.rip + .ofNat 9) ⟨some 12, none, 4095, false⟩ + .ofNat i, false, 0⟩ : Keyproof.Acc) := by
        unfold S.ld Keyproof.C.ld at hl; split at hl
        · simp only [Option.some.injEq, Prod.mk.injEq] at hl; exact hl.2.symm
        · simp at hl
      have hm : (⟨s.rip, a.addr, a.write, a.val, s.st.shared a.addr⟩ : Rec) ∈ recs s e := List.mem_map.mpr ⟨a, ha, rfl⟩
      rw [← hr, recs, hE'] at hm
      simp only [List.map_map, List.mem_map, List.mem_range] at hm
      obtain ⟨i, hi, he2⟩ := hm
      have ha' : a.addr = s.reg 12 + 4095 := by
        have := congrArg Rec.addr he2; simp [Keyproof.C.ea, S.kc, show i = 0 by omega] at this; exact this.symm
      rw [ha', hreg.1] at hx
      rw [show UInt64.ofNat (t.lo + 0x1000 * k) + 4095 = .ofNat (t.lo + 0x1000 * k + 4095) by
        apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat'], UInt64.toNat_ofNat'] at hx
      unfold CopyPage at hx; omega

end Shim.Proof.C
