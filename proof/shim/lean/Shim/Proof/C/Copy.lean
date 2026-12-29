import Shim.Proof.C.ExecTw

/-!
# C: step 3's copy of the secrets page, on twins

The one instruction that loads hidden bytes: REP MOVSQ from the secrets page to its copy.  What it loads is stored only to the
copy, so the twins stay twins but on `Hidden`.
-/

namespace Shim.Proof.C
open Shim Snpfw

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

theorem afterM_off {m : UInt64 → UInt8} {e : List Keyproof.Acc} {x : UInt64} (h : ∀ a ∈ e, a.write = true → a.addr ≠ x) :
    afterM m e x = m x := by
  unfold afterM
  split
  · rename_i a ha
    have hm := List.mem_of_find?_eq_some ha
    have hx := of_decide_eq_true (by simpa using List.find?_some ha)
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp (List.mem_reverse.mp hm)
    exact absurd hx (h a hm1 (by simpa using hm2))
  · rfl

/-- **REP MOVSQ from hidden bytes to hidden bytes, on twins** but on `Hidden`. -/
theorem rep_copy_tw (H : Hw) (next : UInt64) {s s' : S} {m : UInt64 → UInt8} {l : List Rec} (hm : Agr Hidden s.st.mem m)
    (hl : LogEq s.log l) (h : exec H next s (.rep .movsq) = some s')
    (h7 : s.reg 1 ≠ 0 → ∀ j < 8, Hidden (s.reg 7 + .ofNat j).toNat) :
    ∃ m' l', exec H next (S.wm s m l) (.rep .movsq) = some (S.wm s' m' l') ∧ Agr Hidden s'.st.mem m' ∧ LogEq s'.log l' ∧ Ext s s' := by
  simp only [exec] at h ⊢
  split at h
  · simp at h
  · rename_i hdf
    rw [if_neg (show ¬ (S.wm s m l).df = true from hdf)]
    split at h
    · rename_i h1
      rw [if_pos (show (S.wm s m l).reg 1 = 0 from h1)]
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨m, l, rfl, hm, hl, [], by simp⟩
    · rename_i h1
      have h7 := h7 h1
      rw [if_neg (show ¬ (S.wm s m l).reg 1 = 0 from h1)]
      simp only [wm_reg, Str.moves, Str.size, if_true] at h ⊢
      split at h
      · rename_i v e1 hv
        obtain ⟨e2, h2, rfl⟩ := Option.map_eq_some_iff.mp h
        have he1 : e1 = (List.range 8).map fun i => (⟨s.reg 6 + .ofNat i, false, 0⟩ : Keyproof.Acc) := by
          unfold S.ld Keyproof.C.ld at hv; split at hv
          · simp only [Option.some.injEq, Prod.mk.injEq] at hv; exact hv.2.symm
          · simp at hv
        have hok : ((List.range 8).all fun i => s.ok (s.reg 6 + .ofNat i)) = true := by
          unfold S.ld Keyproof.C.ld at hv; split at hv
          · assumption
          · simp at hv
        have hwok : ((List.range 8).all fun i => s.ok (s.reg 7 + .ofNat i)) = true := by
          unfold S.wr at h2; split at h2
          · assumption
          · simp at h2
        have he2 : e2 = (List.range 8).map fun i => (⟨s.reg 7 + .ofNat i, true, UInt8.ofNat (v / 256 ^ i)⟩ : Keyproof.Acc) := by
          unfold S.wr at h2; rw [if_pos hwok] at h2; simp only [Option.some.injEq] at h2; exact h2.symm
        let v2 := (List.range 8).foldr (fun i acc => ((S.wm s m l).see (s.reg 6 + .ofNat i)).toNat + 256 * acc) 0
        have hv2 : (S.wm s m l).ld (s.reg 6) 8 = some (v2, e1) := by
          unfold S.ld Keyproof.C.ld; rw [he1]
          rw [if_pos (by simpa [S.kc, wm_ok] using hok)]; rfl
        let e2' := (List.range 8).map fun i => (⟨s.reg 7 + .ofNat i, true, UInt8.ofNat (v2 / 256 ^ i)⟩ : Keyproof.Acc)
        have hw2 : (S.wm s m l).wr (s.reg 7) 8 v2 = some e2' := by
          rw [wr_wm]; unfold S.wr; rw [if_pos hwok]
        rw [hv2]
        simp only [hw2, Option.map_some]
        refine ⟨afterM m (e1 ++ e2'), l ++ recs s (e1 ++ e2'), rfl, ?_, ?_, _, rfl⟩
        · intro x hx
          have nw : ∀ (E : List Keyproof.Acc), (∀ a ∈ E, a.write = true → Hidden a.addr.toNat) → ∀ a ∈ e1 ++ E, a.write = true → a.addr ≠ x := by
            intro E hE a ha hw
            rcases List.mem_append.mp ha with ha | ha
            · rw [he1] at ha; obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; cases hw
            · intro hax; exact hx (hax ▸ hE a ha hw)
          show afterM s.st.mem (e1 ++ e2) x = afterM m (e1 ++ e2') x
          rw [afterM_off (nw e2 ?_), afterM_off (nw e2' ?_)]
          · exact hm x hx
          · intro a ha _; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha; exact h7 i (List.mem_range.mp hi)
          · intro a ha _; rw [he2] at ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha; exact h7 i (List.mem_range.mp hi)
        · show (s.log ++ recs s (e1 ++ e2)).map bR = (l ++ recs s (e1 ++ e2')).map bR
          rw [List.map_append, List.map_append, hl]
          congr 1
          simp only [recs, List.map_append, List.map_map, he2, e2']
          congr 1
          apply List.map_congr_left
          intro i hi
          have hh := h7 i (List.mem_range.mp hi)
          simp only [Function.comp_apply, bR, if_pos hh]
      · simp at h

end Shim.Proof.C
