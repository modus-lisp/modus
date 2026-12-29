import Keyproof.Proof.Proc

/-! # The claim, from the two routines' specs -/

namespace Keyproof.Proof
open Keyproof Keyproof.Spec

set_option autoImplicit false

/- Elaborating a term whose type is `Record ...` has Lean try to decide the `if` in it, which unfolds `count` over 704 million
places.  Irreducible here, it is unfolded only where a proof says so. -/
attribute [local irreducible] Record

set_option maxRecDepth 20000 in
theorem block_len : Block.bytes.length = 1472 := by decide

theorem rd_num (m : UInt64 → UInt8) (a : UInt64) (n : Nat) : rd m a n = num m a.toNat n := by
  unfold rd num
  apply foldr_congr_mem
  intro i _ b
  rw [ofNat_toNat_add]

/-- The stack the entry gives, in the proof's terms. -/
theorem entry_stack {c : C} (he : Entry Block.bytes c) :
    StackOK c 64 ∧ StackClear c ∧ ∀ a : UInt64, (c.reg 4).toNat - 64 ≤ a.toNat → a.toNat < (c.reg 4).toNat + 8 → ¬ MsgByte a := by
  obtain ⟨h64, hk⟩ := he.stack
  have hlast := (hk 71 (by omega)).1
  have hb : (c.reg 4).toNat + 8 < 2 ^ 32 := by unfold InRam at hlast; omega
  refine ⟨⟨h64, hb, fun j hj => ?_⟩, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩
  · obtain ⟨hr, hs, hcd⟩ := hk j hj
    refine ⟨hr, fun h => ?_, fun h => hcd (by unfold codePage msgPage at *; omega)⟩
    unfold Sec KeyByte keysLo msgPage at h
    unfold secretsPage at hs; unfold codePage msgPage at hcd
    omega
  · obtain ⟨-, hs, hcd⟩ := hk (a.toNat - ((c.reg 4).toNat - 64)) (by omega)
    rw [show (c.reg 4).toNat - 64 + (a.toNat - ((c.reg 4).toNat - 64)) = a.toNat by omega] at hs hcd
    exact ⟨fun h => hs (by unfold KeyByte keysLo at h; unfold secretsPage; omega),
      fun h => hcd (by unfold codePage; unfold msgPage at h ⊢; omega)⟩
  · obtain ⟨-, -, hcd⟩ := hk (a.toNat - ((c.reg 4).toNat - 64)) (by omega)
    rw [show (c.reg 4).toNat - 64 + (a.toNat - ((c.reg 4).toNat - 64)) = a.toNat by omega] at hcd
    exact fun h => hcd (by unfold MsgByte at h; unfold codePage; unfold msgPage at h ⊢; omega)

theorem entry_call {c : C} (he : Entry Block.bytes c) : Call c 64 where
  code := fun i hi => he.code i (by rw [block_len]; exact hi)
  ram := he.ram
  stack := (entry_stack he).1
  ret := by
    intro h
    apply he.back
    have e : UInt64.ofNat (rd c.mem (c.reg 4) 8) = retAddr c := by rw [rd_num]; rfl
    rw [← e]
    simp [zr] at h
    rcases h with h | h <;> rw [h] <;> decide

theorem entry_out {c : C} (he : Entry Block.bytes c) : ¬ Inside ({ c with rip := retAddr c } : C) := he.back

theorem reach_out {H : Hw} {c c' : C} {t : List (List Acc × C)} (hR : Reach H c c') (hout : ¬ Inside c') (hs : Steps H c t)
    (hend : ¬ Inside (last c t)) : last c t = c' := by
  obtain ⟨T, hT, rfl⟩ := hR
  rw [steps_whole hT hout hs hend]

theorem ret_out {c c' : C} (he : Entry Block.bytes c) (h : c'.rip = UInt64.ofNat (rd c.mem (c.reg 4) 8)) : ¬ Inside c' := by
  have : c'.rip = retAddr c := by rw [h, rd_num]; rfl
  intro hin; apply he.back; rw [← this]; exact hin

/-- **Claim 2.** -/
theorem gcm_ends : GcmEnds Block.bytes := by
  intro H c t he hr hs hend
  have hcall := entry_call he
  obtain ⟨-, -, hms⟩ := entry_stack he
  obtain ⟨c', hR, hP⟩ := lisp_gcm_spec H (P := LPost c) c hcall hr hms (fun c' h => ⟨c', Reach.refl H c', h⟩)
  have hl := reach_out hR (ret_out he hP.rip) hs hend
  dsimp only
  rw [hl]
  refine ⟨⟨by rw [hP.rip, rd_num]; rfl, hP.rsp, fun r hr' => ?_⟩, hP.rax, hP.xmm, fun a h1 h2 => hP.mem a h2 h1⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hP.reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem record_of {H : Hw} {c c' : C} {k : Nat} (hr : RecM H c c'.mem k)
    (hf : ∀ a : UInt64, ¬ Scratch c a.toNat → c'.mem a = c.mem a) : Record H c c' k := by
  unfold Record
  dsimp only
  split
  · exact hr.1 ‹_›
  · obtain ⟨w0, mB, mA, hBA, hB, hA, rest⟩ := hr.2 ‹_›
    exact ⟨w0, mB, mA, fun a ha => ⟨(hBA a ha).1, by rw [(hBA a ha).2, hf a ha]⟩, hB, hA, rest⟩

/-- What a returned call of LISP-ERASE leaves, at the end of any run of it. -/
theorem erase_facts (H : Hw) (c : C) (t : List (List Acc × C)) (he : Entry Block.bytes c) (hr : c.rip = eraseAt)
    (hs : Steps H c t) (hend : ¬ Inside (last c t)) : EPost c (last c t) ∧ EMem H c 4 (last c t).mem := by
  have hcall := entry_call he
  obtain ⟨-, hcl, -⟩ := entry_stack he
  obtain ⟨c', hR, hP⟩ := erase_spec H (P := fun c' => EPost c c' ∧ EMem H c 4 c'.mem) c hcall hr hcl
    (fun c' h1 h2 => ⟨c', Reach.refl H c', h1, h2⟩)
  rw [reach_out hR (ret_out he hP.1.rip) hs hend]
  exact hP

/-- **Claim 3.** -/
theorem erase_ends : EraseEnds Block.bytes := by
  intro H c t he hr hs hend
  obtain ⟨hP, hm⟩ := erase_facts H c t he hr hs hend
  dsimp only
  refine ⟨⟨by rw [hP.rip, rd_num]; rfl, hP.rsp, fun r hr' => ?_⟩, hP.rax, hP.xmm, fun a ha => ?_, hP.frame,
    fun k hk => record_of (hm.recs k hk) hP.frame⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hP.reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · unfold KeyByte at ha
    exact hm.zero a ha.1 (by omega)

theorem places_len : places.length = 704019700 := by
  simp [places, scanTable]

theorem places_lt (q : Nat) (hq : q ∈ places) : q < 0xA8000000 := by
  simp only [places, scanTable, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hq
  obtain ⟨⟨lo, hi, st⟩, ht, j, hj, rfl⟩ := hq
  rcases ht with h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> simp only at hj ⊢ <;> omega

theorem count_eq (m : UInt64 → UInt8) (v : V) : count m v = (places.filter fun q => window m q = v).length := by
  unfold count
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by rw [places_len]; decide)

theorem count_le (m : UInt64 → UInt8) (v : V) : count m v ≤ 704019700 := by
  rw [count_eq, ← places_len]; exact List.length_filter_le _ _

theorem count_pos (m : UInt64 → UInt8) (v : V) (q : Nat) (hq : q ∈ places) (hw : window m q = v) : 0 < count m v := by
  rw [count_eq]
  apply List.length_pos_of_mem (a := q)
  simp [List.mem_filter, hq, hw]

/-- **Claim 4.** -/
theorem erase_clean : EraseClean Block.bytes := by
  intro H c t he hr _ hs hend hacc
  obtain ⟨hP, hm⟩ := erase_facts H c t he hr hs hend
  dsimp only
  refine ⟨fun a ha => ?_, hP.xmm, fun k hk hkey q hq hclr => ?_⟩
  · unfold KeyByte at ha
    exact hm.zero a ha.1 (by omega)
  · have hrec := record_of (hm.recs k hk) hP.frame
    unfold Record at hrec
    dsimp only at hrec
    rw [if_neg hkey] at hrec
    obtain ⟨w0, mB, mA, hBA, -, -, -, -, -, w4, w5, w6⟩ := hrec
    obtain ⟨-, -, a4, a5, a6⟩ := hacc.2 k hk w0
    have hql := places_lt q hq
    have hwin : window (last c t).mem q = window mA q := by
      apply window_congr
      intro j hj
      have e : (UInt64.ofNat (q + j)).toNat = q + j := by simp; omega
      exact ((hBA _ (by rw [e]; exact hclr j hj)).2).symm
    rw [hwin]
    intro hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    have hz4 : count mA (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).lo = 0 := by rw [← w4, a4]
    have hz5 : count mA (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hi = 0 := by rw [← w5, a5]
    have hz6 := w6
    rw [a6] at hz6
    have l1 := count_le mA (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).h
    have l2 := count_le mA (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hrev
    have l3 := count_le mA (forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2).hx
    rcases hmem with h | h | h | h | h
    · have := count_pos mA _ q hq h; omega
    · have := count_pos mA _ q hq h; omega
    · have := count_pos mA _ q hq h; omega
    · have := count_pos mA _ q hq h; omega
    · have := count_pos mA _ q hq h; omega

/-- **Claim 1.** -/
theorem key_independent : KeyIndependent Block.bytes := by
  intro H c1 c2 t1 t2 he htw hs1 hs2 hl hz
  obtain ⟨hrip, hreg, hfl, hok, hmem⟩ := htw
  refine ⟨by unfold view; rw [hrip, hreg, hfl], ?_⟩
  have hcall := entry_call he
  obtain ⟨-, hcl, hms⟩ := entry_stack he
  have hrun : ∃ c', Reach H c1 c' ∧ ¬ Inside c' := by
    rcases he.entry with h | h
    · exact lisp_gcm_spec H c1 hcall h hms (fun c' hp => ⟨c', Reach.refl H c', ret_out he hp.rip⟩)
    · exact erase_spec H c1 hcall h hcl (fun c' hp _ => ⟨c', Reach.refl H c', ret_out he hp.rip⟩)
  obtain ⟨c', ⟨T, hT, hlast⟩, hout⟩ := hrun
  refine lockstep H hT (by rw [hlast]; exact hout) hs1 hs2 hl hz
    ⟨⟨hrip, hreg, hfl, hok, fun a ha => hmem a (fun hk => ha (Or.inl hk))⟩, fun h => ?_⟩
  exfalso
  rcases he.entry with h' | h' <;> rw [h'] at h <;> simp [zr, gcmAt, eraseAt] at h

/-- **The claim**, of the released block's bytes. -/
theorem claim : Claim Block.bytes := ⟨key_independent, gcm_ends, erase_ends, erase_clean⟩

end Keyproof.Proof
