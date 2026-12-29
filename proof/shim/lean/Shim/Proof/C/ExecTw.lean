import Shim.Proof.C.Tw

/-!
# C: one instruction of the shim on twins

`exec_tw`: an instruction whose loads avoid `X` (as its record says, and for LTR, the GDT) does the same on twins but on `X`, and
leaves them twins but on `X`.
-/

namespace Shim.Proof.C
open Shim Snpfw

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

variable {X : Nat → Prop}

/-- An instruction that touches neither memory nor the record. -/
def Pure (H : Hw) (next : UInt64) (ins : I) : Prop :=
  ∀ (s : S) (m : UInt64 → UInt8) (l : List Rec), exec H next (S.wm s m l) ins = (exec H next s ins).map (fun s' => S.wm s' m l)

theorem p_movR8 (H : Hw) (next : UInt64) (d : Nat) (v : UInt8) : Pure H next (.movR8 d v) := by
  intro s m l; simp only [exec]; split <;> rfl
theorem p_aluA (H : Hw) (next : UInt64) (k : Keyproof.Alu) (w : Keyproof.W) (v : UInt64) : Pure H next (.aluA k w v) := by
  intro s m l; simp only [exec, wm_reg]
  generalize Keyproof.aluVal _ _ _ _ _ = av; obtain ⟨res, f⟩ := av; cases res <;> rfl
theorem p_movzxR (H : Hw) (next : UInt64) (d q : Nat) : Pure H next (.movzx d (.reg q)) := by intro s m l; rfl
theorem p_movzxI (H : Hw) (next : UInt64) (d : Nat) (q : UInt64) : Pure H next (.movzx d (.imm q)) := by intro s m l; rfl
theorem p_rot (H : Hw) (next : UInt64) (b : Bool) (d n : Nat) : Pure H next (.rot b d n) := by
  intro s m l; simp only [exec, wm_reg, wm_fl]; split <;> rfl
theorem p_cli (H : Hw) (next : UInt64) : Pure H next .cli := by intro s m l; rfl
theorem p_cld (H : Hw) (next : UInt64) : Pure H next .cld := by intro s m l; rfl
theorem p_hlt (H : Hw) (next : UInt64) : Pure H next .hlt := by intro s m l; rfl
theorem p_rdcr (H : Hw) (next : UInt64) (d cr : Nat) : Pure H next (.rdcr d cr) := by
  intro s m l; simp only [exec, wm_reg, wm_cr0, wm_cr2, wm_cr3, wm_cr4, apply_ite (Option.map _), Option.map_some, Option.map_none]; rfl
theorem p_wrcr (H : Hw) (next : UInt64) (cr q : Nat) : Pure H next (.wrcr cr q) := by
  intro s m l; simp only [exec, wm_reg, wm_cr0, wm_cr4, apply_ite (Option.map _), Option.map_some, Option.map_none]; rfl
theorem p_wrmsr (H : Hw) (next : UInt64) : Pure H next .wrmsr := by
  intro s m l; simp only [exec, wm_reg, apply_ite (Option.map _), Option.map_some, Option.map_none]; rfl
theorem p_rdmsr (H : Hw) (next : UInt64) : Pure H next .rdmsr := by
  intro s m l; simp only [exec, wm_reg, apply_ite (Option.map _), Option.map_some, Option.map_none]; rfl
theorem p_vmgexit (H : Hw) (next : UInt64) : Pure H next .vmgexit := by
  intro s m l; simp only [exec]; rfl
theorem p_pvalidate (H : Hw) (next : UInt64) : Pure H next .pvalidate := by
  intro s m l
  simp only [exec, wm_reg, wm_npv, wm_st_shared, wm_st_rmp, wm_st_trace, apply_ite (Option.map _), Option.map_some, Option.map_none]; rfl
theorem p_jmpR (H : Hw) (next : UInt64) (q : Nat) : Pure H next (.jmpR q) := by intro s m l; rfl

theorem ite_none_some {α : Type} {c : Prop} [Decidable c] {x : Option α} {y : α} (h : (if c then none else x) = some y) :
    ¬ c ∧ x = some y := by
  by_cases hc : c
  · rw [if_pos hc] at h; simp at h
  · rw [if_neg hc] at h; exact ⟨hc, h⟩

theorem wm_self (s : S) : S.wm s s.st.mem s.log = s := rfl

/-- Twins after an instruction that touches neither memory nor the record. -/
theorem tw_pure {H : Hw} {next : UInt64} {ins : I} (hp : Pure H next ins) {s s' : S} {m : UInt64 → UInt8} {l : List Rec}
    (hm : Agr X s.st.mem m) (hl : LogEq s.log l) (h : exec H next s ins = some s') :
    ∃ m' l', exec H next (S.wm s m l) ins = some (S.wm s' m' l') ∧ Agr X s'.st.mem m' ∧ LogEq s'.log l' ∧ Ext s s' := by
  have h0 := hp s s.st.mem s.log
  rw [wm_self, h] at h0
  simp only [Option.map_some, Option.some.injEq] at h0
  have e1 : s'.st.mem = s.st.mem := by rw [h0]; rfl
  have e2 : s'.log = s.log := by rw [h0]; rfl
  refine ⟨m, l, by rw [hp, h]; rfl, by rw [e1]; exact hm, by rw [e2]; exact hl, [], by rw [e2]; simp⟩

/-- The GDT's bytes are outside `X`, and below 2^63. -/
def GdtOK (X : Nat → Prop) (s : S) : Prop :=
  s.gdtr.base + s.gdtr.limit < 2 ^ 63 ∧ ∀ x, s.gdtr.base ≤ x → x ≤ s.gdtr.base + s.gdtr.limit → ¬ X x

theorem pword_wm {s : S} {m : UInt64 → UInt8} {l : List Rec} (hm : Agr X s.st.mem m) {a : Nat} (ha : a + 8 < 2 ^ 64)
    (hx : ∀ i < 8, ¬ X (a + i)) : (S.wm s m l).pword (.ofNat a) = s.pword (.ofNat a) := by
  unfold S.pword
  rw [wm_priv]
  split
  · congr 1
    simp only [wm_st_mem]
    have e : (UInt64.ofNat a).toNat = a := by rw [UInt64.toNat_ofNat']; omega
    rw [e]
    unfold Stage0.word
    refine foldr_congr_mem _ _ _ _ fun i hi v => ?_
    have hi := List.mem_range.mp hi
    rw [hm (.ofNat (a + i)) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hx i hi)]
  · rfl

/-- **One instruction of the shim on twins**: if its loads avoid `X` (and, for LTR, the GDT is outside `X`), the twin does the same,
and they stay twins. -/
theorem exec_tw (H : Hw) (next : UInt64) {s s' : S} {m : UInt64 → UInt8} {l : List Rec} (hm : Agr X s.st.mem m)
    (hl : LogEq s.log l) (ins : I) (h : exec H next s ins = some s') (hld : LdNew X s s') (hg : ∀ q, ins = .ltr q → GdtOK X s) :
    ∃ m' l', exec H next (S.wm s m l) ins = some (S.wm s' m' l') ∧ Agr X s'.st.mem m' ∧ LogEq s'.log l' ∧ Ext s s' := by
  cases ins with
  | movR8 d v => exact tw_pure (p_movR8 H next d v) hm hl h
  | aluA k w v => exact tw_pure (p_aluA H next k w v) hm hl h
  | rot b d n => exact tw_pure (p_rot H next b d n) hm hl h
  | cli => exact tw_pure (p_cli H next) hm hl h
  | cld => exact tw_pure (p_cld H next) hm hl h
  | hlt => exact tw_pure (p_hlt H next) hm hl h
  | rdcr d cr => exact tw_pure (p_rdcr H next d cr) hm hl h
  | wrcr cr q => exact tw_pure (p_wrcr H next cr q) hm hl h
  | wrmsr => exact tw_pure (p_wrmsr H next) hm hl h
  | rdmsr => exact tw_pure (p_rdmsr H next) hm hl h
  | vmgexit => exact tw_pure (p_vmgexit H next) hm hl h
  | pvalidate => exact tw_pure (p_pvalidate H next) hm hl h
  | jmpR q => exact tw_pure (p_jmpR H next q) hm hl h
  | movzx d o =>
    cases o with
    | reg q => exact tw_pure (p_movzxR H next d q) hm hl h
    | imm q => exact tw_pure (p_movzxI H next d q) hm hl h
    | mem a =>
      simp only [exec] at h ⊢
      obtain ⟨⟨v, e⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      have hk := ldNew_recs hld rfl
      rw [show (S.wm s m l).kc.ea next a = s.kc.ea next a from rfl, ld_wm hm h1 hk]
      exact ⟨_, _, rfl, (tw_after hm hl e).1, (tw_after hm hl e).2, _, rfl⟩
  | storeImm n a v =>
    simp only [exec] at h ⊢
    obtain ⟨e, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [show (S.wm s m l).kc.ea next a = s.kc.ea next a from rfl, wr_wm, h1]
    exact ⟨_, _, rfl, (tw_after hm hl e).1, (tw_after hm hl e).2, _, rfl⟩
  | lgdt a =>
    simp only [exec] at h ⊢
    rw [show (S.wm s m l).kc.ea next a = s.kc.ea next a from rfl]
    split at h
    · rename_i lim e1 base e2 h1 h2
      simp only [Option.some.injEq] at h
      subst h
      have hk := ldNew_recs (e := e1 ++ e2) hld rfl
      rw [ld_wm hm h1 hk.left, ld_wm hm h2 hk.right]
      exact ⟨_, _, rfl, (tw_after hm hl _).1, (tw_after hm hl _).2, _, rfl⟩
    · simp at h
  | lidt a =>
    simp only [exec] at h ⊢
    rw [show (S.wm s m l).kc.ea next a = s.kc.ea next a from rfl]
    split at h
    · rename_i lim e1 base e2 h1 h2
      simp only [Option.some.injEq] at h
      subst h
      have hk := ldNew_recs (e := e1 ++ e2) hld rfl
      rw [ld_wm hm h1 hk.left, ld_wm hm h2 hk.right]
      exact ⟨_, _, rfl, (tw_after hm hl _).1, (tw_after hm hl _).2, _, rfl⟩
    · simp at h
  | ltr q =>
    have hg := hg q rfl
    simp only [exec] at h ⊢
    simp only [wm_reg, wm_gdtr]
    split at h
    · simp at h
    · rename_i hsel
      simp only [hsel, if_false]
      have hsel' : (s.reg q).toNat % 65536 + 15 ≤ s.gdtr.limit := by omega
      have hx : ∀ j < 16, ¬ X (s.gdtr.base + (s.reg q).toNat % 65536 + j) := fun j hj => hg.2 _ (by omega) (by omega)
      rw [pword_wm hm (by have := hg.1; omega) (fun i hi => hx i (by omega))]
      have e8 : UInt64.ofNat (s.gdtr.base + (s.reg q).toNat % 65536) + 8 = .ofNat (s.gdtr.base + (s.reg q).toNat % 65536 + 8) := by
        apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat']
      rw [e8, pword_wm hm (by have := hg.1; omega) (fun i hi => by have := hx (8 + i) (by omega); rwa [← Nat.add_assoc] at this)]
      rw [← e8]
      cases hlo : s.pword (UInt64.ofNat (s.gdtr.base + (s.reg q).toNat % 65536)) with
      | none => rw [hlo] at h; simp at h
      | some lo =>
        cases hhi : s.pword (UInt64.ofNat (s.gdtr.base + (s.reg q).toNat % 65536) + 8) with
        | none => rw [hlo, hhi] at h; simp at h
        | some hi =>
          simp only [hlo, hhi] at h ⊢
          obtain ⟨hc, h⟩ := ite_none_some h
          simp only [hc, if_false]
          obtain ⟨e, h1, rfl⟩ := Option.map_eq_some_iff.mp h
          rw [wr_wm, h1]
          exact ⟨_, _, rfl, (tw_after hm hl e).1, (tw_after hm hl e).2, _, rfl⟩
  | rep k =>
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
        rw [if_neg (show ¬ (S.wm s m l).reg 1 = 0 from h1)]
        simp only [wm_reg]
        cases hk : k.moves with
        | true =>
          simp only [hk, if_true] at h ⊢
          split at h
          · rename_i v e1 hv
            obtain ⟨e2, h2, rfl⟩ := Option.map_eq_some_iff.mp h
            have hkk := ldNew_recs (e := e1 ++ e2) hld rfl
            rw [ld_wm hm hv hkk.left]
            simp only [wr_wm, h2, Option.map_some]
            exact ⟨_, _, rfl, (tw_after hm hl _).1, (tw_after hm hl _).2, _, rfl⟩
          · simp at h
        | false =>
          simp only [hk, Bool.false_eq_true, if_false] at h ⊢
          obtain ⟨e2, h2, rfl⟩ := Option.map_eq_some_iff.mp h
          simp only [wr_wm, h2, Option.map_some]
          exact ⟨_, _, rfl, (tw_after hm hl _).1, (tw_after hm hl _).2, _, rfl⟩
  | k i =>
    simp only [exec] at h ⊢
    simp only [show (S.wm s m l).sseOn = s.sseOn from rfl]
    split at h
    · simp at h
    · rename_i hss
      simp only [hss, if_false]
      obtain ⟨⟨c, e⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      have hk := ldNew_recs (e := e) hld rfl
      obtain ⟨m'', h2, -⟩ := exec_kw H.k (see_wm (l := l) hm) next i h1 hk
      rw [kc_wm, h2]
      exact ⟨_, _, rfl, (tw_after hm hl e).1, (tw_after hm hl e).2, _, rfl⟩

end Shim.Proof.C
