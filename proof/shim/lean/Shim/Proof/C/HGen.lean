import Shim.Proof.C.HSp

/-!
# C: the host twins, a step `gen_step` takes

`gen_site`: an instruction whose class is `genOK` (`HCls.lean`), with its loads of private bytes and, for a return, where it goes
of kind `eq` or the like, keeps the twins.  Where it goes is read off the instruction (`succ_of`).
-/

namespace Shim.Proof.C
open Shim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

theorem okE_def (q : Nat) : okE q = (kindAt q).impl := rfl

attribute [local irreducible] okE kindAt

theorem rep_rip {H : Hw} {next : UInt64} {s s' : S} {k : Str} (h : exec H next s (.rep k) = some s') :
    s'.rip = s.rip ∨ s'.rip = next := by
  simp only [exec] at h
  split at h
  · simp at h
  · split at h
    · simp only [Option.some.injEq] at h; rw [← h]; exact .inr rfl
    · split at h
      · obtain ⟨e2, -, rfl⟩ := Option.map_eq_some_iff.mp h
        left; simp [S.set, S.after]
      · simp at h

/-- **Where a step goes** but a return, its kind as `succOK` has it. -/
theorem succ_of {H : Hw} {next : UInt64} {s s' : S} {i : I} {pc len : Nat} (h : exec H next s i = some s')
    (hrip : s.rip.toNat = pc) (hn : next.toNat = pc + len) (hs : succOK pc i len = true) (hret : i ≠ .k .ret) :
    (kindAt s'.rip.toNat).impl = true ∨ (i = .wrmsr ∧ kindAt s'.rip.toNat = .eqM) := by
  have dflt : isCF i = false → succOK pc i len = okE (pc + len) ∨ i = .wrmsr → (kindAt s'.rip.toNat).impl = true ∨
      (i = .wrmsr ∧ kindAt s'.rip.toNat = .eqM) := fun hc hs' => by
    rw [exec_rip _ _ _ h hc, hn]
    rcases hs' with e | rfl
    · rw [e, okE_def] at hs; exact .inl hs
    · unfold succOK at hs; simp only [Bool.or_eq_true, beq_iff_eq] at hs
      rcases hs with e | e
      · rw [okE_def] at e; exact .inl e
      · exact .inr ⟨rfl, e⟩
  cases i with
  | k ki =>
    cases ki with
    | jcc cc T =>
      rw [ex_jcc] at h
      simp only [Option.some.injEq] at h
      subst h
      unfold succOK at hs; simp only [Bool.and_eq_true] at hs
      by_cases hc : Keyproof.cond s.fl cc
      · simp only [hc, if_true]; exact .inl (by rw [← okE_def]; exact hs.2)
      · simp only [hc, Bool.false_eq_true, if_false, hn]; exact .inl (by rw [← okE_def]; exact hs.1)
    | jmp T => rw [jmp_rip h, ← okE_def]; exact .inl hs
    | call T => rw [call_rip h, ← okE_def]; exact .inl hs
    | ret => exact absurd rfl hret
    | _ => exact dflt rfl (.inl rfl)
  | rep k =>
    unfold succOK at hs; simp only [Bool.and_eq_true] at hs
    rcases rep_rip h with e | e
    · rw [e, hrip, ← okE_def]; exact .inl hs.1
    · rw [e, hn, ← okE_def]; exact .inl hs.2
  | jmpR q => unfold succOK at hs; simp at hs
  | wrmsr => exact dflt rfl (.inr rfl)
  | _ => exact dflt rfl (.inl rfl)

theorem gen_ok {pc : Nat} {i : I} {len : Nat} (h : genOK pc (some (i, len)) = true) :
    (i ≠ .rdmsr ∧ i ≠ .vmgexit ∧ i ≠ .pvalidate) ∧ (∀ q, i ≠ .wrcr 3 q) ∧ kindAt pc = .eq ∧ succOK pc i len = true := by
  simp only [genOK, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, h6⟩, h7⟩ := h
  exact ⟨⟨h1, h2, h3⟩, fun q e => by subst e; simp [isWr3] at h4, h6, h7⟩

/-- **A step `gen_step` takes.** -/
theorem gen_site {H : Hw} {pv : Nat → UInt64} {t1 t2 t1' t2' : S} (c : Ctx H pv t1 t2 t1' t2') {pc len : Nat} {i : I}
    (hr : t1.rip = .ofNat pc) (hpc : pc + len < 2 ^ 64) (hd : decode t1.rip t1.fetch = some (i, len))
    (hg : genOK pc (some (i, len)) = true) (hld : exec H (t1.rip + .ofNat len) t1 i = some t1' → LdP t1 t1')
    (hret : i = .k .ret → exec H (t1.rip + .ofNat len) t1 i = some t1' → (kindAt t1'.rip.toNat).impl = true) : Goal t1' t2' := by
  obtain ⟨hi, hw, hke, hs⟩ := gen_ok hg
  have x1 := known_exec hd hw c.h1
  have hrp : t1.rip.toNat = pc := by rw [hr, tn (by omega)]
  have hke' : kindAt t1.rip.toNat = .eq := by rw [hrp, hke]
  refine gen_step c.ag c.k hke' hd hi hw c.h1 c.h2 (hld x1) ?_
  by_cases e : i = .k .ret
  · exact .inl (hret e x1)
  · exact succ_of x1 hrp (by rw [UInt64.toNat_add, hrp, tn (by omega), Nat.mod_eq_of_lt (by omega)]) hs e

end Shim.Proof.C
