import A64proof.Proofs.ParkAll

/-!
# What a step of `OwnX` comes to, by the instruction
-/
namespace A64proof
open Mvmproof
section
variable {κ : Nat → Ans} {code : List UInt32} {base : Nat} {m : A} {l : List KEv} {v : UInt64} {y : (A × List KEv) × UInt64} {i : I}

theorem ins_none {w : UInt32} (h : fetch code base m.pc.toNat = some w) (d : decode w.toNat = none) : insAt code base m = none := by unfold insAt; rw [h, Option.bind_some, d]
/-- At an instruction that is not one of the pair; at a LDAXR; at a STLXR; at `clrex`; at a system call. -/
theorem OwnX.ins (o : OwnX κ code base ((m, l), v) y) (h : insAt code base m = some i) (n : isEx i = false) : y = ((exec i m, l), v) := by
  cases o with
  | load e => rw [h] at e; cases e; cases n
  | store e _ => rw [h] at e; cases e; cases n
  | fail e => rw [h] at e; cases e; cases n
  | clrex e => rw [ins_none e dec_clrex] at h; cases h
  | other e _ => rw [stepK_m (mstep_ins h)] at e; cases e; rfl
theorem OwnX.ldx (o : OwnX κ code base ((m, l), v) y) {t n : Nat} (h : insAt code base m = some (.ldaxr t n)) : y = ((exec (.ldaxr t n) m, l), read64 m.mem (m.rs n)) := by
  cases o with
  | load e => rw [h] at e; cases e; rfl
  | store e _ => rw [h] at e; cases e
  | fail e => rw [h] at e; cases e
  | clrex e => rw [ins_none e dec_clrex] at h; cases h
  | other _ n => exact absurd (n _ h) nofun
theorem OwnX.stx (o : OwnX κ code base ((m, l), v) y) {s t n : Nat} (h : insAt code base m = some (.stlxr s t n)) : (y = ((exec (.stlxr s t n) m, l), v) ∧ read64 m.mem (m.rs n) = v) ∨ y = ((m.stfail s, l), v) := by
  cases o with
  | load e => rw [h] at e; cases e
  | store e g => rw [h] at e; cases e; exact .inl ⟨rfl, g⟩
  | fail e => rw [h] at e; cases e; exact .inr rfl
  | clrex e => rw [ins_none e dec_clrex] at h; cases h
  | other _ n => exact absurd (n _ h) nofun
theorem OwnX.clr (o : OwnX κ code base ((m, l), v) y) (h : fetch code base m.pc.toNat = some wClrex) : y = ((m.on, l), v) := by
  have q := ins_none h dec_clrex
  cases o with
  | load e => rw [q] at e; cases e
  | store e _ => rw [q] at e; cases e
  | fail e => rw [q] at e; cases e
  | clrex _ => rfl
  | other e _ =>
    have hs : mstep code base m = none := mstep_none h dec_clrex (.inl (by decide))
    have n : ∀ {w : UInt32}, wClrex ≠ w → ¬ (some wClrex = some w) := fun hw q => hw (Option.some.inj q)
    have d : decodeF wClrex.toNat = none := Option.isNone_iff_eq_none.mp (by decide +kernel)
    simp only [stepK, hs, h] at e
    rw [ite_eq_right fun q => n (by decide) q.1, ite_eq_right (n (by decide)), ite_eq_right (n (by decide)), ite_eq_right (n (by decide)), ite_eq_right (n (by decide)), ite_eq_right (n (by decide)), Option.bind_some, d] at e
    cases e
theorem OwnX.svc (o : OwnX κ code base ((m, l), v) y) (h : fetch code base m.pc.toNat = some wSvc) (hn : nrOkA (m.reg 8) = true) : y = ((m.sysret (κ l.length), ⟨m.kcall, m.mem⟩ :: l), v) := by
  have q := ins_none h dec_svc
  cases o with
  | load e => rw [q] at e; cases e
  | store e _ => rw [q] at e; cases e
  | fail e => rw [q] at e; cases e
  | clrex e => rw [h] at e; exact absurd (Option.some.inj e) (by decide)
  | other e _ => rw [step_svc h hn] at e; cases e; rfl
/-- If `Own` has a step, so has `OwnX`. -/
theorem Own.x {y : A × List KEv} (o : Own κ code base (m, l) y) (v : UInt64) : ∃ y, OwnX κ code base ((m, l), v) y := by
  cases o with
  | step e =>
    cases h : insAt code base m with
    | none => exact ⟨_, .other e fun i q => by rw [show insAt code base m = none from h] at q; cases q⟩
    | some i =>
      cases n : isEx i with
      | false => exact ⟨_, .other e fun i' q => by rw [show insAt code base m = some i from h] at q; cases q; exact n⟩
      | true =>
        cases i <;> first | (cases n; done) | exact ⟨_, .load h⟩ | exact ⟨_, .fail h⟩
  | fail e => exact ⟨_, .fail e⟩
  | clrex e => exact ⟨_, .clrex e⟩
theorem Way.ownX {D K : Nat → Prop} {Q : A → Prop} (h : Way D K code base Q m) (o : OwnX κ code base ((m, l), v) y) : Q m ∨ (y.1.2 = l ∧ y.2 = v ∧ Way D K code base Q y.1.1 ∧ ∀ a, K a → y.1.1.mem a = m.mem a) := by
  obtain ⟨k, m1, q, f⟩ := h
  cases q with
  | refl => left; have := f m.mem; rwa [A.lay_self] at this
  | step u n e w r =>
    right
    cases o with
    | load h => exact absurd (n _ h) nofun
    | store h _ => exact absurd (n _ h) nofun
    | fail h => exact absurd (n _ h) nofun
    | clrex h => rw [mstep_none h dec_clrex (.inl (by decide))] at e; cases e
    | other h _ => rw [stepK_m e] at h; cases h; exact ⟨rfl, rfl, ⟨_, _, r, f⟩, w⟩
end

end A64proof
