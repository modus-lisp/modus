import Mvmproof.Proofs.CxIns

/-!
# Each instruction of a computed run is tame

What `Cn.holds` says of the places read and written is what `tame_of` asks (`Touch.lean`): `ins_tame`.
-/
namespace Mvmproof
variable [Gca] [Oth]
section
variable {ρ : Vl} {sp : UInt64} {cap : Nat} {s s' : Cs} {m : X} {cs : List Cn} {i : Instr}

theorem tame0 (e : i.io m = some ([], [])) : Tame i m := tame_of e ⟨nofun, nofun, nofun⟩
theorem for1 {P : UInt64 × Nat → Prop} {q : UInt64 × Nat} (h : P q) : ∀ r ∈ [q], P r := fun r hr => by rw [List.mem_singleton.mp hr]; exact h
theorem tameR {q : UInt64 × Nat} (e : i.io m = some ([q], [])) (h : Nin Oth.D q) : Tame i m := tame_of e ⟨for1 h, nofun, nofun⟩
theorem tameW {q : UInt64 × Nat} (e : i.io m = some ([], [q])) (h : ∀ k : Nat, k < q.2 → Oth.Free (q.1 + k.toUInt64).toNat) : Tame i m :=
  tame_of e ⟨nofun, for1 fun k hk => (h k hk).1, for1 fun k hk => (h k hk).2⟩
theorem tameRW {q r : UInt64 × Nat} (e : i.io m = some ([q], [r])) (h : Nin Oth.D q) (h' : ∀ k : Nat, k < r.2 → Oth.Free (r.1 + k.toUInt64).toNat) : Tame i m :=
  tame_of e ⟨for1 h, for1 fun k hk => (h' k hk).1, for1 fun k hk => (h' k hk).2⟩

/-- A word of the stack. -/
theorem stk_free (hF : Fit sp cap) {k : Nat} (hk : k < cap) {a : UInt64} (ha : a = sp - UInt64.ofNat (8 * (k + 1))) (j : Nat) (hj : j < 8) : Oth.Free (a + j.toUInt64).toNat := by
  refine hF.fr _ ?_
  have l := hF.le
  have d := down_toNat (sp := sp) (n := 8 * (k + 1)) (by omega)
  have lt := toNat_lt64 sp
  have hj' : j.toUInt64.toNat = j := toU (by omega)
  have e : (a + j.toUInt64).toNat = sp.toNat - 8 * (k + 1) + j := by rw [UInt64.toNat_add, hj', ha, d]; omega
  unfold Off; rw [e]; omega

theorem CxAt.sp4 (H : CxAt ρ sp cap s m) : m.reg 4 = sp - UInt64.ofNat (8 * s.st.length) ∧ s.st.length ≤ cap := by
  have h1 := H.stk.rsp; have h2 := H.stk.len
  rw [List.length_map] at h1 h2; exact ⟨h1, h2⟩
/-- The word on top, and the next to be pushed. -/
theorem CxAt.top (hF : Fit sp cap) (H : CxAt ρ sp cap s m) {x : Ex} {st : List Ex} (hs : s.st = x :: st) (k : Nat) (hk : k < 8) : Oth.Free (m.reg 4 + k.toUInt64).toNat := by
  have ⟨h1, h2⟩ := H.sp4
  rw [hs] at h1 h2
  exact stk_free hF (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2) h1 k hk
theorem CxAt.below (hF : Fit sp cap) (H : CxAt ρ sp cap s m) (hl : s.st.length < cap) (k : Nat) (hk : k < 8) : Oth.Free (m.reg 4 - 8 + k.toUInt64).toNat :=
  stk_free hF hl (by rw [H.sp4.1, sub_sub', Nat.mul_succ, UInt64.ofNat_add]; rfl) k hk

theorem gi_tame (H : CxAt ρ sp cap s m) {i : GI} (h : s.gi i = some (s', cs)) (hcs : ∀ c ∈ cs, c.holds ρ sp cap) : Tame (.gc i) m := by
  cases i <;> try (cases h; done)
  case cld => exact tame0 rfl
  case testI32 d i => exact tame0 rfl
  case load n d a =>
    obtain ⟨-, h⟩ := guard_some h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact tameR (q := (a.ea m, n)) rfl fun k hk => by rw [H.ea he]; exact ((all_cons hcs).1 k hk).2
  case store w a b =>
    obtain ⟨⟨-, hw⟩, h⟩ := guard_some h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; subst hw
    exact tameW (q := (a.ea m, 8)) rfl fun k hk => by rw [H.ea he]; exact ((all_cons hcs).1 k hk).2
  case aluR op d a =>
    cases op <;> try (cases h; done)
    obtain ⟨-, h⟩ := guard_some h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact tameR (q := (a.ea m, 8)) rfl fun k hk => by rw [H.ea he]; exact ((all_cons hcs).1 k hk).2
  case cmpI a i =>
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact tameR (q := (a.ea m, 8)) rfl fun k hk => by rw [H.ea he]; exact ((all_cons hcs).1 k hk).2
  case bt a b =>
    obtain ⟨hb, h⟩ := guard_some h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    refine tameR (q := (a.ea m + Sh.val .sar (m.reg b) 6 <<< 3, 8)) rfl fun k hk => ?_
    have := ((all_cons hcs).1 k hk).2
    rw [Ex.w_add', Ex.w_shl, Ex.w_sar, ← H.ea he, ← H.rg hb] at this
    exact this
  case incM a =>
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have ho := (all_cons hcs).1
    exact tameRW (q := (a.ea m, 8)) (r := (a.ea m, 8)) rfl (fun k hk => by rw [H.ea he]; exact (ho k hk).2.1) fun k hk => by rw [H.ea he]; exact (ho k hk).2
  case decM a =>
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have ho := (all_cons hcs).1
    exact tameRW (q := (a.ea m, 8)) (r := (a.ea m, 8)) rfl (fun k hk => by rw [H.ea he]; exact (ho k hk).2.1) fun k hk => by rw [H.ea he]; exact (ho k hk).2
  case rmw op a b =>
    cases op <;> try (cases h; done)
    all_goals
      obtain ⟨-, h⟩ := guard_some h
      obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have ho := (all_cons hcs).1
      exact tameRW (q := (a.ea m, 8)) (r := (a.ea m, 8)) rfl (fun k hk => by rw [H.ea he]; exact (ho k hk).2.1) fun k hk => by rw [H.ea he]; exact (ho k hk).2
  case cmpxchg a b =>
    obtain ⟨-, h⟩ := guard_some h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have ho := (all_cons hcs).1
    exact tameRW (q := (a.ea m, 8)) (r := (a.ea m, 8)) rfl (fun k hk => by rw [H.ea he]; exact (ho k hk).2.1) fun k hk => by rw [H.ea he]; exact (ho k hk).2
  case movsq =>
    cases h
    obtain ⟨h1, h2⟩ := all_cons hcs
    have h2 := h2 _ List.mem_cons_self
    have r1 := H.reg 1 (by decide) (by decide); have r6 := H.reg 6 (by decide) (by decide); have r7 := H.reg 7 (by decide) (by decide)
    exact tameRW (q := (m.reg 6, 8 * (m.reg 1).toNat)) (r := (m.reg 7, 8 * (m.reg 1).toNat)) rfl (fun k hk => by dsimp only at hk ⊢; rw [r1] at hk; rw [r6]; exact (h2 k hk).2.1)
      fun k hk => by dsimp only at hk ⊢; rw [r1] at hk; rw [r7]; exact (h1 k hk).2

set_option maxRecDepth 8000 in
/-- **An instruction of a computed run is tame.** -/
theorem ins_tame (hF : Fit sp cap) (H : CxAt ρ sp cap s m) (h : s.ins cap i = some (s', cs)) (hcs : ∀ c ∈ cs, c.holds ρ sp cap) : Tame i m := by
  have ⟨rsp, len⟩ := H.sp4
  have efs : m.fs = ρ.x 41 := congrArg Prod.fst H.fs
  cases i <;> try first | (cases h; done) | exact tame0 rfl
  case load d b o =>
    obtain ⟨⟨hd, hb⟩, h⟩ := guard_some h
    by_cases e : b = 4
    · subst e
      have h := ((ite_eq_left rfl).symm.trans h : (if o.toNat % 8 = 0 then (s.st[o.toNat / 8]?).map fun e => (s.set d e, []) else none) = some (s', cs))
      split at h
      · rename_i h8
        cases hg : s.st[o.toNat / 8]? with
        | none => rw [hg] at h; cases h
        | some e =>
          have l := (List.getElem?_eq_some_iff.mp hg).1
          refine tameR (q := (m.reg 4 + o, 8)) rfl fun k hk => (stk_free hF (k := s.st.length - o.toNat / 8 - 1) (by omega) ?_ k hk).1
          have := hF.le
          rw [rsp]; apply UInt64.toNat.inj
          have := toNat_lt64 sp
          rw [UInt64.toNat_add, down_toNat (by omega), down_toNat (by omega)]; omega
      · cases h
    · rw [ite_eq_right e] at h
      cases h
      refine tameR (q := (m.reg b + o, 8)) rfl fun k hk => ?_
      have := ((all_cons hcs).1 k hk).2
      rwa [Ex.w_add', Ex.w_k, ← H.reg b hb e] at this
  case loadAbs d a =>
    obtain ⟨-, h⟩ := guard_some h
    cases h
    exact tameR (q := (a, 8)) rfl fun k hk => ((all_cons hcs).1 k hk).2
  case loadFsAbs d a =>
    obtain ⟨-, h⟩ := guard_some h
    cases h
    refine tameR (q := (m.fs + a, 8)) rfl fun k hk => ?_
    have := ((all_cons hcs).1 k hk).2
    rwa [Ex.w_add', Ex.w_k, Ex.w_x, ← efs] at this
  case loadGsAbs d a =>
    obtain ⟨-, h⟩ := guard_some h
    cases h
    refine tameR (q := (m.gs + a, 8)) rfl fun k hk => ?_
    have := ((all_cons hcs).1 k hk).2
    rwa [Ex.w_add', Ex.w_k, Ex.w_gs, ← show m.gs = ρ.z.1 from congrArg (·.2.1) H.fs] at this
  case store b o v =>
    by_cases e : b = 4
    · subst e
      replace h := ((ite_eq_left rfl).symm.trans h : (if ¬ (o = 0 ∧ Rg v) then none else match s.st with | _ :: st => some ({ s with st := s.g v :: st }, []) | [] => none) = some (s', cs))
      replace h := guard_some h
      obtain ⟨⟨h0, hv⟩, h⟩ := h
      subst h0
      cases hs : s.st with
      | nil => rw [hs] at h; cases h
      | cons x st => exact tameW (q := (m.reg 4 + 0, 8)) rfl fun k hk => by dsimp only; rw [UInt64.add_zero]; exact H.top hF hs k hk
    replace h := else_some e h
    obtain ⟨⟨hb, -⟩, h⟩ := guard_some h
    cases h
    refine tameW (q := (m.reg b + o, 8)) rfl fun k hk => ?_
    have := ((all_cons hcs).1 k hk).2
    rwa [Ex.w_add', Ex.w_k, ← H.rg hb] at this
  case storeI b o v =>
    obtain ⟨hb, h⟩ := guard_some h
    cases h
    refine tameW (q := (m.reg b + o, 8)) rfl fun k hk => ?_
    have := ((all_cons hcs).1 k hk).2
    rwa [Ex.w_add', Ex.w_k, ← H.rg hb] at this
  case storeAbsI a v =>
    cases h
    exact tameW (q := (a, 8)) rfl fun k hk => ((all_cons hcs).1 k hk).2
  case aluAbs op d a =>
    obtain ⟨-, h⟩ := guard_some h
    have : cs = .off (.k a) 8 :: ((Ex.k a).look s.m).2 := by cases op <;> cases h <;> rfl
    subst this
    exact tameR (q := (a, 8)) rfl fun k hk => ((all_cons hcs).1 k hk).2
  case push r =>
    obtain ⟨⟨-, hl⟩, -⟩ := guard_some h
    exact tameW (q := (m.reg 4 - 8, 8)) rfl (H.below hF hl)
  case pop r =>
    obtain ⟨-, h⟩ := guard_some h
    cases hs : s.st with
    | nil => rw [hs] at h; cases h
    | cons e st => exact tameR (q := (m.reg 4, 8)) rfl fun k hk => (H.top hF hs k hk).1
  case cmpAbs64 a i =>
    cases h
    exact tameR (q := (a, 8)) rfl fun k hk => ((all_cons hcs).1 k hk).2
  case cmpMI b o i =>
    obtain ⟨hb, h⟩ := guard_some h
    cases h
    obtain ⟨ho, hl⟩ := all_cons hcs
    have ea : (Ex.add' (s.g b) (.k o)).w ρ = m.reg b + o := by rw [Ex.w_add', Ex.w_k, H.rg hb]
    split at ho
    · rename_i e; subst e
      rcases ho.2 with h | ⟨hz, h1, h2⟩
      · exact tameR (q := (m.reg b + o, 8)) rfl fun k hk => by rw [← ea]; exact h k hk
      · have := H.rd8 ho.1 hl
        rw [← this, ea] at h1 h2; rw [ea] at hz
        exact tame_z hz ⟨h1, h2⟩
    · exact tameR (q := (m.reg b + o, 8)) rfl fun k hk => by rw [← ea]; exact (ho k hk).2
  case cmpAbs32 a i =>
    by_cases e : i = 0
    · have h := ((ite_eq_right (Classical.not_not.mpr e)).symm.trans h : some ({ s with fl := some (Fg.res ((Ex.k a).look s.m 4).1) }, Cn.off (.k a) 4 :: ((Ex.k a).look s.m 4).2) = some (s', cs))
      cases h
      exact tameR (q := (a, 4)) rfl fun k hk => ((all_cons hcs).1 k hk).2
    · have h := ((ite_eq_left e).symm.trans h : none = some (s', cs)); cases h
  case storeFs w a v =>
    by_cases e : w = 8
    · have h := ((ite_eq_right (Classical.not_not.mpr e)).symm.trans h : some ({ s with m := .wr s.m (Ex.add' (.x 41) (.k a)) (.k v) 8 }, [Cn.offw (Ex.add' (.x 41) (.k a)) 8]) = some (s', cs))
      cases h; subst e
      refine tameW (q := (m.fs + a, 8)) rfl fun k hk => ?_
      have := ((all_cons hcs).1 k hk).2
      rwa [Ex.w_add', Ex.w_k, Ex.w_x, ← efs] at this
    · have h := ((ite_eq_left e).symm.trans h : none = some (s', cs)); cases h
  case storeFsAbs a b =>
    obtain ⟨-, h⟩ := guard_some h
    cases h
    refine tameW (q := (m.fs + a, 8)) rfl fun k hk => ?_
    have := ((all_cons hcs).1 k hk).2
    rwa [Ex.w_add', Ex.w_k, Ex.w_x, ← efs] at this
  case repStos w =>
    have r1 := H.reg 1 (by decide) (by decide); have r7 := H.reg 7 (by decide) (by decide)
    by_cases e1 : w = 1
    · subst e1
      have h := ((ite_eq_left rfl).symm.trans h : some ({ (s.set 7 ((s.g 7).add' (s.g 1))).set 1 (.k 0) with m := .fb s.m (s.g 7) (s.g 0) (s.g 1) }, [Cn.offb (s.g 7) (s.g 1)]) = some (s', cs))
      cases h
      exact tameW (q := (m.reg 7, 1 * (m.reg 1).toNat)) rfl fun k hk => by dsimp only at hk ⊢; rw [r1, Nat.one_mul] at hk; rw [r7]; exact ((all_cons hcs).1 k hk).2
    replace h := else_some e1 h
    by_cases e : w = 8
    · have h := ((ite_eq_right (Classical.not_not.mpr e)).symm.trans h : some ({ (s.set 7 ((s.g 7).add' (.shl (s.g 1) 3))).set 1 (.k 0) with m := .fl s.m (s.g 7) (s.g 0) (s.g 1) }, [Cn.offs (s.g 7) (s.g 1)]) = some (s', cs))
      cases h; subst e
      exact tameW (q := (m.reg 7, 8 * (m.reg 1).toNat)) rfl fun k hk => by dsimp only at hk ⊢; rw [r1] at hk; rw [r7]; exact ((all_cons hcs).1 k hk).2
    · have h := ((ite_eq_left e).symm.trans h : none = some (s', cs)); cases h
  case gc i => exact gi_tame H h hcs
end
end Mvmproof
