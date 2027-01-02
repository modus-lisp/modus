import Mvmproof.Proofs.SymNat
import Mvmproof.CoBody
import Mvmproof.SymElab

/-!
# What the coroutine code's small functions do
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof

/-- `t` is a fixnum word not below 0 and under 2^62. -/
def isFx (t : T) : List C := [.eq (.and t (.k 1)) (.k 0), .eq (.shr t 62) (.k 0)]

theorem isFx_iff {ρ : Val} {E : Env} {gc : Bool} {fs : UInt64} {t : T} : (∀ c ∈ isFx t, c.holds ρ E gc fs) ↔ (t.w ρ).toNat % 2 = 0 ∧ (t.w ρ).toNat < 2 ^ 62 := by
  have e1 : (T.and t (.k 1)).w ρ = t.w ρ &&& 1 := rfl
  have e2 : (T.shr t 62).w ρ = shrW (t.w ρ) 62 := rfl
  have e3 : (T.k 0).w ρ = 0 := rfl
  have := toNat_lt64 (t.w ρ)
  simp only [isFx, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, e1, e2, e3]
  constructor
  · rintro ⟨h1, h2⟩
    have h1 := congrArg UInt64.toNat h1; have h2 := congrArg UInt64.toNat h2
    rw [nt_even] at h1; rw [nt_shr62] at h2
    simp only [UInt64.reduceToNat] at h1 h2
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨u64_eq (by rw [nt_even, h1]; rfl), u64_eq (by rw [nt_shr62]; simp only [UInt64.reduceToNat]; omega)⟩

/-- `(%gc-read64 x)`: the word at `x`, a fixnum. -/
def read64S : Summ where
  n := 1
  res := .shl (.ld (.mem 0) (.shr (.x 0) 1) 8) 1
  cs := .rd (.shr (.x 0) 1) 8 :: isFx (.x 0) ++ [.eq (.shr (.ld (.mem 0) (.shr (.x 0) 1) 8) 62) (.k 0)]
  need := 216

section
variable {E : Env} {gc : Bool} {P : Prog} {Λ : Amb}

/-- A summary by cases. -/
theorem SumOk.cases {g : Nat} {S : Summ} (p : Val → Bases → Prop) {S1 S2 : Summ} (h1 : SumOk E P gc Λ g S1) (h2 : SumOk E P gc Λ g S2)
    (e1 : S.n = S1.n ∧ S1.need ≤ S.need) (e2 : S.n = S2.n ∧ S2.need ≤ S.need)
    (c1 : ∀ ρ b, Λ.Ok ρ b → p ρ b → (∀ c ∈ S.cs, c.holds ρ E gc b.fs) → (∀ c ∈ S1.cs, c.holds ρ E gc b.fs) ∧ S1.res.w ρ = S.res.w ρ ∧
      ∀ y : UInt64, ¬ CcW b.fs y → S1.m.mm ρ y.toNat = S.m.mm ρ y.toNat)
    (c2 : ∀ ρ b, Λ.Ok ρ b → ¬ p ρ b → (∀ c ∈ S.cs, c.holds ρ E gc b.fs) → (∀ c ∈ S2.cs, c.holds ρ E gc b.fs) ∧ S2.res.w ρ = S.res.w ρ ∧
      ∀ y : UInt64, ¬ CcW b.fs y → S2.m.mm ρ y.toNat = S.m.mm ρ y.toNat) (k1 : S.na = S1.na := by rfl) (k2 : S.na = S2.na := by rfl) : SumOk E P gc Λ g S := by
  intro ρ A K z h0 hhd hz' hr k19 r19 Gs hna hM W hcs
  by_cases hp : p ρ A.sb
  · obtain ⟨d1, d2, d3⟩ := c1 ρ _ Gs hp hcs
    obtain ⟨s1, K1, a, b, c, d, e⟩ := h1 ρ A K z h0 hhd (by omega) (e1.1 ▸ hr) k19 r19 Gs (k1 ▸ hna) hM W d1
    exact ⟨s1, K1, a, b, c.trans d2, d, fun y hy => (e y hy).trans (d3 y hy)⟩
  · obtain ⟨d1, d2, d3⟩ := c2 ρ _ Gs hp hcs
    obtain ⟨s1, K1, a, b, c, d, e⟩ := h2 ρ A K z h0 hhd (by omega) (e2.1 ▸ hr) k19 r19 Gs (k2 ▸ hna) hM W d1
    exact ⟨s1, K1, a, b, c.trans d2, d, fun y hy => (e y hy).trans (d3 y hy)⟩

/-- The addresses of the two halves. -/
theorem half_at {x : UInt64} (h : x.toNat < 2 ^ 62) : shrW (x + 8) 1 = shrW x 1 + 4 := by
  apply u64_eq
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  rw [nt_shr1, nt_add (by omega), nt_add (by rw [nt_shr1]; omega), nt_shr1]; omega

theorem rd_lo {p : UInt64 → Prop} {a : UInt64} (h : ∀ i : Nat, i < 8 → p (a + i.toUInt64)) :
    (∀ i : Nat, i < 4 → p (a + i.toUInt64)) ∧ ∀ i : Nat, i < 4 → p (a + 4 + i.toUInt64) :=
  ⟨fun i hi => h i (by omega), fun i hi => by
    have := h (i + 4) (by omega)
    rwa [show a + (i + 4).toUInt64 = a + 4 + i.toUInt64 by
      rw [UInt64.add_assoc]; congr 1
      rcases i with _ | _ | _ | _ | i <;> first | rfl | omega] at this⟩

def r64a : Summ := sym_lit% Sy.summ [] (fun _ => none) read64F 1 200 [false, false, false]
def r64b : Summ := sym_lit% Sy.summ [] (fun _ => none) read64F 1 200 [false, false, true, false, false, false]

theorem CC.test_eq (a b : UInt64) : (CC.test a b).eq = (a &&& b == 0) := rfl
theorem CC.cmp_eq (a b : UInt64) : (CC.cmp a b).eq = (a == b) := rfl

/-- `test w 1` says even. -/
theorem even_bne {a : UInt64} (h : a.toNat % 2 = 0) : (!(CC.test a 1).eq) = false := by rw [test1, decide_eq_true h]; rfl
theorem even_beq {a : UInt64} (h : a.toNat % 2 = 0) : (CC.test a 1).eq = true := by rw [test1, decide_eq_true h]

theorem read64_ok (h : P.fn read64 = some read64F) : SumOk E P gc Λ read64 read64S := by
  have ha : SumOk E P gc Λ read64 r64a := SumOk.of_run h (sum := fun _ => none) nofun (h := []) (m := 1) (fuel := 200) (or := [false, false, false]) (by kernel_rfl)
  have hb : SumOk E P gc Λ read64 r64b := SumOk.of_run h (sum := fun _ => none) nofun (h := []) (m := 1) (fuel := 200) (or := [false, false, true, false, false, false]) (by kernel_rfl)
  have key : ∀ (ρ : Val) (fs : UInt64), (∀ c ∈ read64S.cs, c.holds ρ E gc fs) →
      ((ρ.x 0).1.toNat % 2 = 0 ∧ (ρ.x 0).1.toNat < 2 ^ 62) ∧
      (∀ i : Nat, i < 8 → E.O (shrW (ρ.x 0).1 1 + i.toUInt64) ∧ ¬ CcW fs (shrW (ρ.x 0).1 1 + i.toUInt64)) ∧
      (readZ (ρ.m 0).2 (shrW (ρ.x 0).1 1) 8).toNat < 2 ^ 62 := by
    intro ρ fs h
    refine ⟨(isFx_iff (t := .x 0)).mp fun c hc => h c (by simp only [read64S, List.cons_append]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hc)), h _ (List.mem_cons_self ..), ?_⟩
    have h1 : shrW (readZ (ρ.m 0).2 (shrW (ρ.x 0).1 1) 8) 62 = 0 := h (.eq (.shr (.ld (.mem 0) (.shr (.x 0) 1) 8) 62) (.k 0)) (by simp only [read64S]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have h1 := congrArg UInt64.toNat h1
    rw [nt_shr62] at h1
    simp only [UInt64.reduceToNat] at h1; omega
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have nk : (131072 : UInt64).toNat = 131072 := rfl
  refine SumOk.cases (fun ρ _ => readZ (ρ.m 0).2 (shrW (ρ.x 0).1 1 + 4) 4 = 0) ha hb ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ?_ ?_
  all_goals
    intro ρ ⟨fs, gs0⟩ _ hp hc
    dsimp only at hc ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := key ρ fs hc
    simp only [r64a, r64b, read64S, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, half_at h2, chkOv, if_true, if_false, Bool.false_eq_true]
    obtain ⟨h5, h6⟩ := rd_lo (p := fun a => E.O a ∧ ¬ CcW fs a) h3
    have h7 := readZ_44 (ρ.m 0).2 (shrW (ρ.x 0).1 1)
    have h8 := readZ4_lt (ρ.m 0).2 (shrW (ρ.x 0).1 1)
    have h9 := readZ4_lt (ρ.m 0).2 (shrW (ρ.x 0).1 1 + 4)
    revert hp h4 h5 h6 h7 h8 h9
    generalize readZ (ρ.m 0).2 (shrW (ρ.x 0).1 1) 8 = v
    generalize readZ (ρ.m 0).2 (shrW (ρ.x 0).1 1) 4 = lo
    generalize readZ (ρ.m 0).2 (shrW (ρ.x 0).1 1 + 4) 4 = hi
    intro hp h4 h5 h6 h7 h8 h9
    have e1 := nt_shl1 (a := lo) (by omega)
    have e2 := nt_shl1 (a := hi) (by omega)
    have e3 := nt_shl1 (a := v) (by omega)
    have o1 : (!(CC.test ((ρ.x 0).1 ||| 8) 1).eq) = false := even_bne (or_even h1 rfl)
    have o2 : addOv (ρ.x 0).1 8 = false := no_addOv (by rw [n8]; omega)
    have o3 : (!(CC.test (shlW hi 1) 1).eq) = false := even_bne (by omega)
  · subst hp
    refine ⟨⟨h5, o1, o2, h6, o3, rfl⟩, ?_, fun _ _ => trivial⟩
    congr 1; apply u64_eq; rw [h7]; simp
  · have hh : hi.toNat ≠ 0 := fun e => hp (u64_eq e)
    have m1 : (mulW (shlW hi 1) 131072).toNat = hi.toNat * 131072 := by rw [nt_mulW (by omega) (by rw [nk]; omega), e2, nk]; omega
    have m2 : (mulW (mulW (shlW hi 1) 131072) 131072).toNat = hi.toNat * 8589934592 := by rw [nt_mulW (by omega) (by rw [nk]; omega), m1, nk]; omega
    refine ⟨⟨h5, o1, o2, h6, o3, ?_, even_bne (or_even (by omega) rfl), no_mulOv (by omega) (by decide) (by rw [nk]; omega),
      even_bne (or_even (by omega) rfl), no_mulOv (by omega) (by decide) (by rw [nk]; omega), even_bne (or_even (by omega) (by omega)), no_addOv (by omega)⟩, ?_, fun _ _ => trivial⟩
    · rw [CC.cmp_eq]
      have : shlW hi 1 ≠ 0 := fun e => by have := congrArg UInt64.toNat e; rw [e2] at this; simp only [UInt64.reduceToNat] at this; omega
      simp [this]
    · apply u64_eq; rw [nt_add (by omega), m2, e1, e3]; omega

def w64a : Summ := sym_lit% Sy.summ [] (fun _ => none) write64F 2 200 [true, true, false, false, false, false]

/-- `(%gc-write64 x v)`: the word at `x` is `v`, a fixnum not below 0. -/
def write64S : Summ where
  n := 2
  res := w64a.res
  m := .wr (.mem 0) (.shr (.x 0) 1) (.shr (.x 1) 1) 8
  cs := .wr (.shr (.x 0) 1) 8 :: isFx (.x 0) ++ isFx (.x 1)
  need := 216

theorem write64_ok (h : P.fn write64 = some write64F) : SumOk E P gc Λ write64 write64S := by
  have ha : SumOk E P gc Λ write64 w64a :=
    SumOk.of_run h (sum := fun _ => none) nofun (h := []) (m := 2) (fuel := 200) (or := [true, true, false, false, false, false]) (by kernel_rfl)
  refine ha.of_eq rfl (by decide) fun ρ ⟨fs, gs0⟩ _ hc => ?_
  dsimp only at hc ⊢
  have ⟨h1, h2⟩ := (isFx_iff (t := .x 0)).mp fun c h => hc c (by simp only [write64S, List.cons_append]; exact List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have ⟨v1, v2⟩ := (isFx_iff (t := .x 1)).mp fun c h => hc c (by simp only [write64S, List.cons_append]; exact List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have h3 : ∀ i : Nat, i < 8 → E.O (shrW (ρ.x 0).1 1 + i.toUInt64) ∧ ¬ CcW fs (shrW (ρ.x 0).1 1 + i.toUInt64) ∧
      (gc = true → ∀ c ∈ cfgWords, 8 ≤ (shrW (ρ.x 0).1 1 + i.toUInt64 - c).toNat) := hc _ (List.mem_cons_self ..)
  rw [T.x_w] at h1 h2 v1 v2
  obtain ⟨h5, h6⟩ := rd_lo (p := fun a => E.O a ∧ ¬ CcW fs a ∧ (gc = true → ∀ c ∈ cfgWords, 8 ≤ (a - c).toNat)) h3
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have nk : (131072 : UInt64).toNat = 131072 := rfl
  have a1 := nt_sar16 (a := (ρ.x 1).1) (by omega)
  have a2 := nt_even' (sarW (ρ.x 1).1 16)
  have a3 := nt_sar16 (a := sarW (ρ.x 1).1 16 &&& 0xFFFFFFFFFFFFFFFE) (by omega)
  have a4 := nt_even' (sarW (sarW (ρ.x 1).1 16 &&& 0xFFFFFFFFFFFFFFFE) 16)
  simp only [w64a, write64S, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
    Option.some.injEq, half_at h2, chkOv, if_true, if_false, Bool.false_eq_true]
  have a0 : (18446744073709551614 : UInt64) = 0xFFFFFFFFFFFFFFFE := rfl
  revert a1 a2 a3 a4
  generalize sarW (ρ.x 1).1 16 &&& 0xFFFFFFFFFFFFFFFE = u
  generalize sarW (ρ.x 1).1 16 = u0
  generalize sarW u 16 &&& 0xFFFFFFFFFFFFFFFE = hi
  generalize sarW u 16 = u1
  intro a1 a2 a3 a4
  have m1 : (mulW hi 131072).toNat = hi.toNat * 65536 := by rw [nt_mulW (by omega) (by rw [nk]; omega), nk]; omega
  have m2 : (mulW (mulW hi 131072) 131072).toNat = hi.toNat * 4294967296 := by rw [nt_mulW (by omega) (by rw [nk]; omega), m1, nk]; omega
  have m3 := nt_sub (a := (ρ.x 1).1) (b := mulW (mulW hi 131072) 131072) (by omega)
  refine ⟨⟨even_beq v1, even_beq (by omega), even_bne (or_even (by omega) rfl), no_mulOv (by omega) (by decide) (by rw [nk]; omega),
    even_bne (or_even (by omega) rfl), no_mulOv (by omega) (by decide) (by rw [nk]; omega), even_bne (or_even v1 (by omega)),
    no_subOv (by omega) (by omega), h5, even_bne (or_even h1 rfl), no_addOv (by rw [n8]; omega), h6⟩, trivial, fun y hy => ?_⟩
  exact writeN_44 _ _ _ _ _ (by rw [nt_shr1, nt_sar1 (by omega), m3, m2]; omega) (by rw [nt_shr1, nt_sar1 (by omega)]; omega) y

end
end Mvmproof.Co
