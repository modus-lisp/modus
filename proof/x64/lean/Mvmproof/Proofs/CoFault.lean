import Mvmproof.Proofs.CoVal

/-!
# `%take-pending-fault` with no fault pending

Every `handler-case` that catches calls `%take-pending-fault`, which makes a condition of a machine fault; the number of the fault is a word of the thread's window.
Zero there says that the exit came from the program itself (`error`, `throw`, `return-from`), and then the function does nothing: `take_ok`.
-/
namespace Mvmproof.Co.Catch
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind

/-- The window's base is in the self slot, and no fault is pending. -/
structure Flt (E : Env) (W : UInt64 → Prop) (fs : UInt64) (M : Nat → UInt8) : Prop where
  self : Wd E W fs M (fs + 268438576) 8 fs
  lo : 2 ^ 32 ≤ fs.toNat
  hi : fs.toNat < 2 ^ 47
  flt : Wd E W fs M (fs + 268457488) 4 0
theorem Flt.keep {E : Env} {W : UInt64 → Prop} {fs : UInt64} {M M' : Nat → UInt8} (h : Flt E W fs M) (hM : ∀ y : UInt64, ¬ CcW fs y → ¬ W y → M' y.toNat = M y.toNat) : Flt E W fs M' :=
  ⟨h.self.keep hM, h.lo, h.hi, h.flt.keep hM⟩

/-- What the summaries here speak of: twice the window's base (37), and that `Flt` holds; `sg` the slots. -/
def Lf (E : Env) (W : UInt64 → Prop) (fs : UInt64) (sg : Nat → UInt64) : Amb where
  I := fun _ fs' M _ => fs' = fs ∧ Flt E W fs M
  X := fun i => if i = 37 then fs + fs else sg (i - 100)
theorem Lf.slot {E : Env} {W : UInt64 → Prop} {fs : UInt64} {sg : Nat → UInt64} (i : Nat) : (Lf E W fs sg).X (100 + i) = sg i := by
  show (if 100 + i = 37 then _ else sg (100 + i - 100)) = _; rw [if_neg (by omega), Nat.add_sub_cancel_left]

def selfS : Summ := { n := 0, res := .x 37, cs := [.inv 0 (.mem 0) (.k 0)], need := 216 }
def codeS : Summ := { n := 0, res := .k 0, cs := [.inv 0 (.mem 0) (.k 0)], need := 400 }
def takeS : Summ := { n := 0, res := .k nilWord, cs := [.inv 0 (.mem 0) (.k 0), .inv 0 (.mem 0) (.k 0)], need := 700 }
def selfR : Summ := sym_lit% Sy.summ [] nos selfBaseF 0 3000 [false, true, false, true, false, false, false, false]
def codeR : Summ := sym_lit% Sy.summ [] (sumOf [(selfBase, selfS)]) faultCodeF 0 3000 [false, false]
def takeR : Summ := sym_lit% Sy.summ [] (sumOf [(faultCode, codeS)]) takeFaultF 0 3000 [true]

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {fs : UInt64} {sg : Nat → UInt64} {P : Prog}

theorem self_ok (h : P.fn selfBase = some selfBaseF) : SumOk E P gc (Lf E W fs sg) selfBase selfS := by
  refine (SumOk.of_run h (sum := nos) nofun (h := []) (m := 0) (fuel := 3000) (or := [false, true, false, true, false, false, false, false]) (S := selfR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  intro ρ bs ok hc
  have h37 : (ρ.x 37).1 = fs + fs := ok.X 37 (by decide) (by decide) (by decide)
  simp only [selfS, List.mem_cons, List.not_mem_nil, or_false, forall_eq, C.holds, ok.I] at hc
  obtain ⟨e, F⟩ := hc
  have hF : (ρ.x 51).1 = fs := ok.fs.trans e
  have lo := F.lo; have hi := F.hi
  have F1 : Flt E W fs (ρ.m 0).2 := F
  obtain ⟨s1, s2, s3, s4⟩ := F1.self.half
  have e2 : fs + 268438576 + 4 = fs + 268438580 := by rw [UInt64.add_assoc]; rfl
  rw [e2] at s2 s4
  simp only [selfR, selfS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hF, h37, e]
  revert s3 s4
  generalize readZ (ρ.m 0).2 (fs + 268438576) 4 = L
  generalize readZ (ρ.m 0).2 (fs + 268438580) 4 = H
  intro s3 s4
  have n17 : (131072 : UInt64).toNat = 131072 := rfl
  have h31 := nt_shl1 (a := H) (by omega)
  have l31 := nt_shl1 (a := L) (by omega)
  have m1 : (mulW (shlW H 1) 131072).toNat = H.toNat * 131072 := by rw [nt_mulW (by omega) (by rw [n17]; omega), h31, n17]; omega
  have m2 : (mulW (mulW (shlW H 1) 131072) 131072).toNat = H.toNat * 8589934592 := by rw [nt_mulW (by omega) (by rw [n17]; omega), m1, n17]; omega
  have b1 : (mulW (mulW (shlW H 1) 131072) 131072 + shlW L 1).toNat = 2 * fs.toNat := by rw [nt_add (by omega), m2, l31]; omega
  have nz : (!(CC.cmp (shlW H 1) 0).eq) = true := ne0 (by omega)
  exact ⟨⟨s1, s2, even_bne (by omega), nz, even_bne (or_even (by omega) rfl), cmp_lt (by omega) (by decide) (by simp only [UInt64.reduceToNat]; omega),
    even_bne (or_even (by omega) rfl), no_mulOv (by omega) (by decide) (by rw [n17]; omega), even_bne (or_even (by omega) rfl),
    no_mulOv (by omega) (by decide) (by rw [n17]; omega), even_bne (or_even (by omega) (by omega)), no_addOv (by omega)⟩, u64_eq (by rw [b1, nt_add (by omega)]; omega), fun _ _ => trivial⟩

theorem code_ok (h1 : P.fn selfBase = some selfBaseF) (h : P.fn faultCode = some faultCodeF) : SumOk E P gc (Lf E W fs sg) faultCode codeS := by
  refine (SumOk.of_run h (sum := sumOf [(selfBase, selfS)]) (sumOf_ok (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact self_ok h1)) (h := []) (m := 0) (fuel := 3000) (or := [false, false])
    (S := codeR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  intro ρ bs ok hc
  have h37 : (ρ.x 37).1 = fs + fs := ok.X 37 (by decide) (by decide) (by decide)
  simp only [codeS, List.mem_cons, List.not_mem_nil, or_false, forall_eq, C.holds, ok.I] at hc
  obtain ⟨e, F⟩ := hc
  have F1 : Flt E W fs (ρ.m 0).2 := F
  have lo := F.lo; have hi := F.hi
  have nk : (536914976 : UInt64).toNat = 536914976 := rfl
  have a : (fs + fs).toNat = 2 * fs.toNat := by rw [nt_add (by omega)]; omega
  have a1 : shrW (fs + fs + 536914976) 1 = fs + 268457488 := u64_eq (by
    rw [nt_shr1, nt_add (by omega), a, nk, nt_add (by show _ + 268457488 < _; omega)]; show _ = _ + 268457488; omega)
  simp only [codeR, codeS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, h37, e, a1, ok.I]
  exact ⟨⟨⟨rfl, F⟩, even_bne (or_even (by omega) rfl), no_addOv (by omega), F1.flt.rd⟩, by rw [F1.flt.eq]; rfl, fun _ _ => trivial⟩

/-- **`%take-pending-fault`**, no fault pending: NIL, and memory as it was. -/
theorem take_ok (h : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) : SumOk E P gc (Lf E W fs sg) takeFault takeS := by
  have c1 : ∀ {g f}, (g, f) ∈ Catch.all → P.fn g = some f := fun q => h _ q
  refine (SumOk.of_run (c1 (f := takeFaultF) (by simp [Catch.all])) (sum := sumOf [(faultCode, codeS)]) (sumOf_ok (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact code_ok (c1 (by simp [Catch.all])) (c1 (by simp [Catch.all])))) (h := []) (m := 0) (fuel := 3000) (or := [true]) (S := takeR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  exact fun ρ bs ok hc => ⟨hc, rfl, fun _ _ => rfl⟩
end
end Mvmproof.Co.Catch
