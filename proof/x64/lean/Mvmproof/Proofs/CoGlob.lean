import Mvmproof.Proofs.CoInv

/-!
# Reading and writing the two globals
-/
namespace Mvmproof.Co
variable [Gca]
open Mvmproof
section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {fs : UInt64} {M : Nat → UInt8} {P : Prog}

def dynbA : Summ := sym_lit% Sy.summ [] (fun _ => none) dynbAddrF 1 3000 [true, true, true, true, false, true, false, false, false, false, false, true, false, false, false, false, false]

/-- `(%dynb-value-addr k)` on a coroutine, for a global it does not bind. -/
def dynbS : Summ where
  n := 1
  res := .k 0
  cs := [.inv 5 (.mem 0) (.x 0), .inv 0 (.mem 0) (.k 0), .inv 4 (.mem 0) (.k 0)]
  need := 216

theorem dynb_ok (h : P.fn dynbAddr = some dynbAddrF) : SumOk E P gc (Lam E gc W G p) dynbAddr dynbS := by
  have ha : SumOk E P gc (Lam E gc W G p) dynbAddr dynbA :=
    SumOk.of_run h (sum := fun _ => none) nofun (h := []) (m := 1) (fuel := 3000) (or := [true, true, true, true, false, true, false, false, false, false, false, true, false, false, false, false, false]) (by kernel_rfl)
  refine ha.of_eq rfl (show dynbA.need ≤ 216 by decide) fun ρ b ok hc => ?_
  have hI := ok.I; have hF := ok.fs
  obtain ⟨fs, gs⟩ := b
  dsimp only at hc hF ⊢
  simp only [dynbS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, hI, Lam] at hc
  obtain ⟨hk, h1, h2⟩ := hc
  simp only [dynbA, dynbS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
    Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, show fsV = 51 from rfl, show (ρ.x 51).1 = fs from hF]
  generalize (ρ.m 0).2 = M at *
  generalize (ρ.x 0).1 = k at *
  obtain ⟨v, v0, a1⟩ := h1.arm
  have v1 := a1.eq ▸ readZ4_lt M 268438968
  have v2 : v.toNat ≠ 0 := fun e => v0 (u64_eq e)
  obtain ⟨s1, s2, s3, s4⟩ := h2.self.half
  obtain ⟨e, e0, x1⟩ := h2.ext
  have lo := h2.lo; have hi := h2.hi
  have e2 : fs + 268438576 + 4 = fs + 268438580 := by rw [UInt64.add_assoc]; rfl
  rw [e2] at s2 s4
  have F : (k = kc ∨ k = kv) → Wd E W fs M (shrW ((k &&& 8190) + p.wf) 1) 1 0 ∧ (k &&& 8190).toNat % 2 = 0 ∧ (k &&& 8190).toNat < 8192 ∧ k.toNat % 2 = 0 := by
    rintro (rfl | rfl)
    · exact ⟨h2.f1, by decide, by decide, by decide⟩
    · exact ⟨h2.f2, by decide, by decide, by decide⟩
  obtain ⟨f1, f2, f3, f4⟩ := F hk
  obtain ⟨w1, w2, w3⟩ := h2.wf
  revert s3 s4
  generalize readZ M (fs + 268438576) 4 = L
  generalize readZ M (fs + 268438580) 4 = H
  intro s3 s4
  have n17 : (131072 : UInt64).toNat = 131072 := rfl
  have nb : (536870912 : UInt64).toNat = 536870912 := rfl
  have nx : (6336 : UInt64).toNat = 6336 := rfl
  have nw : (6368 : UInt64).toNat = 6368 := rfl
  have nx' : (268438624 : UInt64).toNat = 268438624 := rfl
  have nw' : (268438640 : UInt64).toNat = 268438640 := rfl
  have h31 := nt_shl1 (a := H) (by omega)
  have l31 := nt_shl1 (a := L) (by omega)
  have m1 : (mulW (shlW H 1) 131072).toNat = H.toNat * 131072 := by rw [nt_mulW (by omega) (by rw [n17]; omega), h31, n17]; omega
  have m2 : (mulW (mulW (shlW H 1) 131072) 131072).toNat = H.toNat * 8589934592 := by rw [nt_mulW (by omega) (by rw [n17]; omega), m1, n17]; omega
  have b1 : (mulW (mulW (shlW H 1) 131072) 131072 + shlW L 1).toNat = 2 * fs.toNat := by rw [nt_add (by omega), m2, l31]; omega
  have b2 : (mulW (mulW (shlW H 1) 131072) 131072 + shlW L 1 + 536870912).toNat = 2 * fs.toNat + 536870912 := by rw [nt_add (by omega), b1, nb]
  have b3 : shrW (mulW (mulW (shlW H 1) 131072) 131072 + shlW L 1 + 536870912 + 6336) 1 = fs + 268438624 := by
    apply u64_eq; rw [nt_shr1, nt_add (by omega), nt_add (a := fs) (by omega), b2, nx, nx']; omega
  have b4 : shrW (mulW (mulW (shlW H 1) 131072) 131072 + shlW L 1 + 536870912 + 6368) 1 = fs + 268438640 := by
    apply u64_eq; rw [nt_shr1, nt_add (by omega), nt_add (a := fs) (by omega), b2, nw, nw']; omega
  rw [b3, b4, x1.eq, h2.wide.eq, f1.eq, a1.eq]
  have nz : (!(CC.cmp (shlW H 1) 0).eq) = true := cmp_ne (by simp only [UInt64.reduceToNat]; omega)
  have ne : ∀ a : UInt64, a ≠ 0 → (!(CC.cmp a 0).eq) = true := fun a h => by rw [CC.cmp_eq]; simp [h]
  exact ⟨⟨a1.rd, cmp_ne (by have := nt_shl1 (a := v) (by omega); simp only [UInt64.reduceToNat]; omega), s1, s2, nz, nz, nz, even_bne (or_even (by omega) rfl), cmp_lt (by omega) (by decide) (by simp only [UInt64.reduceToNat]; omega),
    even_bne (or_even (by omega) rfl), no_mulOv (by omega) (by decide) (by rw [n17]; omega), even_bne (or_even (by omega) rfl),
    no_mulOv (by omega) (by decide) (by rw [n17]; omega), even_bne (or_even (by omega) (by omega)), no_addOv (by omega), even_bne (or_even (by omega) rfl),
    no_addOv (by omega), even_bne (or_even (by omega) rfl), no_addOv (by omega), x1.rd, ne _ e0, even_bne (or_even (by omega) rfl), no_addOv (by omega),
    h2.wide.rd, cmp_f (by simp only [UInt64.reduceToNat]; omega), even_bne (or_even f4 rfl), even_bne (or_even f2 w1), no_addOv (by omega), f1.rd, by decide⟩, trivial, fun _ _ => trivial⟩

/-- What the functions called here do. -/
def gSum (g : Nat) : Option Summ := if g = dynbAddr then some dynbS else none

def refA : Summ := sym_lit% Sy.summ [] gSum gvRefFillF 2 3000 [true, true, false, false, false, false, false, false, false, false, false, true]

/-- `(%gv-ref-fill k slot)` on a coroutine: what the cell in the slot holds. -/
def refS (k slot : UInt64) (cell : Nat) : Summ where
  n := 2
  res := .ld (.mem 0) (.add (.x cell) (.k 7)) 8
  cs := [.eq (.x 0) (.k k), .eq (.x 1) (.k slot), .inv 0 (.mem 0) (.k 0), .inv 4 (.mem 0) (.k 0), .rd (.add (.x cell) (.k 7)) 8,
    .jc .bne true (.ld (.mem 0) (.add (.x cell) (.k 7)) 8) (.k 195932341) true]
  need := refA.need

theorem ref_raw (h : P.fn gvRefFill = some gvRefFillF) (h1 : P.fn dynbAddr = some dynbAddrF) : SumOk E P gc (Lam E gc W G p) gvRefFill refA :=
  SumOk.of_run h (sum := gSum) (fun g S hS => by
    unfold gSum at hS; split at hS
    · rename_i hg; cases hS; subst hg; exact dynb_ok h1
    · cases hS) (h := []) (m := 2) (fuel := 3000) (or := [true, true, false, false, false, false, false, false, false, false, false, true]) (by kernel_rfl)

/-- What a cell in slot `s` answers to the tests of a cache hit. -/
theorem Cell.hit {k c off : UInt64} (h : Cell E W G p fs M off k c) : (c == 3735879681) = false ∧ (!(CC.cmp (shlW (c &&& 15) 1) 2).eq) = false ∧
    (!(CC.cmp (readZ M (c - 1) 8) k).eq) = false := by
  refine ⟨beq_false_of_ne h.nn, ?_, ?_⟩
  · rw [h.tag]; decide
  · rw [h.car.eq, CC.cmp_eq]; simp

theorem GI.long (h : GI E gc W G p fs M) {s : UInt64} (hs : s.toNat ≤ 828) :
    (∀ i : Nat, i < 8 → E.O (p.cv - 9 + i.toUInt64) ∧ ¬ CcW fs (p.cv - 9 + i.toUInt64)) ∧
    (!(CC.cmp s (shlW (shrW (readZ M (p.cv - 9) 8) 8) 1)).lt) = false ∧ (CC.cmp s 0).lt = false := by
  obtain ⟨L, h1, h2, h3, -⟩ := h.len
  refine ⟨h1.rd, ?_, cmp_ge (by omega) (by decide) (Nat.zero_le _)⟩
  rw [h1.eq, cmp_lt (by omega) h3 (by omega)]; rfl

/-- The word that says threads are armed. -/
theorem GI.armed (h : GI E gc W G p fs M) : (∀ i : Nat, i < 4 → E.O (268438968 + i.toUInt64) ∧ ¬ CcW fs (268438968 + i.toUInt64)) ∧
    (CC.cmp (readZ M 268438968 4) 0).eq = false ∧ (CC.cmp (shlW (readZ M 268438968 4) 1) 0).eq = false := by
  obtain ⟨v, v0, h⟩ := h.arm
  have h1 := h.eq ▸ readZ4_lt M 268438968
  have h2 : v.toNat ≠ 0 := fun e => v0 (u64_eq e)
  have h3 := nt_shl1 (a := v) (by omega)
  rw [h.eq]
  exact ⟨h.rd, cmp_f h2, cmp_f (by rw [h3]; simp only [UInt64.reduceToNat]; omega)⟩

theorem ref_ok (h : P.fn gvRefFill = some gvRefFillF) (h1 : P.fn dynbAddr = some dynbAddrF) {k s off c : UInt64} {ci : Nat}
    (hk : k = kc ∨ k = kv) (hs : s.toNat ≤ 828) (ho : shlW s 2 + 7 = off) (hci : (Lam E gc W G p).X ci = c) (hc3 : 19 ≤ ci ∧ ci ≠ gsV ∧ ci ≠ fsV)
    (hcell : ∀ fs M, GI E gc W G p fs M → Cell E W G p fs M off k c) : SumOk E P gc (Lam E gc W G p) gvRefFill (refS k s ci) := by
  refine (ref_raw h h1).of_eq rfl (Nat.le_refl _) fun ρ b ok hc => ?_
  have hI := ok.I; have hF := ok.fs; have hX := (ok.X ci hc3.1 hc3.2.1 hc3.2.2).trans hci
  obtain ⟨fs, gs⟩ := b
  dsimp only at hc hF ⊢
  simp only [refS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, hI, hX, ccOf, ccV, Option.map_some,
    Option.some.injEq, ite_true] at hc
  obtain ⟨x0, x1, h1, h2, h3, h4⟩ := hc
  have h1' : GI E gc W G p fs (ρ.m 0).2 := h1
  have e1 : p.cv + shlW s 2 + 7 = p.cv + off := by rw [UInt64.add_assoc, ho]
  have cl := hcell _ _ h1'
  obtain ⟨t1, t2, t3⟩ := cl.hit
  obtain ⟨l1, l2, l3⟩ := h1'.long hs
  obtain ⟨g1, g2, g3⟩ := h1'.armed
  simp only [refA, refS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
    Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, x0, x1, hX, hI, h1'.cv.eq, e1, cl.at_.eq]
  exact ⟨⟨h1'.cv.rd, g1, by rw [g3]; rfl, hk, h1, h2, by rw [test1, h1'.obj.2]; rfl, l3, l1, h1'.obj.1, l2, cl.at_.rd, t1, t2, t1, t2, cl.car.rd, t3, t1, t2, h3, h4⟩,
    trivial, fun _ _ => trivial⟩

theorem ref_kc (h : P.fn gvRefFill = some gvRefFillF) (h1 : P.fn dynbAddr = some dynbAddrF) : SumOk E P gc (Lam E gc W G p) gvRefFill (refS kc 824 21) :=
  ref_ok h h1 (.inl rfl) (by decide) rfl rfl (by decide) fun _ _ h => h.s1
theorem ref_kv (h : P.fn gvRefFill = some gvRefFillF) (h1 : P.fn dynbAddr = some dynbAddrF) : SumOk E P gc (Lam E gc W G p) gvRefFill (refS kv 828 22) :=
  ref_ok h h1 (.inr rfl) (by decide) rfl rfl (by decide) fun _ _ h => h.s2

/-! The conditions of an inline read or write of a global, up to the test of the cell's key. -/
abbrev Rd (E : Env) (fs a : UInt64) (n : Nat) : Prop := ∀ i : Nat, i < n → E.O (a + i.toUInt64) ∧ ¬ CcW fs (a + i.toUInt64)

theorem hit_ {k c off : UInt64} {Q : Prop} (h : GI E gc W G p fs M) (cl : Cell E W G p fs M off k c) (q : Q) :
    Rd E fs 268439456 8 ∧ (CC.test p.cv 1).eq = false ∧ Rd E fs (p.cv + off) 8 ∧ (c == 3735879681) = false ∧
      (!(CC.cmp (shlW (c &&& 15) 1) 2).eq) = false ∧ Rd E fs (c - 1) 8 ∧ (!(CC.cmp k k).eq) = false ∧ Q :=
  ⟨h.cv.rd, by rw [test1, h.obj.2]; rfl, cl.at_.rd, cl.hit.1, cl.hit.2.1, cl.car.rd, by rw [CC.cmp_eq]; simp, q⟩

/-- Main without a binding stack. -/
theorem pre0 {Q : Prop} (h : GI E gc W G p fs M) (hs : Wd E W fs M (fs + 268438576) 8 0) (hb : Wd E W fs M 268438880 8 0) (q : Q) :
    Rd E fs 268438968 4 ∧ (CC.cmp (readZ M 268438968 4) 0).eq = false ∧ Rd E fs (fs + 268438576) 8 ∧
      (!(CC.cmp (readZ M (fs + 268438576) 8) 0).eq) = false ∧ Rd E fs 268438880 8 ∧ (CC.cmp (readZ M 268438880 8) 0).eq = true ∧ Q :=
  ⟨h.armed.1, h.armed.2.1, hs.rd, by rw [hs.eq]; decide, hb.rd, by rw [hb.eq]; decide, q⟩

/-- Main with one, at the filter's byte `a`. -/
theorem pre1 {Q : Prop} {v a : UInt64} (h : GI E gc W G p fs M) (hs : Wd E W fs M (fs + 268438576) 8 0) (v0 : v ≠ 0) (hb : Wd E W fs M 268438880 8 v)
    (hf : Wd E W fs M a 1 0) (q : Q) :
    Rd E fs 268438968 4 ∧ (CC.cmp (readZ M 268438968 4) 0).eq = false ∧ Rd E fs (fs + 268438576) 8 ∧
      (!(CC.cmp (readZ M (fs + 268438576) 8) 0).eq) = false ∧ Rd E fs 268438880 8 ∧ (CC.cmp (readZ M 268438880 8) 0).eq = false ∧
      Rd E fs a 1 ∧ (!(CC.cmp (readZ M a 1) 0).eq) = false ∧ Q :=
  ⟨h.armed.1, h.armed.2.1, hs.rd, by rw [hs.eq]; decide, hb.rd, by rw [hb.eq]; exact cmp_f fun e => v0 (u64_eq e), hf.rd, by rw [hf.eq]; decide, q⟩

/-- A coroutine: its own segment base is not 0. -/
theorem pre2 {Q : Prop} (h : GI E gc W G p fs M) (hs : GCo E W p fs M) (q : Q) :
    Rd E fs 268438968 4 ∧ (CC.cmp (readZ M 268438968 4) 0).eq = false ∧ Rd E fs (fs + 268438576) 8 ∧
      (!(CC.cmp (readZ M (fs + 268438576) 8) 0).eq) = true ∧ Q :=
  ⟨h.armed.1, h.armed.2.1, hs.self.rd, by rw [hs.self.eq]; have := hs.lo; exact cmp_ne (by simp only [UInt64.reduceToNat]; omega), q⟩

end
end Mvmproof.Co
