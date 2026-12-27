import Mvmproof.Proofs.CoLook

/-!
# The globals' readers and writers, for a special the coroutine has bound

`%dynb-value-addr` finds the entry's value; `%gv-ref-fill`, `%gv-set` and `%gv-set-c` read and write there.
-/
namespace Mvmproof.Co.Bind
variable [Gca]
open Mvmproof Mvmproof.Co Mvmproof.Co.Catch

/-- `(%dynb-value-addr key)`. -/
def dynbVS : Summ where
  n := 1
  res := .x 37
  m := .wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2
  cs := [.eq (.x 0) (.x 29), st0 (.mem 0), .inv 1 (.mem 0) (.k 0), .inv 2 (.mem 0) (.k 0), .inv 8 (.mem 0) (.k 0)]
  need := 1200
/-- `(%gv-ref-fill key slot)`: the entry's value. -/
def refVS : Summ := { dynbVS with n := 2, na := 2, res := .x 40, need := 1500 }
/-- `(%gv-set key v)`, `(%gv-set-c key v slot)`. -/
def setVS : Summ := { dynbVS with n := 2, na := 2, res := .x 1, m := .wr dynbVS.m (.shr (.x 37) 1) (.x 1) 8, need := 1500 }
def setCVS : Summ := { setVS with n := 3, na := 3, need := 1800 }

def lv : List (Nat × Summ) := [(cacheSlot, cacheSlotS), (dynbLookup, lookupS)]
def vaR0 : Summ := sym_lit% Sy.summ [] (sumOf lv) dynbAddrF 1 3000 [true, true, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, true]
def vaR1 : Summ := sym_lit% Sy.summ [] (sumOf lv) dynbAddrF 1 3000 [true, true, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true]
def vaR2 : Summ := sym_lit% Sy.summ [] (sumOf lv) dynbAddrF 1 3000 [true, true, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, true, false, false, true]
def vaR3 : Summ := sym_lit% Sy.summ [] (sumOf lv) dynbAddrF 1 3000 [true, true, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, true, true, false, false]
def refVR : Summ := sym_lit% Sy.summ [] (sumOf [(dynbAddr, dynbVS)]) gvRefFillF 2 3000 [true, false, true]
def refVRu : Summ := sym_lit% Sy.summ [] (sumOf [(dynbAddr, dynbVS)]) gvRefFillF 2 3000 [true, false, false]
def setVR : Summ := sym_lit% Sy.summ [] (sumOf [(dynbAddr, dynbVS)]) gvSetF 2 3000 [true, true]
def setCVR : Summ := sym_lit% Sy.summ [] (sumOf [(gvSet, setVS)]) gvSetCF 3 3000 [false, true]
def setCVR2 : Summ := sym_lit% Sy.summ [] (sumOf [(gvSet, setVS)]) gvSetCF 3 3000 [false, false, true]

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {b : Bp} {fs : UInt64} {M : Nat → UInt8} {P : Prog}

/-- The block's address from the two halves of the FS base. -/
theorem Bk.blk (k : Bk E gc W G p b fs M) :
    mulW (mulW (shlW (readZ M (fs + 268438580) 4) 1) 131072) 131072 + shlW (readZ M (fs + 268438576) 4) 1 + 536870912 = b.bk ∧
    ((∀ i : Nat, i < 4 → E.O (fs + 268438576 + i.toUInt64) ∧ ¬ CcW fs (fs + 268438576 + i.toUInt64)) ∧ (∀ i : Nat, i < 4 → E.O (fs + 268438580 + i.toUInt64) ∧ ¬ CcW fs (fs + 268438580 + i.toUInt64))) ∧
    ((!(CC.cmp (shlW (readZ M (fs + 268438580) 4) 1) 0).eq) = true ∧ (!(CC.test (shlW (readZ M (fs + 268438580) 4) 1 ||| 4294967296) 1).eq) = false ∧
      (CC.cmp (shlW (readZ M (fs + 268438580) 4) 1) 4294967296).lt = true ∧ (!(CC.test (shlW (readZ M (fs + 268438580) 4) 1 ||| 131072) 1).eq) = false ∧
      mulOv (sarW (shlW (readZ M (fs + 268438580) 4) 1) 1) 131072 = false ∧ (!(CC.test (mulW (shlW (readZ M (fs + 268438580) 4) 1) 131072 ||| 131072) 1).eq) = false ∧
      mulOv (sarW (mulW (shlW (readZ M (fs + 268438580) 4) 1) 131072) 1) 131072 = false ∧
      (!(CC.test (mulW (mulW (shlW (readZ M (fs + 268438580) 4) 1) 131072) 131072 ||| shlW (readZ M (fs + 268438576) 4) 1) 1).eq) = false ∧
      addOv (mulW (mulW (shlW (readZ M (fs + 268438580) 4) 1) 131072) 131072) (shlW (readZ M (fs + 268438576) 4) 1) = false ∧
      (!(CC.test (mulW (mulW (shlW (readZ M (fs + 268438580) 4) 1) 131072) 131072 + shlW (readZ M (fs + 268438576) 4) 1 ||| 536870912) 1).eq) = false ∧
      addOv (mulW (mulW (shlW (readZ M (fs + 268438580) 4) 1) 131072) 131072 + shlW (readZ M (fs + 268438576) 4) 1) 536870912 = false) := by
  obtain ⟨s1, s2, s3, s4⟩ := k.co.self.half
  have lo := k.co.lo; have hi := k.co.hi
  have e2 : fs + 268438576 + 4 = fs + 268438580 := by rw [UInt64.add_assoc]; rfl
  rw [e2] at s2 s4
  have ebk := k.num.nums.bk
  rw [← k.fs_] at ebk
  revert s3 s4
  generalize readZ M (fs + 268438576) 4 = L
  generalize readZ M (fs + 268438580) 4 = H
  intro s3 s4
  have n17 : (131072 : UInt64).toNat = 131072 := rfl
  have nb : (536870912 : UInt64).toNat = 536870912 := rfl
  have h31 := nt_shl1 (a := H) (by omega)
  have l31 := nt_shl1 (a := L) (by omega)
  have m1 : (mulW (shlW H 1) 131072).toNat = H.toNat * 131072 := by rw [nt_mulW (by omega) (by rw [n17]; omega), h31, n17]; omega
  have m2 : (mulW (mulW (shlW H 1) 131072) 131072).toNat = H.toNat * 8589934592 := by rw [nt_mulW (by omega) (by rw [n17]; omega), m1, n17]; omega
  have b1 : (mulW (mulW (shlW H 1) 131072) 131072 + shlW L 1).toNat = 2 * fs.toNat := by rw [nt_add (by omega), m2, l31]; omega
  have b2 : (mulW (mulW (shlW H 1) 131072) 131072 + shlW L 1 + 536870912).toNat = 2 * fs.toNat + 536870912 := by rw [nt_add (by omega), b1, nb]
  have nz : (!(CC.cmp (shlW H 1) 0).eq) = true := ne0 (by omega)
  exact ⟨u64_eq (by rw [b2, ebk]), ⟨s1, s2⟩, nz, even_bne (or_even (by omega) rfl), cmp_lt (by omega) (by decide) (by simp only [UInt64.reduceToNat]; omega),
    even_bne (or_even (by omega) rfl), no_mulOv (by omega) (by decide) (by rw [n17]; omega), even_bne (or_even (by omega) rfl),
    no_mulOv (by omega) (by decide) (by rw [n17]; omega), even_bne (or_even (by omega) (by omega)), no_addOv (by omega), even_bne (or_even (by omega) rfl),
    no_addOv (by omega)⟩

theorem dynbV_ok (h1 : SumOk E P gc (Lb E gc W G p b) cacheSlot cacheSlotS) (h2 : SumOk E P gc (Lb E gc W G p b) dynbLookup lookupS) (h : P.fn dynbAddr = some dynbAddrF) :
    SumOk E P gc (Lb E gc W G p b) dynbAddr dynbVS := by
  have hl : ∀ g S, sumOf lv g = some S → SumOk E P gc (Lb E gc W G p b) g S := sumOf_ok (by
    simp only [lv, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h1, h2⟩)
  have r0 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 1) (fuel := 3000) (or := [true, true, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, true]) (S := vaR0) (by kernel_rfl)
  have r1 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 1) (fuel := 3000) (or := [true, true, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true]) (S := vaR1) (by kernel_rfl)
  have r2 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 1) (fuel := 3000) (or := [true, true, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, true, false, false, true]) (S := vaR2) (by kernel_rfl)
  have r3 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 1) (fuel := 3000) (or := [true, true, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, true, true, false, false]) (S := vaR3) (by kernel_rfl)
  refine SumOk.of_some ?_
  suffices ∀ ρ bs, (Lb E gc W G p b).Ok ρ bs → (∀ c ∈ dynbVS.cs, c.holds ρ E gc bs.fs) → (ρ.x 37).1 = b.va → (ρ.x 38).1 = UInt64.ofNat (b.ix + 1) → _ from
    fun ρ bs ok hc => this ρ bs ok hc (ok.X 37 (by decide) (by decide) (by decide)) (ok.X 38 (by decide) (by decide) (by decide))
  b_prep [dynbVS]
  intro h37 h38
  obtain ⟨x0, k, q, c, e⟩ := hc
  have N := k.num.nums
  obtain ⟨a1, a2, a3, a4, c1, c2, c3, c4, e1, e2⟩ := k.lk q
  obtain ⟨B0, ⟨B1, B2⟩, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12, B13⟩ := k.blk
  obtain ⟨G1, G2, G3⟩ := k.g.armed
  have G4 : (!(CC.cmp (shlW (readZ (ρ.m 0).2 268438968 4) 1) 0).eq) = true := by rw [G3]; rfl
  obtain ⟨wa, w1, w2⟩ := N.at_ (d := 6368) (k := 268438640) (by decide) (by decide) (by decide)
  have wa : _ = b.f0 + 268438640 := wa
  have wd := k.co.wide
  rw [k.fs_, k.wfe] at wd
  have w3 := wd.rd
  rw [← wa] at w3
  have w4 := wd.eq
  rw [← wa] at w4
  rw [← k.fs_] at w3
  have w5 : (CC.cmp b.wf 0).eq = false := by rw [← Bool.not_eq_true']; exact ne0 k.num.wf1
  obtain ⟨f, f1, f2, f3⟩ := N.fa_
  have q2 : readZ (ρ.m 0).2 b.fa 1 = b.v := c
  have v1' := k.num.v1
  have cn := e.cn
  have f4 := k.rd k.ins.fa
  have f5 : (!(CC.cmp (shlW b.v 1) 0).eq) = true := ne0 (by rw [nt_shl1 (by omega)]; omega)
  have g0 := N.D0; have g1 := N.D1; have g2 := N.cw2; have g3 := N.ex0; have g4 := N.ex2; have g5 := N.ex1
  have lt := e.lt
  obtain ⟨v1, -⟩ := N.ix_ lt
  have il := readZ2_lt (ρ.m 0).2 (shrW b.ca 1)
  have X1 : (!(CC.cmp b.ex 0).eq) = true := ne0 (by omega)
  have ea := nt_shl1 (a := readZ (ρ.m 0).2 (shrW b.ca 1) 2) (by omega)
  have C1 : (!(CC.test (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 1).eq) = false := even_bne (by omega)
  by_cases p0 : (readZ (ρ.m 0).2 (shrW b.ca 1) 2).toNat = 0
  · refine ⟨_, r0, ⟨rfl, by decide, rfl⟩, ?_⟩
    have C2 := le_t (a := shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) (b := 0) (by omega) (by decide) (by omega)
    simp only [vaR0, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, x0, show (ρ.x 51).1 = fs from hF, B0, a4, c4, w4, f, q2]
    refine ⟨?_, trivial, fun _ _ => trivial⟩
    repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro
  have C2 := le_f (a := shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) (b := 0) (by omega) (by decide) (by show 0 < _; omega)
  have C3 : (!(CC.test (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1 ||| b.D) 1).eq) = false := even_bne (or_even (by omega) g0)
  by_cases p1 : b.D.toNat < (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1).toNat
  · refine ⟨_, r1, ⟨rfl, by decide, rfl⟩, ?_⟩
    have C4 := gt_t (by omega) (by omega) p1
    simp only [vaR1, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, x0, show (ρ.x 51).1 = fs from hF, B0, a4, c4, w4, f, q2]
    refine ⟨?_, trivial, fun _ _ => trivial⟩
    repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro
  have C4 := gt_f (by omega) (by omega) (Nat.le_of_not_lt p1)
  obtain ⟨-, -, -, -, s5, s6, s7⟩ := N.slot_ (i := readZ (ρ.m 0).2 (shrW b.ca 1) 2) (by omega) (by omega)
  have jl : (readZ (ρ.m 0).2 (shrW b.ca 1) 2).toNat - 1 < b.D.toNat / 2 := by omega
  have t1 : (shlW (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 4 - 32).toNat = 32 * ((readZ (ρ.m 0).2 (shrW b.ca 1) 2).toNat - 1) := by
    rw [nt_sub (by show 32 ≤ _; omega), s5]; show _ - 32 = _; omega
  have t2 : shrW (shlW (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 4 - 32 + b.ex) 1 = b.ek ((readZ (ρ.m 0).2 (shrW b.ca 1) 2).toNat - 1) :=
    u64_eq (by rw [nt_shr1, nt_add (by omega), t1, (N.ea_ (by omega)).2.2]; omega)
  have K2 : (CC.test (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 1).eq = true := even_beq (by omega)
  have K3 : (CC.cmp (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1)).eq = true := cmp_t rfl
  have C5 : (!(CC.test (shlW (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 4 ||| 32) 1).eq) = false := even_bne (or_even (by omega) rfl)
  have C6 : subOv (shlW (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 4) 32 = false := no_subOv (by omega) (by decide)
  have C9 : (!(CC.test (shlW (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 4 - 32 ||| b.ex) 1).eq) = false := even_bne (or_even (by omega) g3)
  have C10 : addOv (shlW (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 4 - 32) b.ex = false := no_addOv (by omega)
  have C11 := k.ent_rd jl
  by_cases p2 : readZ (ρ.m 0).2 (b.ek ((readZ (ρ.m 0).2 (shrW b.ca 1) 2).toNat - 1)) 8 = b.key
  · refine ⟨_, r3, ⟨rfl, by decide, rfl⟩, ?_⟩
    have ix := (e.key _ jl).mp p2
    have K1 : (!(CC.cmp b.key b.key).eq) = false := by rw [cmp_t rfl]; rfl
    have K4 : (!(CC.test (shlW (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 4 ||| 16) 1).eq) = false := even_bne (or_even (by omega) rfl)
    have K5 : subOv (shlW (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 4) 16 = false := no_subOv (by omega) (by decide)
    have K6 : (!(CC.test ((shlW (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 4 - 16) ||| b.ex) 1).eq) = false := even_bne (or_even (by omega) g3)
    have K7 : addOv (shlW (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 4 - 16) b.ex = false := no_addOv (by omega)
    simp only [vaR3, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, x0, show (ρ.x 51).1 = fs from hF, B0, a4, c4, w4, f, q2, t2, s6, p2]
    refine ⟨?_, u64_eq (by rw [nt_add (by omega), s7, v1]; omega), fun y _ => ?_⟩
    repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro
    have : UInt64.ofNat (b.ix + 1) = readZ (ρ.m 0).2 (shrW b.ca 1) 2 := u64_eq (by rw [ofN (by omega)]; omega)
    rw [this]; exact (wr2_self _ _).symm
  · refine ⟨_, r2, ⟨rfl, by decide, rfl⟩, ?_⟩
    have K1 := cmp_ne fun q => p2 (u64_eq q)
    simp only [vaR2, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, x0, show (ρ.x 51).1 = fs from hF, B0, a4, c4, w4, f, q2, t2, s6]
    refine ⟨?_, trivial, fun _ _ => trivial⟩
    repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro

/-- The value's word, and its place apart from the cache's slot. -/
theorem Bk.va_ (k : Bk E gc W G p b fs M) (e : Ent b M) : (∀ i : Nat, i < 8 → W (shrW b.va 1 + i.toUInt64)) ∧ (shrW b.va 1).toNat = b.ex.toNat / 2 + 16 * b.ix + 8 ∧
    (shrW b.ca 1).toNat = 8 * b.cw.toNat + (b.key &&& 1022).toNat + b.ex.toNat / 2 := by
  have N := k.num.nums
  have g1 := N.D1; have g2 := N.cw2; have g3 := N.ex0; have g4 := N.ex2; have g5 := N.ex1; have g6 := N.ca; have c1 := N.c1; have c0 := N.c0
  have lt := e.lt
  obtain ⟨v1, -⟩ := N.ix_ lt
  have a : (shrW b.va 1).toNat = b.ex.toNat / 2 + 16 * b.ix + 8 := by rw [nt_shr1, v1]; omega
  exact ⟨fun i hi => k.w2 _ (rg (n := 8) (by omega) (by omega) (by omega) (by decide) i hi), a, by rw [nt_shr1]; omega⟩

/-- The value after the index is in the cache. -/
theorem Bk.va_put (k : Bk E gc W G p b fs M) (e : Ent b M) (v : UInt64) : readZ (writeN M (shrW b.ca 1) v 2) (shrW b.va 1) 8 = b.vv := by
  have N := k.num.nums
  have g1 := N.D1; have g2 := N.cw2; have g4 := N.ex2; have c1 := N.c1; have lt := e.lt
  obtain ⟨-, a, c⟩ := k.va_ e
  rw [rd_away (.inl (by omega)) (by omega) (by omega) (by decide)]; exact e.val

theorem refV_ok (h1 : SumOk E P gc (Lb E gc W G p b) dynbAddr dynbVS) (h : P.fn gvRefFill = some gvRefFillF) : SumOk E P gc (Lb E gc W G p b) gvRefFill refVS := by
  have hl : ∀ g S, sumOf [(dynbAddr, dynbVS)] g = some S → SumOk E P gc (Lb E gc W G p b) g S := sumOf_ok (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact h1)
  have r0 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 2) (fuel := 3000) (or := [true, false, true]) (S := refVR) (by kernel_rfl)
  have r1 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 2) (fuel := 3000) (or := [true, false, false]) (S := refVRu) (by kernel_rfl)
  refine SumOk.of_some ?_
  suffices ∀ ρ bs, (Lb E gc W G p b).Ok ρ bs → (∀ c ∈ refVS.cs, c.holds ρ E gc bs.fs) → (ρ.x 37).1 = b.va → (ρ.x 38).1 = UInt64.ofNat (b.ix + 1) → (ρ.x 40).1 = b.un → _ from
    fun ρ bs ok hc => this ρ bs ok hc (ok.X 37 (by decide) (by decide) (by decide)) (ok.X 38 (by decide) (by decide) (by decide)) (ok.X 40 (by decide) (by decide) (by decide))
  b_prep [refVS, dynbVS]
  intro h37 h38 h40
  obtain ⟨x0, k, q, c, e⟩ := hc
  obtain ⟨cv1, cv2⟩ := (⟨k.g.cv.rd, k.g.cv.eq⟩ : _ ∧ _)
  obtain ⟨G1, G2, G3⟩ := k.g.armed
  have G4 : (!(CC.cmp (shlW (readZ (ρ.m 0).2 268438968 4) 1) 0).eq) = true := by rw [G3]; rfl
  have w := k.rd (k.va_ e).1
  have u := k.va_put e (UInt64.ofNat (b.ix + 1))
  have T1 : (CC.cmp b.va 0).eq = false := by rw [← Bool.not_eq_true']; exact ne0 (by have := (k.num.nums.ix_ e.lt).1; omega)
  by_cases hv : b.vv = 195932341
  · refine ⟨_, r1, ⟨rfl, by decide, rfl⟩, ?_⟩
    have hv' : (!(CC.cmp b.vv 195932341).eq) = false := by rw [hv]; rfl
    simp only [refVRu, refVS, dynbVS, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, h40, x0, show (ρ.x 51).1 = fs from hF, u]
    refine ⟨?_, ?_, fun _ _ => trivial⟩
    repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro
    unfold Bp.un; rw [if_pos hv]; rfl
  · refine ⟨_, r0, ⟨rfl, by decide, rfl⟩, ?_⟩
    have hv' : (!(CC.cmp b.vv 195932341).eq) = true := cmp_ne fun h => hv (u64_eq h)
    simp only [refVR, refVS, dynbVS, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, h40, x0, show (ρ.x 51).1 = fs from hF, u]
    refine ⟨?_, ?_, fun _ _ => trivial⟩
    repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro
    unfold Bp.un; rw [if_neg hv]

theorem setV_ok (h1 : SumOk E P gc (Lb E gc W G p b) dynbAddr dynbVS) (h : P.fn gvSet = some gvSetF) : SumOk E P gc (Lb E gc W G p b) gvSet setVS := by
  have hl : ∀ g S, sumOf [(dynbAddr, dynbVS)] g = some S → SumOk E P gc (Lb E gc W G p b) g S := sumOf_ok (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact h1)
  refine (SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 2) (fuel := 3000) (or := [true, true]) (S := setVR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  suffices ∀ ρ bs, (Lb E gc W G p b).Ok ρ bs → (∀ c ∈ setVS.cs, c.holds ρ E gc bs.fs) → (ρ.x 37).1 = b.va → (ρ.x 38).1 = UInt64.ofNat (b.ix + 1) → (ρ.x 40).1 = b.un → _ from
    fun ρ bs ok hc => this ρ bs ok hc (ok.X 37 (by decide) (by decide) (by decide)) (ok.X 38 (by decide) (by decide) (by decide)) (ok.X 40 (by decide) (by decide) (by decide))
  b_prep [setVS, dynbVS]
  intro h37 h38 h40
  obtain ⟨x0, k, q, c, e⟩ := hc
  obtain ⟨G1, G2, G3⟩ := k.g.armed
  have G4 : (!(CC.cmp (shlW (readZ (ρ.m 0).2 268438968 4) 1) 0).eq) = true := by rw [G3]; rfl
  have w := k.wr (k.va_ e).1
  have T1 : (!(CC.cmp b.va 0).eq) = true := ne0 (by have := (k.num.nums.ix_ e.lt).1; omega)
  simp only [setVR, setVS, dynbVS, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, h40, x0, show (ρ.x 51).1 = fs from hF]
  refine ⟨?_, trivial, fun _ _ => trivial⟩
  repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro

theorem setCV_ok (h1 : SumOk E P gc (Lb E gc W G p b) gvSet setVS) (h : P.fn gvSetC = some gvSetCF) : SumOk E P gc (Lb E gc W G p b) gvSetC setCVS := by
  have hl : ∀ g S, sumOf [(gvSet, setVS)] g = some S → SumOk E P gc (Lb E gc W G p b) g S := sumOf_ok (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact h1)
  have r0 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 3) (fuel := 3000) (or := [false, true]) (S := setCVR) (by kernel_rfl)
  have r1 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 3) (fuel := 3000) (or := [false, false, true]) (S := setCVR2) (by kernel_rfl)
  refine SumOk.of_some ?_
  suffices ∀ ρ bs, (Lb E gc W G p b).Ok ρ bs → (∀ c ∈ setCVS.cs, c.holds ρ E gc bs.fs) → (ρ.x 37).1 = b.va → (ρ.x 38).1 = UInt64.ofNat (b.ix + 1) → (ρ.x 40).1 = b.un → _ from
    fun ρ bs ok hc => this ρ bs ok hc (ok.X 37 (by decide) (by decide) (by decide)) (ok.X 38 (by decide) (by decide) (by decide)) (ok.X 40 (by decide) (by decide) (by decide))
  b_prep [setCVS, setVS, dynbVS]
  intro h37 h38 h40
  obtain ⟨x0, k, q, c, e⟩ := hc
  obtain ⟨G1, G2, G3⟩ := k.g.armed
  by_cases hp : (CC.cmp (shlW (readZ (ρ.m 0).2 (fs + 268438576) 4) 1) 0).eq = false
  · refine ⟨_, r0, ⟨rfl, by decide, rfl⟩, ?_⟩
    obtain ⟨s1, -, -, -⟩ := k.co.self.half
    have hp' : (!(CC.cmp (shlW (readZ (ρ.m 0).2 (fs + 268438576) 4) 1) 0).eq) = true := by rw [hp]; rfl
    simp only [setCVR, setCVS, setVS, dynbVS, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, h40, x0, show (ρ.x 51).1 = fs from hF]
    refine ⟨?_, trivial, fun _ _ => trivial⟩
    repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro
  · refine ⟨_, r1, ⟨rfl, by decide, rfl⟩, ?_⟩
    obtain ⟨s1, s2, s3, s4⟩ := self_hi k.co ((Bool.not_eq_false _).mp hp)
    simp only [setCVR2, setCVS, setVS, dynbVS, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, h40, x0, show (ρ.x 51).1 = fs from hF]
    refine ⟨?_, trivial, fun _ _ => trivial⟩
    repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro
end
end Mvmproof.Co.Bind
