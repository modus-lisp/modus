import Mvmproof.Proofs.CoLook

/-!
# The globals' readers and writers, for a special the coroutine has bound

`%dynb-value-addr` finds the entry's value; `%gv-ref-fill`, `%gv-set` and `%gv-set-c` read and write there.
-/
namespace Mvmproof.Co.Bind
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co Mvmproof.Co.Catch

/-- `(%dynb-value-addr key)`. -/
def dynbVS : Summ where
  n := 1
  res := .x 37
  m := .wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2
  cs := [.eq (.x 0) (.x 29), st0 (.mem 0), .inv 1 (.mem 0) (.k 0), .inv 2 (.mem 0) (.k 0), .inv 8 (.mem 0) (.k 0)]
  need := 1300
/-- `(%gv-ref-fill key slot)`: the entry's value. -/
def refVS : Summ := { dynbVS with n := 2, na := 2, res := .x 40, need := 1700 }
/-- `(%gv-set key v)`, `(%gv-set-c key v slot)`. -/
def setVS : Summ := { dynbVS with n := 2, na := 2, res := .x 1, m := .wr dynbVS.m (.shr (.x 37) 1) (.x 1) 8, need := 1700 }
def setCVS : Summ := { setVS with n := 3, na := 3, need := 2000 }

/-- The filter counts something.  The cache has nothing; an index above the top; another key's; the key's. -/
def lv : List (Nat × Summ) := [(dynbLookup, lookupS)]
def orV : List Bool := [true, false, false, true, false, true, false]
def vaR0 : Summ := sym_lit% Sy.summ [] (sumOf lv) dynbAddrF 1 3000 (orV ++ [true])
def vaR1 : Summ := sym_lit% Sy.summ [] (sumOf lv) dynbAddrF 1 3000 (orV ++ [false, true])
def vaR2 : Summ := sym_lit% Sy.summ [] (sumOf lv) dynbAddrF 1 3000 (orV ++ [false, false, true])
def vaR3 : Summ := sym_lit% Sy.summ [] (sumOf lv) dynbAddrF 1 3000 (orV ++ [false, false, false])
/-- A read asks the filter itself first. -/
def orW : List Bool := [false, false, false, false, false]
def refVR : Summ := sym_lit% Sy.summ [] (sumOf [(dynbAddr, dynbVS)]) gvRefFillF 2 3000 (orW ++ [false, true])
def refVRu : Summ := sym_lit% Sy.summ [] (sumOf [(dynbAddr, dynbVS)]) gvRefFillF 2 3000 (orW ++ [false, false])
def setVR : Summ := sym_lit% Sy.summ [] (sumOf [(dynbAddr, dynbVS)]) gvSetF 2 3000 [true, true]
def setCVR : Summ := sym_lit% Sy.summ [] (sumOf [(gvSet, setVS)]) gvSetCF 3 3000 [false, true]
def setCVR2 : Summ := sym_lit% Sy.summ [] (sumOf [(gvSet, setVS)]) gvSetCF 3 3000 [false, false, true]

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {b : Bp} {fs : UInt64} {M : Nat → UInt8} {P : Prog}

/-- The addresses on the way of a thread with a block above 4 GB: the block's, the filter's word, the entries' word, the depth; the capacity below the entries; the slot of the cache. -/
theorem Bk.near (k : Bk E gc W G p b fs M) :
    536870912 + (fs + fs) = b.bk ∧ shrW (536877232 + (fs + fs)) 1 = b.dp ∧ (shrW (b.ex + 18446744073709551600) 1 = UInt64.ofNat (b.ex.toNat / 2 - 8)) ∧
    shrW (b.ex + (b.cw + b.cw + (b.cw + b.cw) + (b.cw + b.cw + (b.cw + b.cw)) + (b.cw + b.cw + (b.cw + b.cw) + (b.cw + b.cw + (b.cw + b.cw)))) + ((b.key &&& 1022) + (b.key &&& 1022))) 1 = shrW b.ca 1 ∧
    b.wf + (b.key &&& 8190) = (b.key &&& 8190) + b.wf := by
  have N := k.num.nums
  have lo := N.f1; have hi := N.f2; have g1 := N.cw2; have g2 := N.ex0; have g3 := N.ex1; have g4 := N.ex2; have g5 := N.c1; have g6 := N.ca; have g7 := N.bk; have g8 := N.dp
  have n1 : (536870912 : UInt64).toNat = 536870912 := rfl
  have n2 : (536877232 : UInt64).toNat = 536877232 := rfl
  have n3 : (18446744073709551600 : UInt64).toNat = 18446744073709551600 := rfl
  have f : (fs + fs).toNat = 2 * b.f0.toNat := by rw [k.fs_, nt_add (by omega)]; omega
  have c2 : (b.cw + b.cw).toNat = 2 * b.cw.toNat := by rw [nt_add (by omega)]; omega
  have c4 : (b.cw + b.cw + (b.cw + b.cw)).toNat = 4 * b.cw.toNat := by rw [nt_add (by omega)]; omega
  have c8 : (b.cw + b.cw + (b.cw + b.cw) + (b.cw + b.cw + (b.cw + b.cw))).toNat = 8 * b.cw.toNat := by rw [nt_add (by omega)]; omega
  have k2 : ((b.key &&& 1022) + (b.key &&& 1022)).toNat = 2 * (b.key &&& 1022).toNat := by rw [nt_add (by omega)]; omega
  refine ⟨u64_eq (by rw [nt_add (by omega), n1, f, g7]; omega), u64_eq (by rw [nt_shr1, nt_add (by omega), n2, f, g8]; omega), u64_eq ?_, ?_, UInt64.add_comm _ _⟩
  · rw [nt_shr1, UInt64.toNat_add, n3, ofN (by omega)]; omega
  · generalize b.cw + b.cw + (b.cw + b.cw) + (b.cw + b.cw + (b.cw + b.cw)) = q at c8 ⊢
    generalize (b.key &&& 1022) + (b.key &&& 1022) = r at k2 ⊢
    have c16 : (q + q).toNat = 16 * b.cw.toNat := by rw [nt_add (by omega)]; omega
    have a : (b.ex + (q + q)).toNat = b.ex.toNat + 16 * b.cw.toNat := by rw [nt_add (by omega)]; omega
    exact u64_eq (by rw [nt_shr1, nt_shr1, nt_add (by omega), a, g6]; omega)

/-- Entry `i - 1` from the index `i` in the cache: its key and its value. -/
theorem Nums.slot8 (n : Nums b) {i : UInt64} (h0 : 0 < i.toNat) (h1 : 2 * i.toNat ≤ b.D.toNat) :
    let j := shlW i 1; let e := b.ex + (j + j + (j + j) + (j + j + (j + j)) + (j + j + (j + j) + (j + j + (j + j))))
    shrW (e + 18446744073709551584) 1 = b.ek (i.toNat - 1) ∧ (e + 18446744073709551600).toNat = b.ex.toNat + 32 * (i.toNat - 1) + 16 := by
  intro j e
  have g1 := n.cw2; have g2 := n.ex0; have g3 := n.ex1; have g4 := n.ex2; have g5 := n.D1
  have c1 : j.toNat = 2 * i.toNat := nt_shl1 (by omega)
  have c2 : (j + j).toNat = 4 * i.toNat := by rw [nt_add (by omega)]; omega
  have c4 : (j + j + (j + j)).toNat = 8 * i.toNat := by rw [nt_add (by omega)]; omega
  have c8 : (j + j + (j + j) + (j + j + (j + j))).toNat = 16 * i.toNat := by rw [nt_add (by omega)]; omega
  have c16 : (j + j + (j + j) + (j + j + (j + j)) + (j + j + (j + j) + (j + j + (j + j)))).toNat = 32 * i.toNat := by rw [nt_add (by omega)]; omega
  have ee : e.toNat = b.ex.toNat + 32 * i.toNat := by rw [nt_add (by omega), c16]
  have n3 : (18446744073709551600 : UInt64).toNat = 18446744073709551600 := rfl
  have n4 : (18446744073709551584 : UInt64).toNat = 18446744073709551584 := rfl
  exact ⟨u64_eq (by rw [nt_shr1, UInt64.toNat_add, n4, ee, (n.ea_ (by omega)).2.2]; omega), by rw [UInt64.toNat_add, n3, ee]; omega⟩

theorem dynbV_ok (h2 : SumOk E P gc (Lb E gc W G p b) dynbLookup lookupS) (h : P.fn dynbAddr = some dynbAddrF) :
    SumOk E P gc (Lb E gc W G p b) dynbAddr dynbVS := by
  have hl : ∀ g S, sumOf lv g = some S → SumOk E P gc (Lb E gc W G p b) g S := sumOf_ok (by
    simp only [lv, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact h2)
  have r0 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 1) (fuel := 3000) (or := orV ++ [true]) (S := vaR0) (by kernel_rfl)
  have r1 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 1) (fuel := 3000) (or := orV ++ [false, true]) (S := vaR1) (by kernel_rfl)
  have r2 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 1) (fuel := 3000) (or := orV ++ [false, false, true]) (S := vaR2) (by kernel_rfl)
  have r3 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 1) (fuel := 3000) (or := orV ++ [false, false, false]) (S := vaR3) (by kernel_rfl)
  refine SumOk.of_some ?_
  suffices ∀ ρ bs, (Lb E gc W G p b).Ok ρ bs → (∀ c ∈ dynbVS.cs, c.holds ρ E gc bs.fs) → (ρ.x 37).1 = b.va → (ρ.x 38).1 = UInt64.ofNat (b.ix + 1) → _ from
    fun ρ bs ok hc => this ρ bs ok hc (ok.X 37 (by decide) (by decide) (by decide)) (ok.X 38 (by decide) (by decide) (by decide))
  b_prep [dynbVS]
  intro h37 h38
  obtain ⟨x0, k, q, c, e⟩ := hc
  have N := k.num.nums
  obtain ⟨-, -, -, -, -, -, -, -, e1, e2⟩ := k.lk q
  obtain ⟨⟨A1, A2⟩, ⟨B1, B2⟩, B3, -⟩ := k.co.near
  obtain ⟨D1, D2⟩ := k.co.near'
  obtain ⟨F1, F2, F3, F4, F5⟩ := k.near
  obtain ⟨G1, G2, G3⟩ := k.g.armed
  have G4 : (!(CC.cmp (shlW (readZ (ρ.m 0).2 268438968 4) 1) 0).eq) = true := by rw [G3]; rfl
  have w3 := k.co.wide.rd
  have w4 := k.co.wide.eq
  rw [k.wfe] at w4
  have x3 : ∀ i : Nat, i < 8 → E.O (fs + 268438624 + i.toUInt64) ∧ ¬ CcW fs (fs + 268438624 + i.toUInt64) := by have := k.exw.rd; rwa [← k.fs_] at this
  have x4 : readZ (ρ.m 0).2 (fs + 268438624) 8 = b.ex := by have := k.exw.eq; rwa [← k.fs_] at this
  have y3 := k.cap.rd
  have y4 := k.cap.eq
  have z3 := k.rd k.ins.dp
  have z4 : readZ (ρ.m 0).2 b.dp 8 = b.D := q.2
  have w5 : (CC.cmp b.wf 0).eq = false := by rw [← Bool.not_eq_true']; exact ne0 k.num.wf1
  obtain ⟨f, f1, f2, f3⟩ := N.fa_
  have q2 : readZ (ρ.m 0).2 b.fa 1 = b.v := c
  have v1' := k.num.v1
  have cn := e.cn
  have f4 := k.rd k.ins.fa
  have f5 : (!(CC.cmp (shlW b.v 1) 0).eq) = true := ne0 (by rw [nt_shl1 (by omega)]; omega)
  have f6 : (!(CC.test (b.key ||| 1022) 1).eq) = false := even_bne (or_even N.k0 rfl)
  have g0 := N.D0; have g1 := N.D1; have g2 := N.cw2; have g3 := N.ex0; have g4 := N.ex2; have g5 := N.ex1
  have lt := e.lt
  obtain ⟨v1, -⟩ := N.ix_ lt
  have il := readZ2_lt (ρ.m 0).2 (shrW b.ca 1)
  have X1 : (!(CC.cmp b.ex 0).eq) = true := ne0 (by omega)
  have ea := nt_shl1 (a := readZ (ρ.m 0).2 (shrW b.ca 1) 2) (by omega)
  by_cases p0 : (readZ (ρ.m 0).2 (shrW b.ca 1) 2).toNat = 0
  · refine ⟨_, r0, ⟨rfl, by decide, rfl⟩, ?_⟩
    have C2 : (CC.cmp (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 0).eq = true := by rw [CC.cmp_eq, beq_iff_eq]; exact u64_eq (by rw [ea, p0]; rfl)
    simp only [vaR0, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, x0, show (ρ.x 51).1 = fs from hF, A2, D1, D2, w4, x4, F1, F2, F3, F5, y4, F4, z4, f, q2]
    refine ⟨?_, trivial, fun _ _ => trivial⟩
    repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro
  have C2 : (CC.cmp (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 0).eq = false := cmp_f (by simp only [UInt64.reduceToNat]; omega)
  by_cases p1 : b.D.toNat < (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1).toNat
  · refine ⟨_, r1, ⟨rfl, by decide, rfl⟩, ?_⟩
    have C4 := gt_t (by omega) (by omega) p1
    simp only [vaR1, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, x0, show (ρ.x 51).1 = fs from hF, A2, D1, D2, w4, x4, F1, F2, F3, F5, y4, F4, z4, f, q2]
    refine ⟨?_, trivial, fun _ _ => trivial⟩
    repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro
  have C4 := gt_f (by omega) (by omega) (Nat.le_of_not_lt p1)
  obtain ⟨t2, s6⟩ := N.slot8 (i := readZ (ρ.m 0).2 (shrW b.ca 1) 2) (by omega) (by omega)
  have jl : (readZ (ρ.m 0).2 (shrW b.ca 1) 2).toNat - 1 < b.D.toNat / 2 := by omega
  have C11 := k.ent_rd jl
  by_cases p2 : readZ (ρ.m 0).2 (b.ek ((readZ (ρ.m 0).2 (shrW b.ca 1) 2).toNat - 1)) 8 = b.key
  · refine ⟨_, r3, ⟨rfl, by decide, rfl⟩, ?_⟩
    have ix := (e.key _ jl).mp p2
    have K1 : (!(CC.cmp b.key b.key).eq) = false := by rw [cmp_t rfl]; rfl
    simp only [vaR3, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, x0, show (ρ.x 51).1 = fs from hF, A2, D1, D2, w4, x4, F1, F2, F3, F5, y4, F4, z4, f, q2, t2, p2]
    refine ⟨?_, u64_eq (by rw [s6, v1]; omega), fun y _ => ?_⟩
    repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro
    have : UInt64.ofNat (b.ix + 1) = readZ (ρ.m 0).2 (shrW b.ca 1) 2 := u64_eq (by rw [ofN (by omega)]; omega)
    rw [this]; exact (wr2_self _ _).symm
  · refine ⟨_, r2, ⟨rfl, by decide, rfl⟩, ?_⟩
    have K1 := cmp_ne fun q => p2 (u64_eq q)
    simp only [vaR2, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, x0, show (ρ.x 51).1 = fs from hF, A2, D1, D2, w4, x4, F1, F2, F3, F5, y4, F4, z4, f, q2, t2]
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
  have r0 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 2) (fuel := 3000) (or := orW ++ [false, true]) (S := refVR) (by kernel_rfl)
  have r1 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 2) (fuel := 3000) (or := orW ++ [false, false]) (S := refVRu) (by kernel_rfl)
  refine SumOk.of_some ?_
  suffices ∀ ρ bs, (Lb E gc W G p b).Ok ρ bs → (∀ c ∈ refVS.cs, c.holds ρ E gc bs.fs) → (ρ.x 37).1 = b.va → (ρ.x 38).1 = UInt64.ofNat (b.ix + 1) → (ρ.x 40).1 = b.un → _ from
    fun ρ bs ok hc => this ρ bs ok hc (ok.X 37 (by decide) (by decide) (by decide)) (ok.X 38 (by decide) (by decide) (by decide)) (ok.X 40 (by decide) (by decide) (by decide))
  b_prep [refVS, dynbVS]
  intro h37 h38 h40
  obtain ⟨x0, k, q, c, e⟩ := hc
  obtain ⟨cv1, cv2⟩ := (⟨k.g.cv.rd, k.g.cv.eq⟩ : _ ∧ _)
  obtain ⟨G1, G2, G3⟩ := k.g.armed
  obtain ⟨⟨A1, A2⟩, ⟨B1, B2⟩, B3, -⟩ := k.co.near
  obtain ⟨D1, -⟩ := k.co.near'
  have F5 : b.wf + (b.key &&& 8190) = (b.key &&& 8190) + b.wf := UInt64.add_comm _ _
  have w3 := k.co.wide.rd
  have w4 := k.co.wide.eq
  rw [k.wfe] at w4
  have w5 : (CC.cmp b.wf 0).eq = false := by rw [← Bool.not_eq_true']; exact ne0 k.num.wf1
  obtain ⟨f, f1, f2, f3⟩ := k.num.nums.fa_
  have q2 : readZ (ρ.m 0).2 b.fa 1 = b.v := c
  have f4 := k.rd k.ins.fa
  have f5 : (CC.cmp (shlW b.v 1) 0).eq = false := by
    have := k.num.v1; have := e.cn
    rw [← Bool.not_eq_true']; exact ne0 (by rw [nt_shl1 (by omega)]; omega)
  have G4 : (!(CC.cmp (shlW (readZ (ρ.m 0).2 268438968 4) 1) 0).eq) = true := by rw [G3]; rfl
  have w := k.rd (k.va_ e).1
  have u := k.va_put e (UInt64.ofNat (b.ix + 1))
  have T1 : (CC.cmp b.va 0).eq = false := by rw [← Bool.not_eq_true']; exact ne0 (by have := (k.num.nums.ix_ e.lt).1; omega)
  by_cases hv : b.vv = 195932341
  · refine ⟨_, r1, ⟨rfl, by decide, rfl⟩, ?_⟩
    have hv' : (!(CC.cmp b.vv 195932341).eq) = false := by rw [hv]; rfl
    simp only [refVRu, refVS, dynbVS, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, h40, x0, show (ρ.x 51).1 = fs from hF, A2, D1, w4, F5, f, q2, u]
    refine ⟨?_, ?_, fun _ _ => trivial⟩
    repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro
    unfold Bp.un; rw [if_pos hv]; rfl
  · refine ⟨_, r0, ⟨rfl, by decide, rfl⟩, ?_⟩
    have hv' : (!(CC.cmp b.vv 195932341).eq) = true := cmp_ne fun h => hv (u64_eq h)
    simp only [refVR, refVS, dynbVS, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, h40, x0, show (ρ.x 51).1 = fs from hF, A2, D1, w4, F5, f, q2, u]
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
