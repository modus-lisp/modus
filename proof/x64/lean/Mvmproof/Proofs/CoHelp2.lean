import Mvmproof.Proofs.CoHelp

/-!
# The coroutine code's own small functions, continued
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof

def isId (t : T) : List C := [.eq (.and t (.k 1)) (.k 0), .eq (.shr t 7) (.k 0)]
def i0 : C := .inv 0 (.mem 0) (.k 0)
def coSetS : Summ where
  n := 2
  res := w64a.res.sub1 [.k 0, .x 1] (.mem 0)
  m := .wr (.mem 0) (adr (.x 0)) (.shr (.x 1) 1) 8
  cs := i0 :: .inv 1 (.mem 0) (adr (.x 0)) :: isSm (.x 0) ++ isFx (.x 1)
  need := 2000
def saveW (x : T) : T := .add (.x 20) (.add (.mul x (.k 128)) (.k 512))
def scanW (x : T) : T := .add (.x 20) (.add (.mul x (.k 96)) (.k 10240))
def saveS : Summ := { n := 1, res := saveW (.x 0), cs := i0 :: isId (.x 0), need := 2000 }
def scanS : Summ := { n := 1, res := scanW (.x 0), cs := i0 :: isId (.x 0), need := 2000 }
def topS : Summ := { n := 1, res := .ap 1 (.x 0), cs := i0 :: isId (.x 0), need := 3000 }
def stateA (x : T) : T := adr (.add (.mul x (.k 16)) (.k 20480))
def stateS : Summ := { n := 1, res := .shl (.ld (.mem 0) (stateA (.x 0)) 8) 1, cs := i0 :: .rd (stateA (.x 0)) 8 :: isId (.x 0) ++ [.eq (.shr (.ld (.mem 0) (stateA (.x 0)) 8) 62) (.k 0)], need := 3000 }
def windowS : Summ := { n := 1, res := .add (.x 24) (.mul (.x 0) (.k 65536)), cs := i0 :: isId (.x 0), need := 3000 }
def deltaS : Summ := { n := 1, res := .ap 0 (.x 0), cs := i0 :: isId (.x 0), need := 4000 }
def startedS : Summ := { n := 0, res := .k 3735883785, cs := [i0], need := 3000 }
def onMainS : Summ := { n := 0, res := .k 3735883785, cs := [.inv 2 (.mem 0) (.x gsV)], need := 144 }
def cellS : Summ := { n := 0, res := .k 536878608, cs := [.inv 2 (.mem 0) (.x gsV)], need := 144 }
def regionS : Summ := { n := 0, res := .k 536871040, cs := [.inv 2 (.mem 0) (.x gsV), .inv 3 (.mem 0) (.x 17)], need := 1000 }
def region0S : Summ := { n := 0, res := .k 536871040, need := 144 }
def scaleS : Summ := { n := 0, res := .k 2, cs := [.inv 2 (.mem 0) (.x gsV), .inv 3 (.mem 0) (.x 17)], need := 2000 }
def maxS : Summ := { n := 0, res := .k 128, need := 144 }
def slotS : Summ := { n := 0, res := .k 536877904, need := 144 }
def pageS : Summ := { n := 0, res := .x 23, cs := [i0], need := 1000 }
def tableS : Summ := { n := 0, res := .add (.x 23) (.k 155648), cs := [i0], need := 2000 }
def recS : Summ := { n := 1, res := .add (.x 23) (.k 156160), cs := [i0, .eq (.x 0) (.k 0)], need := 3000 }
def s5 (g : Nat) : Option Summ := match sGet g with
  | some S => some S
  | none => ([(coGet, coGetS), (coSet, coSetS), (coSaveArea, saveS), (coScanEntry, scanS), (coStackTop, topS), (coState, stateS), (coWindow, windowS), (coDelta, deltaS),
      (coStarted, startedS), (onMain, onMainS), (regionCell, cellS), (region, regionS), (region0, region0S), (metaScale, scaleS), (coMax, maxS), (thrPageSlot, slotS), (thrPage, pageS),
      (thrTable, tableS), (thrRec, recS)].find? (·.1 == g)).map (·.2)

/-- Runs of the readers of `*co-ctl*`. -/
def save0 : Summ := sym_lit% Sy.summ [] sGet coSaveAreaF 1 3000 (rd0 ++ [false, false, false])
def save1 : Summ := sym_lit% Sy.summ [] sGet coSaveAreaF 1 3000 (rd1 ++ [false, false, false])
def save2 : Summ := sym_lit% Sy.summ [] sGet coSaveAreaF 1 3000 (rd2 ++ [false, false, false])
/-- And `%co-get`. -/
def s1 (g : Nat) : Option Summ := if g = coGet then some coGetS else sGet g
def scan0 : Summ := sym_lit% Sy.summ [] sGet coScanEntryF 1 3000 (rd0 ++ [false, false, false])
def scan1 : Summ := sym_lit% Sy.summ [] sGet coScanEntryF 1 3000 (rd1 ++ [false, false, false])
def scan2 : Summ := sym_lit% Sy.summ [] sGet coScanEntryF 1 3000 (rd2 ++ [false, false, false])
def set0 : Summ := sym_lit% Sy.summ [] sGet coSetF 2 3000 (rd0 ++ [false])
def set1 : Summ := sym_lit% Sy.summ [] sGet coSetF 2 3000 (rd1 ++ [false])
def set2 : Summ := sym_lit% Sy.summ [] sGet coSetF 2 3000 (rd2 ++ [false])
def start0 : Summ := sym_lit% Sy.summ [] s1 coStartedF 0 3000 (rd0 ++ [false, false, true])
def start1 : Summ := sym_lit% Sy.summ [] s1 coStartedF 0 3000 (rd1 ++ [false, false, true])
def start2 : Summ := sym_lit% Sy.summ [] s1 coStartedF 0 3000 (rd2 ++ [false, false, false, true])

theorem id_raw {w : UInt64} (h1 : w &&& 1 = 0) (h2 : shrW w 7 = 0) : w.toNat % 2 = 0 ∧ w.toNat < 128 := by
  have h1 := congrArg UInt64.toNat h1; have h2 := congrArg UInt64.toNat h2
  rw [nt_even] at h1; rw [nt_shr (by decide)] at h2
  simp only [UInt64.reduceToNat] at h1 h2; omega
theorem sm_raw {w : UInt64} (h1 : w &&& 1 = 0) (h2 : shrW w 48 = 0) : w.toNat % 2 = 0 ∧ w.toNat < 2 ^ 48 := by
  have h1 := congrArg UInt64.toNat h1; have h2 := congrArg UInt64.toNat h2
  rw [nt_even] at h1; rw [nt_shr (by decide)] at h2
  simp only [UInt64.reduceToNat] at h1 h2; omega
theorem fx_raw {w : UInt64} (h1 : w &&& 1 = 0) (h2 : shrW w 62 = 0) : w.toNat % 2 = 0 ∧ w.toNat < 2 ^ 62 := by
  have h1 := congrArg UInt64.toNat h1; have h2 := congrArg UInt64.toNat h2
  rw [nt_even] at h1; rw [nt_shr (by decide)] at h2
  simp only [UInt64.reduceToNat] at h1 h2; omega
theorem ev0 {w : UInt64} (h : w.toNat % 2 = 0) : w &&& 1 = 0 := u64_eq (by rw [nt_even, h]; rfl)
theorem lt0 {w : UInt64} {n : Nat} (hn : n < 64) (h : w.toNat < 2 ^ n) : shrW w n = 0 := u64_eq (by
  rw [nt_shr hn, Nat.div_eq_of_lt h]; rfl)

/-- `x` times `k` and `d` more, small ones: no test for fixnums fails and nothing overflows. -/
theorem lin {x k d : UInt64} (h1 : x.toNat % 2 = 0) (h2 : x.toNat < 128) (k1 : k.toNat % 2 = 0) (k2 : k.toNat < 2 ^ 20) (d1 : d.toNat % 2 = 0) (d2 : d.toNat < 2 ^ 20) :
    (!(CC.test (x ||| k) 1).eq) = false ∧ mulOv (sarW x 1) k = false ∧ (!(CC.test (mulW x k ||| d) 1).eq) = false ∧ addOv (mulW x k) d = false ∧
      (mulW x k + d).toNat % 2 = 0 ∧ (mulW x k + d).toNat < 2 ^ 28 ∧ (mulW x k + d).toNat = x.toNat / 2 * k.toNat + d.toNat := by
  have a : x.toNat / 2 * k.toNat ≤ 63 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
  have b := nt_mulW (a := x) (b := k) (by omega) (by omega)
  have e : x.toNat / 2 * k.toNat % 2 = 0 := by rw [Nat.mul_mod, k1]; simp
  have c := nt_add (a := mulW x k) (b := d) (by omega)
  exact ⟨even_bne (or_even h1 k1), no_mulOv (by omega) (by omega) (by omega), even_bne (or_even (by omega) d1), no_addOv (by omega), by omega, by omega, by omega⟩

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {fs : UInt64} {M : Nat → UInt8} {P : Prog}

/-- What an address of the code's to write is good for. -/
theorem GI.wr (g : GI E gc W G p fs M) {a : UInt64} (h : ∀ i : Nat, i < 8 → W (a + i.toUInt64)) :
    (∀ i : Nat, i < 8 → E.O (a + i.toUInt64) ∧ ¬ CcW fs (a + i.toUInt64) ∧ (gc = true → ∀ c ∈ cfgWords, 8 ≤ (a + i.toUInt64 - c).toNat)) ∧ Rd E fs a 8 :=
  ⟨fun i hi => g.w _ (h i hi), fun i hi => ⟨(g.w _ (h i hi)).1, (g.w _ (h i hi)).2.1⟩⟩

theorem GI.or1 (g : GI E gc W G p fs M) {x : UInt64} (h1 : x.toNat % 2 = 0) (h2 : x.toNat < 2 ^ 28) :
    (!(CC.test (G.c ||| x) 1).eq) = false ∧ addOv G.c x = false ∧ (CC.cmp G.c 195932341).eq = false :=
  ⟨(g.plus h1 (by omega)).2.1, (g.plus h1 (by omega)).2.2.1, (g.plus h1 (by omega)).1⟩

set_option hygiene false in
/-- The three cases of `SumOk.three`, with the conditions as statements about words; the sets name what else to unfold. -/
macro "three_prep" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro ρ b ok g hs hb hc; rotate_left
  intro ρ b v ok g hs v0 hb f1 f2 hc; rotate_left
  intro ρ b ok g hs hc; rotate_left
  all_goals
    have hI := ok.I; have hF := ok.fs; have hFF := ok.F
    have hX : (ρ.x 20).1 = G.c := ok.X 20 (by decide) (by decide) (by decide)
    have hX1 : (ρ.x 21).1 = p.c1 := ok.X 21 (by decide) (by decide) (by decide)
    have hX4 : (ρ.x 24).1 = shlW G.win 1 := ok.X 24 (by decide) (by decide) (by decide)
    obtain ⟨fs, gs⟩ := b
    dsimp only at hc hF g hs
    simp only [$ls,*, i0, adr, isSm, isFx, isId, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, hFF, hX, hX1, hX4, show (ρ.x 51).1 = fs from hF, g.cv.eq,
      show p.cv + 3464 + 7 = p.cv + 3471 by rw [UInt64.add_assoc]; rfl, g.s1.at_.eq, g.v1.eq, g.s1.car.eq] at hc ⊢))

theorem saves_ok (B : Base P) (h : P.fn coSaveArea = some coSaveAreaF) : SumOk E P gc (Lam E gc W G p) coSaveArea saveS := by
  have r0 := SumOk.of_run h (sGet_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) B) (h := []) (m := 1) (fuel := 3000) (or := rd0 ++ [false, false, false]) (S := save0) (by kernel_rfl)
  have r1 := SumOk.of_run h (sGet_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) B) (h := []) (m := 1) (fuel := 3000) (or := rd1 ++ [false, false, false]) (S := save1) (by kernel_rfl)
  have r2 := SumOk.of_run h (sGet_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) B) (h := []) (m := 1) (fuel := 3000) (or := rd2 ++ [false, false, false]) (S := save2) (by kernel_rfl)
  refine SumOk.three r0 r1 r2 ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ (List.mem_cons_self ..) ?_ ?_ ?_
  three_prep [save0, save1, save2, saveS, saveW]
  all_goals
    obtain ⟨_, i1, i2⟩ := hc
    obtain ⟨i1, i2⟩ := id_raw i1 i2
    obtain ⟨l1, l2, l3, l4, l5, l6, _⟩ := lin (k := 128) (d := 512) i1 i2 (by decide) (by decide) (by decide) (by decide)
    obtain ⟨t2, t3, t1⟩ := g.or1 l5 l6
  · exact ⟨pre0 g hs hb (hit_ g g.s1 ⟨g.v1.rd, t1, l1, l2, l3, l4, t2, t3⟩), trivial, fun _ _ => trivial⟩
  · exact ⟨pre1 g hs v0 hb f1 (hit_ g g.s1 ⟨g.v1.rd, t1, l1, l2, l3, l4, t2, t3⟩), trivial, fun _ _ => trivial⟩
  · exact ⟨pre2 g hs ⟨trivial, trivial, g, hs, g.v1.rd, by rw [t1]; rfl, l1, l2, l3, l4, t2, t3⟩, trivial, fun _ _ => trivial⟩

theorem scans_ok (B : Base P) (h : P.fn coScanEntry = some coScanEntryF) : SumOk E P gc (Lam E gc W G p) coScanEntry scanS := by
  have r0 := SumOk.of_run h (sGet_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) B) (h := []) (m := 1) (fuel := 3000) (or := rd0 ++ [false, false, false]) (S := scan0) (by kernel_rfl)
  have r1 := SumOk.of_run h (sGet_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) B) (h := []) (m := 1) (fuel := 3000) (or := rd1 ++ [false, false, false]) (S := scan1) (by kernel_rfl)
  have r2 := SumOk.of_run h (sGet_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) B) (h := []) (m := 1) (fuel := 3000) (or := rd2 ++ [false, false, false]) (S := scan2) (by kernel_rfl)
  refine SumOk.three r0 r1 r2 ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ (List.mem_cons_self ..) ?_ ?_ ?_
  three_prep [scan0, scan1, scan2, scanS, scanW]
  all_goals
    obtain ⟨_, i1, i2⟩ := hc
    obtain ⟨i1, i2⟩ := id_raw i1 i2
    obtain ⟨l1, l2, l3, l4, l5, l6, _⟩ := lin (k := 96) (d := 10240) i1 i2 (by decide) (by decide) (by decide) (by decide)
    obtain ⟨t2, t3, t1⟩ := g.or1 l5 l6
  · exact ⟨pre0 g hs hb (hit_ g g.s1 ⟨g.v1.rd, t1, l1, l2, l3, l4, t2, t3⟩), trivial, fun _ _ => trivial⟩
  · exact ⟨pre1 g hs v0 hb f1 (hit_ g g.s1 ⟨g.v1.rd, t1, l1, l2, l3, l4, t2, t3⟩), trivial, fun _ _ => trivial⟩
  · exact ⟨pre2 g hs ⟨trivial, trivial, g, hs, g.v1.rd, by rw [t1]; rfl, l1, l2, l3, l4, t2, t3⟩, trivial, fun _ _ => trivial⟩

theorem sets_ok (B : Base P) (h : P.fn coSet = some coSetF) : SumOk E P gc (Lam E gc W G p) coSet coSetS := by
  have r0 := SumOk.of_run h (sGet_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) B) (h := []) (m := 2) (fuel := 3000) (or := rd0 ++ [false]) (S := set0) (by kernel_rfl)
  have r1 := SumOk.of_run h (sGet_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) B) (h := []) (m := 2) (fuel := 3000) (or := rd1 ++ [false]) (S := set1) (by kernel_rfl)
  have r2 := SumOk.of_run h (sGet_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) B) (h := []) (m := 2) (fuel := 3000) (or := rd2 ++ [false]) (S := set2) (by kernel_rfl)
  refine SumOk.three r0 r1 r2 ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ (List.mem_cons_self ..) ?_ ?_ ?_
  three_prep [set0, set1, set2, coSetS]
  all_goals
    obtain ⟨_, hw, i1, i2, i3, i4⟩ := hc
    obtain ⟨j1, j2⟩ := sm_raw i1 i2
    obtain ⟨t1, t2, t3, t4, t5⟩ := g.plus j1 j2
    have w1 := (g.wr hw).1
  · exact ⟨pre0 g hs hb (hit_ g g.s1 ⟨g.v1.rd, t1, t2, t3, w1, t4, t5, i3, i4⟩), rfl, fun _ _ => trivial⟩
  · exact ⟨pre1 g hs v0 hb f1 (hit_ g g.s1 ⟨g.v1.rd, t1, t2, t3, w1, t4, t5, i3, i4⟩), rfl, fun _ _ => trivial⟩
  · exact ⟨pre2 g hs ⟨trivial, trivial, g, hs, g.v1.rd, by rw [t1]; rfl, t2, t3, w1, t4, t5, i3, i4⟩, rfl, fun _ _ => trivial⟩

theorem s1_ok (B : Base P) (hg : P.fn coGet = some coGetF) : ∀ g S, s1 g = some S → SumOk E P gc (Lam E gc W G p) g S := by
  intro g S h
  unfold s1 at h
  split at h
  · rename_i e; cases h; subst e; exact coGet_ok B hg
  · exact sGet_ok B g S h

theorem started_ok (B : Base P) (hg : P.fn coGet = some coGetF) (h : P.fn coStarted = some coStartedF) : SumOk E P gc (Lam E gc W G p) coStarted startedS := by
  have r0 := SumOk.of_run h (s1_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) B hg) (h := []) (m := 0) (fuel := 3000) (or := rd0 ++ [false, false, true]) (S := start0) (by kernel_rfl)
  have r1 := SumOk.of_run h (s1_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) B hg) (h := []) (m := 0) (fuel := 3000) (or := rd1 ++ [false, false, true]) (S := start1) (by kernel_rfl)
  have r2 := SumOk.of_run h (s1_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) B hg) (h := []) (m := 0) (fuel := 3000) (or := rd2 ++ [false, false, false, true]) (S := start2) (by kernel_rfl)
  refine SumOk.three r0 r1 r2 ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ (List.mem_cons_self ..) ?_ ?_ ?_
  three_prep [start0, start1, start2, startedS]
  all_goals
    obtain ⟨c1, c2, c3⟩ := g.ctl
    have z : shrW (G.c + 0) 1 = shrW G.c 1 := by rw [UInt64.add_zero]
    have u1 : (!(CC.test G.c 1).eq) = false := even_bne c1
    have u2 : (CC.cmp G.c 195932341).eq = false := (g.plus (x := 0) rfl (by decide)).1
    have u3 : ((CC.cmp G.c 0).eq || (CC.cmp G.c 0).lt) = false := by
      rw [cmp_f (by simp only [UInt64.reduceToNat]; omega), cmp_ge (by omega) (by decide) (Nat.zero_le _)]; rfl
    rw [z, g.on.eq]
  · exact ⟨pre0 g hs hb (hit_ g g.s1 ⟨g.v1.rd, u2, u1, u3, g, g.on.rd, trivial, trivial, by decide, by decide, by decide⟩), trivial, fun _ _ => trivial⟩
  · exact ⟨pre1 g hs v0 hb f1 (hit_ g g.s1 ⟨g.v1.rd, u2, u1, u3, g, g.on.rd, trivial, trivial, by decide, by decide, by decide⟩), trivial, fun _ _ => trivial⟩
  · exact ⟨pre2 g hs ⟨trivial, trivial, g, hs, g.v1.rd, by rw [u2]; rfl, u1, u3, g, g.on.rd, trivial, trivial, by decide, by decide, by decide⟩, trivial, fun _ _ => trivial⟩

end
end Mvmproof.Co
