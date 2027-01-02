import Mvmproof.Proofs.CoHelp2

/-!
# The coroutine code's own small functions: those that run one way
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof

def mwriteS : Summ where
  n := 3
  res := w64a.res.sub1 [.k 0, .x 1] (.mem 0)
  m := .wr (.mem 0) (.shr (.x 0) 1) (.shr (.x 1) 1) 8
  cs := .wr (.shr (.x 0) 1) 8 :: .eq (.x 2) (.k 2) :: isFx (.x 0) ++ isFx (.x 1)
  need := 1000
/-- The byte address of a word, the word given. -/
def half (t : T) : T := .shr t 1
/-- `(%co-mark-parked x sp)`: the scan entry has the RSP, the stack's top, the window delta, 0, and 1 for parked. -/
def parkedM (x sp m : T) : T :=
  .wr (.wr (.wr (.wr (.wr m (half (.add (scanW x) (.k 16))) (half sp) 8) (half (.add (scanW x) (.k 32))) (half (.ap 1 x)) 8)
    (half (.add (scanW x) (.k 48))) (half (.ap 0 x)) 8) (half (.add (scanW x) (.k 64))) (.k 0) 8) (half (scanW x)) (.k 1) 8
def parkedS : Summ where
  n := 2
  res := .k 0
  m := parkedM (.x 0) (.x 1) (.mem 0)
  cs := i0 :: .inv 1 (.mem 0) (half (.add (scanW (.x 0)) (.k 16))) :: .inv 1 (.mem 0) (half (.add (scanW (.x 0)) (.k 32))) :: .inv 1 (.mem 0) (half (.add (scanW (.x 0)) (.k 48))) ::
    .inv 1 (.mem 0) (half (.add (scanW (.x 0)) (.k 64))) :: .inv 1 (.mem 0) (half (scanW (.x 0))) :: isId (.x 0) ++ isFx (.x 1)
  need := 5000
def runningS : Summ where
  n := 1
  res := .k 0
  m := .wr (.mem 0) (half (scanW (.x 0))) (.k 0) 8
  cs := i0 :: .inv 1 (.mem 0) (half (scanW (.x 0))) :: isId (.x 0)
  need := 3000

def s0 (_ : Nat) : Option Summ := none
def s2 (g : Nat) : Option Summ := if g = coWindow then some windowS else s1 g
def s3 (g : Nat) : Option Summ := if g = regionCell then some cellS else none
/-- The summaries of a list. -/
def sumOf (l : List (Nat × Summ)) (g : Nat) : Option Summ := (l.find? (·.1 == g)).map (·.2)
theorem sumOf_ok {E : Env} {P : Prog} {gc : Bool} {Λ : Amb} {l : List (Nat × Summ)} (h : ∀ q ∈ l, SumOk E P gc Λ q.1 q.2) :
    ∀ g S, sumOf l g = some S → SumOk E P gc Λ g S := by
  intro g S e
  unfold sumOf at e
  obtain ⟨q, h1, h2⟩ := Option.map_eq_some_iff.mp e
  have h3 := List.find?_some h1
  simp only [beq_iff_eq] at h3
  subst h3; subst h2
  exact h q (List.mem_of_find?_eq_some h1)

def l4 : List (Nat × Summ) := [(Co.read64, read64S), (Co.write64, write64S), (region, regionS), (thrPageSlot, slotS), (coScanEntry, scanS), (coStackTop, topS), (coDelta, deltaS)]
def s4 : Nat → Option Summ := sumOf l4
def s6 (g : Nat) : Option Summ := if g = thrPage then some pageS else s4 g
def s7 (g : Nat) : Option Summ := if g = thrTable then some tableS else s6 g
def topR : Summ := sym_lit% Sy.summ [] s1 coStackTopF 1 3000 [false, false]
def stateR : Summ := sym_lit% Sy.summ [] s1 coStateF 1 3000 [false, false]
def windowR : Summ := sym_lit% Sy.summ [] s1 coWindowF 1 3000 [false, false]
def deltaAR : Summ := sym_lit% Sy.summ [] s2 coDeltaF 1 3000 [false, false, false]
def deltaBR : Summ := sym_lit% Sy.summ [] s2 coDeltaF 1 3000 [false, true]
def onMainR : Summ := sym_lit% Sy.summ [] s0 onMainF 0 3000 [false, true, false, false]
def cellR : Summ := sym_lit% Sy.summ [] s0 regionCellF 0 3000 [false, true, false, false]
def regionR : Summ := sym_lit% Sy.summ [] s3 regionF 0 3000 [false, false, false, false]
def region0R : Summ := sym_lit% Sy.summ [] s0 region0F 0 3000 []
def scaleR : Summ := sym_lit% Sy.summ [] s4 metaScaleF 0 3000 [false, true, false, false, true]
def mwriteR : Summ := sym_lit% Sy.summ [] sGet metaWriteF 3 3000 [false, false]
def maxR : Summ := sym_lit% Sy.summ [] s0 coMaxF 0 3000 []
def slotR : Summ := sym_lit% Sy.summ [] s0 thrPageSlotF 0 3000 []
def pageR : Summ := sym_lit% Sy.summ [] s4 thrPageF 0 3000 [false, false]
def tableR : Summ := sym_lit% Sy.summ [] s6 thrTableF 0 3000 [false, false, false]
def recR : Summ := sym_lit% Sy.summ [] s7 thrRecF 1 3000 [false, false, false]
def parkedR : Summ := sym_lit% Sy.summ [] s4 coParkedF 2 3000 [false, false, false, false]
def runningR : Summ := sym_lit% Sy.summ [] s4 coRunningF 1 3000 []

set_option hygiene false in
/-- One case: the conditions as statements about words. -/
macro "one_prep" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro ρ b ok hc
  have hI := ok.I; have hF := ok.fs; have hFF := ok.F
  have hX : (ρ.x 20).1 = G.c := ok.X 20 (by decide) (by decide) (by decide)
  have hX3 : (ρ.x 23).1 = G.pg := ok.X 23 (by decide) (by decide) (by decide)
  have hX4 : (ρ.x 24).1 = shlW G.win 1 := ok.X 24 (by decide) (by decide) (by decide)
  obtain ⟨fs, gs⟩ := b
  dsimp only at hc hF
  simp only [$ls,*, i0, half, adr, isSm, isFx, isId, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
    Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, hFF, hX, hX3, hX4, show (ρ.x 51).1 = fs from hF] at hc ⊢))

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {fs : UInt64} {M : Nat → UInt8} {P : Prog}

theorem GI.put (g : GI E gc W G p fs M) {a : UInt64} (h : ∀ i : Nat, i < 8 → W (a + i.toUInt64)) (v : UInt64) : GI E gc W G p fs (writeN M a v 8) :=
  g.keep fun y _ hy => writeN_other _ _ _ _ _ (Nat.le_of_not_lt fun hl => by
    obtain ⟨i, hi, e⟩ := byte_of hl
    exact hy (e ▸ h i hi))

theorem s0_ok : ∀ g S, s0 g = some S → SumOk E P gc (Lam E gc W G p) g S := by intro g S h; cases h
theorem s2_ok (h1 : ∀ g S, s1 g = some S → SumOk E P gc (Lam E gc W G p) g S) (h2 : SumOk E P gc (Lam E gc W G p) coWindow windowS) :
    ∀ g S, s2 g = some S → SumOk E P gc (Lam E gc W G p) g S := by
  intro g S h
  unfold s2 at h
  split at h
  · rename_i e; cases h; subst e; exact h2
  · exact h1 g S h
theorem s3_ok (h2 : SumOk E P gc (Lam E gc W G p) regionCell cellS) : ∀ g S, s3 g = some S → SumOk E P gc (Lam E gc W G p) g S := by
  intro g S h
  unfold s3 at h
  split at h
  · rename_i e; cases h; subst e; exact h2
  · cases h

theorem top_ok (h1 : ∀ g S, s1 g = some S → SumOk E P gc (Lam E gc W G p) g S) (h : P.fn coStackTop = some coStackTopF) : SumOk E P gc (Lam E gc W G p) coStackTop topS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (h1) (h := []) (m := 1) (fuel := 3000) (or := [false, false]) (S := topR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [topR, topS]
  obtain ⟨g, i1, i2⟩ := hc
  have g : GI E gc W G p fs (ρ.m 0).2 := g
  obtain ⟨i1, i2⟩ := id_raw i1 i2
  obtain ⟨l1, l2, l3, l4, l5, l6, _⟩ := lin (k := 16) (d := 18432) i1 i2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t1, t2⟩ := g.top _ i1 i2
  rw [t1.eq]
  exact ⟨⟨l1, l2, l3, l4, g, t1.rd, ev0 l5, lt0 (by decide) (by omega), lt0 (by decide) (by omega)⟩, rfl, fun _ _ => trivial⟩

theorem state_ok (h1 : ∀ g S, s1 g = some S → SumOk E P gc (Lam E gc W G p) g S) (h : P.fn coState = some coStateF) : SumOk E P gc (Lam E gc W G p) coState stateS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (h1) (h := []) (m := 1) (fuel := 3000) (or := [false, false]) (S := stateR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [stateR, stateS, stateA]
  obtain ⟨g, hr, i1, i2, hv⟩ := hc
  have g : GI E gc W G p fs (ρ.m 0).2 := g
  obtain ⟨i1, i2⟩ := id_raw i1 i2
  obtain ⟨l1, l2, l3, l4, l5, l6, _⟩ := lin (k := 16) (d := 20480) i1 i2 (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨l1, l2, l3, l4, g, hr, ev0 l5, lt0 (by decide) (by omega), hv⟩, trivial, fun _ _ => trivial⟩

theorem window_ok (h1 : ∀ g S, s1 g = some S → SumOk E P gc (Lam E gc W G p) g S) (h : P.fn coWindow = some coWindowF) : SumOk E P gc (Lam E gc W G p) coWindow windowS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (h1) (h := []) (m := 1) (fuel := 3000) (or := [false, false]) (S := windowR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [windowR, windowS]
  obtain ⟨g, i1, i2⟩ := hc
  have g : GI E gc W G p fs (ρ.m 0).2 := g
  obtain ⟨i1, i2⟩ := id_raw i1 i2
  obtain ⟨l1, l2, _, _, l5, l6, l7⟩ := lin (k := 65536) (d := 0) i1 i2 (by decide) (by decide) (by decide) (by decide)
  rw [UInt64.add_zero] at l5 l6 l7
  obtain ⟨w1, w2, w3⟩ := g.win
  have e := nt_shl1 (a := G.win) (by omega)
  rw [w1.eq]
  exact ⟨⟨g, w1.rd, trivial, trivial, lt0 (by decide) (by omega), l1, l2, even_bne (or_even (by omega) l5), no_addOv (by omega)⟩, rfl, fun _ _ => trivial⟩

/-- A window delta is a fixnum, and 0 only for the main computation. -/
theorem GI.dlt (g : GI E gc W G p fs M) {x : UInt64} (h1 : x.toNat % 2 = 0) (h2 : x.toNat < 128) :
    (G.dlt x).toNat % 2 = 0 ∧ (G.dlt x).toNat < 2 ^ 48 ∧ (x ≠ 0 → (G.dlt x).toNat = 2 * G.win.toNat + x.toNat / 2 * 65536 - 536870912) := by
  obtain ⟨w1, w2, w3⟩ := g.win
  have e := nt_shl1 (a := G.win) (by omega)
  unfold Gc.dlt
  by_cases h : x = 0
  · rw [if_pos h]; exact ⟨rfl, by decide, fun h' => absurd h h'⟩
  · rw [if_neg h]
    have k : (65536 : UInt64).toNat = 65536 := rfl
    have k' : (536870912 : UInt64).toNat = 536870912 := rfl
    have m := nt_mulW (a := x) (b := 65536) (by omega) (by rw [k]; omega)
    have a := nt_add (a := shlW G.win 1) (b := mulW x 65536) (by rw [k] at m; omega)
    have b := nt_sub (a := shlW G.win 1 + mulW x 65536) (b := 536870912) (by rw [k'] ; omega)
    rw [k] at m; rw [k'] at b
    exact ⟨by omega, by omega, fun _ => by rw [b, a, m, e]⟩

theorem delta_ok (h2 : ∀ g S, s2 g = some S → SumOk E P gc (Lam E gc W G p) g S) (h : P.fn coDelta = some coDeltaF) :
    SumOk E P gc (Lam E gc W G p) coDelta deltaS := by
  have r1 := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (h2) (h := []) (m := 1) (fuel := 3000) (or := [false, false, false]) (S := deltaAR) (by kernel_rfl)
  have r2 := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (h2) (h := []) (m := 1) (fuel := 3000) (or := [false, true]) (S := deltaBR) (by kernel_rfl)
  refine SumOk.cases (fun ρ _ => (ρ.x 0).1 = 0) r2 r1 ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ?_ ?_
  · intro ρ b ok h0; revert ρ b ok h0
    suffices ∀ ρ b, (Lam E gc W G p).Ok ρ b → (∀ c ∈ deltaS.cs, c.holds ρ E gc b.fs) → (ρ.x 0).1 = 0 → _ from fun ρ b ok h0 hc => this ρ b ok hc h0
    one_prep [deltaBR, deltaS]
    intro h0
    rw [h0]
    exact ⟨⟨rfl, rfl⟩, rfl, fun _ _ => trivial⟩
  · intro ρ b ok h0; revert ρ b ok h0
    suffices ∀ ρ b, (Lam E gc W G p).Ok ρ b → (∀ c ∈ deltaS.cs, c.holds ρ E gc b.fs) → ¬ (ρ.x 0).1 = 0 → _ from fun ρ b ok h0 hc => this ρ b ok hc h0
    one_prep [deltaAR, deltaS]
    intro h0
    obtain ⟨g, j1, j2⟩ := hc
    have g : GI E gc W G p fs (ρ.m 0).2 := g
    obtain ⟨i1, i2⟩ := id_raw j1 j2
    obtain ⟨l1, l2, _, _, l5, l6, l7⟩ := lin (k := 65536) (d := 0) i1 i2 (by decide) (by decide) (by decide) (by decide)
    rw [UInt64.add_zero] at l5 l6 l7
    obtain ⟨w1, w2, w3⟩ := g.win
    have e := nt_shl1 (a := G.win) (by omega)
    have a := nt_add (a := shlW G.win 1) (b := mulW (ρ.x 0).1 65536) (by omega)
    have h0' : (ρ.x 0).1.toNat ≠ 0 := fun e => h0 (u64_eq e)
    have k' : (536870912 : UInt64).toNat = 536870912 := rfl
    refine ⟨⟨even_bne (or_even i1 rfl), cmp_f h0', g, j1, j2, even_bne (or_even (by omega) rfl), no_subOv (by omega) (by decide)⟩, ?_, fun _ _ => trivial⟩
    show _ = G.dlt _
    unfold Gc.dlt; rw [if_neg h0]

/-- A 32-bit word that is not 0, as a fixnum. -/
theorem nz32 {v : UInt64} (hv : v.toNat < 2 ^ 32) (v0 : v ≠ 0) : (!(CC.test (shlW v 1) 1).eq) = false ∧ (!(CC.cmp (shlW v 1) 0).eq) = true := by
  have a := nt_shl1 (a := v) (by omega)
  have b : v.toNat ≠ 0 := fun e => v0 (u64_eq e)
  exact ⟨even_bne (by omega), cmp_ne (by rw [a]; simp only [UInt64.reduceToNat]; omega)⟩

theorem onMain_ok (h : P.fn onMain = some onMainF) : SumOk E P gc (Lam E gc W G p) onMain onMainS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (s0_ok) (h := []) (m := 0) (fuel := 3000) (or := [false, true, false, false]) (S := onMainR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [onMainR, onMainS]
  obtain ⟨⟨v, v0, h1⟩, h2⟩ := hc
  have v1 := h1.eq ▸ readZ4_lt (ρ.m 0).2 268439544
  obtain ⟨n1, n2⟩ := nz32 v1 v0
  have h2 : Wd E W fs (ρ.m 0).2 ((ρ.x 50).1 + 16) 8 0 := h2
  rw [h1.eq, h2.eq]
  exact ⟨⟨h1.rd, n1, n2, h2.rd, by decide, by decide⟩, trivial, fun _ _ => trivial⟩

theorem cell_ok (h : P.fn regionCell = some regionCellF) : SumOk E P gc (Lam E gc W G p) regionCell cellS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (s0_ok) (h := []) (m := 0) (fuel := 3000) (or := [false, true, false, false]) (S := cellR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [cellR, cellS]
  obtain ⟨⟨v, v0, h1⟩, h2⟩ := hc
  have v1 := h1.eq ▸ readZ4_lt (ρ.m 0).2 268439544
  obtain ⟨n1, n2⟩ := nz32 v1 v0
  have h2 : Wd E W fs (ρ.m 0).2 ((ρ.x 50).1 + 16) 8 0 := h2
  rw [h1.eq, h2.eq]
  exact ⟨⟨h1.rd, n1, n2, h2.rd, by decide, by decide, by decide, by decide⟩, by decide, fun _ _ => trivial⟩

theorem region_ok (h3 : ∀ g S, s3 g = some S → SumOk E P gc (Lam E gc W G p) g S) (h : P.fn region = some regionF) : SumOk E P gc (Lam E gc W G p) region regionS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (h3) (h := []) (m := 0) (fuel := 3000) (or := [false, false, false, false]) (S := regionR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [regionR, regionS]
  obtain ⟨h1, h2, _⟩ := hc
  obtain ⟨a, b, c, d⟩ := h2.half
  have c : readZ (ρ.m 0).2 268439304 4 = 0 := u64_eq c
  have d : readZ (ρ.m 0).2 268439308 4 = 0 := u64_eq d
  rw [c, d]
  exact ⟨⟨h1, a, b, by decide, by decide, by decide, by decide⟩, trivial, fun _ _ => trivial⟩

theorem region0_ok (h : P.fn region0 = some region0F) : SumOk E P gc (Lam E gc W G p) region0 region0S := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (s0_ok) (h := []) (m := 0) (fuel := 3000) (or := []) (S := region0R) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [region0R, region0S]
  exact ⟨fun _ h => False.elim h, trivial, fun _ _ => trivial⟩

theorem scale_ok (h4 : ∀ g S, s4 g = some S → SumOk E P gc (Lam E gc W G p) g S) (h : P.fn metaScale = some metaScaleF) : SumOk E P gc (Lam E gc W G p) metaScale scaleS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (h4) (h := []) (m := 0) (fuel := 3000) (or := [false, true, false, false, true]) (S := scaleR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [scaleR, scaleS]
  obtain ⟨h1, h2⟩ := hc
  have h2' : GReg E W fs (ρ.m 0).2 (ρ.x 17).1 := h2
  obtain ⟨_, f, s, a, b, c, d, e⟩ := h2'
  rw [a.eq, b.eq]
  have x1 := nt_shl1 (a := f) (by omega)
  have x2 := nt_shl1 (a := s) (by omega)
  have x3 := nt_shl1 (a := (ρ.x 17).1) (by omega)
  have x4 := nt_add (a := shlW f 1) (b := shlW s 1) (by omega)
  exact ⟨⟨h1, h2, a.rd, trivial, trivial, lt0 (by decide) (by omega), b.rd, trivial, trivial, lt0 (by decide) (by omega), even_bne (or_even (by omega) (by omega)),
    by rw [cmp_ge (by omega) (by omega) (by omega)]; rfl, even_bne (or_even (by omega) (by omega)), no_addOv (by omega), even_bne (or_even (by omega) (by omega)),
    cmp_lt (by omega) (by omega) (by omega)⟩, trivial, fun _ _ => trivial⟩

theorem mwrite_ok (B : Base P) (h : P.fn metaWrite = some metaWriteF) : SumOk E P gc (Lam E gc W G p) metaWrite mwriteS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (sGet_ok B) (h := []) (m := 3) (fuel := 3000) (or := [false, false]) (S := mwriteR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [mwriteR, mwriteS]
  obtain ⟨h1, h2, i1, i2, i3, i4⟩ := hc
  rw [h2]
  exact ⟨⟨by decide, by decide, h1, i1, i2, i3, i4⟩, rfl, fun _ _ => trivial⟩

theorem max_ok (h : P.fn coMax = some coMaxF) : SumOk E P gc (Lam E gc W G p) coMax maxS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (s0_ok) (h := []) (m := 0) (fuel := 3000) (or := []) (S := maxR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [maxR, maxS]
  exact ⟨fun _ h => False.elim h, trivial, fun _ _ => trivial⟩

theorem slot_ok (h : P.fn thrPageSlot = some thrPageSlotF) : SumOk E P gc (Lam E gc W G p) thrPageSlot slotS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (s0_ok) (h := []) (m := 0) (fuel := 3000) (or := []) (S := slotR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [slotR, slotS]
  exact ⟨fun _ h => False.elim h, trivial, fun _ _ => trivial⟩

theorem GI.page (g : GI E gc W G p fs M) : shlW (shrW G.pg 1) 1 = G.pg := by
  obtain ⟨_, a, b, c⟩ := g.pg
  apply u64_eq
  rw [nt_shl1 (by rw [nt_shr1]; omega), nt_shr1]; omega

theorem page_ok (h4 : ∀ g S, s4 g = some S → SumOk E P gc (Lam E gc W G p) g S) (h : P.fn thrPage = some thrPageF) : SumOk E P gc (Lam E gc W G p) thrPage pageS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (h4) (h := []) (m := 0) (fuel := 3000) (or := [false, false]) (S := pageR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [pageR, pageS]
  have g := hc
  have g : GI E gc W G p fs (ρ.m 0).2 := g
  obtain ⟨p1, p2, p3, p4⟩ := g.pg
  rw [p1.eq, g.page]
  exact ⟨⟨p1.rd, trivial, trivial, lt0 (by decide) (by rw [nt_shr1]; omega), even_bne p2, by
    rw [cmp_f (by simp only [UInt64.reduceToNat]; omega), cmp_ge (by omega) (by decide) (Nat.zero_le _)]; rfl⟩, rfl, fun _ _ => trivial⟩

theorem table_ok (h4 : ∀ g S, s6 g = some S → SumOk E P gc (Lam E gc W G p) g S) (h : P.fn thrTable = some thrTableF) : SumOk E P gc (Lam E gc W G p) thrTable tableS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (h4) (h := []) (m := 0) (fuel := 3000) (or := [false, false, false]) (S := tableR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [tableR, tableS]
  have g := hc
  have g : GI E gc W G p fs (ρ.m 0).2 := g
  obtain ⟨p1, p2, p3, p4⟩ := g.pg
  have k : (155648 : UInt64).toNat = 155648 := rfl
  exact ⟨⟨g, even_bne (or_even p2 rfl), cmp_f (by simp only [UInt64.reduceToNat]; omega), even_bne (or_even p2 rfl), no_addOv (by omega)⟩, trivial, fun _ _ => trivial⟩

theorem rec_ok (h4 : ∀ g S, s7 g = some S → SumOk E P gc (Lam E gc W G p) g S) (h : P.fn thrRec = some thrRecF) : SumOk E P gc (Lam E gc W G p) thrRec recS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (h4) (h := []) (m := 1) (fuel := 3000) (or := [false, false, false]) (S := recR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [recR, recS]
  obtain ⟨g, h0⟩ := hc
  have g : GI E gc W G p fs (ρ.m 0).2 := g
  obtain ⟨p1, p2, p3, p4⟩ := g.pg
  have k : (155648 : UInt64).toNat = 155648 := rfl
  have a := nt_add (a := G.pg) (b := 155648) (by omega)
  rw [h0]
  exact ⟨⟨g, by decide, by decide, by decide, by decide, even_bne (or_even (by omega) (by decide)), no_addOv (by rw [a]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_right p4 _) _) (by decide))⟩,
    by rw [UInt64.add_assoc]; rfl, fun _ _ => trivial⟩

theorem running_ok (h4 : ∀ g S, s4 g = some S → SumOk E P gc (Lam E gc W G p) g S) (h : P.fn coRunning = some coRunningF) : SumOk E P gc (Lam E gc W G p) coRunning runningS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (h4) (h := []) (m := 1) (fuel := 3000) (or := []) (S := runningR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [runningR, runningS, scanW]
  obtain ⟨g, w1, i1, i2⟩ := hc
  have g : GI E gc W G p fs (ρ.m 0).2 := g
  obtain ⟨j1, j2⟩ := id_raw i1 i2
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lin (k := 96) (d := 10240) j1 j2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c1, c2, c3⟩ := g.ctl
  have a := nt_add (a := G.c) (b := mulW (ρ.x 0).1 96 + 10240) (by omega)
  exact ⟨⟨g, i1, i2, (g.wr w1).1, ev0 (by omega), lt0 (by decide) (by omega), trivial, trivial⟩, trivial, fun _ _ => trivial⟩

/-- A small even offset from an even word. -/
theorem offs {e d : UInt64} (h1 : e.toNat % 2 = 0) (h2 : e.toNat < 2 ^ 60) (d1 : d.toNat % 2 = 0) (d2 : d.toNat < 2 ^ 20) :
    (!(CC.test (e ||| d) 1).eq) = false ∧ addOv e d = false ∧ e + d &&& 1 = 0 ∧ shrW (e + d) 62 = 0 := by
  have a := nt_add (a := e) (b := d) (by omega)
  exact ⟨even_bne (or_even h1 d1), no_addOv (by omega), ev0 (by omega), lt0 (by decide) (by omega)⟩

theorem parked_ok (h4 : ∀ g S, s4 g = some S → SumOk E P gc (Lam E gc W G p) g S) (h : P.fn coParked = some coParkedF) : SumOk E P gc (Lam E gc W G p) coParked parkedS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (h4) (h := []) (m := 2) (fuel := 3000) (or := [false, false, false, false]) (S := parkedR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [parkedR, parkedS, scanW, parkedM]
  obtain ⟨g, w1, w2, w3, w4, w5, i1, i2, i3, i4⟩ := hc
  have g : GI E gc W G p fs (ρ.m 0).2 := g
  obtain ⟨j1, j2⟩ := id_raw i1 i2
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lin (k := 96) (d := 10240) j1 j2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c1, c2, c3⟩ := g.ctl
  have a := nt_add (a := G.c) (b := mulW (ρ.x 0).1 96 + 10240) (by omega)
  obtain ⟨_, q⟩ := g.top _ j1 j2
  have q' := nt_shl1 (a := G.top (ρ.x 0).1) (by omega)
  have F1 : (Lam E gc W G p).F 1 (ρ.x 0).1 = shlW (G.top (ρ.x 0).1) 1 := rfl
  have F0 : (Lam E gc W G p).F 0 (ρ.x 0).1 = G.dlt (ρ.x 0).1 := rfl
  obtain ⟨r1, r2, _⟩ := g.dlt j1 j2
  rw [F1, F0]
  revert w1 w2 w3 w4 w5 a
  generalize G.c + (mulW (ρ.x 0).1 96 + 10240) = e
  intro w1 w2 w3 w4 w5 a
  have e1 : e.toNat % 2 = 0 := by omega
  have e2 : e.toNat < 2 ^ 60 := by omega
  obtain ⟨a1, a2, a3, a4⟩ := offs (d := 16) e1 e2 (by decide) (by decide)
  obtain ⟨b1, b2, b3, b4⟩ := offs (d := 32) e1 e2 (by decide) (by decide)
  obtain ⟨c1, c2, c3, c4⟩ := offs (d := 48) e1 e2 (by decide) (by decide)
  obtain ⟨d1, d2, d3, d4⟩ := offs (d := 64) e1 e2 (by decide) (by decide)
  have g1 := g.put w1 (shrW (ρ.x 1).1 1)
  have g2 := g1.put w2 (shrW (shlW (G.top (ρ.x 0).1) 1) 1)
  refine ⟨⟨g, i1, i2, a1, a2, (g.wr w1).1, a3, a4, i3, i4, b1, b2, g1, i1, i2, (g.wr w2).1, b3, b4, ev0 (by omega), lt0 (by decide) (by omega),
    c1, c2, g2, i1, i2, (g.wr w3).1, c3, c4, ev0 r1, lt0 (by decide) (by omega), d1, d2, (g.wr w4).1, d3, d4, trivial, trivial, (g.wr w5).1, ev0 e1, lt0 (by decide) (by omega), trivial, trivial⟩,
    trivial, fun _ _ => trivial⟩

/-- The functions of `CoBody.lean` are the program's. -/
def Fns (P : Prog) : Prop := ∀ q ∈ Co.all, P.fn q.1 = some q.2

/-- What the coroutine switch's own code calls. -/
def l8 : List (Nat × Summ) := [(coStarted, startedS), (onMain, onMainS), (coGet, coGetS), (coMax, maxS), (coState, stateS), (coSet, coSetS), (coSaveArea, saveS), (coParked, parkedS),
  (coRunning, runningS), (metaScale, scaleS), (metaWrite, mwriteS), (thrRec, recS), (region0, region0S)] ++ l4
def s8 : Nat → Option Summ := sumOf l8

theorem l8_ok (H : Fns P) : ∀ q ∈ l8, SumOk E P gc (Lam E gc W G p) q.1 q.2 := by
  have f : ∀ q ∈ Co.all, P.fn q.1 = some q.2 := H
  simp only [Co.all, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at f
  obtain ⟨fr0, fr, frd, fwr, fsc, fmw, ftt, frec, fmax, fget, fset, fsave, fscan, ftop, fstate, fwin, fdelta, fstart, fmain, fpark, frun, _, _, fref, fdyn, _, _, _, _, _, fcell, fpage, fslot⟩ := f
  have B : Base P := ⟨frd, fwr, fref, fdyn⟩
  have h1 := s1_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) B fget
  have h2 := s2_ok h1 (window_ok h1 fwin)
  have h3 := s3_ok (cell_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) fcell)
  have k4 : ∀ q ∈ l4, SumOk E P gc (Lam E gc W G p) q.1 q.2 := by
    simp only [l4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨read64_ok B.r64, write64_ok B.w64, region_ok h3 fr, slot_ok fslot, scans_ok B fscan, top_ok h1 ftop, delta_ok h2 fdelta⟩
  have h4 : ∀ g S, s4 g = some S → SumOk E P gc (Lam E gc W G p) g S := sumOf_ok k4
  have h6 : ∀ g S, s6 g = some S → SumOk E P gc (Lam E gc W G p) g S := by
    intro g S h
    unfold s6 at h
    split at h
    · rename_i e; cases h; subst e; exact page_ok h4 fpage
    · exact h4 g S h
  have h7 : ∀ g S, s7 g = some S → SumOk E P gc (Lam E gc W G p) g S := by
    intro g S h
    unfold s7 at h
    split at h
    · rename_i e; cases h; subst e; exact table_ok h6 ftt
    · exact h6 g S h
  intro q hq0
  rcases List.mem_append.mp hq0 with hq | hq <;> clear hq0
  · revert q
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨started_ok B fget fstart, onMain_ok fmain, coGet_ok B fget, max_ok fmax, state_ok h1 fstate, sets_ok B fset, saves_ok B fsave, parked_ok h4 fpark,
      running_ok h4 frun, scale_ok h4 fsc, mwrite_ok B fmw, rec_ok h7 frec, region0_ok fr0⟩
  · exact k4 q hq
theorem s8_ok (H : Fns P) : ∀ g S, s8 g = some S → SumOk E P gc (Lam E gc W G p) g S := sumOf_ok (l8_ok H)
end
end Mvmproof.Co
