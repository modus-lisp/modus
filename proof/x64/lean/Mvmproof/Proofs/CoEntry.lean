import Mvmproof.Proofs.CoDone
import Mvmproof.CoEntryBody

/-!
# `%co-entry`: its beginning and its end

Every coroutine starts in `%co-entry`.  It marks itself running and takes the value in flight; then comes a long middle (the bindings
of `%with-computation-state`, `handler-case`, and the call of the user's function); then it marks itself finished, puts the result in flight,
and enters the one that resumed it last, or the main computation if that one has finished.  Here are the first 107 instructions and the last ones,
in place in the function (`EntryFn`); the middle is whatever it is.
-/
namespace Mvmproof
variable [Gca] [Hosted]

/-- `Sy.run` on some of a function's instructions: it stops where `bd` has none.  `n`: the frame's slots. -/
def Sy.runP (sum : Nat → Option Summ) (n : Nat) (bd : Nat → Option Ins) : Nat → Nat → Sy → List Bool → Nat × Sy × List C × Nat
  | 0, pc, s, _ => (pc, s, [], frameBytes n + 8 + 8 * s.st.length + 40)
  | fuel + 1, pc, s, or =>
    let w := frameBytes n + 8 + 8 * s.st.length + 40
    match (bd pc).bind (s.step [] sum pc or) with
    | none => (pc, s, [], w)
    | some (pc', s', cs, or', nd) =>
      let (q, t, cs', w') := Sy.runP sum n bd fuel pc' s' or'
      (q, t, cs ++ cs', max (max w (if nd = 0 then 0 else frameBytes n + 8 * s.st.length + 40 + nd)) w')

section
variable {E : Env} {gc : Bool} {P : Prog} {Λ : Amb} {ρ : Val} {A0 : Act} {F : Fn} {f z : Nat}

theorem runP_goes (hF : P.fn f = some F) (Gs : Λ.Ok ρ A0.sb) (W : ∀ y, CcW A0.sb.fs y → E.O y)
    {sum : Nat → Option Summ} (SU : ∀ g S, sum g = some S → SumOk E P gc Λ g S) {bd : Nat → Option Ins} (hB : ∀ pc i, bd pc = some i → F.body[pc]? = some i) :
    ∀ (fuel : Nat) {pc : Nat} {s : Sy} {or : List Bool} {A : Act} {K : Nat → Bool} {pc' w : Nat} {s' : Sy} {cs : List C},
      Rep1 ρ A0 F.n s A K → Sy.runP sum F.n bd fuel pc s or = (pc', s', cs, w) → w ≤ z → (∀ c ∈ cs, c.holds ρ E gc A0.sb.fs) →
      Goes E P gc f z ρ A0 F.n pc A K pc' s' ∧ frameBytes F.n + 8 + 8 * s'.st.length + 40 ≤ z := by
  intro fuel
  induction fuel with
  | zero =>
    intro pc s or A K pc' w s' cs H hr hw _
    simp only [Sy.runP, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    exact ⟨⟨A, K, H, fun R h => h⟩, hw⟩
  | succ fuel ih =>
    intro pc s or A K pc' w s' cs H hr hw hc
    simp only [Sy.runP] at hr
    split at hr
    · simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
      exact ⟨⟨A, K, H, fun R h => h⟩, hw⟩
    · rename_i pc1 s1 cs1 or1 nd hst
      obtain ⟨i, hb, hst⟩ := Option.bind_eq_some_iff.mp hst
      generalize hq : Sy.runP sum F.n bd fuel pc1 s1 or1 = q at hr
      obtain ⟨q, t, cs2, w2⟩ := q
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
      obtain ⟨A1, K1, H1, r1⟩ := step_goes (z := z) hF H Gs W SU (hB _ _ hb) (by omega) hst (by split at hw <;> omega) fun c hh => hc c (List.mem_append_left _ hh)
      obtain ⟨⟨A2, K2, H2, r2⟩, h2⟩ := ih H1 hq (by omega) fun c hh => hc c (List.mem_append_right _ hh)
      exact ⟨⟨A2, K2, H2, fun R hR => r1 R (r2 R hR)⟩, h2⟩

/-- `seg_goes` for some of a function's instructions. -/
theorem segP_goes {A : Act} {K : Nat → Bool} (hF : P.fn f = some F) {bd : Nat → Option Ins} (hB : ∀ pc i, bd pc = some i → F.body[pc]? = some i)
    {sum : Nat → Option Summ} (SU : ∀ g S, sum g = some S → SumOk E P gc Λ g S) (Gs : Λ.Ok ρ A.sb)
    (W : ∀ y, CcW A.sb.fs y → E.O y) {pc fuel : Nat} {s : Sy} {or : List Bool} {r : Nat × Sy × List C × Nat} (H : Rep1 ρ A F.n s A K)
    (hr : Sy.runP sum F.n bd fuel pc s or = r) (hz : r.2.2.2 ≤ z) (hc : ∀ c ∈ r.2.2.1, c.holds ρ E gc A.sb.fs) :
    ∃ A' K', Rep1 ρ A F.n r.2.1 A' K' ∧ Fits F.n A'.stack.length z ∧ ∀ R, Runs E P gc f r.1 z A' K' R → Runs E P gc f pc z A K R := by
  obtain ⟨pc', s', cs, w⟩ := r
  obtain ⟨⟨A', K', H', r'⟩, h⟩ := runP_goes hF Gs W SU hB fuel H hr hz hc
  exact ⟨A', K', H', by unfold Fits; rw [H'.st.len]; exact h, r'⟩
end
end Mvmproof

namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co.Entry

/-- What is at `pc` in the parts `l`. -/
def partAt (l : List (Nat × List Ins)) (pc : Nat) : Option Ins :=
  match l with
  | [] => none
  | (a, is) :: l => if Nat.ble a pc && Nat.blt pc (a + is.length) then is[pc - a]? else partAt l pc

/-- `F` is `%co-entry`: its frame, its beginning and its end. -/
structure EntryFn (F : Fn) : Prop where
  n : F.n = coEntryN
  at_ : ∀ pc i, partAt coEntryP pc = some i → F.body[pc]? = some i

def setStateS : Summ where
  n := 2
  res := w64a.res.sub1 [.k 0, .x 1] (.mem 0)
  m := .wr (.mem 0) (stateA (.x 0)) (.shr (.x 1) 1) 8
  cs := i0 :: .inv 1 (.mem 0) (stateA (.x 0)) :: isId (.x 0) ++ isFx (.x 1)
  need := 3000
def setStateR : Summ := sym_lit% Sy.summ [] s8 coSetStateF 2 3000 [false, false]

def l10 : List (Nat × Summ) := (coSetState, setStateS) :: l9
def s10 : Nat → Option Summ := sumOf l10

section
variable {E : Env} {gc : Bool} {W W' : UInt64 → Prop} {G : Gc} {p p' : Gp} {b b' : Bases} {fs : UInt64} {M M' : Nat → UInt8} {va : UInt64} {P : Prog}

theorem setState_ok (H : Fns P) (h : P.fn coSetState = some coSetStateF) : SumOk E P gc (Lam E gc W G p) coSetState setStateS := by
  have r := SumOk.of_run (E := E) (gc := gc) (Λ := Lam E gc W G p) h (s8_ok H) (h := []) (m := 2) (fuel := 3000) (or := [false, false]) (S := setStateR) (by kernel_rfl)
  refine r.of_eq rfl (by decide) ?_
  one_prep [setStateR, setStateS, stateA]
  obtain ⟨g, w1, i1, i2, i3, i4⟩ := hc
  have g : GI E gc W G p fs (ρ.m 0).2 := g
  obtain ⟨j1, j2⟩ := id_raw i1 i2
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lin (k := 16) (d := 20480) j1 j2 (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨l1, l2, l3, l4, g, w1, ev0 l5, lt0 (by decide) (by omega), i3, i4⟩, rfl, fun _ _ => trivial⟩

theorem s10_ok (H : Fns P) (h : P.fn coSetState = some coSetStateF) : ∀ g S, s10 g = some S → SumOk E P gc (Lam E gc W G p) g S := by
  refine sumOf_ok fun q hq => ?_
  rcases List.mem_cons.mp hq with rfl | hq
  · exact setState_ok H h
  · exact l9_ok H q hq
end

/-- The beginning, on a coroutine; the end up to the call of `%co-enter`, when the one that resumed it last goes on (`eT`), and when
that one has finished (`eM`: on to the main computation). -/
def entF : Fn := ⟨coEntryN, []⟩
def eH := seg_lit% Sy.runP s10 coEntryN (partAt coEntryP) 3000 0 (syAt entF [] 0) (a2 ++ a2)
def eT := seg_lit% Sy.runP s10 coEntryN (partAt coEntryP) 3000 32573 (syAt entF [] 3) ([false, false] ++ a2 ++ [false, true, false, true])
def eM := seg_lit% Sy.runP s10 coEntryN (partAt coEntryP) 3000 32573 (syAt entF [] 3) ([false, false] ++ a2 ++ [false, true, false, false])

section
variable {E : Env} {gc : Bool} {W W' : UInt64 → Prop} {G : Gc} {p p' : Gp} {b b' : Bases} {fs : UInt64} {M M' : Nat → UInt8} {va : UInt64} {P : Prog}

theorem GI.co (g : GI E gc W G p fs M) (h : p.md = 2) : GCo E W p fs M := by
  rcases g.me with ⟨-, ⟨h', -⟩ | ⟨h', -⟩⟩ | h'
  · rw [h] at h'; exact absurd h' (by decide)
  · rw [h] at h'; exact absurd h' (by decide)
  · exact h'

/-- What the beginning writes. -/
def begW (G : Gc) (c2 x : UInt64) : List (UInt64 × UInt64) := [(G.state x, 2), (c2 + 7, nilWord)]
/-- What the end writes before `%co-enter`. -/
def endW (G : Gc) (c2 x v : UInt64) : List (UInt64 × UInt64) := [(G.state x, 3), (c2 + 7, v), (shrW (G.scan x) 1, 0)]

/-- An act between two stretches of `%co-entry`: nothing pushed, the frame's first slots, the registers every stretch counts on. -/
structure Rest (A : Act) (K : Nat → Bool) (z : Nat) (va vl : UInt64) : Prop where
  st : A.stack = []
  fit : Fits coEntryN 0 z
  r17 : K 17 = false ∧ A.s.reg 17 = va
  r18 : K 18 = false ∧ A.s.reg 18 = vl
  r19 : K 19 = false ∧ A.s.reg 19 = nilWord

/-- **The beginning.**  A coroutine `x` starts, `v` in flight: its state word says it runs, `v` is its own now, and nothing is in flight. -/
theorem entry_begin (H : Fns P) (hs : P.fn coSetState = some coSetStateF) {F : Fn} (hF : P.fn coEntry = some F) (hE : EntryFn F) {A : Act} {K : Nat → Bool} {z : Nat} {x : UInt64}
    (h0 : A.stack = []) (hz : 6872 ≤ z) (h17 : K 17 = false ∧ A.s.reg 17 = va) (h18 : K 18 = false ∧ A.s.reg 18 = vl) (h19 : K 19 = false ∧ A.s.reg 19 = nilWord)
    (g : GA E gc W G p A.sb A.s.mem va) (md : p.md = 2) (hf : Clr G p.c2) (hx : IdOk x) (cur : readZ A.s.mem G.cur 8 = shrW x 1) (vn : readZ A.s.mem (p.c2 + 7) 8 ≠ 195932341) :
    ∃ A' K', Rest A' K' z va vl ∧ A'.sb = A.sb ∧ A'.w = A.w ∧ A'.up = A.up ∧ A'.hd = A.hd ∧ A'.hd0 = A.hd0 ∧
      A'.slot 0 = some x ∧ A'.slot 1 = some (readZ A.s.mem (p.c2 + 7) 8) ∧ A'.slot 2 = some nilWord ∧
      (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = wrs (begW G p.c2 x) A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc coEntry 107 z A' K' R → Runs E P gc coEntry 0 z A K R := by
  have ex : shlW (readZ A.s.mem (shrW (G.c + 16) 1) 8) 1 = x := by rw [show readZ A.s.mem (shrW (G.c + 16) 1) 8 = _ from cur]; exact dbl hx.1
  have g1 := g.gi.put (g.sw.state x hx) 2
  have x2 := hx.2
  have e1 : readZ (writeN A.s.mem (G.state x) 2 8) (p.c2 + 7) 8 = readZ A.s.mem (p.c2 + 7) 8 := by
    obtain ⟨-, -, -, -, -, b6, -⟩ := cpAt g.gi.ctl hx
    exact wrs_rd (l := [(G.state x, 2)]) (by simp only [List.mem_singleton, forall_eq]; exact (hf.at g.gi.ctl.2.2 (by simp) b6 (by omega)).symm)
  have r0 : Rep1 (Λv (Lam E gc W G p) A.sb A.s.reg A.s.mem) A entF.n (syAt entF [] 0) A K := Rep1.mid h0 (fun _ h => nomatch h) ⟨⟨h17.1, rfl⟩, ⟨h18.1, rfl⟩, h19⟩ (fun _ h => absurd h (Nat.not_lt_zero _)) fun _ _ => rfl
  have n' : F.n = entF.n := hE.n
  obtain ⟨A1, K1, R1, f1, r1⟩ := segP_goes (z := z) (gc := gc) (E := E) hF hE.at_ (s10_ok H hs) Λv.ok g.cc (by rw [n']; exact r0) (r := eH) (pc := 0) (fuel := 3000) (or := a2 ++ a2)
    (by rw [n']; kernel_rfl) (by exact hz) (by
      obtain ⟨i1, i2⟩ := id0 hx
      seg_prep [eH, ex]
      have e1' : readZ (writeN A.s.mem (shrW (G.c + (mulW x 16 + 20480)) 1) 2 8) (p.c2 + 7) 8 = readZ A.s.mem (p.c2 + 7) 8 := e1
      rw [e1']
      exact ⟨g.gi, (g.gi.wr g.sw.cur).2, trivial, trivial, by rw [show readZ A.s.mem (shrW (G.c + 16) 1) 8 = _ from cur]; exact lt0 (by decide) (by rw [nt_shr1]; omega),
        g.gi, g.sw.state x hx, i1, i2, trivial, trivial, pre2 g1 (g1.co md) ⟨trivial, trivial, g1, g1.co md, (g1.wr g1.v2).2, by rw [CC.cmp_eq]; simp [vn], pre2 g1 (g1.co md) ⟨trivial, g1, g1.co md⟩⟩⟩)
  rw [n'] at R1 f1
  have st1 : A1.stack = [] := List.length_eq_zero_iff.mp R1.st.len
  refine ⟨A1, K1, ⟨st1, by rw [st1] at f1; exact f1, (R1.r 17 _ rfl).imp_right (·.trans h17.2), (R1.r 18 _ rfl).imp_right (·.trans h18.2), R1.r 19 _ rfl⟩, R1.sb, R1.w, R1.up, R1.hd, R1.hd0, (R1.sl 0 _ rfl).trans ?_, (R1.sl 1 _ rfl).trans ?_, R1.sl 2 _ rfl, fun y hy => (R1.m y hy).trans ?_, r1⟩
  · exact congrArg some ex
  · refine congrArg some ?_
    seg_prep [ex]; exact e1
  · seg_prep [eH, ex]; rfl

/-- Who a finished coroutine goes on to: `y`, who resumed it last, or the main computation if that one has finished. -/
def goesTo (G : Gc) (M : Nat → UInt8) (y : UInt64) : UInt64 := if readZ M (G.state y) 8 = 3 then 0 else y

/-- **The end**, up to the call of `%co-enter`: the state word says finished, the result `v` is in flight. -/
theorem entry_end (H : Fns P) (hs : P.fn coSetState = some coSetStateF) {F : Fn} (hF : P.fn coEntry = some F) (hE : EntryFn F) {A : Act} {K : Nat → Bool} {z : Nat} {x y u v : UInt64}
    (h : Rest A K z va vl) (hz : 6872 ≤ z) (s0 : A.slot 0 = some x) (s1 : A.slot 1 = some u) (s2 : A.slot 2 = some v)
    (g : GA E gc W G p A.sb A.s.mem va) (md : p.md = 2) (hf : Clr G p.c2) (hx : IdOk x) (hy : IdOk y) (hxy : y ≠ x)
    (last : readZ A.s.mem (G.last x) 8 = shrW y 1) (st : readZ A.s.mem (G.state y) 8 = 1 ∨ readZ A.s.mem (G.state y) 8 = 2 ∨ readZ A.s.mem (G.state y) 8 = 3) :
    ∃ A' K', Rest A' K' z va vl ∧ A'.sb = A.sb ∧ A'.w = A.w ∧ (K' 0 = false ∧ A'.s.reg 0 = goesTo G A.s.mem y) ∧ readZ A'.s.mem (A'.sb.fs + nargsA) 4 = 1 ∧
      (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = wrs (endW G p.c2 x v) A.s.mem y.toNat) ∧
      ∀ R, Runs E P gc coEntry 32665 z A' K' R → Runs E P gc coEntry 32573 z A K R := by
  have x2 := hx.2; have y2 := hy.2
  have ne : x.toNat / 2 ≠ y.toNat / 2 := fun e => hxy (u64_eq (by have := hx.1; have := hy.1; omega))
  obtain ⟨-, -, -, -, a5, a6, -, a8, -⟩ := cpAt g.gi.ctl hx
  obtain ⟨-, -, -, -, -, b6, -⟩ := cpAt g.gi.ctl hy
  have c3 := g.gi.ctl.2.2
  -- the three writes leave the two words read
  have e1 : readZ (writeN A.s.mem (G.state x) 3 8) (G.last x) 8 = shrW y 1 :=
    (wrs_rd (l := [(G.state x, 3)]) (by simp only [List.mem_singleton, forall_eq]; exact a6.dj a5 (by omega))).trans last
  have e2 : readZ (writeN (writeN (writeN A.s.mem (G.state x) 3 8) (p.c2 + 7) v 8) (shrW (G.scan x) 1) 0 8) (G.state y) 8 = readZ A.s.mem (G.state y) 8 :=
    wrs_rd (l := endW G p.c2 x v) (by
      simp only [endW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨a6.dj b6 (by omega), hf.at c3 (by simp) b6 (by omega), a8.dj b6 (by omega)⟩)
  have ey : shlW (readZ (writeN A.s.mem (shrW (G.c + (mulW x 16 + 20480)) 1) 3 8) (shrW (G.c + (mulW x 16 + 21504)) 1) 8) 1 = y := by
    rw [show readZ (writeN A.s.mem (shrW (G.c + (mulW x 16 + 20480)) 1) 3 8) (shrW (G.c + (mulW x 16 + 21504)) 1) 8 = _ from e1]; exact dbl hy.1
  have e2' : readZ (writeN (writeN (writeN A.s.mem (shrW (G.c + (mulW x 16 + 20480)) 1) 3 8) (p.c2 + 7) v 8) (shrW (G.c + (mulW x 96 + 10240)) 1) 0 8) (shrW (G.c + (mulW y 16 + 20480)) 1) 8 =
      readZ A.s.mem (G.state y) 8 := e2
  have g1 := g.gi.put (g.sw.state x hx) 3
  have g2 := g1.put g1.v2 v
  have g3 := g2.put (g.sw.scan x hx).1 0
  obtain ⟨l1, l2, l3, l4, l5, l6, _⟩ := lin (k := 16) (d := 21504) hx.1 hx.2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨i1, i2⟩ := id0 hx
  obtain ⟨j1, j2⟩ := id0 hy
  have e96 : (!(CC.test (y ||| x) 1).eq) = false := even_bne (or_even hy.1 hx.1)
  have exy : (!(CC.cmp y x).eq) = true := cmp_ne fun h => hxy (u64_eq h)
  have hq : shrW (readZ A.s.mem (G.state y) 8) 62 = 0 ∧ (!(CC.test (shlW (readZ A.s.mem (G.state y) 8) 1) 1).eq) = false := by
    rcases st with h | h | h <;> rw [h] <;> decide
  let vs : Nat → UInt64 := fun i => if i = 0 then x else if i = 1 then u else if i = 2 then v else A.s.reg i
  have r0 : Rep1 (Λv (Lam E gc W G p) A.sb vs A.s.mem) A entF.n (syAt entF [] 3) A K := Rep1.mid h.st (fun _ h => nomatch h) ⟨⟨h.r17.1, rfl⟩, ⟨h.r18.1, rfl⟩, h.r19⟩
    (fun i hi => by
      match i, hi with
      | 0, _ => exact s0
      | 1, _ => exact s1
      | 2, _ => exact s2) fun _ _ => rfl
  have n' : F.n = entF.n := hE.n
  have go : ∀ {or : List Bool} {t : Nat × Sy × List C × Nat}, Sy.runP s10 entF.n (partAt coEntryP) 3000 32573 (syAt entF [] 3) or = t → t.1 = 32665 → t.2.2.2 ≤ 6872 →
      (∀ c ∈ t.2.2.1, c.holds (Λv (Lam E gc W G p) A.sb vs A.s.mem) E gc A.sb.fs) → t.2.1.st = [] → t.2.1.na = some (.k 1) →
      gr t.2.1.r 17 = some (.x 17) → gr t.2.1.r 18 = some (.x 18) → gr t.2.1.r 19 = some (.k nilWord) →
      (∃ e, gr t.2.1.r 0 = some e ∧ e.w (Λv (Lam E gc W G p) A.sb vs A.s.mem) = goesTo G A.s.mem y) →
      t.2.1.m.mm (Λv (Lam E gc W G p) A.sb vs A.s.mem) = wrs (endW G p.c2 x v) A.s.mem →
      ∃ A' K', Rest A' K' z va vl ∧ A'.sb = A.sb ∧ A'.w = A.w ∧ (K' 0 = false ∧ A'.s.reg 0 = goesTo G A.s.mem y) ∧ readZ A'.s.mem (A'.sb.fs + nargsA) 4 = 1 ∧
        (∀ y : UInt64, ¬ CcW A.sb.fs y → A'.s.mem y.toNat = wrs (endW G p.c2 x v) A.s.mem y.toNat) ∧
        ∀ R, Runs E P gc coEntry 32665 z A' K' R → Runs E P gc coEntry 32573 z A K R := by
    intro or t hr h1 h2 hc h3 h4 h17 h18 h19 ⟨e, h5, h6⟩ h7
    obtain ⟨A1, K1, R1, f1, r1⟩ := segP_goes (z := z) (gc := gc) (E := E) hF hE.at_ (s10_ok H hs) Λv.ok g.cc (by rw [n']; exact r0) (r := t) (pc := 32573) (fuel := 3000) (or := or)
      (by rw [n']; exact hr) (Nat.le_trans h2 hz) hc
    rw [n'] at R1 f1
    have st1 : A1.stack = [] := List.length_eq_zero_iff.mp (R1.st.len.trans (by rw [h3]; rfl))
    refine ⟨A1, K1, ⟨st1, by rw [st1] at f1; exact f1, (R1.r 17 _ h17).imp_right (·.trans h.r17.2), (R1.r 18 _ h18).imp_right (·.trans h.r18.2), R1.r 19 _ h19⟩, R1.sb, R1.w, (R1.r 0 _ h5).imp_right (·.trans h6),
      by rw [R1.sb]; exact R1.na _ h4, fun y hy => (R1.m y hy).trans (congrFun h7 _), by rw [h1] at r1; exact r1⟩
  by_cases h3 : readZ A.s.mem (G.state y) 8 = 3
  · have gt : goesTo G A.s.mem y = 0 := ite_eq_left h3
    refine go (or := [false, false] ++ a2 ++ [false, true, false, false]) (t := eM) (by kernel_rfl) rfl (by decide) ?_ rfl rfl rfl rfl rfl ⟨_, rfl, gt.symm⟩ ?_
    · seg_prep [eM, vs, ey, e2', h3]
      exact ⟨g.gi, g.sw.state x hx, i1, i2, trivial, trivial, l1, l2, l3, l4, g1, (g1.wr (g.sw.last x hx)).2, ev0 l5, lt0 (by decide) (by omega),
        by rw [show readZ (writeN A.s.mem (shrW (G.c + (mulW x 16 + 20480)) 1) 3 8) (shrW (G.c + (mulW x 16 + 21504)) 1) 8 = _ from e1]; exact lt0 (by decide) (by rw [nt_shr1]; omega),
        pre2 g1 (g1.co md) ⟨trivial, g1, g1.co md, g2, (g.sw.scan x hx).1, i1, i2, e96, exy, g3, (g3.wr (g.sw.state y hy)).2, j1, j2, by decide, by decide, by decide⟩⟩
    · seg_prep [eM, vs]; rfl
  · have gt : goesTo G A.s.mem y = y := ite_eq_right h3
    have h12 : (!(CC.cmp (shlW (readZ A.s.mem (G.state y) 8) 1) 6).eq) = true := by
      rcases st with h | h | h
      · rw [h]; decide
      · rw [h]; decide
      · exact absurd h h3
    refine go (or := [false, false] ++ a2 ++ [false, true, false, true]) (t := eT) (by kernel_rfl) rfl (by decide) ?_ rfl rfl rfl rfl rfl ⟨_, rfl, ey.trans gt.symm⟩ ?_
    · seg_prep [eT, vs, ey, e2']
      exact ⟨g.gi, g.sw.state x hx, i1, i2, trivial, trivial, l1, l2, l3, l4, g1, (g1.wr (g.sw.last x hx)).2, ev0 l5, lt0 (by decide) (by omega),
        by rw [show readZ (writeN A.s.mem (shrW (G.c + (mulW x 16 + 20480)) 1) 3 8) (shrW (G.c + (mulW x 16 + 21504)) 1) 8 = _ from e1]; exact lt0 (by decide) (by rw [nt_shr1]; omega),
        pre2 g1 (g1.co md) ⟨trivial, g1, g1.co md, g2, (g.sw.scan x hx).1, i1, i2, e96, exy, g3, (g3.wr (g.sw.state y hy)).2, j1, j2, hq.1, hq.2, h12⟩⟩
    · seg_prep [eT, vs]; rfl
end
end Mvmproof.Co
