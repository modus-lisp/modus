import Mvmproof.Proofs.CoStk
import Mvmproof.CoCatchBody

/-!
# Reading and writing a special the coroutine has bound

The entry of a key on the coroutine's binding stack is found through a cache of indices (a `u16` for each of 512 residues), and when that has another
key's by a walk down from the top (`%dynb-find`), which puts the index there.  With the key bound once both ways end the same: a hit found in the cache what
the walk would write.  `Ent` says where the entry is.
-/
namespace Mvmproof.Co.Bind
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co Mvmproof.Co.Catch

/-! ## The walk -/

/-- Before the first round, the last round, another round and the test after its `yield`. -/
def fA := seg_lit% Sy.run [] nos dynbFindF 10 0 (Sy.enter dynbFindF 4) [false, true]
def fH := seg_lit% Sy.run [] nos dynbFindF 3000 15 (syAt dynbFindF [] 4) [false, true, true, false]
def fN := seg_lit% Sy.run [] nos dynbFindF 3000 15 (syAt dynbFindF [] 4) [false, true, false, true, true, false, false]
def fB := seg_lit% Sy.run [] nos dynbFindF 5 93 (syAt dynbFindF [] 4) [false, true]

/-- `(%dynb-find key a i base)` from the top: where the value is. -/
def findS : Summ where
  n := 4
  res := .x 37
  cs := [.eq (.x 0) (.x 29), .eq (.x 1) (.sub (.x 28) (.k 32)), .eq (.x 2) (.sub (.x 27) (.k 2)), .eq (.x 3) (.x 26), st0 (.mem 0), .inv 8 (.mem 0) (.k 0)]
  need := 300

section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {b : Bp} {fs : UInt64} {M : Nat → UInt8} {P : Prog}

/-- Entry `j`, its address twice. -/
def Bp.ea (b : Bp) (j : Nat) : UInt64 := UInt64.ofNat (b.ex.toNat + 32 * j)

theorem Nums.ea_ (n : Nums b) {j : Nat} (h : j < 2 ^ 20) : (b.ea j).toNat = b.ex.toNat + 32 * j ∧ shrW (b.ea j) 1 = b.ek j ∧ (b.ek j).toNat = b.ex.toNat / 2 + 16 * j := by
  have h2 := n.ex2; have h0 := n.ex0
  have e : (b.ea j).toNat = b.ex.toNat + 32 * j := ofN (by omega)
  have e' : (b.ek j).toNat = b.ex.toNat / 2 + 16 * j := ofN (by omega)
  exact ⟨e, u64_eq (by rw [nt_shr1, e, e']; omega), e'⟩

/-- The tag of an even word is not that of an object. -/
theorem tag_even {w : UInt64} (h : w.toNat % 2 = 0) : (!(CC.cmp (shlW (w &&& 15) 1) 18).eq) = true := by
  refine cmp_ne fun e => ?_
  have h1 : (w &&& 15).toNat % 2 = 0 := and_ev h
  have h2 : (w &&& 15).toNat ≤ 15 := and_le _ _
  rw [nt_shl1 (by omega)] at e
  simp only [UInt64.reduceToNat] at e
  omega

theorem cmp_nlt {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) (h : b.toNat ≤ a.toNat) : (!(CC.cmp a b).lt) = true := by rw [cmp_ge ha hb h]; rfl

/-- At the head of the loop, at entry `j`. -/
structure InF (b : Bp) (M : Nat → UInt8) (j : Nat) (va vl : UInt64) (A : Act) (K : Nat → Bool) : Prop where
  st : A.stack = []
  hd : A.hd = A.hd0
  s0 : A.slot 0 = some b.key
  s1 : A.slot 1 = some (b.ea j)
  s2 : A.slot 2 = some (UInt64.ofNat (2 * j))
  s3 : A.slot 3 = some b.ex
  k17 : K 17 = false ∧ A.s.reg 17 = va
  k18 : K 18 = false ∧ A.s.reg 18 = vl
  k19 : K 19 = false ∧ A.s.reg 19 = nilWord
  m : ∀ y : UInt64, ¬ CcW A.sb.fs y → A.s.mem y.toNat = M y.toNat

/-- The variables of a round. -/
def xF (b : Bp) (j : Nat) (va vl : UInt64) : Nat → UInt64 := fun i =>
  if i = 0 then b.key else if i = 1 then b.ea j else if i = 2 then UInt64.ofNat (2 * j) else if i = 3 then b.ex else if i = 17 then va else vl

theorem InF.rep {Λ : Amb} {A : Act} {K : Nat → Bool} {j : Nat} {va vl : UInt64} (I : InF b M j va vl A K) :
    Rep1 (Λv Λ A.sb (xF b j va vl) M) A dynbFindF.n (syAt dynbFindF [] 4) A K :=
  Rep1.mid I.st (fun _ h => nomatch h) ⟨I.k17, I.k18, I.k19⟩ (fun i hi => by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact I.s0
    · exact I.s1
    · exact I.s2
    · exact I.s3) I.m

theorem find_loop (hF : P.fn dynbFind = some dynbFindF) (k : Bk E gc W G p b fs M) (e : Ent b M) {va vl : UInt64} {z : Nat} (hz : 300 ≤ z) (CO : ∀ y, CcW fs y → E.O y) :
    ∀ (n : Nat) {A : Act} {K : Nat → Bool}, b.ix + n < b.D.toNat / 2 → A.sb.fs = fs → InF b M (b.ix + n) va vl A K →
      ∃ s1 K1, Runs E P gc dynbFind 15 z A K (.ret s1 K1 A.sb A.w) ∧ (K1 16 = false ∧ s1.reg 16 = b.va) ∧ (K1 17 = false ∧ s1.reg 17 = va) ∧ (K1 18 = false ∧ s1.reg 18 = vl) ∧
        (K1 19 = false ∧ s1.reg 19 = nilWord) ∧ ∀ y : UInt64, ¬ CcW fs y → s1.mem y.toNat = M y.toNat := by
  have N := k.num.nums
  have g2 := N.ex0; have g3 := N.ex1; have g4 := N.D1; have g5 := N.cw2; have g6 := N.ex2
  have rdj : ∀ j, j < b.D.toNat / 2 → ∀ i : Nat, i < 8 → E.O (b.ek j + i.toUInt64) ∧ ¬ CcW fs (b.ek j + i.toUInt64) := fun j hj =>
    k.rd fun i hi => k.w2 _ (rg (n := 8) (by rw [(N.ea_ (j := j) (by omega)).2.2]; omega) (by rw [(N.ea_ (j := j) (by omega)).2.2]; omega) (by rw [(N.ea_ (j := j) (by omega)).2.2]; omega) (by decide) i hi)
  intro n
  induction n with
  | zero =>
    intro A K hj hb I
    obtain ⟨e1, e2, e3⟩ := N.ea_ (b := b) (j := b.ix) (by omega)
    have kx : readZ M (b.ek b.ix) 8 = b.key := (e.key _ e.lt).mpr rfl
    obtain ⟨A1, K1, R1, f1, r1⟩ := seg_goes (z := z) (gc := gc) (E := E) (Λ := {}) hF (sum := nos) nofun Λv.ok (by rw [hb]; exact CO) I.rep (r := fH) (pc := 15) (fuel := 3000) (or := [false, true, true, false]) (by kernel_rfl)
      (by show 216 ≤ z; omega) (by
        simp only [fH, Λv, xF, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true,
          Nat.reduceLT, Nat.reduceEqDiff, chkOv, Nat.add_zero, hb]
        rw [e2, kx]
        exact ⟨even_bne (or_even (by omega) g2), cmp_nlt (by omega) (by omega) (by omega), rdj _ e.lt, cmp_t rfl, even_bne (or_even (by omega) rfl), no_addOv (by rw [e1]; show _ + 16 < _; omega)⟩)
    have e16 := R1.r 16 _ rfl
    refine ⟨_, _, r1 _ (by
      have := Runs.ret (E := E) (P := P) (gc := gc) (pc := 77) (K := K1) hF f1 (by kernel_rfl) (by rw [R1.hd, R1.hd0]; exact I.hd)
      rwa [R1.sb, R1.w] at this), ⟨e16.1, e16.2.trans ?_⟩, R1.r 17 _ rfl, R1.r 18 _ rfl, R1.r 19 _ rfl, fun y hy => R1.m y (by rw [hb]; exact hy)⟩
    show b.ea b.ix + 16 = b.va
    exact u64_eq (by rw [nt_add (by rw [e1]; show _ + 16 < _; omega), e1]; unfold Bp.va; rw [ofN (by omega)]; rfl)
  | succ n ih =>
    intro A K hj hb I
    obtain ⟨e1, e2, e3⟩ := N.ea_ (b := b) (j := b.ix + (n + 1)) (by omega)
    obtain ⟨d1, -, -⟩ := N.ea_ (b := b) (j := b.ix + n) (by omega)
    have kx : readZ M (b.ek (b.ix + (n + 1))) 8 ≠ b.key := fun h => by have := (e.key _ hj).mp h; omega
    have n2 : (UInt64.ofNat (2 * (b.ix + (n + 1)))).toNat = 2 * (b.ix + (n + 1)) := ofN (by omega)
    have n2' : (UInt64.ofNat (2 * (b.ix + n))).toNat = 2 * (b.ix + n) := ofN (by omega)
    obtain ⟨A1, K1, R1, f1, r1⟩ := seg_goes (z := z) (gc := gc) (E := E) (Λ := {}) hF (sum := nos) nofun Λv.ok (by rw [hb]; exact CO) I.rep (r := fN) (pc := 15) (fuel := 3000) (or := [false, true, false, true, true, false, false])
      (by kernel_rfl) (by show 216 ≤ z; omega) (by
        simp only [fN, Λv, xF, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true,
          Nat.reduceLT, Nat.reduceEqDiff, chkOv, hb]
        rw [e2]
        exact ⟨even_bne (or_even (by omega) g2), cmp_nlt (by omega) (by omega) (by omega), rdj _ hj, cmp_f fun q => kx (u64_eq q), tag_even (e.ev _ hj), tag_even N.k0, even_bne (or_even (by omega) rfl),
          no_subOv (by omega) (by decide), even_bne (or_even (by omega) rfl), no_subOv (by omega) (by decide)⟩)
    have sb1 : A1.sb = A.sb := R1.sb
    have stop := k.g.tab.2
    let A2 : Act := { A1 with s := A1.s.clobber }
    have J : InF b M (b.ix + n) va vl A2 K1 :=
      { st := List.length_eq_zero_iff.mp (R1.st.len.trans rfl)
        hd := by show A1.hd = A1.hd0; rw [R1.hd, R1.hd0]; exact I.hd
        s0 := R1.sl 0 (.x 0) rfl
        s1 := (R1.sl 1 (.sub (.x 1) (.k 32)) rfl).trans (congrArg some (by
          show b.ea (b.ix + (n + 1)) - 32 = b.ea (b.ix + n)
          exact u64_eq (by rw [nt_sub (by show 32 ≤ _; omega), e1, d1]; show _ - 32 = _; omega)))
        s2 := (R1.sl 2 (.sub (.x 2) (.k 2)) rfl).trans (congrArg some (by
          show UInt64.ofNat (2 * (b.ix + (n + 1))) - 2 = _
          exact u64_eq (by rw [nt_sub (by show 2 ≤ _; omega), n2, n2']; show _ - 2 = _; omega)))
        s3 := R1.sl 3 (.x 3) rfl
        k17 := R1.r 17 _ rfl
        k18 := R1.r 18 _ rfl
        k19 := R1.r 19 _ rfl
        m := fun y hy => R1.m y (by rw [← sb1]; exact hy) }
    have hb2 : A2.sb.fs = fs := by show A1.sb.fs = _; rw [sb1, hb]
    obtain ⟨A3, K3, R3, f3, r3⟩ := seg_goes (z := z) (gc := gc) (E := E) (Λ := {}) hF (sum := nos) nofun Λv.ok (by rw [hb2]; exact CO) J.rep (r := fB) (pc := 93) (fuel := 5) (or := [false, true]) (by kernel_rfl)
      (by show 208 ≤ z; omega) (by
        simp only [fB, Λv, xF, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true,
          Nat.reduceLT, Nat.reduceEqDiff]
        exact ⟨even_bne (by omega), cmp_nlt (by omega) (by decide) (Nat.zero_le _)⟩)
    have sb3 : A3.sb = A.sb := R3.sb.trans sb1
    have J3 : InF b M (b.ix + n) va vl A3 K3 :=
      { st := List.length_eq_zero_iff.mp (R3.st.len.trans rfl)
        hd := by rw [R3.hd, R3.hd0]; exact J.hd
        s0 := R3.sl 0 (.x 0) rfl
        s1 := R3.sl 1 (.x 1) rfl
        s2 := R3.sl 2 (.x 2) rfl
        s3 := R3.sl 3 (.x 3) rfl
        k17 := R3.r 17 _ rfl
        k18 := R3.r 18 _ rfl
        k19 := R3.r 19 _ rfl
        m := fun y hy => R3.m y (by rw [← R3.sb]; exact hy) }
    obtain ⟨s1, K4, run, c1, c2, c3, c4, c5⟩ := ih (A := A3) (K := K3) (by omega) (by rw [sb3, hb]) J3
    rw [sb3, show A3.w = A.w from R3.w.trans R1.w] at run
    refine ⟨s1, K4, r1 _ (.yieldH hF f1 (by kernel_rfl) ?_ (fun i hi => (stop.rd i hi).1) (r3 _ run)), c1, c2, c3, c4, c5⟩
    rw [← readZ_8, ← stop.eq]
    exact readZ_congr fun i hi => J.m _ (by rw [hb2]; exact (stop.rd i hi).2)

theorem find_ok (hF : P.fn dynbFind = some dynbFindF) : SumOk E P gc (Lb E gc W G p b) dynbFind findS := by
  intro ρ A K z h0 hhd hz hr k19 r19 Gs hna hM CO hcs
  have hI := Gs.I
  have h26 : (ρ.x 26).1 = b.ex := Gs.X 26 (by decide) (by decide) (by decide)
  have h27 : (ρ.x 27).1 = b.D := Gs.X 27 (by decide) (by decide) (by decide)
  have h28 : (ρ.x 28).1 = b.N := Gs.X 28 (by decide) (by decide) (by decide)
  have h29 : (ρ.x 29).1 = b.key := Gs.X 29 (by decide) (by decide) (by decide)
  have h37 : (ρ.x 37).1 = b.va := Gs.X 37 (by decide) (by decide) (by decide)
  simp only [findS, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, T.mm, hI, h26, h27, h28, h29] at hcs
  obtain ⟨x0, x1, x2, x3, k, e⟩ := hcs
  have k : Bk E gc W G p b A.sb.fs (ρ.m 0).2 := k
  have e : Ent b (ρ.m 0).2 := e
  have N := k.num.nums
  have nN := N.N; have g1 := N.D0; have g2 := N.ex0; have g3 := N.ex1; have g4 := N.D1; have g5 := N.cw2; have g6 := N.ex2
  have lt := e.lt
  let j := b.D.toNat / 2 - 1
  obtain ⟨e1, -, -⟩ := N.ea_ (b := b) (j := j) (by omega)
  have x1' : (ρ.x 1).1 = b.ea j := x1.trans (u64_eq (by rw [nt_sub (by show 32 ≤ _; omega), e1]; show _ - 32 = _; omega))
  have x2' : (ρ.x 2).1 = UInt64.ofNat (2 * j) := x2.trans (u64_eq (by rw [nt_sub (by show 2 ≤ _; omega), ofN (by omega)]; show _ - 2 = _; omega))
  have n2 : (UInt64.ofNat (2 * j)).toNat = 2 * j := ofN (by omega)
  have H0 := Rep1.enter (F := dynbFindF) (m := 4) (by decide) h0 hr k19 r19 hna hM
  obtain ⟨A1, K1, R1, f1, r1⟩ := seg_goes (z := z) (gc := gc) (E := E) hF (sum := nos) nofun Gs CO H0 (r := fA) (pc := 0) (fuel := 10) (or := [false, true]) (by kernel_rfl)
    (by show 208 ≤ z; exact Nat.le_trans (by decide) hz) (by
      simp only [fA, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true]
      rw [x2']
      exact ⟨even_bne (by omega), cmp_nlt (by omega) (by decide) (Nat.zero_le _)⟩)
  have I : InF b (ρ.m 0).2 (b.ix + (j - b.ix)) (ρ.x 17).1 (ρ.x 18).1 A1 K1 := by
    rw [show b.ix + (j - b.ix) = j by omega]
    exact
      { st := List.length_eq_zero_iff.mp (R1.st.len.trans rfl)
        hd := by rw [R1.hd, R1.hd0]; exact hhd
        s0 := (R1.sl 0 (.x 0) rfl).trans (congrArg some x0)
        s1 := (R1.sl 1 (.x 1) rfl).trans (congrArg some x1')
        s2 := (R1.sl 2 (.x 2) rfl).trans (congrArg some x2')
        s3 := (R1.sl 3 (.x 3) rfl).trans (congrArg some x3)
        k17 := R1.r 17 _ rfl
        k18 := R1.r 18 _ rfl
        k19 := R1.r 19 _ rfl
        m := fun y hy => R1.m y (by rw [← R1.sb]; exact hy) }
  obtain ⟨s1, K2, run, q1, q2, q3, q4, q5⟩ := find_loop hF k e hz CO (j - b.ix) (by omega) (by rw [R1.sb]) I
  rw [R1.sb, R1.w] at run
  refine ⟨s1, K2, r1 _ run, q1.1, q1.2.trans h37.symm, ?_, q5⟩
  rintro v (rfl | rfl | rfl)
  · exact ⟨q2.1, q2.2.trans (hr 17 (by simp)).2.symm⟩
  · exact ⟨q3.1, q3.2.trans (hr 18 (by simp)).2.symm⟩
  · exact ⟨q4.1, q4.2.trans r19.symm⟩

/-! ## The look-up around it -/

/-- `(%dynb-unbound-p block filter key)`: the counter of a bound key is not 0. -/
def unbS : Summ := { n := 3, res := .k nilWord, cs := [.eq (.x 0) (.x 25), .eq (.x 1) (.x 31), .eq (.x 2) (.x 29), st0 (.mem 0), .inv 2 (.mem 0) (.k 0), .inv 8 (.mem 0) (.k 0)], need := 500 }
def unbR : Summ := sym_lit% Sy.summ [] (sumOf [(wideP, wideR)]) unboundPF 3 3000 [false, false, false, false, false]

theorem unb_ok (h1 : P.fn wideP = some widePF) (h : P.fn unboundP = some unboundPF) : SumOk E P gc (Lb E gc W G p b) unboundP unbS := by
  have hw : SumOk E P gc (Lb E gc W G p b) wideP wideR := SumOk.of_run h1 (sum := nos) nofun (h := []) (m := 1) (fuel := 3000) (or := [false, false]) (S := wideR) (by kernel_rfl)
  refine (SumOk.of_run h (sum := sumOf [(wideP, wideR)]) (sumOf_ok (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact hw))
    (h := []) (m := 3) (fuel := 3000) (or := [false, false, false, false, false]) (S := unbR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  b_prep [unbR, unbS]
  obtain ⟨x0, x1, x2, k, q, e⟩ := hc
  obtain ⟨c, c1, c2⟩ := k.num.nums.at_ (d := 6368) (k := 268438640) (by decide) (by decide) (by decide)
  have c : _ = b.f0 + 268438640 := c
  obtain ⟨f, f1, f2, f3⟩ := k.num.nums.fa_
  have wd := k.co.wide
  rw [k.fs_, k.wfe] at wd
  have q : readZ (ρ.m 0).2 b.fa 1 = b.v := q
  have v1 := k.num.v1
  have cn := e.cn
  have e1 := nt_shl1 (a := b.v) (by omega)
  rw [x0, x1, x2, c, f, k.fs_, wd.eq, q]
  exact ⟨⟨c1, c2, wd.rd, by rw [← Bool.not_eq_true']; exact ne0 k.num.wf1, f1, f2, f3, by have := k.rd k.ins.fa; rwa [k.fs_] at this,
    by rw [← Bool.not_eq_true']; exact ne0 (by omega)⟩, rfl, fun _ _ => trivial⟩

def ll : List (Nat × Summ) := [(cacheSlot, cacheSlotS), (filter, filterS), (next, nextS), (unboundP, unbS), (dynbFind, findS)]
/-- `(%dynb-lookup block key)`: where the value is; its index is in the cache after it. -/
def lookupS : Summ where
  n := 2
  res := .x 37
  m := .wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2
  cs := [.eq (.x 0) (.x 25), .eq (.x 1) (.x 29), st0 (.mem 0), .inv 1 (.mem 0) (.k 0), .inv 2 (.mem 0) (.k 0), .inv 8 (.mem 0) (.k 0)]
  need := 900
/-- What the branches do.  The cache has nothing; an index above the top; the mark of a key looked for in vain, which is another key; another key's; the key's. -/
def lo0 : List Bool := [false, true, false, false, true, true, false, false, true, false, false, true, false]
def lo1 : List Bool := [false, true, false, false, false, false, true, true, false, false, true, false, false, true, false]
def lo4 : List Bool := [false, true, false, false, false, false, true, false, false, true, true, false, true, false, false, true, false, false, true, false]
def lo2 : List Bool := [false, true, false, false, false, false, false, false, true, true, false, true, true, false, false, true, false, false, true, false]
def lo3 : List Bool := [false, true, false, false, false, false, false, false, true, true, false, false, true, true, false, false]
def lookR0 : Summ := sym_lit% Sy.summ [] (sumOf ll) dynbLookupF 2 3000 lo0
def lookR1 : Summ := sym_lit% Sy.summ [] (sumOf ll) dynbLookupF 2 3000 lo1
def lookR4 : Summ := sym_lit% Sy.summ [] (sumOf ll) dynbLookupF 2 3000 lo4
def lookR2 : Summ := sym_lit% Sy.summ [] (sumOf ll) dynbLookupF 2 3000 lo2
def lookR3 : Summ := sym_lit% Sy.summ [] (sumOf ll) dynbLookupF 2 3000 lo3

theorem readZ2_lt (m : Nat → UInt8) (a : UInt64) : (readZ m a 2).toNat < 65536 := by
  have b0 := (m (a + (0 : Nat).toUInt64).toNat).toNat_lt; have b1 := (m (a + (1 : Nat).toUInt64).toNat).toNat_lt
  simp only [readZ, List.range, List.range.loop, List.foldr]
  simp at b0 b1 ⊢
  omega

theorem even_mask {w : UInt64} (h : w.toNat % 2 = 0) : w &&& 18446744073709551614 = w := u64_eq (by
  have := nt_even' w
  rw [show (18446744073709551614 : UInt64) = 0xFFFFFFFFFFFFFFFE from rfl, this]; omega)

/-- What the walk's end computes from the address: the index. -/
theorem Nums.ix_ (n : Nums b) (h : b.ix < b.D.toNat / 2) :
    b.va.toNat = b.ex.toNat + 32 * b.ix + 16 ∧ (b.va - 16 - b.ex).toNat = 32 * b.ix ∧ (sarW (b.va - 16 - b.ex) 4 &&& 18446744073709551614).toNat = 2 * b.ix ∧
      sarW ((sarW (b.va - 16 - b.ex) 4 &&& 18446744073709551614) + 2) 1 = UInt64.ofNat (b.ix + 1) := by
  have h2 := n.ex2; have h0 := n.ex0; have g4 := n.D1; have g5 := n.cw2
  have a : b.va.toNat = b.ex.toNat + 32 * b.ix + 16 := ofN (by omega)
  have a1 : (b.va - 16).toNat = b.ex.toNat + 32 * b.ix := by rw [nt_sub (by show 16 ≤ _; omega), a]; show _ - 16 = _; omega
  have a2 : (b.va - 16 - b.ex).toNat = 32 * b.ix := by rw [nt_sub (by omega), a1]; omega
  have a3 : (sarW (b.va - 16 - b.ex) 4).toNat = 2 * b.ix := by rw [nt_sar (n := 4) (by decide) (by omega), a2]; omega
  have a4 : sarW (b.va - 16 - b.ex) 4 &&& 18446744073709551614 = sarW (b.va - 16 - b.ex) 4 := by
    exact even_mask (by omega)
  refine ⟨a, a2, by rw [a4, a3], u64_eq ?_⟩
  rw [a4, nt_sar1 (by rw [nt_add (by rw [a3]; show _ + 2 < _; omega), a3]; show _ + 2 < _; omega), nt_add (by rw [a3]; show _ + 2 < _; omega), a3, ofN (by omega)]
  show (_ + 2) / 2 = _; omega

theorem le_f {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) (h : b.toNat < a.toNat) : ((CC.cmp a b).eq || (CC.cmp a b).lt) = false := by
  rw [cmp_f (by omega), cmp_ge ha hb (by omega)]; rfl
theorem le_t {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) (h : a.toNat ≤ b.toNat) : ((CC.cmp a b).eq || (CC.cmp a b).lt) = true := by
  rw [cmp_lt' ha hb]
  by_cases e : a.toNat = b.toNat
  · rw [cmp_t e]; rfl
  · rw [decide_eq_true (by omega)]; simp
theorem gt_f {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) (h : a.toNat ≤ b.toNat) : (!(CC.cmp a b).eq && !(CC.cmp a b).lt) = false := by
  rw [← Bool.not_or, le_t ha hb h]; rfl
theorem gt_t {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) (h : b.toNat < a.toNat) : (!(CC.cmp a b).eq && !(CC.cmp a b).lt) = true := by
  rw [← Bool.not_or, le_f ha hb h]; rfl

theorem nt_shl3 {a : UInt64} (h : a.toNat < 2 ^ 60) : (shlW a 3).toNat = 8 * a.toNat := by
  show (a <<< (3 : UInt64)).toNat = _
  rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq]; omega
theorem nt_shl4 {a : UInt64} (h : a.toNat < 2 ^ 59) : (shlW a 4).toNat = 16 * a.toNat := by
  show (a <<< (4 : UInt64)).toNat = _
  rw [UInt64.toNat_shiftLeft, show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftLeft_eq]; omega

/-- The entry the cached index `i` (1 more than the entry's) is for. -/
theorem Nums.slot_ (n : Nums b) {i : UInt64} (h0 : 0 < i.toNat) (h1 : 2 * i.toNat ≤ b.D.toNat) :
    (shlW i 1 - 2).toNat = 2 * (i.toNat - 1) ∧ (shlW (shlW i 1 - 2) 4).toNat = 32 * (i.toNat - 1) ∧ sarW (shlW (shlW i 1 - 2) 4) 4 = shlW i 1 - 2 ∧
      shrW (shlW (shlW i 1 - 2) 4 + b.ex) 1 = b.ek (i.toNat - 1) ∧ (shlW (shlW i 1) 4).toNat = 32 * i.toNat ∧ sarW (shlW (shlW i 1) 4) 4 = shlW i 1 ∧
      (shlW (shlW i 1) 4 - 16).toNat = 32 * i.toNat - 16 := by
  have h2 := n.ex2; have g0 := n.ex0; have g4 := n.D1; have g5 := n.cw2
  have a := nt_shl1 (a := i) (by omega)
  have a1 : (shlW i 1 - 2).toNat = 2 * (i.toNat - 1) := by rw [nt_sub (by show 2 ≤ _; omega), a]; show _ - 2 = _; omega
  have a2 : (shlW (shlW i 1 - 2) 4).toNat = 32 * (i.toNat - 1) := by rw [nt_shl4 (by omega), a1]; omega
  have a5 : (shlW (shlW i 1) 4).toNat = 32 * i.toNat := by rw [nt_shl4 (by omega), a]; omega
  refine ⟨a1, a2, u64_eq (by rw [nt_sar (n := 4) (by decide) (by omega), a2, a1]; omega), u64_eq ?_, a5, u64_eq (by rw [nt_sar (n := 4) (by decide) (by omega), a5, a]; omega), ?_⟩
  · rw [nt_shr1, nt_add (by omega), a2, (n.ea_ (by omega)).2.2]; omega
  · rw [nt_sub (by show 16 ≤ _; omega), a5]; rfl

theorem ll_ok (hw : P.fn wideP = some widePF) (h1 : P.fn extCap = some extCapF) (h2 : P.fn cacheSlot = some cacheSlotF) (h3 : P.fn filter = some filterF) (h4 : P.fn next = some nextF)
    (h5 : P.fn unboundP = some unboundPF) (h6 : P.fn dynbFind = some dynbFindF) : ∀ g S, sumOf ll g = some S → SumOk E P gc (Lb E gc W G p b) g S := by
  refine sumOf_ok ?_
  simp only [ll, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cacheSlot_ok h1 h2, filter_ok h3, next_ok h4, unb_ok hw h5, find_ok h6⟩

/-- What all the ways use. -/
structure LkA (E : Env) (b : Bp) (fs : UInt64) (M : Nat → UInt8) : Prop where
  a1 : (!(CC.test (b.bk ||| 6336) 1).eq) = false
  a2 : addOv b.bk 6336 = false
  a3 : ∀ i : Nat, i < 8 → E.O (shrW (b.bk + 6336) 1 + i.toUInt64) ∧ ¬ CcW fs (shrW (b.bk + 6336) 1 + i.toUInt64)
  a4 : readZ M (shrW (b.bk + 6336) 1) 8 = b.ex
  c1 : (!(CC.test (b.bk ||| 6320) 1).eq) = false
  c2 : addOv b.bk 6320 = false
  c3 : ∀ i : Nat, i < 8 → E.O (shrW (b.bk + 6320) 1 + i.toUInt64) ∧ ¬ CcW fs (shrW (b.bk + 6320) 1 + i.toUInt64)
  c4 : readZ M (shrW (b.bk + 6320) 1) 8 = b.D
  e1 : ∀ i : Nat, i < 2 → E.O (shrW b.ca 1 + i.toUInt64) ∧ ¬ CcW fs (shrW b.ca 1 + i.toUInt64)
  e2 : ∀ i : Nat, i < 2 → E.O (shrW b.ca 1 + i.toUInt64) ∧ ¬ CcW fs (shrW b.ca 1 + i.toUInt64) ∧ (gc = true → ∀ c ∈ cfgWords, 8 ≤ (shrW b.ca 1 + i.toUInt64 - c).toNat)

theorem Bk.lk (k : Bk E gc W G p b fs M) (q : Pre b M) : LkA (gc := gc) E b fs M := by
  obtain ⟨a, a1, a2⟩ := k.num.nums.at_ (d := 6336) (k := 268438624) (by decide) (by decide) (by decide)
  obtain ⟨c, c1, c2⟩ := k.num.nums.at_ (d := 6320) (k := 268438616) (by decide) (by decide) (by decide)
  have a : _ = b.f0 + 268438624 := a
  have c : _ = b.dp := c
  exact ⟨a1, a2, by rw [a]; exact k.exw.rd, by rw [a]; exact k.exw.eq, c1, c2, by rw [c]; exact k.rd k.ins.dp, by rw [c]; exact q.2, k.rd k.ins.ca, k.wr k.ins.ca⟩

/-- One of several ways, found from what is so at the start. -/
theorem _root_.Mvmproof.SumOk.of_some {Λ : Amb} {g : Nat} {S' : Summ}
    (hc : ∀ (ρ : Val) (b : Bases), Λ.Ok ρ b → (∀ c ∈ S'.cs, c.holds ρ E gc b.fs) → ∃ S, SumOk E P gc Λ g S ∧ (S'.n = S.n ∧ S.need ≤ S'.need ∧ S'.na = S.na) ∧ (∀ c ∈ S.cs, c.holds ρ E gc b.fs) ∧ S.res.w ρ = S'.res.w ρ ∧
      ∀ y : UInt64, ¬ CcW b.fs y → S.m.mm ρ y.toNat = S'.m.mm ρ y.toNat) : SumOk E P gc Λ g S' := by
  intro ρ A K z h0 hhd hz' hr k19 r19 Gs hna hM W hcs
  obtain ⟨S, h, ⟨hn, hz, hk⟩, c1, c2, c3⟩ := hc ρ _ Gs hcs
  rw [hn] at hr; rw [hk] at hna
  obtain ⟨s1, K1, a, b, c, d, e⟩ := h ρ A K z h0 hhd (by omega) hr k19 r19 Gs hna hM W c1
  exact ⟨s1, K1, a, b, c.trans c2, d, fun y hy => (e y hy).trans (c3 y hy)⟩

/-- A half-word written back. -/
theorem wr2_self {M : Nat → UInt8} (a : UInt64) (y : Nat) : writeN M a (readZ M a 2) 2 y = M y := by
  simp only [writeN]
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := h
    have e : (UInt64.ofNat y).toNat = y := ofN h2
    have b0 := (M (a + (0 : Nat).toUInt64).toNat).toNat_lt; have b1 := (M (a + (1 : Nat).toUInt64).toNat).toNat_lt
    rw [show a + (0 : Nat).toUInt64 = a from UInt64.add_zero _] at b0
    generalize hd : UInt64.ofNat y - a = d at h1 ⊢
    have ey : UInt64.ofNat y = a + d := by rw [← hd, UInt64.add_comm, UInt64.sub_add_cancel]
    have : d = (0 : Nat).toUInt64 ∨ d = (1 : Nat).toUInt64 := by
      rcases (by omega : d.toNat = 0 ∨ d.toNat = 1) with h | h
      · exact .inl (u64_eq h)
      · exact .inr (u64_eq h)
    have em : M y = M (a + d).toNat := by rw [← ey, e]
    rw [em]
    apply UInt8.toNat_inj.mp
    simp only [readZ, List.range, List.range.loop, List.foldr]
    rcases this with rfl | rfl
    · simp; try omega
    · generalize M (a + (1 : Nat).toUInt64).toNat = B1 at *
      simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; omega
  · rfl

theorem Bk.ent_rd (k : Bk E gc W G p b fs M) {j : Nat} (hj : j < b.D.toNat / 2) : ∀ i : Nat, i < 8 → E.O (b.ek j + i.toUInt64) ∧ ¬ CcW fs (b.ek j + i.toUInt64) := by
  have N := k.num.nums
  have g3 := N.ex1; have g4 := N.D1; have g5 := N.cw2; have g6 := N.ex2
  have h := (N.ea_ (b := b) (j := j) (by omega)).2.2
  exact k.rd fun i hi => k.w2 _ (rg (n := 8) (by omega) (by omega) (by omega) (by decide) i hi)

theorem lookup_ok (hl : ∀ g S, sumOf ll g = some S → SumOk E P gc (Lb E gc W G p b) g S) (h : P.fn dynbLookup = some dynbLookupF) : SumOk E P gc (Lb E gc W G p b) dynbLookup lookupS := by
  have r0 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 2) (fuel := 3000) (or := lo0) (S := lookR0) (by kernel_rfl)
  have r1 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 2) (fuel := 3000) (or := lo1) (S := lookR1) (by kernel_rfl)
  have r4 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 2) (fuel := 3000) (or := lo4) (S := lookR4) (by kernel_rfl)
  have r2 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 2) (fuel := 3000) (or := lo2) (S := lookR2) (by kernel_rfl)
  have r3 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 2) (fuel := 3000) (or := lo3) (S := lookR3) (by kernel_rfl)
  refine SumOk.of_some ?_
  suffices ∀ ρ bs, (Lb E gc W G p b).Ok ρ bs → (∀ c ∈ lookupS.cs, c.holds ρ E gc bs.fs) → (ρ.x 37).1 = b.va → (ρ.x 38).1 = UInt64.ofNat (b.ix + 1) → _ from
    fun ρ bs ok hc => this ρ bs ok hc (ok.X 37 (by decide) (by decide) (by decide)) (ok.X 38 (by decide) (by decide) (by decide))
  b_prep [lookupS]
  intro h37 h38
  obtain ⟨x0, x1, k, q, c, e⟩ := hc
  have N := k.num.nums
  obtain ⟨a1, a2, a3, a4, c1, c2, c3, c4, e1, e2⟩ := k.lk q
  have g0 := N.D0; have g1 := N.D1; have g2 := N.cw2; have g3 := N.ex0; have g4 := N.ex2; have g5 := N.ex1
  have eN := N.N
  have lt := e.lt
  obtain ⟨v1, v2, v3, v4⟩ := N.ix_ lt
  have il := readZ2_lt (ρ.m 0).2 (shrW b.ca 1)
  have T1 : (!(CC.cmp b.va 0).eq) = true := ne0 (by omega)
  have T2 : (!(CC.test (b.va ||| 16) 1).eq) = false := even_bne (or_even (by omega) rfl)
  have T3 : subOv b.va 16 = false := no_subOv (by omega) (by decide)
  have T4 : (!(CC.test ((b.va - 16) ||| b.ex) 1).eq) = false := even_bne (or_even (by rw [nt_sub (by show 16 ≤ _; omega)]; show (_ - 16) % 2 = 0; omega) g3)
  have T5 : subOv (b.va - 16) b.ex = false := no_subOv (by rw [nt_sub (by show 16 ≤ _; omega)]; omega) (by omega)
  have T6 : (CC.test (b.va - 16 - b.ex) 1).eq = true := even_beq (by omega)
  have T7 : (!(CC.test ((sarW (b.va - 16 - b.ex) 4 &&& 18446744073709551614) ||| 2) 1).eq) = false := even_bne (or_even (by omega) rfl)
  have T8 : addOv (sarW (b.va - 16 - b.ex) 4 &&& 18446744073709551614) 2 = false := no_addOv (by rw [v3]; show _ + 2 < _; omega)
  have N1 : (!(CC.test (b.N ||| 32) 1).eq) = false := even_bne (or_even (by omega) rfl)
  have N2 : subOv b.N 32 = false := no_subOv (by omega) (by decide)
  have D1 : (!(CC.test (b.D ||| 2) 1).eq) = false := even_bne (or_even (by omega) rfl)
  have D2 : subOv b.D 2 = false := no_subOv (by omega) (by decide)
  have X1 : (!(CC.cmp b.ex 0).eq) = true := ne0 (by omega)
  have ea := nt_shl1 (a := readZ (ρ.m 0).2 (shrW b.ca 1) 2) (by omega)
  have C1 : (!(CC.test (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 1).eq) = false := even_bne (by omega)
  have M0 : (readZ (ρ.m 0).2 (shrW b.ca 1) 2).toNat < 65535 → (!(CC.cmp (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 131070).eq) = true := fun h => cmp_ne fun e => by
    rw [ea, show (131070 : UInt64).toNat = 131070 from rfl] at e; omega
  by_cases p0 : (readZ (ρ.m 0).2 (shrW b.ca 1) 2).toNat = 0
  · refine ⟨_, r0, ⟨rfl, by decide, rfl⟩, ?_⟩
    have M1 := M0 (by omega)
    have C2 := le_t (a := shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) (b := 0) (by omega) (by decide) (by omega)
    simp only [lookR0, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, x0, x1, a4, c4, v4]
    refine ⟨?_, trivial, fun _ _ => trivial⟩
    repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro
  have C2 := le_f (a := shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) (b := 0) (by omega) (by decide) (by show 0 < _; omega)
  have C3 : (!(CC.test (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1 ||| b.D) 1).eq) = false := even_bne (or_even (by omega) g0)
  by_cases p1 : b.D.toNat < (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1).toNat
  · have C4 := gt_t (by omega) (by omega) p1
    by_cases pm : (readZ (ρ.m 0).2 (shrW b.ca 1) 2).toNat = 65535
    -- the mark: the key looked for in vain is another
    · refine ⟨_, r4, ⟨rfl, by decide, rfl⟩, ?_⟩
      have nm := e.nm (u64_eq pm)
      have M1 : (!(CC.cmp (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 131070).eq) = false := by
        rw [cmp_t (by rw [ea, show (131070 : UInt64).toNat = 131070 from rfl]; omega)]; rfl
      have u : (b.key &&& 126).toNat ≤ 126 := and_le _ _
      have u0 : (b.key &&& 126).toNat % 2 = 0 := and_ev N.k0
      have u3 := nt_shl3 (a := b.key &&& 126) (by omega)
      have f1 := N.f1; have f2 := N.f2; have nb := N.bk
      have U1 : (!(CC.test (b.key ||| 126) 1).eq) = false := even_bne (or_even N.k0 rfl)
      have U2 : (CC.test (b.key &&& 126) 1).eq = true := even_beq u0
      have U3 : (CC.cmp (b.key &&& 126) (b.key &&& 126)).eq = true := cmp_t rfl
      have U4 : sarW (shlW (b.key &&& 126) 3) 3 = b.key &&& 126 := u64_eq (by rw [nt_sar (n := 3) (by decide) (by omega), u3]; omega)
      have u5 : (shlW (b.key &&& 126) 3 + 6400).toNat = 8 * (b.key &&& 126).toNat + 6400 := by rw [nt_add (by rw [u3]; show _ + 6400 < _; omega), u3]; rfl
      have U5 : (!(CC.test (shlW (b.key &&& 126) 3 + 6400 ||| b.bk) 1).eq) = false := even_bne (or_even (by omega) (by omega))
      have U6 : addOv (shlW (b.key &&& 126) 3 + 6400) b.bk = false := no_addOv (by omega)
      have nk : b.nk.toNat = b.f0.toNat + 268438656 + 4 * (b.key &&& 126).toNat := ofN (by omega)
      have U7 : shrW (shlW (b.key &&& 126) 3 + 6400 + b.bk) 1 = b.nk := u64_eq (by rw [nt_shr1, nt_add (by omega), u5, nk]; omega)
      have U8 := k.rd fun i hi => k.w4 _ (rg (a := b.nk) (n := 8) (by omega) (by omega) (by omega) (by decide) i hi)
      have U9 : (!(CC.cmp (readZ (ρ.m 0).2 b.nk 8) b.key).eq) = true := cmp_ne fun q => nm (u64_eq q)
      simp only [lookR4, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
        Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, x0, x1, a4, c4, v4, U4, U7]
      refine ⟨?_, trivial, fun _ _ => trivial⟩
      repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro
    · refine ⟨_, r1, ⟨rfl, by decide, rfl⟩, ?_⟩
      have M1 := M0 (by omega)
      simp only [lookR1, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
        Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, x0, x1, a4, c4, v4]
      refine ⟨?_, trivial, fun _ _ => trivial⟩
      repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro
  have C4 := gt_f (by omega) (by omega) (Nat.le_of_not_lt p1)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := N.slot_ (i := readZ (ρ.m 0).2 (shrW b.ca 1) 2) (by omega) (by omega)
  have jl : (readZ (ρ.m 0).2 (shrW b.ca 1) 2).toNat - 1 < b.D.toNat / 2 := by omega
  have C5 : (!(CC.test (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1 ||| 2) 1).eq) = false := even_bne (or_even (by omega) rfl)
  have C6 : subOv (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 2 = false := no_subOv (by omega) (by decide)
  have C7 : (CC.test (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1 - 2) 1).eq = true := even_beq (by omega)
  have C8 : (CC.cmp (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1 - 2) (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1 - 2)).eq = true := cmp_t rfl
  have C9 : (!(CC.test (shlW (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1 - 2) 4 ||| b.ex) 1).eq) = false := even_bne (or_even (by omega) g3)
  have C10 : addOv (shlW (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1 - 2) 4) b.ex = false := no_addOv (by omega)
  have C11 := k.ent_rd jl
  by_cases p2 : readZ (ρ.m 0).2 (b.ek ((readZ (ρ.m 0).2 (shrW b.ca 1) 2).toNat - 1)) 8 = b.key
  · refine ⟨_, r3, ⟨rfl, by decide, rfl⟩, ?_⟩
    have ix := (e.key _ jl).mp p2
    have K1 : (!(CC.cmp b.key b.key).eq) = false := by rw [cmp_t rfl]; rfl
    have K2 : (CC.test (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 1).eq = true := even_beq (by omega)
    have K3 : (CC.cmp (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1)).eq = true := cmp_t rfl
    have K4 : (!(CC.test (shlW (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 4 ||| 16) 1).eq) = false := even_bne (or_even (by omega) rfl)
    have K5 : subOv (shlW (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 4) 16 = false := no_subOv (by omega) (by decide)
    have K6 : (!(CC.test ((shlW (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 4 - 16) ||| b.ex) 1).eq) = false := even_bne (or_even (by omega) g3)
    have K7 : addOv (shlW (shlW (readZ (ρ.m 0).2 (shrW b.ca 1) 2) 1) 4 - 16) b.ex = false := no_addOv (by omega)
    simp only [lookR3, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, x0, x1, a4, c4, v4, s3, s4, s6, p2]
    refine ⟨?_, u64_eq (by rw [nt_add (by omega), s7, v1]; omega), fun y _ => ?_⟩
    repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro
    have : UInt64.ofNat (b.ix + 1) = readZ (ρ.m 0).2 (shrW b.ca 1) 2 := u64_eq (by rw [ofN (by omega)]; omega)
    rw [this]; exact (wr2_self _ _).symm
  · refine ⟨_, r2, ⟨rfl, by decide, rfl⟩, ?_⟩
    have M1 := M0 (by omega)
    have K1 := cmp_ne fun q => p2 (u64_eq q)
    simp only [lookR2, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.mm, T.ev, ccOf, ccV, Option.map_some,
      Option.some.injEq, chkOv, ite_true, ite_false, Bool.false_eq_true, hI, h25, h26, h27, h28, h29, h31, h33, h37, h38, x0, x1, a4, c4, v4, s3, s4]
    refine ⟨?_, trivial, fun _ _ => trivial⟩
    repeat' first | with_reducible exact True.intro | with_reducible assumption | with_reducible apply And.intro
end
end Mvmproof.Co.Bind
