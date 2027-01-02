import Mvmproof.Proofs.CoBindB
import Mvmproof.Proofs.CoCell

/-!
# `%dynunbind` on a coroutine

It pops the entry: `%dynb-filter-drop` counts the key out (a loop with the stop flag's poll in it, one round here), then `next` and `depth`
go back.  The constants are the ones of the binding: `D` is the depth without the entry.
-/
namespace Mvmproof.Co.Bind
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co

def st4 (m : T) : C := .inv 4 m (.k 0)
def st5 (m : T) : C := .inv 5 m (.k 0)
def topT : T := .add (.x 28) (.k 32)
def depth2S : Summ := { n := 1, res := .add (.x 27) (.k 2), cs := [.eq (.x 0) (.x 25), st0 (.mem 0), st4 (.mem 0)], need := 300 }
def next2S : Summ := { n := 1, res := topT, cs := [.eq (.x 0) (.x 25), st0 (.mem 0), st4 (.mem 0)], need := 300 }
def wideS : Summ := { n := 1, res := .k tWord, cs := [.eq (.x 0) (.x 25), st0 (.mem 0)], need := 300 }
def dropS : Summ := { n := 4, res := .k 0, m := .wr (.mem 0) (.x 32) (.x 34) 1, cs := [.eq (.x 0) (.x 25), .eq (.x 1) (.x 31), .eq (.x 2) (.x 28), .eq (.x 3) topT, st0 (.mem 0), st4 (.mem 0), st5 (.mem 0)], need := 600 }
def unwindS : Summ := { n := 4, res := .k 2, m := .wr (.wr (.wr (.mem 0) (.x 32) (.x 34) 1) (.x 35) (.x 28) 8) (.x 36) (.x 27) 8, cs := [.eq (.x 0) (.x 25), .eq (.x 1) (.x 29), .eq (.x 2) (.x 28), .eq (.x 3) (.x 27), st0 (.mem 0), st4 (.mem 0), st5 (.mem 0)], need := 1200 }
/-- `(%dynunbind key val)`: the entry gone. -/
def dynunbindS : Summ := { unwindS with n := 2, na := 2, res := .x 1, cs := [.eq (.x 0) (.x 29), st0 (.mem 0), st4 (.mem 0), st5 (.mem 0)], need := 1600 }
def dynunbindCS : Summ := { dynunbindS with n := 3, na := 3, need := 2000 }

def wd1 : List (Nat × Summ) := [(wideP, wideS)]
/-- The round, to the poll; from there to the end. -/
def dropA := seg_lit% Sy.run [] (sumOf wd1) filterDropF 3000 0 (Sy.enter filterDropF 4) [false, true, false, false, false, false, false, false, false, false]
def dropB := seg_lit% Sy.run [] (sumOf wd1) filterDropF 3000 110 (syAt filterDropF [] 5) [false, false]
def lu0 : List (Nat × Summ) := [(bblk, bblkS), (depth, depth2S), (next, next2S), (base, baseS), (filter, filterS), (setTop, setTopS), (filterDrop, dropS)]
def lu : List (Nat × Summ) := lu0 ++ [(unwind, unwindS)]
def wide2R : Summ := sym_lit% Sy.summ [] nos widePF 1 3000 [false, false]
def unwindR : Summ := sym_lit% Sy.summ [] (sumOf lu0) unwindF 4 3000 [false, false, true, true, false]
def dynunbindR : Summ := sym_lit% Sy.summ [] (sumOf lu) dynunbindF 2 3000 [true, false, true, true, false, false, false, false]
def dynunbindR2 : Summ := sym_lit% Sy.summ [] (sumOf lu) dynunbindF 2 3000 [true, true, true, false, false, false, false]
def dynunbindCR : Summ := sym_lit% Sy.summ [] (sumOf [(dynunbind, dynunbindS)]) dynunbindCF 3 3000 [false, false, true]
def dynunbindCR2 : Summ := sym_lit% Sy.summ [] (sumOf [(dynunbind, dynunbindS)]) dynunbindCF 3 3000 [false, true]
section
variable {E : Env} {gc : Bool} {W : UInt64 → Prop} {G : Gc} {p : Gp} {b : Bp} {fs : UInt64} {M : Nat → UInt8} {P : Prog}

theorem depth2_ok (h : P.fn depth = some depthF) : SumOk E P gc (Lb E gc W G p b) depth depth2S := by
  refine (SumOk.of_run h (sum := nos) nofun (h := []) (m := 1) (fuel := 3000) (or := [false]) (S := depthR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  b_prep [depthR, depth2S, st4]
  obtain ⟨x0, k, q⟩ := hc
  obtain ⟨a, a1, a2⟩ := k.num.nums.at_ (d := 6320) (k := 268438616) (by decide) (by decide) (by decide)
  have a : _ = b.dp := a
  rw [x0, a]
  exact ⟨⟨a1, a2, k.rd k.ins.dp⟩, q.2.1, fun _ _ => trivial⟩

theorem next2_ok (h : P.fn next = some nextF) : SumOk E P gc (Lb E gc W G p b) next next2S := by
  refine (SumOk.of_run h (sum := nos) nofun (h := []) (m := 1) (fuel := 3000) (or := [false, true]) (S := nextR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  b_prep [nextR, next2S, topT, st4]
  obtain ⟨x0, k, q⟩ := hc
  obtain ⟨a, a1, a2⟩ := k.num.nums.at_ (d := 6304) (k := 268438608) (by decide) (by decide) (by decide)
  have a : _ = b.nx := a
  have n := k.num.nums
  have h1 := n.N; have h2 := n.ex1; have h3 := n.ex2; have h4 := n.D1; have h5 := n.cw2
  rw [x0, a, q.1]
  exact ⟨⟨a1, a2, k.rd k.ins.nx, ne0 (by rw [nt_add (by show _ + 32 < _; omega)]; omega)⟩, rfl, fun _ _ => trivial⟩

theorem wide_ok (h : P.fn wideP = some widePF) : SumOk E P gc (Lb E gc W G p b) wideP wideS := by
  refine (SumOk.of_run h (sum := nos) nofun (h := []) (m := 1) (fuel := 3000) (or := [false, false]) (S := wideR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  b_prep [wideR, wideS]
  obtain ⟨x0, k⟩ := hc
  obtain ⟨c, c1, c2⟩ := k.num.nums.at_ (d := 6368) (k := 268438640) (by decide) (by decide) (by decide)
  have c : _ = b.f0 + 268438640 := c
  have wd := k.co.wide
  rw [k.fs_, k.wfe] at wd
  rw [x0, c, k.fs_, wd.eq]
  exact ⟨⟨c1, c2, wd.rd, by rw [← Bool.not_eq_true']; exact ne0 k.num.wf1⟩, rfl, fun _ _ => trivial⟩

theorem wd1_ok (h : P.fn wideP = some widePF) : ∀ g S, sumOf wd1 g = some S → SumOk E P gc (Lb E gc W G p b) g S := sumOf_ok (by
  simp only [wd1, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact wide_ok h)

/-- Halving what was doubled, less one. -/
theorem less1 {v : UInt64} (h : v.toNat < 254) : shlW (v + 1) 1 = shlW v 1 + 2 ∧ (shlW (v + 1) 1).toNat = 2 * v.toNat + 2 ∧ sarW (shlW (v + 1) 1 - 2) 1 = v := by
  have n1 : (1 : UInt64).toNat = 1 := rfl
  have n2 : (2 : UInt64).toNat = 2 := rfl
  have a : (v + 1).toNat = v.toNat + 1 := nt_add (by omega)
  have e : (shlW (v + 1) 1).toNat = 2 * v.toNat + 2 := by rw [nt_shl1 (by omega), a]; omega
  have c : (shlW (v + 1) 1 - 2).toNat = 2 * v.toNat := by rw [nt_sub (by omega), e]; omega
  exact ⟨u64_eq (by rw [e, nt_add (by rw [nt_shl1 (by omega)]; omega), nt_shl1 (by omega), n2]), e, u64_eq (by rw [nt_sar1 (by omega), c]; omega)⟩

theorem drop_ok (hw : P.fn wideP = some widePF) (hF : P.fn filterDrop = some filterDropF) : SumOk E P gc (Lb E gc W G p b) filterDrop dropS := by
  intro ρ A K z h0 hhd hz hr k19 r19 Gs hna hM CO hcs
  have hI := Gs.I
  have h25 : (ρ.x 25).1 = b.bk := Gs.X 25 (by decide) (by decide) (by decide)
  have h28 : (ρ.x 28).1 = b.N := Gs.X 28 (by decide) (by decide) (by decide)
  have h31 : (ρ.x 31).1 = b.wf := Gs.X 31 (by decide) (by decide) (by decide)
  have h32 : (ρ.x 32).1 = b.fa := Gs.X 32 (by decide) (by decide) (by decide)
  have h34 : (ρ.x 34).1 = b.v := Gs.X 34 (by decide) (by decide) (by decide)
  simp only [dropS, topT, st0, st4, st5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, T.mm, hI, h25, h28, h31] at hcs
  obtain ⟨x0, x1, x2, x3, k, q, c⟩ := hcs
  have k : Bk E gc W G p b A.sb.fs (ρ.m 0).2 := k
  have q : Post b (ρ.m 0).2 := q
  have c : readZ (ρ.m 0).2 b.fa 1 = b.v + 1 := c
  obtain ⟨f, f1, f2, f3⟩ := k.num.nums.fa_
  obtain ⟨l1, l2, l3⟩ := less1 k.num.v1
  have n := k.num.nums
  have v1 := k.num.v1
  have nN := n.N; have g2 := n.ex0; have g3 := n.ex2; have g4 := n.D1; have g5 := n.cw2; have g1 := n.D0
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have e32 : (b.N + 32).toNat = b.N.toNat + 32 := nt_add (by omega)
  have q3 := q.2.2
  have aw := n.away
  have H0 := Rep1.enter (F := filterDropF) (m := 4) (by decide) h0 hr k19 r19 hna hM
  obtain ⟨A1, K1, R1, F1, r1⟩ := seg_goes (z := z) (gc := gc) (E := E) hF (wd1_ok hw) Gs CO H0 (r := dropA) (pc := 0) (fuel := 3000) (or := [false, true, false, false, false, false, false, false, false, false]) (by kernel_rfl)
      (by show 508 ≤ z; exact Nat.le_trans (by decide) hz) (by
        simp only [dropA, st0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, T.mm, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true, chkOv, hI, h25]
        rw [x0, x1, x2, x3, q3, f, c]
        exact ⟨rfl, k, even_bne (or_even (by omega) (by omega)), cmp_lt (by omega) (by omega) (by omega), k.rd k.ins.e1, f1, f2, f3, k.rd k.ins.fa, even_bne (by omega),
          cmp_nle (by omega) (by decide) (by show 0 < _; omega), even_bne (by omega), by rw [cmp_lt (by omega) (by decide) (by show _ < 510; omega)]; rfl, even_bne (or_even (by omega) rfl), no_subOv (by omega) (by decide), k.wr k.ins.fa,
          even_bne (or_even (by omega) rfl), no_addOv (by omega)⟩)
  have sb1 : A1.sb = A.sb := R1.sb
  have k' := k.put k.ins.fa (by decide) b.v
  have stop := k'.g.tab.2
  -- the memory after the round
  have mm : ∀ y : UInt64, ¬ CcW A.sb.fs y → A1.s.mem y.toNat = writeN (ρ.m 0).2 b.fa b.v 1 y.toNat := fun y hy => by
    rw [R1.m y hy]
    simp only [dropA, T.mm, T.ev]
    rw [x1, x2, q3, f, c, l3]
  let A2 : Act := { A1 with s := A1.s.clobber }
  let x : Nat → UInt64 := fun i => if i = 0 then b.bk else if i = 1 then b.wf else if i = 2 then b.N + 32 else if i = 3 then b.N + 32 else if i = 4 then tWord else if i = 17 then (ρ.x 17).1 else (ρ.x 18).1
  have CO2 : ∀ y, CcW A2.sb.fs y → E.O y := by show ∀ y, CcW A1.sb.fs y → _; rw [sb1]; exact CO
  have H2 : Rep1 (Λv (Lb E gc W G p b) A2.sb x (writeN (ρ.m 0).2 b.fa b.v 1)) A2 filterDropF.n (syAt filterDropF [] 5) A2 K1 :=
    Rep1.mid (List.length_eq_zero_iff.mp (R1.st.len.trans rfl)) (fun _ h => nomatch h) ⟨R1.r 17 _ rfl, R1.r 18 _ rfl, R1.r 19 _ rfl⟩ (fun i hi => by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact (R1.sl 0 (.x 0) rfl).trans (congrArg some x0)
      · exact (R1.sl 1 (.x 1) rfl).trans (congrArg some x1)
      · exact (R1.sl 2 (.add (.x 2) (.k 32)) rfl).trans (congrArg some (by show (ρ.x 2).1 + 32 = _; rw [x2]; rfl))
      · exact (R1.sl 3 (.x 3) rfl).trans (congrArg some x3)
      · exact R1.sl 4 (.k tWord) rfl) (fun y hy => mm y (by rw [← sb1]; exact hy))
  obtain ⟨A3, K3, R3, F3, r3⟩ := seg_goes (z := z) (gc := gc) (E := E) hF (wd1_ok hw) Λv.ok CO2 H2 (r := dropB) (pc := 110) (fuel := 3000) (or := [false, false]) (by kernel_rfl)
      (by show 208 ≤ z; exact Nat.le_trans (by decide) hz) (by
        simp only [dropB, Λv, x, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, ite_false, Bool.false_eq_true,
          Nat.reduceLT, Nat.reduceEqDiff]
        exact ⟨even_bne (or_even (by omega) (by omega)), cmp_ge (by omega) (by omega) (Nat.le_refl _)⟩)
  have sb3 : A3.sb = A.sb := R3.sb.trans sb1
  have w3 : A3.w = A.w := R3.w.trans R1.w
  refine ⟨_, _, r1 _ (.yieldH hF F1 (by kernel_rfl) ?_ (fun i hi => (stop.rd i hi).1) (r3 _ (by
      have := Runs.ret (E := E) (P := P) (gc := gc) (pc := 22) (K := K3) hF F3 (by kernel_rfl) (by rw [R3.hd, R3.hd0]; show A1.hd = A1.hd0; rw [R1.hd, R1.hd0]; exact hhd)
      rwa [sb3, w3] at this))), (R3.r 16 _ rfl).1, (R3.r 16 _ rfl).2, ?_, fun y hy => ?_⟩
  · rw [← readZ_8, ← stop.eq]
    exact readZ_congr fun i hi => mm _ (stop.rd i hi).2
  · rintro v (rfl | rfl | rfl)
    · exact ⟨(R3.r 17 _ rfl).1, (R3.r 17 _ rfl).2.trans (hr 17 (by simp)).2.symm⟩
    · exact ⟨(R3.r 18 _ rfl).1, (R3.r 18 _ rfl).2.trans (hr 18 (by simp)).2.symm⟩
    · exact ⟨(R3.r 19 _ rfl).1, (R3.r 19 _ rfl).2.trans r19.symm⟩
  · rw [R3.m y (by rw [show A2.sb = A.sb from sb1]; exact hy)]
    simp only [dropB, dropS, Λv, T.mm, T.ev, h32, h34]

/-- The memory after the counter, and after `next` and `depth`. -/
def u1 (b : Bp) (M : Nat → UInt8) : Nat → UInt8 := writeN M b.fa b.v 1
def u2 (b : Bp) (M : Nat → UInt8) : Nat → UInt8 := writeN (writeN (u1 b M) b.nx b.N 8) b.dp b.D 8
theorem Bk.u1 (h : Bk E gc W G p b fs M) : Bk E gc W G p b fs (u1 b M) := h.put h.ins.fa (by decide) _
theorem Bk.u2 (h : Bk E gc W G p b fs M) : Bk E gc W G p b fs (u2 b M) := (h.u1.put h.ins.nx (by decide) _).put h.ins.dp (by decide) _
theorem Bk.post1 (h : Bk E gc W G p b fs M) (q : Post b M) : Post b (Bind.u1 b M) := by
  have n := h.num.nums
  have a := n.away
  obtain ⟨⟨f1, f2, ex0, ex1, ex2, cw0, cw2, wf0, wf1, wf2, D0, D1, k0, k1, v1, s1, s2, s3⟩, nN, nbk, a0, a1, c0, c1, nfa, nca, nnx, ndp⟩ := n
  obtain ⟨e1, e2, e3⟩ := a
  unfold Post Bind.u1
  rw [rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide)]
  exact q
/-- After it, the stack is as before the binding. -/
theorem Bk.undone (h : Bk E gc W G p b fs M) : Pre b (Bind.u2 b M) ∧ Cnt b (Bind.u2 b M) := by
  have n := h.num.nums
  obtain ⟨⟨f1, f2, ex0, ex1, ex2, cw0, cw2, wf0, wf1, wf2, D0, D1, k0, k1, v1, s1, s2, s3⟩, nN, nbk, a0, a1, c0, c1, nfa, nca, nnx, ndp⟩ := n
  unfold Pre Cnt Bind.u2 Bind.u1
  refine ⟨⟨?_, rd_same _ _⟩, ?_⟩
  · rw [rd_away (by omega) (by omega) (by omega) (by decide), rd_same]
  · rw [rd_away (by omega) (by omega) (by omega) (by decide), rd_away (by omega) (by omega) (by omega) (by decide), rd_byte _ (by omega)]

/-- An entry down, and back. -/
theorem Nums.back (n : Nums b) : (!(CC.test ((b.D + 2) ||| 2) 1).eq) = false ∧ subOv (b.D + 2) 2 = false ∧ b.D + 2 - 2 = b.D ∧ (!(CC.test (b.D + 2) 1).eq) = false ∧
    ((CC.cmp (b.D + 2) 0).eq || (CC.cmp (b.D + 2) 0).lt) = false ∧ (!(CC.test ((b.N + 32) ||| 32) 1).eq) = false ∧ subOv (b.N + 32) 32 = false ∧ b.N + 32 - 32 = b.N ∧
    (!(CC.test (b.N ||| b.ex) 1).eq) = false ∧ (CC.cmp b.N b.ex).lt = false := by
  obtain ⟨⟨f1, f2, ex0, ex1, ex2, cw0, cw2, wf0, wf1, wf2, D0, D1, k0, k1, v1, s1, s2, s3⟩, nN, nbk, a0, a1, c0, c1, nfa, nca, nnx, ndp⟩ := n
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have n2 : (2 : UInt64).toNat = 2 := rfl
  have d : (b.D + 2).toNat = b.D.toNat + 2 := nt_add (by omega)
  have e : (b.N + 32).toNat = b.N.toNat + 32 := nt_add (by omega)
  exact ⟨even_bne (or_even (by omega) rfl), no_subOv (by omega) (by decide), UInt64.add_sub_cancel _ _, even_bne (by omega), cmp_nle (by omega) (by decide) (by show 0 < _; omega),
    even_bne (or_even (by omega) rfl), no_subOv (by omega) (by decide), UInt64.add_sub_cancel _ _, even_bne (or_even (by omega) (by omega)), cmp_ge (by omega) (by omega) (by omega)⟩

/-- The helpers' summaries without `%dynb-unwind`'s own. -/
theorem lu_ok (hw : P.fn wideP = some widePF) (hP : ∀ x ∈ [(block, blockF), (bblk, bblkF), (depth, depthF), (next, nextF), (base, baseF), (filter, filterF), (setTop, setTopF), (filterDrop, filterDropF)], P.fn x.1 = some x.2) :
    ∀ g S, sumOf lu0 g = some S → SumOk E P gc (Lb E gc W G p b) g S := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hP
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hP
  refine sumOf_ok ?_
  simp only [lu0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨bblk_ok h1 h2, depth2_ok h3, next2_ok h4, base_ok h5, filter_ok h6, setTop_ok h7, drop_ok hw h8⟩

theorem unwind_ok (hw : P.fn wideP = some widePF) (hP : ∀ x ∈ [(block, blockF), (bblk, bblkF), (depth, depthF), (next, nextF), (base, baseF), (filter, filterF), (setTop, setTopF), (filterDrop, filterDropF)], P.fn x.1 = some x.2)
    (h : P.fn unwind = some unwindF) : SumOk E P gc (Lb E gc W G p b) unwind unwindS := by
  refine (SumOk.of_run h (lu_ok hw hP) (h := []) (m := 4) (fuel := 3000) (or := [false, false, true, true, false]) (S := unwindR) (by kernel_rfl)).of_eq rfl (by decide) ?_
  b_prep [unwindR, unwindS, st4, st5]
  obtain ⟨x0, x1, x2, x3, k, q, c⟩ := hc
  have k : Bk E gc W G p b fs (ρ.m 0).2 := k
  have q : Post b (ρ.m 0).2 := q
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := k.num.nums.back
  rw [x0, x1, x2, q.2.2, d3]
  exact ⟨⟨rfl, k, d9, by rw [d10], k.rd k.ins.e1, cmp_t rfl, rfl, k, ne0 k.num.wf1, rfl, k, q, rfl, trivial, rfl, trivial, k, q, c, rfl, k.u1, k.post1 q, d1, d2, rfl, k.u1⟩, trivial, fun _ _ => rfl⟩

theorem lu2_ok (hw : P.fn wideP = some widePF) (hP : ∀ x ∈ [(block, blockF), (bblk, bblkF), (depth, depthF), (next, nextF), (base, baseF), (filter, filterF), (setTop, setTopF), (filterDrop, filterDropF)], P.fn x.1 = some x.2)
    (h : P.fn unwind = some unwindF) : ∀ g S, sumOf lu g = some S → SumOk E P gc (Lb E gc W G p b) g S := by
  have h0 := unwind_ok (E := E) (gc := gc) (W := W) (G := G) (p := p) (b := b) hw hP h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hP
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hP
  refine sumOf_ok ?_
  simp only [lu, lu0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨bblk_ok h1 h2, depth2_ok h3, next2_ok h4, base_ok h5, filter_ok h6, setTop_ok h7, drop_ok hw h8, h0⟩

theorem dynunbind_ok (hl : ∀ g S, sumOf lu g = some S → SumOk E P gc (Lb E gc W G p b) g S) (h : P.fn dynunbind = some dynunbindF) : SumOk E P gc (Lb E gc W G p b) dynunbind dynunbindS := by
  have r1 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 2) (fuel := 3000) (or := [true, false, true, true, false, false, false, false]) (S := dynunbindR) (by kernel_rfl)
  have r2 := SumOk.of_run (E := E) (gc := gc) h hl (h := []) (m := 2) (fuel := 3000) (or := [true, true, true, false, false, false, false]) (S := dynunbindR2) (by kernel_rfl)
  refine SumOk.cases (fun ρ b => (CC.cmp (shlW (readZ (ρ.m 0).2 (b.fs + 268438576) 4) 1) 0).eq = false) r2 r1 ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ?_ ?_
  · intro ρ b' ok h0; revert ρ b' ok h0
    suffices ∀ ρ b', (Lb E gc W G p b).Ok ρ b' → (∀ c ∈ dynunbindS.cs, c.holds ρ E gc b'.fs) → (CC.cmp (shlW (readZ (ρ.m 0).2 (b'.fs + 268438576) 4) 1) 0).eq = false → _ from fun ρ b' ok h0 hc => this ρ b' ok hc h0
    b_prep [dynunbindR2, dynunbindS, unwindS, st4, st5]
    intro h0
    obtain ⟨x0, k, q, c⟩ := hc
    obtain ⟨a1, a2, a3⟩ := k.g.armed
    obtain ⟨s1, s2, s3, s4⟩ := k.co.self.half
    have nk := k.num.nums.bk
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := k.num.nums.back
    exact ⟨⟨a1, by rw [a3]; rfl, s1, by rw [h0]; rfl, k, ne0 (by omega), trivial, k, q, d4, d5, trivial, k, q, d6, d7, d1, d2, trivial, x0, d8, d3, k, q, c⟩, trivial, fun _ _ => trivial⟩
  · intro ρ b' ok h0; revert ρ b' ok h0
    suffices ∀ ρ b', (Lb E gc W G p b).Ok ρ b' → (∀ c ∈ dynunbindS.cs, c.holds ρ E gc b'.fs) → ¬ (CC.cmp (shlW (readZ (ρ.m 0).2 (b'.fs + 268438576) 4) 1) 0).eq = false → _ from fun ρ b' ok h0 hc => this ρ b' ok hc h0
    b_prep [dynunbindR, dynunbindS, unwindS, st4, st5]
    intro h0
    obtain ⟨x0, k, q, c⟩ := hc
    obtain ⟨a1, a2, a3⟩ := k.g.armed
    obtain ⟨s1, s2, s3, s4⟩ := self_hi k.co ((Bool.not_eq_false _).mp h0)
    have nk := k.num.nums.bk
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := k.num.nums.back
    exact ⟨⟨a1, by rw [a3]; rfl, s1, s2, s3, s4, k, ne0 (by omega), trivial, k, q, d4, d5, trivial, k, q, d6, d7, d1, d2, trivial, x0, d8, d3, k, q, c⟩, trivial, fun _ _ => trivial⟩

/-- `(%dynunbind-c key val slot)`. -/
theorem dynunbindC_ok (h1 : SumOk E P gc (Lb E gc W G p b) dynunbind dynunbindS) (h : P.fn dynunbindC = some dynunbindCF) : SumOk E P gc (Lb E gc W G p b) dynunbindC dynunbindCS := by
  have hs : ∀ g S, sumOf [(dynunbind, dynunbindS)] g = some S → SumOk E P gc (Lb E gc W G p b) g S := sumOf_ok (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact h1)
  have r1 := SumOk.of_run (E := E) (gc := gc) h hs (h := []) (m := 3) (fuel := 3000) (or := [false, false, true]) (S := dynunbindCR) (by kernel_rfl)
  have r2 := SumOk.of_run (E := E) (gc := gc) h hs (h := []) (m := 3) (fuel := 3000) (or := [false, true]) (S := dynunbindCR2) (by kernel_rfl)
  refine SumOk.cases (fun ρ b => (CC.cmp (shlW (readZ (ρ.m 0).2 (b.fs + 268438576) 4) 1) 0).eq = false) r2 r1 ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ?_ ?_
  · intro ρ b' ok h0; revert ρ b' ok h0
    suffices ∀ ρ b', (Lb E gc W G p b).Ok ρ b' → (∀ c ∈ dynunbindCS.cs, c.holds ρ E gc b'.fs) → (CC.cmp (shlW (readZ (ρ.m 0).2 (b'.fs + 268438576) 4) 1) 0).eq = false → _ from fun ρ b' ok h0 hc => this ρ b' ok hc h0
    b_prep [dynunbindCR2, dynunbindCS, dynunbindS, unwindS, st4, st5]
    intro h0
    obtain ⟨x0, k, q, c⟩ := hc
    obtain ⟨a1, a2, a3⟩ := k.g.armed
    obtain ⟨s1, s2, s3, s4⟩ := k.co.self.half
    exact ⟨⟨a1, a3, s1, by rw [h0]; rfl, x0, k, q, c⟩, trivial, fun _ _ => trivial⟩
  · intro ρ b' ok h0; revert ρ b' ok h0
    suffices ∀ ρ b', (Lb E gc W G p b).Ok ρ b' → (∀ c ∈ dynunbindCS.cs, c.holds ρ E gc b'.fs) → ¬ (CC.cmp (shlW (readZ (ρ.m 0).2 (b'.fs + 268438576) 4) 1) 0).eq = false → _ from fun ρ b' ok h0 hc => this ρ b' ok hc h0
    b_prep [dynunbindCR, dynunbindCS, dynunbindS, unwindS, st4, st5]
    intro h0
    obtain ⟨x0, k, q, c⟩ := hc
    obtain ⟨a1, a2, a3⟩ := k.g.armed
    obtain ⟨s1, s2, s3, s4⟩ := self_hi k.co ((Bool.not_eq_false _).mp h0)
    exact ⟨⟨a1, a3, s1, s2, s3, s4, x0, k, q, c⟩, trivial, fun _ _ => trivial⟩
end
end Mvmproof.Co.Bind
