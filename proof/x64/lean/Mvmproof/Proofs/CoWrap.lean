import Mvmproof.Proofs.CoRun
import Mvmproof.Proofs.CoFn

/-!
# `%co-run`'s function when it is generic, or the interpreter's

`%co-run` calls `%funcall-gf-1` with a generic function and `%funcall-ic-1` with a closure the interpreter made.  `gf_ok` and `ic_ok`: these do what is asked of the user's function if what they call does,
`%gf-dispatch-1g` with the function, its name and the value, `%call-interp-closure` with the closure and a list of the value.
-/
namespace Mvmproof.Co.Entry
variable [Gca]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Progv Mvmproof.Co.Catch

/-- `(%gf-dispatch-1g f name x)`, `(%call-interp-closure f args)`. -/
def gfDispatch : Nat := 2508
def callInterp : Nat := 8623
def wS := sumOf [(Symb.gfP, Symb.gfPS), (Symb.gfName, Symb.gfNameS)]
def wI := sumOf [(Symb.icP, Symb.icPS)]
def gr1 : Run := seg_lit% Sy.run [] wS Symb.gf1F 3000 0 (Sy.enter Symb.gf1F 2) []
def ir1 : Run := seg_lit% Sy.run [] wI Symb.ic1F 3000 0 (Sy.enter Symb.ic1F 2) []
def Kr (t : Run) (pc : Nat) : Prop := t.1 = pc ∧ t.2.1.m = .mem 0 ∧ t.2.2.2 ≤ 1000 ∧ Catch.Kp t
instance : Decidable (Kr t pc) := by unfold Kr; infer_instance
theorem gr1_ : Kr gr1 28 ∧ gr1.2.1.st = [] ∧ gr gr1.2.1.r 0 = some (.x 0) ∧ gr gr1.2.1.r 1 = some (.ld (.mem 0) (.add (.x 0) (.k 15)) 8) ∧ gr gr1.2.1.r 2 = some (.x 1) ∧ gr1.2.1.na = some (.k 3) ∧
    gr1.2.2.1 = Symb.gfPS.cs ++ Symb.gfNameS.cs := by decide +kernel
theorem ir1_ : Kr ir1 23 ∧ ir1.2.1.st = [some (.x 0)] ∧ gr ir1.2.1.r 1 = some (.k nilWord) ∧ gr ir1.2.1.r 4 = some (.x 1) ∧ ir1.2.2.1 = Symb.icPS.cs := by decide +kernel
def ir2 : Run := seg_lit% Sy.run [] (sumOf []) Symb.ic1F 2 25 (syG 8 [(1, .x 1)] 0 1) []
theorem ir2_ : Kr ir2 27 ∧ ir2.2.1.st = [] ∧ gr ir2.2.1.r 0 = some (.x 400) ∧ gr ir2.2.1.r 1 = some (.x 1) ∧ ir2.2.1.na = some (.k 2) ∧ ir2.2.2.1 = [] := by decide +kernel

set_option linter.unusedSectionVars false
section
variable {ι : Type} [DecidableEq ι] {S : Sys ι} {P : Prog} {main j : ι} {z z' h : Nat} {c : Bc} {κ : Nat → Ans} {s : Stt} {A A1 : Act} {K K1 : Nat → Bool} {F : Fn} {f g pc : Nat}

/-- What a callee does, called last by `f`, `f` does. -/
theorem Fin1.last (hF : P.fn f = some F) (st : A1.stack = []) (ft : Fits F.n 0 z') (i0 : F.body[pc]? = some (.call g)) (i1 : F.body[pc + 1]? = some (.skip true)) (i2 : F.body[pc + 1 + 1]? = some .ret) (hd : A1.hd = A1.hd0)
    (r : ∀ R, Runs (S.Y.env j κ) P S.gc f pc z' A1 K1 R → Runs (S.Y.env j κ) P S.gc f 0 z' A K R) (hg : Fin1 S P main j z (down F.n 0 z') h c κ s g (A1.sub F.n) (fun v => K1 v || spilled v)) : Fin1 S P main j z z' h c κ s f A K := by
  have l : A1.stack.length = 0 := by rw [st]; rfl
  have ft1 : Fits F.n A1.stack.length z' := by rw [l]; exact ft
  rcases hg with ⟨R, q1, q2, q3, q4⟩ | ⟨e, ρ, s5, K5, w5, hT, q1, q2, q3, q4, past⟩ | ⟨e, ρ, s5, K5, B, KB, w5, hT, q1, q2, q3, past, tk⟩
  · exact .inl ⟨R, r _ (.callX hF ft1 i0 (by rw [l]; exact q1) q2), q2, q3, q4⟩
  · have ft2 : Fits F.n ((A1.mv ρ).back s5 (S.sb j) w5).stack.length z' := by show Fits F.n (A1.stack.map _).length z'; rw [List.length_map]; exact ft1
    refine .inr (.inl ⟨e, ρ, ((A1.mv ρ).back s5 (S.sb j) w5).s, kBack K1 K5, w5, hT, r _ (.callG (R := .ret _ _ _ _) hF ft1 i0 (by rw [l]; exact q1) (.skip hF ft2 i1 (.ret hF ft2 i2 hd))), fun v hv => ?_, q3, q4, past⟩)
    rcases hv with rfl | rfl | rfl | rfl
    · exact q2 16 (by simp)
    · exact q2 17 (by simp)
    · exact q2 18 (by simp)
    · exact q2 19 (by simp)
  · exact .inr (.inr ⟨e, ρ, s5, K5, A1.mv ρ, K1, w5, hT, r _ (.callGT hF ft1 i0 (by rw [l]; exact q1)), q2, q3, past, tk⟩)

/-- How a callee is entered from a function so entered. -/
theorem AtU.sub {d m k n n' N : Nat} {ar ar' : List UInt64} {ce : Option UInt64} {Z : UInt64 → Prop} {sg : Nat → UInt64} {va vl : UInt64} (a : AtU S j z d c κ s ar n ce Z A K) (sm : Same A A1) (f1 : Fr A1 K1 k m sg va vl)
    (hn : n' ≤ 4) (r : ∀ i, i < n' → K1 i = false ∧ A1.s.reg i = ar'.getD i nilWord) (na : readZ A1.s.mem (S.Y.fs j + nargsA) 4 = UInt64.ofNat ar'.length) (G : Got S j c κ s Z A1.s.mem va vl) :
    AtU S j z d c κ s ar' n' none Z (A1.sub N) (fun v => K1 v || spilled v) where
  good := a.good
  ent := a.ent
  inn := a.inn
  al := a.al
  sp := a.sp
  sp0 := a.sp0
  st := rfl
  r := fun i hi => ⟨by
    show (K1 i || spilled i) = false
    rw [(r i hi).1]
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals rfl, (r i hi).2⟩
  r17 := by show (K1 17 || spilled 17) = false; rw [f1.r17.1]; rfl
  r18 := by show (K1 18 || spilled 18) = false; rw [f1.r18.1]; rfl
  r19 := ⟨by show (K1 19 || spilled 19) = false; rw [f1.r19.1]; rfl, f1.r19.2⟩
  na := na
  cenv := fun _ h => nomatch h
  sb := sm.sb.trans a.sb
  w := sm.w.trans a.w
  hd := sm.hd.trans a.hd
  hd0 := sm.hd.trans a.hd
  got := by
    show Got S j c κ s Z A1.s.mem (A1.s.reg 17) (A1.s.reg 18)
    rw [f1.r17.2, f1.r18.2]; exact G

/-- `w` is a generic function with the name `nm`: a vector whose first word is the image's mark for one. -/
def GfObj (E : Env) (W : UInt64 → Prop) (G : Gc) (fs : UInt64) (M : Nat → UInt8) (w nm : UInt64) : Prop :=
  isObj w nilWord = true ∧ w &&& 15 = 9 ∧ ∃ hd cp mk, Wd E W fs M (w - 9) 8 hd ∧ hd &&& 255 = 50 ∧ 2 ≤ hd.toNat / 256 ∧ Wd E W fs M (w + 7) 8 mk ∧ Wd E W fs M (w + 15) 8 nm ∧
    Wd E W fs M Symb.cvA 8 cp ∧ cp.toNat % 2 = 1 ∧ Wd E W fs M (cp + 175) 8 mk ∧ mk ≠ 0
/-- `w` is a closure the interpreter made: a cons whose first word is its mark. -/
def IcObj (E : Env) (W : UInt64 → Prop) (G : Gc) (fs : UInt64) (M : Nat → UInt8) (w : UInt64) : Prop :=
  w ≠ nilWord ∧ w &&& 15 = 1 ∧ ∃ cp mk, Wd E W fs M (w - 1) 8 mk ∧ Wd E W fs M Symb.cvA 8 cp ∧ cp.toNat % 2 = 1 ∧ Wd E W fs M (cp + 3304 + 7) 8 mk ∧ mk ≠ 0

theorem odd_f {a : UInt64} (h : a.toNat % 2 = 1) : (CC.test a 1).eq = false := by rw [test1]; simp [h]

/-- **`%funcall-gf-1`.** -/
theorem gf_ok {w nm v : UInt64} {Z : UInt64 → Prop} (hS : S.Ok) (zh : Zok S (Zh c S.h0 S.h1)) (md : (S.gp j).md = 2) (hF : P.fn funcallGF = some Symb.gf1F) (h1 : P.fn Symb.gfP = some Symb.gfPF) (h2 : P.fn Symb.gfName = some Symb.gfNameF)
    (hz : 1000 ≤ z') (ob : GfObj (S.Y.env j κ) (fun y => Mv S c s y ∨ Z y) S.G (S.Y.fs j) s.mem w nm) (ok : UserOk S P main j z (down 8 0 z') h c κ s gfDispatch [w, nm, v] 3 none Z) :
    UserOk S P main j z z' h c κ s funcallGF [w, v] 4 none Z := by
  intro A K a
  have fsb : A.sb.fs = S.Y.fs j := by rw [a.sb]; rfl
  have cx := a.got.bs.cx md a.got.runs
  have mv := a.got.mv
  obtain ⟨o, tg, hd, cp, mk, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := ob
  have w1 := w1.keep mv; have w4 := w4.keep mv; have w5 := w5.keep mv; have w6 := w6.keep mv; have w8 := w8.keep mv
  have x0 : A.s.reg 0 = w := (a.r 0 (by decide)).2
  have x1 : A.s.reg 1 = v := (a.r 1 (by decide)).2
  have c0 : readZ A.s.mem 268439472 8 = cp := w6.eq
  have ln : (!(CC.cmp 2 (shlW (shrW hd 8) 1)).lt) = false := by
    have b := toNat_lt64 hd
    have e : (shrW hd 8).toNat = hd.toNat / 256 := nt_shr (by decide)
    have e2 := nt_shl1 (a := shrW hd 8) (by omega)
    rw [cmp_lt (by decide) (by omega) (by show 2 < _; omega)]; rfl
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, b2, b3, b4, b5, b6⟩ := gr1_
  obtain ⟨A1, K1, f1, sm1, ft, m1, r1, g1, n1⟩ := seg_G (E := S.Y.env j κ) (gc := S.gc) (z := z') (Λ := Lp fun _ => 0) (k' := 0) (m' := 0) (sg' := fun _ => 0) (va := A.s.reg 17) (vl := A.s.reg 18) (sum := wS) hF (sumOf_ok (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨Symb.gfP_ok h1, Symb.gfName_ok h2⟩)) (by rw [fsb]; exact cx.cc) (Rep1.enter (F := Symb.gf1F) (m := 2) (by decide) a.st (fun i hi => by
      rcases hi with hi | rfl | rfl
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact ⟨(a.r 0 (by decide)).1, rfl⟩
        · exact ⟨(a.r 1 (by decide)).1, rfl⟩
      · exact ⟨a.r17, rfl⟩
      · exact ⟨a.r18, rfl⟩) a.r19.1 a.r19.2 (k := 2) (by rw [fsb]; exact a.na) fun _ _ => rfl) rfl rfl (t := gr1) (fuel := 3000) (pc := 0) (or := []) (by kernel_rfl) (by omega) a4 a5 a6 (by
      rw [b6]
      simp only [Symb.gfPS, Symb.gfNameS, Symb.hd0, Symb.mk1, Symb.cvA, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq,
        ite_true, ite_false, Bool.false_eq_true, show ((rv (Lp fun _ => 0) A).x 0).1 = w from x0, show ((rv (Lp fun _ => 0) A).m 0).2 = A.s.mem from rfl, w1.eq, w4.eq, c0, w8.eq]
      rw [fsb]
      exact ⟨tg, w1.rd, o, w2, ln, w4.rd, w6.rd, odd_f w7, w8.rd, by rw [CC.cmp_eq]; simp [w9], by rw [CC.cmp_eq]; simp, tg, w1.rd, o, w2, ln, w5.rd⟩) (fun i hi => absurd hi (Nat.not_lt_zero _)) ⟨[], b1, rfl⟩
  rw [a1] at r1
  rw [fsb] at m1 n1
  have m1 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A1.s.mem y.toNat = A.s.mem y.toNat := fun y hy => (m1 y hy).trans (by rw [a2]; rfl)
  refine Fin1.last hF f1.st ft (by rfl) (by rfl) (by rfl) (sm1.hd.trans (a.hd.trans (a.hd0.symm.trans sm1.hd0.symm))) r1 (ok _ _ (a.sub sm1 f1 (by decide) (fun i hi => ?_) (n1 _ b5) (a.got.cc hS zh m1)))
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact ⟨(g1 0 _ b2).1, (g1 0 _ b2).2.trans x0⟩
  · exact ⟨(g1 1 _ b3).1, (g1 1 _ b3).2.trans (by show readZ A.s.mem (A.s.reg 0 + 15) 8 = _; rw [x0]; exact w5.eq)⟩
  · exact ⟨(g1 2 _ b4).1, (g1 2 _ b4).2.trans x1⟩

/-- **What is asked of `%call-interp-closure`**, called with the closure `w` and `l`, a new list of the one value `v`. -/
def IcUser (S : Sys ι) (P : Prog) (main j : ι) (z z' h : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (w v : UInt64) (Z : UInt64 → Prop) : Prop :=
  ∀ A K l, AtU S j z (h + 3) c κ s [w, l] 2 none Z A K → l.toNat % 16 = 1 → (s.reg 12).toNat < l.toNat → l.toNat + 15 ≤ S.h1 → readZ A.s.mem (l - 1) 8 = v → readZ A.s.mem (l + 7) 8 = nilWord →
    Fin1 S P main j z z' h c κ s callInterp A K

/-- **`%funcall-ic-1`.** -/
theorem ic_ok {w v : UInt64} {Z : UInt64 → Prop} (hS : S.Ok) (zh : Zok S (Zh c S.h0 S.h1)) (dis : ∀ y, S.Hp y → ¬ Zb keys c y) (md : (S.gp j).md = 2) (h0 : S.h0 ≤ (s.reg 12).toNat) (hF : P.fn funcallIC = some Symb.ic1F)
    (h1 : P.fn Symb.icP = some Symb.icPF) (hz : 1000 ≤ z') (ob : IcObj (S.Y.env j κ) (fun y => Mv S c s y ∨ Z y) S.G (S.Y.fs j) s.mem w) (ok : IcUser S P main j z (down 8 0 z') h c κ s w v Z) :
    UserOk S P main j z z' h c κ s funcallIC [w, v] 4 none Z := by
  intro A K a
  have fsb : A.sb.fs = S.Y.fs j := by rw [a.sb]; rfl
  have cx := a.got.bs.cx md a.got.runs
  have mv := a.got.mv
  obtain ⟨nn, tg, cp, mk, w1, w6, w7, w8, w9⟩ := ob
  have w1 := w1.keep mv; have w6 := w6.keep mv; have w8 := w8.keep mv
  have x0 : A.s.reg 0 = w := (a.r 0 (by decide)).2
  have x1 : A.s.reg 1 = v := (a.r 1 (by decide)).2
  have c0 : readZ A.s.mem 268439472 8 = cp := w6.eq
  -- to the heap check
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, b2, b3, b6⟩ := ir1_
  obtain ⟨A1, K1, f1, sm1, ft, m1, r1, g1, -⟩ := seg_G (E := S.Y.env j κ) (gc := S.gc) (z := z') (Λ := Lp fun _ => 0) (k' := 0) (m' := 1) (sg' := fun _ => w) (va := A.s.reg 17) (vl := A.s.reg 18) (sum := wI) hF (sumOf_ok (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact Symb.icP_ok h1)) (by rw [fsb]; exact cx.cc) (Rep1.enter (F := Symb.ic1F) (m := 2) (by decide) a.st (fun i hi => by
      rcases hi with hi | rfl | rfl
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact ⟨(a.r 0 (by decide)).1, rfl⟩
        · exact ⟨(a.r 1 (by decide)).1, rfl⟩
      · exact ⟨a.r17, rfl⟩
      · exact ⟨a.r18, rfl⟩) a.r19.1 a.r19.2 (k := 2) (by rw [fsb]; exact a.na) fun _ _ => rfl) rfl rfl (t := ir1) (fuel := 3000) (pc := 0) (or := []) (by kernel_rfl) (by omega) a4 a5 a6 (by
      rw [b6]
      simp only [Symb.icPS, Symb.mk2, Symb.cvA, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq,
        ite_true, ite_false, Bool.false_eq_true, show ((rv (Lp fun _ => 0) A).x 0).1 = w from x0, show ((rv (Lp fun _ => 0) A).m 0).2 = A.s.mem from rfl, w1.eq, c0, w8.eq]
      rw [fsb]
      exact ⟨by simpa using nn, tg, w1.rd, w6.rd, odd_f w7, w8.rd, by rw [CC.cmp_eq]; simp [w9], by rw [CC.cmp_eq]; simp⟩) (fun i hi => absurd hi (Nat.not_lt_zero _)) ⟨[.x 0], b1, by show [A.s.reg 0] = _; rw [x0]; rfl⟩
  rw [a1] at r1
  rw [fsb] at m1
  have m1 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A1.s.mem y.toNat = A.s.mem y.toNat := fun y hy => (m1 y hy).trans (by rw [a2]; rfl)
  have fs1 : A1.sb.fs = S.Y.fs j := by rw [sm1.sb, fsb]
  have G1 := a.got.cc hS zh m1
  have H1 := hb_of hS md G1.runs G1.bs G1.bnd dis
  have l1 : A1.stack.length = 1 := by rw [f1.st]; rfl
  have k1 := g1 1 _ b2
  have k4 := g1 4 _ b3
  -- the cons
  rcases cons_run (d := 1) (a := 4) (b := 1) (pc := 23) (A := A1) (K := K1) (by rw [fs1]; exact H1.cx.g.w) (by rw [fs1]; exact H1.rm) hF (by rw [l1]; exact ft) rfl rfl (by decide) f1.r17 f1.r18 k4.1 k1.1 with
    ⟨s', q⟩ | ⟨lt, A2, K2, st2, sl2, sm2, m2, c1, c17, cr, r2⟩
  · have e : A1.w = [] := sm1.w.trans a.w
    exact .inl ⟨_, r1 _ q, trivial, by show SwOk S.Y S.P j κ s A1.w; rw [e]; exact .nil, fun _ _ _ e => nomatch e⟩
  rw [show A1.s.reg 4 = v from k4.2.trans x1, show A1.s.reg 1 = nilWord from k1.2] at m2
  have lo := H1.rm.lo; have hi := H1.rm.hi; have v1 := H1.rm.va_
  have up := G1.up
  obtain ⟨n1, n2, n3⟩ := cons_mem (M := A1.s.mem) (x := v) (y := nilWord) v1
  rw [← m2] at n1 n2 n3
  have m2' : ∀ y : UInt64, ¬ Zh c (s.reg 12).toNat S.h1 y → A2.s.mem y.toNat = A1.s.mem y.toNat := fun y h => n3 y fun q => h (.inr (by unfold Rg at q; omega))
  have zh' : ∀ {y}, Zh c (s.reg 12).toNat S.h1 y → Zh c S.h0 S.h1 y := fun q => q.imp id fun ⟨q1, q2⟩ => ⟨by omega, q2⟩
  have e16 : (A.s.reg 17 + 16).toNat = (A.s.reg 17).toNat + 16 := nt_add (by show _ + 16 < _; omega)
  have G2 : Got S j c κ s Z A2.s.mem (A.s.reg 17 + 16) (A.s.reg 18) :=
    { up := by omega
      runs := (G1.runs.area hS zh fun y _ h => m2' y fun q => h (zh' q)).up lt (by decide)
      bs := G1.bs.keep fun y _ h => m2' y fun q => h (hS.VW (zh.V y (zh' q)))
      bnd := stk_off G1.bnd G1.bs.bs (Nat.le_of_lt bound_n) fun y hy => n3 y fun q => dis y ⟨by unfold Rg at q; omega, by unfold Rg at q; omega⟩ hy
      m := fun y h1 h2 h3 => (m2' y h2).trans (G1.m y h1 h2 h3) }
  have f2 : Fr A2 K2 0 1 (fun _ => w) (A.s.reg 17 + 16) (A.s.reg 18) := by
    refine ⟨st2.trans f1.st, fun i hi => absurd hi (Nat.not_lt_zero _), c17, ?_, ?_⟩
    · have := cr 18 (by decide) (by decide) (by decide) f1.r18.1; exact ⟨this.1, this.2.trans f1.r18.2⟩
    · have := cr 19 (by decide) (by decide) (by decide) f1.r19.1; exact ⟨this.1, this.2.trans f1.r19.2⟩
  have fs2 : A2.sb.fs = S.Y.fs j := by rw [sm2.sb]; exact fs1
  -- to the call
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, b2, b3, b5, b6⟩ := ir2_
  obtain ⟨A3, K3, f3, sm3, ft3, m3, r3, g3, na3⟩ := seg_G (E := S.Y.env j κ) (gc := S.gc) (z := z') (Λ := Lp fun _ => w) (k' := 0) (m' := 0) (sg' := fun _ => w) (sum := sumOf []) hF nosum (by rw [fs2]; exact cx.cc)
    (f2.repG (F := Symb.ic1F) (l := [(1, .x 1)]) (fun i => Lp.slot i) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact ⟨c1.1, rfl⟩)) c17.2 f2.r18.2 (t := ir2) (fuel := 2) (pc := 25) (or := []) (by kernel_rfl) (by omega) a4 a5 a6
    (by rw [b6]; exact fun _ h => nomatch h) (fun i hi => absurd hi (Nat.not_lt_zero _)) ⟨[], b1, rfl⟩
  rw [a1] at r3
  rw [fs2] at m3 na3
  have m3 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A3.s.mem y.toNat = A2.s.mem y.toNat := fun y hy => (m3 y hy).trans (by rw [a2]; rfl)
  have G3 := G2.cc hS zh m3
  have sm : Same A A3 := ⟨sm3.sb.trans (sm2.sb.trans sm1.sb), sm3.w.trans (sm2.w.trans sm1.w), sm3.up.trans (sm2.up.trans sm1.up), sm3.hd.trans (sm2.hd.trans sm1.hd), sm3.hd0.trans (sm2.hd0.trans sm1.hd0)⟩
  have g30 := g3 0 _ b2
  have g31 := g3 1 _ b3
  have el : (A.s.reg 17 + 1).toNat = (A.s.reg 17).toNat + 1 := nt_add (by show _ + 1 < _; omega)
  have al := G1.runs.all.2.al
  have rd : ∀ a : UInt64, (A.s.reg 17).toNat ≤ a.toNat → a.toNat + 8 ≤ (A.s.reg 17).toNat + 16 → readZ A3.s.mem a 8 = readZ A2.s.mem a 8 := fun a ha hb => readZ_congr fun i hi => by
    have e : (a + i.toUInt64).toNat = a.toNat + i := by rw [nt_add (by rw [toU32 (by omega)]; omega), toU32 (by omega)]
    exact m3 _ ((hS.O (hS.hp ⟨by omega, by omega⟩)).2 j)
  have e8 : (A.s.reg 17 + 8).toNat = (A.s.reg 17).toNat + 8 := nt_add (by show _ + 8 < _; omega)
  refine Fin1.last hF f3.st ft3 (by rfl) (by rfl) (by rfl) (sm.hd.trans (a.hd.trans (a.hd0.symm.trans sm.hd0.symm))) (fun R q => r1 _ (r2 _ (r3 _ q)))
    (ok _ _ (A.s.reg 17 + 1) (a.sub sm f3 (by decide) (fun i hi => ?_) (na3 _ b5) G3) (by omega) (by omega) (by omega) ?_ ?_)
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨g30.1, g30.2.trans rfl⟩
    · exact ⟨g31.1, g31.2.trans c1.2⟩
  · show readZ A3.s.mem _ 8 = _
    rw [UInt64.add_sub_cancel, rd _ (by omega) (by omega)]; exact n1
  · show readZ A3.s.mem _ 8 = _
    rw [show A.s.reg 17 + 1 + 7 = A.s.reg 17 + 8 by rw [UInt64.add_assoc]; rfl, rd _ (by omega) (by omega)]; exact n2
end
end Mvmproof.Co.Entry
