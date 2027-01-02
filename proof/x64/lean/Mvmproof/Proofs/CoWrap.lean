import Mvmproof.Proofs.CoRun
import Mvmproof.Proofs.CoFn

/-!
# `%co-run`'s function when it is generic, or the interpreter's

`%co-run` calls `%funcall-gf-1` with a generic function and `%funcall-ic-1` with a closure the interpreter made.  `gf_ok` and `ic_ok`: these do what is asked of the user's function if what they call does,
`%gf-dispatch-1g` with the function, its name and the value, `%call-interp-closure` with the closure and a list of the value.
-/
namespace Mvmproof.Co.Entry
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Progv Mvmproof.Co.Catch

/-- `(%gf-dispatch-1g f name x)`, `(%call-interp-closure f args)`. -/
def gfDispatch : Nat := 2673
def callInterp : Nat := 9211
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

/-- What a callee does, called last by `f`, `f` does; a collection perhaps on the way to the call. -/
theorem Fin1.last {σ : UInt64 → UInt64} (hF : P.fn f = some F) (st : A1.stack = []) (ft : Fits F.n 0 z') (i0 : F.body[pc]? = some (.call g)) (i1 : F.body[pc + 1]? = some (.skip true)) (i2 : F.body[pc + 1 + 1]? = some .ret) (hd : A1.hd = A1.hd0)
    (r : ∀ R, (R.quits ∨ ∃ ρ R', R = .moved ρ R') → Runs (S.Y.env j κ) P S.gc f pc z' A1 K1 R → Runs (S.Y.env j κ) P S.gc f 0 z' A K (R.mv σ)) (hg : Fin1 S P main j z (down F.n 0 z') h c κ s g (A1.sub F.n) (fun v => K1 v || spilled v)) :
    Fin1 S P main j z z' h c κ s f A K := by
  have l : A1.stack.length = 0 := by rw [st]; rfl
  have ft1 : Fits F.n A1.stack.length z' := by rw [l]; exact ft
  rcases hg with ⟨R, q1, q2, q3, q4⟩ | ⟨e, ρ, s5, K5, w5, hT, q1, q2, q3, q4, past⟩ | ⟨e, ρ, s5, K5, B, KB, w5, hT, q1, q2, q3, past, tk⟩
  · exact .inl ⟨R, by have := r _ (.inl q2) (.callX hF ft1 i0 (by rw [l]; exact q1) q2); rwa [q2.mv] at this, q2, q3, q4⟩
  · have ft2 : Fits F.n ((A1.mv ρ).back s5 (S.sb j) w5).stack.length z' := by show Fits F.n (A1.stack.map _).length z'; rw [List.length_map]; exact ft1
    refine .inr (.inl ⟨e, _, ((A1.mv ρ).back s5 (S.sb j) w5).s, kBack K1 K5, w5, hT, r (.moved ρ _) (.inr ⟨_, _, rfl⟩) (.callG (R := .ret _ _ _ _) hF ft1 i0 (by rw [l]; exact q1) (.skip hF ft2 i1 (.ret hF ft2 i2 hd))), fun v hv => ?_, q3, q4, past⟩)
    rcases hv with rfl | rfl | rfl | rfl
    · exact q2 16 (by simp)
    · exact q2 17 (by simp)
    · exact q2 18 (by simp)
    · exact q2 19 (by simp)
  · exact .inr (.inr ⟨e, _, s5, K5, A1.mv ρ, K1, w5, hT, r (.moved ρ _) (.inr ⟨_, _, rfl⟩) (.callGT hF ft1 i0 (by rw [l]; exact q1)), q2, q3, past, tk⟩)

/-- How a callee is entered from a function so entered: `ar'` are words of the time `b'`. -/
theorem AtU.sub {d m k n n' N : Nat} {ar ar' : List UInt64} {ce : Option UInt64} {b b' : Bas} {e e' : Ep} {ρ ρ' : UInt64 → UInt64} {sg : Nat → UInt64} {va vl : UInt64} (a : AtU S j z d c κ s b ar n ce e ρ A K) (sb : A1.sb = A.sb) (hd : A1.hd = A.hd)
    (f1 : Fr A1 K1 k m sg va vl) (hn : n' ≤ 4) (r : ∀ i, i < n' → K1 i = false ∧ A1.s.reg i = ρ' (ar'.getD i nilWord)) (na : readZ A1.s.mem (S.Y.fs j + nargsA) 4 = UInt64.ofNat ar'.length) (G : Got S j c κ s b' ar' e' ρ' A1.s.mem A1.w va vl) :
    AtU S j z d c κ s b' ar' n' none e' ρ' (A1.sub N) (fun v => K1 v || spilled v) where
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
  sb := sb.trans a.sb
  hd := hd.trans a.hd
  hd0 := hd.trans a.hd
  got := by
    show Got S j c κ s b' (ar' ++ []) e' ρ' A1.s.mem A1.w (A1.s.reg 17) (A1.s.reg 18)
    rw [f1.r17.2, f1.r18.2, List.append_nil]; exact G

/-- `w` is a generic function with the name `nm`: a vector whose first word is the image's mark for one, which the vector of constants has. -/
def GfObj (E : Env) (W : UInt64 → Prop) (o : Obj) (fs : UInt64) (M : Nat → UInt8) (w nm : UInt64) : Prop :=
  ∃ hd cp cl mk, Vc E W o fs M w hd ∧ hd &&& 255 = 50 ∧ 2 ≤ hd.toNat / 256 ∧ Wd E W fs M (w + 7) 8 mk ∧ Wd E W fs M (w + 15) 8 nm ∧
    Wd E W fs M Symb.cvA 8 cp ∧ Vc E W o fs M cp cl ∧ 20 < cl.toNat / 256 ∧ Wd E W fs M (cp + 167) 8 mk ∧ mk ≠ 0
/-- `w` is a closure the interpreter made: a cons whose first word is its mark. -/
def IcObj (E : Env) (W : UInt64 → Prop) (o : Obj) (fs : UInt64) (M : Nat → UInt8) (w : UInt64) : Prop :=
  ∃ cp cl mk, Car E W o fs M w mk ∧ Wd E W fs M Symb.cvA 8 cp ∧ Vc E W o fs M cp cl ∧ 409 < cl.toNat / 256 ∧ Wd E W fs M (cp + 3272 + 7) 8 mk ∧ mk ≠ 0

section
variable {X : List UInt64} {Ch W0 W1 : UInt64 → Prop} {M M' : Nat → UInt8} {ρ : UInt64 → UInt64} {E : Env} {W W' : UInt64 → Prop} {G : Gc} {o o' : Obj} {fs : UInt64} (T : Tr X Ch W0 W1 M M' ρ E W W' G o o' fs)
include T
theorem _root_.Mvmproof.Co.Tr.gf {w nm : UInt64} (h : GfObj E W o fs M w nm) (l : Lk o X W0 M w) : GfObj E W' o' fs M' (ρ w) (ρ nm) ∧ Lk o X W0 M nm := by
  obtain ⟨hd, cp, cl, mk, w1, w2, w3, w4, w5, w6, w7, w8, w9, w0⟩ := h
  obtain ⟨c6, l6⟩ := T.root (by simp [Rts, Symb.cvA]) w6
  obtain ⟨c4, l4⟩ := T.el (i := 0) w1 l (by omega) rfl w4
  obtain ⟨c5, l5⟩ := T.el (i := 1) w1 l (by omega) rfl w5
  obtain ⟨c9, -⟩ := T.el (i := 20) w7 l6 w8 rfl w9
  exact ⟨⟨hd, ρ cp, cl, ρ mk, T.vc w1 l, w2, w3, c4, c5, c6, T.vc w7 l6, w8, c9, T.ne (by decide) l4 w0⟩, l5⟩
theorem _root_.Mvmproof.Co.Tr.ic {w : UInt64} (h : IcObj E W o fs M w) (l : Lk o X W0 M w) : IcObj E W' o' fs M' (ρ w) := by
  obtain ⟨cp, cl, mk, w1, w6, w7, w8, w9, w0⟩ := h
  obtain ⟨c6, l6⟩ := T.root (by simp [Rts, Symb.cvA]) w6
  obtain ⟨c1, l1⟩ := T.car w1 l
  rw [UInt64.add_assoc] at w9
  obtain ⟨c9, -⟩ := T.el (i := 409) w7 l6 w8 rfl w9
  exact ⟨ρ cp, cl, ρ mk, c1, c6, T.vc w7 l6, w8, by rw [UInt64.add_assoc]; exact c9, T.ne (by decide) l1 w0⟩
/-- What has an object's tag and is no T or NIL. -/
theorem _root_.Mvmproof.Co.Tr.vco {v L : UInt64} (h : Vc E W' o' fs M' v L) : isObj v nilWord = true ∧ v ≠ nilWord ∧ v.toNat % 2 = 1 := T.nno ⟨h.tag, h.hp⟩
end

theorem odd_f {a : UInt64} (h : a.toNat % 2 = 1) : (CC.test a 1).eq = false := by rw [test1]; simp [h]

/-- **`%funcall-gf-1`.** -/
theorem gf_ok {b : Bas} {w nm : UInt64} (hB : (S.at b.e).Ok) (bk : BcOk S j c) (md : (S.gp j).md = 2) (hF : P.fn funcallGF = some Symb.gf1F) (h1 : P.fn Symb.gfP = some Symb.gfPF) (h2 : P.fn Symb.gfName = some Symb.gfNameF)
    (hz : 1000 ≤ z') (ob : GfObj (S.Y.env j κ) ((S.at b.e).Wm c b.n) b.e.ob (S.Y.fs j) b.m w nm) (ok : UserOk S P main j z (down 8 0 z') h c κ s b gfDispatch [w, nm, b.v] 3 none) :
    UserOk S P main j z z' h c κ s b funcallGF [w, b.v] 4 none := by
  intro e ρ A K a
  have fsb : A.sb.fs = S.Y.fs j := by rw [a.sb]; rfl
  have cx := (a.got.cur.hb (bk.at e) md).cx
  have TR := a.got.tr
  obtain ⟨ob, lm⟩ := TR.gf ob (.kn (by simp))
  obtain ⟨hd, cp, cl, mk, w1, w2, w3, w4, w5, w6, w7, w8', w8, w9⟩ := ob
  obtain ⟨o, -, -⟩ := TR.vco w1
  have tg := w1.tag
  have w1 := w1.hdr
  have w7 := (TR.vco w7).2.2
  have x0 : A.s.reg 0 = ρ w := (a.r 0 (by decide)).2
  have x1 : A.s.reg 1 = ρ b.v := (a.r 1 (by decide)).2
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
        ite_true, ite_false, Bool.false_eq_true, show ((rv (Lp fun _ => 0) A).x 0).1 = ρ w from x0, show ((rv (Lp fun _ => 0) A).m 0).2 = A.s.mem from rfl, w1.eq, w4.eq, c0, w8.eq]
      rw [fsb]
      exact ⟨tg, w1.rd, o, w2, ln, w4.rd, w6.rd, odd_f w7, w8.rd, by rw [CC.cmp_eq]; simp [w9], by rw [CC.cmp_eq]; simp, tg, w1.rd, o, w2, ln, w5.rd⟩) (fun i hi => absurd hi (Nat.not_lt_zero _)) ⟨[], b1, rfl⟩
  rw [a1] at r1
  rw [fsb] at m1 n1
  have m1 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A1.s.mem y.toNat = A.s.mem y.toNat := fun y hy => (m1 y hy).trans (by rw [a2]; rfl)
  refine Fin1.last (pc := 28) hF f1.st ft (by rfl) (by rfl) (by rfl) (sm1.hd.trans (a.hd.trans (a.hd0.symm.trans sm1.hd0.symm))) (σ := _root_.id) (fun R hR q => by
    have := r1 _ q
    rcases hR with hR | ⟨_, _, rfl⟩
    · rwa [hR.mv]
    · exact this) (ok _ _ _ _ (a.sub sm1.sb sm1.hd f1 (by decide) (fun i hi => ?_) (n1 _ b5) (by
      rw [sm1.w]
      exact (a.got.sub fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .kn (by simp)
        rcases List.mem_cons.mp hx with rfl | hx
        · exact lm
        · obtain rfl := List.mem_singleton.mp hx; exact .kn (by simp)).cc bk m1)))
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact ⟨(g1 0 _ b2).1, (g1 0 _ b2).2.trans x0⟩
  · exact ⟨(g1 1 _ b3).1, (g1 1 _ b3).2.trans (by show readZ A.s.mem (A.s.reg 0 + 15) 8 = _; rw [x0]; exact w5.eq)⟩
  · exact ⟨(g1 2 _ b4).1, (g1 2 _ b4).2.trans x1⟩

/-- **What is asked of `%call-interp-closure`**, called with the closure and `l`, a new list of the one value: `b'` is the time of the call. -/
def IcUser (S : Sys ι) (P : Prog) (main j : ι) (z z' h : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (b : Bas) (w : UInt64) : Prop :=
  ∀ ρ b' A K l, Got S j c κ s b [w] b'.e ρ b'.m A.w (A.s.reg 17) (A.s.reg 18) → b'.v = ρ b.v → AtU S j z (h + 3) c κ s b' [ρ w, l] 2 none b'.e _root_.id A K →
    Car (S.Y.env j κ) ((S.at b'.e).Wm c b'.n) b'.e.ob (S.Y.fs j) b'.m l (ρ b.v) → Cdr (S.Y.env j κ) ((S.at b'.e).Wm c b'.n) b'.e.ob (S.Y.fs j) b'.m l nilWord → Fin1 S P main j z z' h c κ s callInterp A K

/-- **`%funcall-ic-1`.** -/
theorem ic_ok {b : Bas} {w : UInt64} (hB : (S.at b.e).Ok) (bk : BcOk S j c) (md : (S.gp j).md = 2) (hF : P.fn funcallIC = some Symb.ic1F)
    (h1 : P.fn Symb.icP = some Symb.icPF) (hz : 1000 ≤ z') (al : (S.Y.lo j + z') % 8 = 0) (ob : IcObj (S.Y.env j κ) ((S.at b.e).Wm c b.n) b.e.ob (S.Y.fs j) b.m w) (nv : S.In j s.mem (s.reg 12) (s.reg 14) → Gcp.Nf S.G.bm b.v) (ok : IcUser S P main j z (down 8 0 z') h c κ s b w) :
    UserOk S P main j z z' h c κ s b funcallIC [w, b.v] 4 none := by
  intro e ρ A K a
  have fsb : A.sb.fs = S.Y.fs j := by rw [a.sb]; rfl
  have cx := (a.got.cur.hb (bk.at e) md).cx
  have TR := a.got.tr
  obtain ⟨cp, cl, mk, w1, w6, w7, w8', w8, w9⟩ := TR.ic ob (.kn (by simp))
  have nn := w1.nn
  have tg := w1.tag
  have w1 := w1.at_
  have w7 := (TR.vco w7).2.2
  have x0 : A.s.reg 0 = ρ w := (a.r 0 (by decide)).2
  have x1 : A.s.reg 1 = ρ b.v := (a.r 1 (by decide)).2
  have c0 : readZ A.s.mem 268439472 8 = cp := w6.eq
  -- to the heap check
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, b2, b3, b6⟩ := ir1_
  obtain ⟨A1, K1, f1, sm1, ft, m1, r1, g1, -⟩ := seg_G (E := S.Y.env j κ) (gc := S.gc) (z := z') (Λ := Lp fun _ => 0) (k' := 0) (m' := 1) (sg' := fun _ => ρ w) (va := A.s.reg 17) (vl := A.s.reg 18) (sum := wI) hF (sumOf_ok (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact Symb.icP_ok h1)) (by rw [fsb]; exact cx.cc) (Rep1.enter (F := Symb.ic1F) (m := 2) (by decide) a.st (fun i hi => by
      rcases hi with hi | rfl | rfl
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact ⟨(a.r 0 (by decide)).1, rfl⟩
        · exact ⟨(a.r 1 (by decide)).1, rfl⟩
      · exact ⟨a.r17, rfl⟩
      · exact ⟨a.r18, rfl⟩) a.r19.1 a.r19.2 (k := 2) (by rw [fsb]; exact a.na) fun _ _ => rfl) rfl rfl (t := ir1) (fuel := 3000) (pc := 0) (or := []) (by kernel_rfl) (by omega) a4 a5 a6 (by
      rw [b6]
      simp only [Symb.icPS, Symb.mk2, Symb.cvA, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq,
        ite_true, ite_false, Bool.false_eq_true, show ((rv (Lp fun _ => 0) A).x 0).1 = ρ w from x0, show ((rv (Lp fun _ => 0) A).m 0).2 = A.s.mem from rfl, w1.eq, c0, w8.eq]
      rw [fsb]
      exact ⟨by simpa using nn, tg, w1.rd, w6.rd, odd_f w7, w8.rd, by rw [CC.cmp_eq]; simp [w9], by rw [CC.cmp_eq]; simp⟩) (fun i hi => absurd hi (Nat.not_lt_zero _)) ⟨[.x 0], b1, by show [A.s.reg 0] = _; rw [x0]; rfl⟩
  rw [a1] at r1
  rw [fsb] at m1
  have m1 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A1.s.mem y.toNat = A.s.mem y.toNat := fun y hy => (m1 y hy).trans (by rw [a2]; rfl)
  have fs1 : A1.sb.fs = S.Y.fs j := by rw [sm1.sb, fsb]
  have G1 : Got S j c κ s b ([w, b.v] ++ (none : Option UInt64).toList) e ρ A1.s.mem A1.w (A1.s.reg 17) (A1.s.reg 18) := by rw [f1.r17.2, f1.r18.2, sm1.w]; exact a.got.cc bk m1
  have l1 : A1.stack.length = 1 := by rw [f1.st]; rfl
  have k1 := g1 1 _ b2
  have k4 := g1 4 _ b3
  -- the cons
  rcases cons_S (S := S.at e) (P := P) (z := z') (d := 1) (a := 4) (b := 1) (pc := 23) (A := A1) (K := K1) G1.cur (bk.at e) md al (sm1.sb.trans a.sb) hF (by rw [l1]; exact ft) rfl rfl (by decide) (by decide) f1.r17.1 f1.r18.1 f1.r19 k4.1 k1.1 (fun _ => by rw [show A1.s.reg 4 = ρ b.v from k4.2.trans x1]; exact TR.nf (.kn (by simp)) (nv a.inn)) with
    ⟨R, q1, q2, q3, q4⟩ | ⟨e2, ρ2, A2, K2, go, st2, sl2, k21, ⟨k27, k28⟩, -, c19, car, cdr⟩
  · exact .inl ⟨R, r1 _ q1, q2, q3, q4⟩
  rw [show A1.s.reg 4 = ρ b.v from k4.2.trans x1] at car
  have G2 : Got S j c κ s b [w] e2 (fun x => ρ2 (ρ x)) A2.s.mem A2.w (A2.s.reg 17) (A2.s.reg 18) := (G1.sub (X' := [w]) fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact .kn (by simp)).stp (go.stp _ fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · have := Kn.reg (n := Symb.ic1F.n) (K := K1) (A := A1) (v := 4) (by decide) k4.1
      rwa [k4.2.trans x1] at this
    · obtain rfl := List.mem_singleton.mp hx
      exact Kn.st (i := 0) (by rw [f1.st]; rfl))
  have nil2 : ρ2 nilWord = nilWord := by have := G2.nil; rwa [show ρ nilWord = nilWord from G1.nil] at this
  rw [show A1.s.reg 1 = nilWord from k1.2, nil2] at cdr
  have k19 := c19 (by decide) f1.r19.1
  have f2 : Fr A2 K2 0 1 (fun _ => ρ2 (ρ w)) (A2.s.reg 17) (A2.s.reg 18) := ⟨st2.trans (by rw [f1.st]; rfl), fun i hi => absurd hi (Nat.not_lt_zero _), ⟨k27, rfl⟩, ⟨k28, rfl⟩, k19.1, k19.2.trans f1.r19.2⟩
  have fs2 : A2.sb.fs = S.Y.fs j := by rw [go.sb, sm1.sb]; exact fsb
  -- to the call
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, b2, b3, b5, b6⟩ := ir2_
  obtain ⟨A3, K3, f3, sm3, ft3, m3, r3, g3, na3⟩ := seg_G (E := S.Y.env j κ) (gc := S.gc) (z := z') (Λ := Lp fun _ => ρ2 (ρ w)) (k' := 0) (m' := 0) (sg' := fun _ => ρ2 (ρ w)) (sum := sumOf []) hF nosum (by rw [fs2]; exact cx.cc)
    (f2.repG (F := Symb.ic1F) (l := [(1, .x 1)]) (fun i => Lp.slot i) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact ⟨k21, rfl⟩)) rfl rfl (t := ir2) (fuel := 2) (pc := 25) (or := []) (by kernel_rfl) (by omega) a4 a5 a6
    (by rw [b6]; exact fun _ h => nomatch h) (fun i hi => absurd hi (Nat.not_lt_zero _)) ⟨[], b1, rfl⟩
  rw [a1] at r3
  rw [fs2] at m3 na3
  have m3 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A3.s.mem y.toNat = A2.s.mem y.toNat := fun y hy => (m3 y hy).trans (by rw [a2]; rfl)
  have G3 : Got S j c κ s b [w] e2 (fun x => ρ2 (ρ x)) A3.s.mem A3.w (A3.s.reg 17) (A3.s.reg 18) := by rw [f3.r17.2, f3.r18.2, sm3.w]; exact G2.cc bk m3
  have g30 := g3 0 _ b2
  have g31 := g3 1 _ b3
  have hd3 : A3.hd = A.hd := sm3.hd.trans (go.hd.trans sm1.hd)
  have hd30 : A3.hd0 = A.hd0 := sm3.hd0.trans (go.hd0.trans sm1.hd0)
  have mv : ∀ y : UInt64, ¬ (S.at e2).Wm c (A2.s.reg 17).toNat y → ¬ CcW (S.Y.fs j) y → A3.s.mem y.toNat = A2.s.mem y.toNat := fun y _ h => m3 y h
  refine Fin1.last (σ := ρ2) hF f3.st ft3 (by rfl) (by rfl) (by rfl) (hd3.trans (a.hd.trans (a.hd0.symm.trans hd30.symm))) (fun R _ q => r1 _ (go.runs _ (r3 _ q)))
    (ok (fun x => ρ2 (ρ x)) ⟨e2, A3.s.mem, (A3.s.reg 17).toNat, ρ2 (ρ b.v)⟩ _ _ (A2.s.reg 1) G3 rfl (a.sub (sm3.sb.trans (go.sb.trans sm1.sb)) hd3 f3 (by decide) (fun i hi => ?_) (na3 _ b5)
      (by have := Got.refl (X := [ρ2 (ρ w), A2.s.reg 1]) G3.cur bk G3.sw G3.val (ρ2 (ρ b.v)); rw [f3.r17.2, f3.r18.2] at this; rw [f3.r17.2]; exact this)) ?_ ?_)
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨g30.1, g30.2.trans rfl⟩
    · exact ⟨g31.1, g31.2.trans rfl⟩
  · show Car _ ((S.at e2).Wm c (A3.s.reg 17).toNat) _ _ _ _ _
    rw [f3.r17.2]; exact Car.mono (fun _ q => q) mv car
  · show Cdr _ ((S.at e2).Wm c (A3.s.reg 17).toNat) _ _ _ _ _
    rw [f3.r17.2]; exact Cdr.mono (fun _ q => q) mv cdr
end
end Mvmproof.Co.Entry
