import Mvmproof.Proofs.CoRunP

/-!
# `%co-run`

`run_ok`: `%co-run` does what the middle of `%co-entry` asks of it (`RunOk`), if the function it finds in `*co-fns*` does what `UserOk` says.  `UserOk` is the assumption on the user's function.
-/
namespace Mvmproof.Co.Entry
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Progv Mvmproof.Co.Catch
variable {ι : Type} [DecidableEq ι] {S : Sys ι}

/-- The allocation pointer moved up. -/
theorem _root_.Mvmproof.Co.Sys.Runs1.up {j : ι} {M0 M : Nat → UInt8} {va vl n : UInt64} (R : S.Runs1 j M0 M va vl) (lt : va.toNat < vl.toNat) (hn : n.toNat ≤ 4096) : S.Runs1 j M0 M (va + n) vl := by
  obtain ⟨-, f, s, hf, hs, r1, r2, r3⟩ := (R.all.1 j j fun _ => ⟨0, fun _ => none, fun _ => none, fun _ => 0, 0, 0⟩).reg
  have rr := R.all.2.reg
  rw [hf.eq, hs.eq] at rr
  have e : (va + n).toNat = va.toNat + n.toNat := nt_add (by omega)
  refine ⟨⟨fun k i κ => { R.all.1 k i κ with reg := ?_ }, { R.all.2 with lo := by have := R.all.2.lo; omega }⟩, R.cur, R.oth⟩
  obtain ⟨a, f', s', hf', hs', -, -, -⟩ := (R.all.1 k i κ).reg
  have ef : f' = f := hf'.eq.symm.trans hf.eq
  have es : s' = s := hs'.eq.symm.trans hs.eq
  exact ⟨a, f', s', hf', hs', by rw [ef]; omega, by rw [ef, es]; omega, by rw [ef, es]; omega⟩

/-- `*handler-bind-stack*` and `*co-fns*` among the bound specials. -/
theorem solo_kb : Solo bound kb 31 := (by decide +kernel : 31 < bound.length ∧ ∀ j, j < bound.length → (bound.reverse[j]? = some kb ↔ j = 31))
theorem bound_kf : cnt kf bound = 0 := by decide +kernel
theorem bound_n : bound.length < 100 := by decide +kernel
theorem bound_in : ∀ a ∈ bound, a ∈ keys := fun a ha => by
  unfold bound at ha
  rw [k_unbinds, List.mem_reverse] at ha
  obtain ⟨r, h1, rfl⟩ := List.mem_map.mp ha
  exact k_binds r h1

/-- What the protocol says of a running coroutine is what the code that allocates and binds asks. -/
theorem hb_of (hS : S.Ok) {j : ι} {c : Bc} {κ : Nat → Ans} {M0 M : Nat → UInt8} {va vl : UInt64} (md : (S.gp j).md = 2) (R : S.Runs1 j M0 M va vl) (b : Bs S j c κ M) (st : Bind.Stk keys c M bound)
    (dis : ∀ y, S.Hp y → ¬ Zb keys c y) : Hb (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) c S.h0 S.h1 bound (S.Y.fs j) M va vl := by
  obtain ⟨-, f, s, hf, hs, r1, r2, r3⟩ := (R.all.1 j j κ).reg
  have rr := R.all.2.reg
  rw [hf.eq, hs.eq] at rr
  exact
    { cx := b.cx md R
      st := st
      rm := ⟨R.all.2.lo, R.all.2.hi, by omega, by omega, fun y h1 h2 => hS.VW (hS.hp ⟨h1, h2⟩), fun g a h1 h2 k => R.all.2.bit g a ⟨h1, h2⟩ k j κ, fun a ha i hi => by
        obtain ⟨-, h1, h2⟩ := hS.cfg a ha i hi
        exact ⟨h1 j, fun h => h.1.elim h2 fun ⟨k, h⟩ => h1 k h⟩⟩
      dis := fun y h1 h2 => dis y ⟨h1, h2⟩
      len := bound_n
      al := bound_in }

/-- How the user's function is entered: the first value in V0, NIL in V1 to V3, `z` bytes of stack, `d` handlers armed, the environment in place if it is a closure.
What memory was when the coroutine was entered it still is, but for the binding stack and new objects. -/
structure AtU (S : Sys ι) (j : ι) (z z' d : Nat) (c : Bc) (ce : Option UInt64) (κ : Nat → Ans) (s : Stt) (A : Act) (K : Nat → Bool) : Prop where
  good : ∀ n, S.Y.Good j (κ n)
  ent : Entered S.P j κ s []
  sp : (s.reg 4).toNat = S.Y.lo j + z
  sp0 : s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0)
  stk : z' = down 8 0 (down coEntryN 0 z)
  st : A.stack = []
  up : A.up = []
  r0 : K 0 = false ∧ A.s.reg 0 = readZ s.mem (S.c2 + 7) 8
  rn : ∀ i, 1 ≤ i ∧ i ≤ 3 → K i = false ∧ A.s.reg i = nilWord
  r17 : K 17 = false
  r18 : K 18 = false
  r19 : K 19 = false ∧ A.s.reg 19 = nilWord
  na : readZ A.s.mem (S.Y.fs j + nargsA) 4 = 1
  cenv : ∀ e, ce = some e → A.cenv = some e
  sb : A.sb = S.sb j
  w : A.w = []
  hd : A.hd = d
  hd0 : A.hd0 = d
  runs : S.Runs1 j s.mem A.s.mem (A.s.reg 17) (A.s.reg 18)
  bs : Bs S j c κ A.s.mem
  bnd : Bind.Stk keys c A.s.mem bound
  m : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zh c S.h0 S.h1 y → A.s.mem y.toNat = Co.wrs (begW S.G S.c2 (S.id j)) s.mem y.toNat

/-- **What is asked of the user's function**, the program's `g`: it ends the run, or switches away for good, or returns a value, its bindings undone.  It has three handlers over it, and no exit
may go to them: an error it does not handle itself is not covered. -/
def UserOk (S : Sys ι) (P : Prog) (main j : ι) (z h : Nat) (c : Bc) (g : Nat) (ce : Option UInt64) : Prop :=
  ∀ κ s z' A K, AtU S j z z' (h + 3) c ce κ s A K →
    (∃ R, Runs (S.Y.env j κ) P S.gc g 0 z' A K R ∧ R.quits ∧ SwOk S.Y S.P j κ s R.log ∧ ∀ l, Entered S.P j κ s l → Lives S.P j l → R ≠ .off l) ∨
    ∃ s1 K1 w, Runs (S.Y.env j κ) P S.gc g 0 z' A K (.ret s1 K1 (S.sb j) w) ∧ (∀ v, v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 → K1 v = false) ∧ s1.reg 19 = nilWord ∧
      s1.reg 16 ≠ 195932341 ∧ Past S main j c bound κ s s1.mem w (s1.reg 17) (s1.reg 18) (s1.reg 16)

/-- What a coroutine finds in `*co-fns*` when it is entered: at its id a function (`FnW`), one that does what `UserOk` says. -/
structure FnAt (S : Sys ι) (P : Prog) (main j : ι) (z h : Nat) (c : Bc) (κ : Nat → Ans) (M : Nat → UInt8) (cl v L w : UInt64) (g : Nat) (ce : Option UInt64) : Prop where
  fv : Fv (S.Y.env j κ) S.gc (S.W j) (S.gp j) (S.Y.fs j) M (S.id j) cl v L
  el : Zok S (El (v + shlW (S.id j) 2 + 7))
  /-- the element is neither on the binding stack nor among new objects -/
  off : ∀ y, El (v + shlW (S.id j) 2 + 7) y → ¬ Zh c S.h0 S.h1 y
  rd : readZ M (v + shlW (S.id j) 2 + 7) 8 = w
  nn : w ≠ nilWord
  fn : FnW (S.Y.env j κ) P (S.W j) (S.Y.fs j) M w g ce
  ok : UserOk S P main j z h c g ce

/-- **`%co-run`.** -/
theorem run_ok {P : Prog} {main j : ι} {z h : Nat} {c : Bc} (hS : S.Ok) (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) (hF : P.fn Progv.coRun = some coRunF)
    (hz : 8000 ≤ z) (hh : h + 2 < 512) (md : (S.gp j).md = 2) (zh : Zok S (Zh c S.h0 S.h1)) (dis : ∀ y, S.Hp y → ¬ Zb keys c y)
    (fn : ∀ κ s, (∀ n, S.Y.Good j (κ n)) → Entered S.P j κ s [] → s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0) → ∃ cl v L w g ce, FnAt S P main j z h c κ s.mem cl v L w g ce) :
    RunOk S P main j z h c := by
  intro κ s A K a
  obtain ⟨ix, o⟩ : ∃ ix, Solo bound kb ix := ⟨31, solo_kb⟩
  have zz : Zok S (Zb keys c) := ⟨fun y h => zh.V y (.inl h), fun a h i hi q => zh.off a h i hi (.inl q)⟩
  have nil : SwOk S.Y S.P j κ s [] := fun _ _ _ _ _ ⟨_, _, p, _⟩ _ => by simp at p
  obtain ⟨cl, v, L, w, g, ce, F0⟩ := fn κ s a.good a.ent a.sp0
  have fsb : A.sb.fs = S.Y.fs j := by rw [a.sb]; rfl
  have dn : down coEntryN 0 z = z - 1520 := by unfold down; rw [show frameBytes coEntryN = 1504 from by decide]; omega
  have z4 : 4000 ≤ down coEntryN 0 z := by rw [dn]; omega
  have z5 : down 8 0 (down coEntryN 0 z) = z - 1520 - 176 := by unfold down; rw [show frameBytes 8 = 160 from by decide]; unfold down at dn; rw [dn]; omega
  have cc : ∀ y, CcW A.sb.fs y → (S.Y.env j κ).O y := by rw [fsb]; exact (a.bs.cx md a.runs).cc
  have ft : ∀ {m}, m ≤ 7 → Fits 8 m (down coEntryN 0 z) := fun h => fits8 hF z4 h
  have ks : ∀ {K2 : Nat → Bool} v, spilled v = false → K2 v = false → (K2 v || spilled v) = false := fun v h h' => by rw [h, h']; rfl
  -- to the first call
  obtain ⟨A1, K1, sg1, f1, g0, g1, sm1, m1, k0, na1, r1⟩ := run_a (E := S.Y.env j κ) (gc := S.gc) hF z4 cc a.st a.r0 a.r1 ⟨a.r17, rfl⟩ ⟨a.r18, rfl⟩ a.r19 (by rw [fsb]; exact a.na)
  rw [fsb] at m1 na1
  have fs1 : A1.sb.fs = S.Y.fs j := by rw [sm1.sb, fsb]
  have R1 : S.Runs1 j s.mem A1.s.mem (A.s.reg 17) (A.s.reg 18) := a.runs.area hS zh fun y h _ => m1 y h
  have b1 := a.bs.keep fun y h _ => m1 y h
  have st1 : Bind.Stk keys c A1.s.mem bound := stk_off a.bnd a.bs.bs (Nat.le_of_lt bound_n) fun y h => m1 y ((hS.O (zz.V y h)).2 j)
  have H1 := hb_of hS md R1 b1 st1 dis
  have w1 : A1.w = [] := sm1.w.trans a.w
  have fit : ∀ {B : Act}, B.stack = [] → Fits coRunF.n B.stack.length (down coEntryN 0 z) := fun e => by rw [e]; exact ft (Nat.zero_le _)
  have dn1 : ∀ {B : Act}, B.stack = [] → down coRunF.n B.stack.length (down coEntryN 0 z) = down 8 0 (down coEntryN 0 z) := fun e => by rw [e]; rfl
  rcases push_ok (E := S.Y.env j κ) (P := P) (gc := S.gc) (A := A1.enter A1.stack) (K := fun v => K1 v || spilled v) (z := down 8 0 (down coEntryN 0 z)) (x := A1.s.reg 0) H hb hc (by show Hb _ _ _ _ _ _ _ _ _ A1.sb.fs _ _ _; rw [fs1]; exact H1) o rfl rfl
      (by rw [z5]; omega) ⟨ks 0 rfl k0, rfl⟩ ⟨ks 17 rfl f1.r17.1, f1.r17.2⟩ ⟨ks 18 rfl f1.r18.1, f1.r18.2⟩ ⟨ks 19 rfl f1.r19.1, f1.r19.2⟩ (by show readZ A1.s.mem (A1.sb.fs + nargsA) 4 = 1; rw [fs1]; exact na1) with
    ⟨s', K', q⟩ | ⟨lt, s2, K2, q, k16, k17, k18, k19, H2, m2⟩
  · refine .inl ⟨.stop .collect s' K' A1.w, r1 _ (.callX hF (fit f1.st) rfl (by rw [dn1 f1.st]; exact q) trivial), trivial, ?_, fun _ _ _ e => nomatch e⟩
    show SwOk S.Y S.P j κ s A1.w; rw [w1]; exact nil
  have H2 : Hb (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) c S.h0 S.h1 bound (S.Y.fs j) s2.mem (A.s.reg 17 + 16) (A.s.reg 18) := by rw [← fs1]; exact H2
  have m2 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zh c S.h0 S.h1 y → s2.mem y.toNat = A1.s.mem y.toNat := by rw [← fs1]; exact m2
  -- the list that was
  obtain ⟨A3, K3, sg3, f3, t3, t3', sm3, m3, r3⟩ := run_b (E := S.Y.env j κ) (P := P) (gc := S.gc) hF z4 (by show ∀ y, CcW A1.sb.fs y → _; rw [fs1, ← fsb]; exact cc) (f1.back (b := A1.sb) (w := A1.w) k17 k18 k19) (show kBack K1 K2 16 = false from k16.1)
  have m3 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A3.s.mem y.toNat = s2.mem y.toNat := by rw [← fs1]; exact m3
  have fs3 : A3.sb.fs = S.Y.fs j := by rw [sm3.sb]; exact fs1
  have sb3 : A3.sb = S.sb j := sm3.sb.trans (sm1.sb.trans a.sb)
  have m13 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zh c S.h0 S.h1 y → A3.s.mem y.toNat = A1.s.mem y.toNat := fun y h1 h2 => (m3 y h1).trans (m2 y h1 h2)
  have R3 : S.Runs1 j s.mem A3.s.mem (A.s.reg 17 + 16) (A.s.reg 18) := (R1.area hS zh m13).up lt (by decide)
  have zw : ∀ y, ¬ S.W j y → ¬ Zh c S.h0 S.h1 y := fun y h1 h2 => h1 (hS.VW (zh.V y h2))
  have b3 := b1.keep fun y h h' => m13 y h (zw y h')
  have st3 : Bind.Stk keys c A3.s.mem bound := stk_off H2.st H2.cx.bs (Nat.le_of_lt bound_n) fun y h => m3 y ((hS.O (zz.V y h)).2 j)
  have H3 := hb_of hS md R3 b3 st3 dis
  have hd3 : A3.hd = h + 2 := sm3.hd.trans (sm1.hd.trans a.hd)
  have hd30 : A3.hd0 = h + 2 := sm3.hd0.trans (sm1.hd0.trans a.hd0)
  have up3 : A3.up = [] := sm3.up.trans (sm1.up.trans a.up)
  have w3 : A3.w = [] := sm3.w.trans w1
  -- the function
  have bW : ∀ q ∈ begW S.G S.c2 (S.id j), SwW S q.1 := by
    simp only [begW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inr (.inr ⟨j, .inl rfl⟩), .inr (.inl rfl)⟩
  have am : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zh c S.h0 S.h1 y → A3.s.mem y.toNat = Co.wrs (begW S.G S.c2 (S.id j)) s.mem y.toNat := fun y h1 h2 =>
    (m13 y h1 h2).trans ((m1 y h1).trans (a.m y h1 fun h => h2 (.inl h)))
  have mw : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ S.W j y → A3.s.mem y.toNat = s.mem y.toNat := fun y h1 h2 =>
    (am y h1 (zw y h2)).trans (wrs_in (W := S.V) (fun h => h2 (hS.VW h)) fun q hq => (bW q hq).v hS)
  have me : ∀ y : UInt64, El (v + shlW (S.id j) 2 + 7) y → A3.s.mem y.toNat = s.mem y.toNat := fun y h =>
    (am y ((hS.O (F0.el.V y h)).2 j) (F0.off y h)).trans (wrs_in (W := fun y => ¬ El (v + shlW (S.id j) 2 + 7) y) (fun q => q h) fun q hq => F0.el.off _ (bW q hq))
  have s30 : sg3 0 = S.id j := (t3 0 (by decide)).trans g0
  obtain ⟨pc, A4, K4, hpc, f4, sm4, m4, u0, un, u4, ue, na4, r4⟩ := run_c (E := S.Y.env j κ) (W := S.W j) (G := S.G) (p := S.gp j) (c := c) (P := P) (gc := S.gc) (cl := cl) (v := v) (L := L) (w := w) (g := g) (ce := ce) hF z4 H
    (by rw [fs3]; exact H3.cx) st3 bound_kf (by rw [fs3, s30]; exact F0.fv.keep mw) (by rw [s30]; exact hS.id j) f3
    (by rw [s30]; exact (readZ_congr fun i hi => me _ ⟨i, hi, rfl⟩).trans F0.rd) F0.nn (by rw [fs3]; exact F0.fn.keep mw)
  rw [fs3] at m4 na4
  have fs4 : A4.sb.fs = S.Y.fs j := by rw [sm4.sb]; exact fs3
  have sb4 : A4.sb = S.sb j := sm4.sb.trans sb3
  have w4 : A4.w = [] := sm4.w.trans w3
  have hd4 : A4.hd = h + 3 := by rw [sm4.hd]; show A3.hd + 1 = _; rw [hd3]
  have hd40 : A4.hd0 = h + 2 := sm4.hd0.trans hd30
  have go : ∀ {R}, (∀ s g Kt B KB w, R ≠ .thr (h + 3) s g Kt B KB w) → Runs (S.Y.env j κ) P S.gc Progv.coRun pc (down coEntryN 0 z) A4 K4 R → Runs (S.Y.env j κ) P S.gc Progv.coRun 0 (down coEntryN 0 z) A K R := fun n hR => by
    refine r1 _ (.call (b := A1.sb) hF (fit f1.st) rfl (by rw [dn1 f1.st]; exact q) (r3 _ (.setjmp hF (fit f3.st) rfl fs3 (by omega) (r4 _ hR) ?_)))
    rw [hd3]; exact n
  have ind : ∀ {v}, v ≠ 4 → K4 v = false → indK 4 K4 v = false := fun h h' => by unfold indK; simp [h, h', spilled]
  have E4 : AtU S j z (down 8 0 (down coEntryN 0 z)) (h + 3) c ce κ s (A4.enter A4.stack) (fun v => indK 4 K4 v || spilled v) :=
    { good := a.good, ent := a.ent, sp := a.sp, sp0 := a.sp0, stk := rfl, st := rfl, up := f4.st
      r0 := ⟨ks 0 rfl (ind (by decide) u0.1), u0.2.trans ((t3 1 (by decide)).trans g1)⟩
      rn := fun i hi => ⟨ks i (by obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
                                  all_goals rfl) (ind (by omega) (un i hi).1), (un i hi).2⟩
      r17 := ks 17 rfl (ind (by decide) f4.r17.1), r18 := ks 18 rfl (ind (by decide) f4.r18.1), r19 := ⟨ks 19 rfl (ind (by decide) f4.r19.1), f4.r19.2⟩
      na := na4, cenv := ue, sb := sb4, w := w4, hd := hd4, hd0 := hd4
      runs := by
        show S.Runs1 j s.mem A4.s.mem (A4.s.reg 17) (A4.s.reg 18)
        rw [f4.r17.2, f4.r18.2]; exact R3.area hS zh fun y h _ => m4 y h
      bs := b3.keep fun y h _ => m4 y h
      bnd := stk_off st3 b3.bs (Nat.le_of_lt bound_n) fun y h => m4 y ((hS.O (zz.V y h)).2 j)
      m := fun y h1 h2 => (m4 y h1).trans (am y h1 h2) }
  have hi : coRunF.body[pc]? = some (.callInd false 4) := by rcases hpc with rfl | rfl <;> rfl
  have qn : ∀ {R : Ends} {d : Nat}, R.quits → ∀ s g Kt B KB w, R ≠ .thr d s g Kt B KB w := fun q s g Kt B KB w e => by rw [e] at q; exact q
  rcases F0.ok κ s _ _ _ E4 with ⟨R, q1, q2, q3, q4⟩ | ⟨s5, K5, w5, q1, q2, q3, q4, past⟩
  · exact .inl ⟨R, go (qn q2) (.callIndX hF (fit f4.st) hi (by decide) u4.1 u4.2 (by rw [dn1 f4.st]; exact q1) q2), q2, q3, q4⟩
  -- the value
  obtain ⟨k, l, cl', fv, L', R5, ok, le, en, rs, lv, Fv', ze, hQ⟩ := past.ex
  have f4' : Fr A4 (indK 4 K4) 3 0 sg3 (A.s.reg 17 + 16) (A.s.reg 18) := ⟨f4.st, f4.sl, ⟨ind (by decide) f4.r17.1, f4.r17.2⟩, ⟨ind (by decide) f4.r18.1, f4.r18.2⟩, ⟨ind (by decide) f4.r19.1, f4.r19.2⟩⟩
  have f5 : Fr (A4.back s5 (S.sb j) w5) (kBack (indK 4 K4) K5) 3 0 sg3 (s5.reg 17) (s5.reg 18) := f4'.back ⟨q2 17 (by simp), rfl⟩ ⟨q2 18 (by simp), rfl⟩ ⟨q2 19 (by simp), q3⟩
  obtain ⟨A6, K6, f6, k6, sm6, m6, r6⟩ := run_d (E := S.Y.env j κ) (P := P) (gc := S.gc) hF z4 (by exact (past.bs.cx md R5).cc) hpc f5 (show kBack _ K5 16 = false from q2 16 (by simp))
  have m6 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A6.s.mem y.toNat = s5.mem y.toNat := m6
  have fs6 : A6.sb.fs = S.Y.fs j := by rw [sm6.sb]; rfl
  have b6 := past.bs.keep fun y h _ => m6 y h
  have R6 := R5.area hS zh fun y h _ => m6 y h
  have st6 : Bind.Stk keys c A6.s.mem bound := stk_off past.st past.bs.bs (Nat.le_of_lt bound_n) fun y h => m6 y ((hS.O (zz.V y h)).2 j)
  have H6 := hb_of hS md R6 b6 st6 dis
  obtain ⟨s7, K7, r7, v16, v17, v18, v19, m7⟩ := run_e (E := S.Y.env j κ) (P := P) (gc := S.gc) hF z4 H hb hc (by rw [fs6]; exact H6) o f6 k6.1 fs6 (by rw [sm6.hd, sm6.hd0]; show A4.hd = A4.hd0 + 1; omega)
  have m7 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y → ¬ Rg (c.ex.toNat / 2 + 16 * ix + 8) 8 y → s7.mem y.toNat = A6.s.mem y.toNat := by rw [← fs6]; exact m7
  have mz : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zb keys c y → s7.mem y.toNat = s5.mem y.toNat := fun y h1 h2 => (m7 y h1 (H6.zb o h2).1 (H6.zb o h2).2).trans (m6 y h1)
  have nz : ∀ y, ¬ S.W j y → ¬ Zb keys c y := fun y h1 h2 => h1 (hS.VW (zz.V y h2))
  have e16 : s7.reg 16 = s5.reg 16 := v16.2.trans (k6.2.trans rfl)
  refine .inr ⟨s7, K7, w5, go (fun _ _ _ _ _ _ e => nomatch e) (.callInd (b := S.sb j) (w := w5) hF (fit f4.st) hi (by decide) u4.1 u4.2 (by rw [dn1 f4.st]; exact q1) (r6 _ ?_)), fun x hx => ?_, v19.2, by rw [e16]; exact q4, ?_⟩
  · have e1 : A6.sb = S.sb j := sm6.sb
    have e2 : A6.w = w5 := sm6.w
    rw [← e1, ← e2]; exact r7
  · rcases hx with rfl | rfl | rfl | rfl
    · exact v16.1
    · exact v17.1
    · exact v18.1
    · exact v19.1
  · rw [v17.2, v18.2, e16]
    exact
      { bs := past.bs.keep fun y h h' => mz y h (nz y h')
        st := H6.st.put H6.cx.bs H6.len o.1 fun y hy y1 y2 => m7 y ((hS.O (zz.V y hy)).2 j) y1 y2
        ex := ⟨k, l, cl', fv, L', R5.area hS zz mz, ok, le, en, rs.area hS zz mz, zz.live hS mz lv, Fv'.keep fun y h h' => mz y h (nz y h'), ze,
          fun t M' ht hM => hQ t M' ht fun q h1 h2 h3 => (hM q h1 h2 h3).trans (wrs_pt (writeN_pt (mz q h1 h3)))⟩ }
end Mvmproof.Co.Entry
