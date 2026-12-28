import Mvmproof.Proofs.CoCont
import Mvmproof.Proofs.CoGot

/-!
# `%co-run`

`run_ok`: `%co-run` does what the middle of `%co-entry` asks of it (`RunOk`), if the function it finds in `*co-fns*` does what `UserOk` says.  `UserOk` is the assumption on the user's function.  A collection may come at any heap check on the way.
-/
namespace Mvmproof.Co.Entry
variable [Gca]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Progv Mvmproof.Co.Catch
variable {ι : Type} [DecidableEq ι] {S : Sys ι}

/-- The first value, which `%co-run` calls the function with. -/
def val1 (S : Sys ι) (s : Stt) : UInt64 := readZ s.mem (S.c2 + 7) 8
/-- The time the coroutine was entered, in the state `s`. -/
def bas0 (S : Sys ι) (s : Stt) : Bas := ⟨S.e, s.mem, (s.reg 12).toNat, val1 S s⟩

theorem At.got {j : ι} {z d : Nat} {c : Bc} {κ : Nat → Ans} {s : Stt} {A : Act} {K : Nat → Bool} (a : At S j z d c κ s A K) (hS : S.Ok) (bk : BcOk S j c) :
    Got S j c κ s (bas0 S s) [] S.e _root_.id A.s.mem A.w (A.s.reg 17) (A.s.reg 18) := by
  have zh := (bk.hp hS).zh
  have lo := a.runs.all.2.lo
  have va := a.va
  have m : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zh c S.h0 S.h1 y → A.s.mem y.toNat = Co.wrs (begW S.G S.c2 (S.id j)) s.mem y.toNat := fun y h1 h2 => a.m y h1 fun q => h2 (.inl q)
  refine ⟨⟨hS, a.runs, a.bs, a.bnd, by rw [a.w]; exact .nil, by rw [a.w]; exact ⟨[], rfl, fun _ h => nomatch h⟩, a.ent⟩, ?_, fun x hx => zh.rd hS m (swU hx), (zh.rd hS m (.inr (.inl rfl))).trans (rd_same _ _)⟩
  refine .of_eq (fun _ _ h => h) (fun y h => by rw [va] at h; exact h) (fun y h => ?_) (rts_um hS bk (by show _ ≤ (s.reg 12).toNat; rw [← va]; exact lo))
  have h1 : ¬ CcW (S.Y.fs j) y := fun q => h (.inr (.inl (.inl ⟨j, q⟩)))
  exact (a.m y h1 fun q => h (.inr (.inr (.inl q)))).trans (wrs_in (W := fun y => ∃ a, SwW S a ∧ El a y) (fun q => h (.inr (.inr (.inr q)))) (by
    simp only [begW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun i hi => ⟨_, .inr (.inr ⟨j, .inl rfl⟩), i, hi, rfl⟩, fun i hi => ⟨_, .inr (.inl rfl), i, hi, rfl⟩⟩))

/-- How a function is entered with the arguments `ar` before anything has switched: `d` handlers armed, the environment `ce` in place if it is a closure.  `ar` and `ce` are the words of the time `b`: since then the
collections made `ρ` of them.  The first `n` argument registers are known: those past the arguments are NIL. -/
structure AtU (S : Sys ι) (j : ι) (z d : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (b : Bas) (ar : List UInt64) (n : Nat) (ce : Option UInt64) (e : Ep) (ρ : UInt64 → UInt64) (A : Act) (K : Nat → Bool) : Prop where
  good : ∀ n, S.Y.Good j (κ n)
  ent : Entered S.P j κ s []
  inn : S.In j s.mem (s.reg 12) (s.reg 14)
  al : (S.Y.lo j + z) % 8 = 0
  sp : (s.reg 4).toNat = S.Y.lo j + z
  sp0 : s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0)
  st : A.stack = []
  r : ∀ i, i < n → K i = false ∧ A.s.reg i = ρ (ar.getD i nilWord)
  r17 : K 17 = false
  r18 : K 18 = false
  r19 : K 19 = false ∧ A.s.reg 19 = nilWord
  na : readZ A.s.mem (S.Y.fs j + nargsA) 4 = UInt64.ofNat ar.length
  cenv : ∀ e, ce = some e → A.cenv = some (ρ e)
  sb : A.sb = S.sb j
  hd : A.hd = d
  hd0 : A.hd0 = d
  got : Got S j c κ s b (ar ++ ce.toList) e ρ A.s.mem A.w (A.s.reg 17) (A.s.reg 18)

/-- What the user's function, the program's `g`, may do: it ends the run, or switches away for good, or returns a value, its bindings undone, or ends in an error it does not handle: a longjmp to the last of the
three handlers over it, which is `%co-run`'s, its bindings undone.  `z'`: the stack it has. -/
def Fin1 (S : Sys ι) (P : Prog) (main j : ι) (z z' h : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (g : Nat) (A : Act) (K : Nat → Bool) : Prop :=
  Quit S P j z' κ s g 0 A K ∨
  (∃ e ρ s1 K1 w, (S.at e).Ok ∧ Runs (S.Y.env j κ) P S.gc g 0 z' A K (.moved ρ (.ret s1 K1 (S.sb j) w)) ∧ (∀ v, v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 → K1 v = false) ∧ s1.reg 19 = nilWord ∧
    S.Vg (s1.reg 16) ∧ Past (S.at e) main j c bound κ s s1.mem w (s1.reg 17) (s1.reg 18) (s1.reg 16)) ∨
  Throws S P main j z' (h + 3) c κ s g 0 A K (TakeOk S P main j z (down 8 0 (down coEntryN 0 z)) (h + 2) c κ s)

/-- **What is asked of the user's function**, entered in the state `s` of the coroutine with the arguments `ar`, words of the time `b`, whatever the collections since then. -/
def UserOk (S : Sys ι) (P : Prog) (main j : ι) (z z' h : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (b : Bas) (g : Nat) (ar : List UInt64) (n : Nat) (ce : Option UInt64) : Prop :=
  ∀ e ρ A K, AtU S j z (h + 3) c κ s b ar n ce e ρ A K → Fin1 S P main j z z' h c κ s g A K

/-- `w`, at the time `b`, is a function (`FnC`) that does what is asked. -/
def Good1 (S : Sys ι) (P : Prog) (main j : ι) (z h : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (b : Bas) (w : UInt64) : Prop :=
  ∃ g pre ce, FnC (S.Y.env j κ) P ((S.at b.e).Wm c b.n) b.e.ob (S.Y.fs j) b.m w g pre ce ∧ UserOk S P main j z (down 8 0 (down coEntryN 0 z)) h c κ s b g (pre ++ [b.v]) 4 ce

/-- **What is asked of `%native-sym-resolve`** when the function is given as the symbol `w`: the same, but what it returns is a function that does what is asked of one from then on, and it switches to nobody before.
(`hit_res`: for a symbol that is in the cache it is so.) -/
def ResOk (S : Sys ι) (P : Prog) (main j : ι) (z h : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (w : UInt64) : Prop :=
  ∀ e ρ A K, AtU S j z (h + 3) c κ s (bas0 S s) [w] 4 none e ρ A K →
    Quit S P j (down 8 4 (down coEntryN 0 z)) κ s symResolve 0 A K ∨
    (∃ e1 ρ1 s1 K1 w1, Runs (S.Y.env j κ) P S.gc symResolve 0 (down 8 4 (down coEntryN 0 z)) A K (.moved ρ1 (.ret s1 K1 (S.sb j) w1)) ∧ (∀ v, v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 → K1 v = false) ∧ s1.reg 19 = nilWord ∧
      Got S j c κ s ⟨e1, s1.mem, (s1.reg 17).toNat, ρ1 (ρ (val1 S s))⟩ [s1.reg 16] e1 _root_.id s1.mem w1 (s1.reg 17) (s1.reg 18) ∧ Good1 S P main j z h c κ s ⟨e1, s1.mem, (s1.reg 17).toNat, ρ1 (ρ (val1 S s))⟩ (s1.reg 16)) ∨
    Throws S P main j (down 8 4 (down coEntryN 0 z)) (h + 3) c κ s symResolve 0 A K (TakeOk S P main j z (down 8 0 (down coEntryN 0 z)) (h + 2) c κ s)

/-- What a coroutine finds in `*co-fns*` when it is entered: at its id a function that does what `UserOk` says, or a symbol the resolver makes one of. -/
structure FnAt (S : Sys ι) (P : Prog) (main j : ι) (z h : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (w : UInt64) : Prop where
  el : Wd (S.Y.env j κ) (S.Wm c (s.reg 12).toNat) (S.Y.fs j) s.mem (S.el j) 8 w
  nn : w ≠ nilWord
  fn : Good1 S P main j z h c κ s (bas0 S s) w ∨ IsSym (S.Y.env j κ) (S.Wm c (s.reg 12).toNat) S.e.ob (S.Y.fs j) s.mem w ∧ ResOk S P main j z h c κ s w

theorem getD_mv {ρ : UInt64 → UInt64} (h : ρ nilWord = nilWord) (l : List UInt64) (i : Nat) : (l.map ρ).getD i nilWord = ρ (l.getD i nilWord) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? with
  | none => exact h.symm
  | some => rfl

set_option maxHeartbeats 1000000 in
/-- **`%co-run`.** -/
theorem run_ok {P : Prog} {main j : ι} {z h : Nat} {c : Bc} {cw : UInt64} (hS : S.Ok) (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) (hF : P.fn Progv.coRun = some coRunF)
    (hz : 8000 ≤ z) (hh : h + 2 < 512) (md : (S.gp j).md = 2) (bk : BcOk S j c) (hq : QgcOk S j c) (al : (S.Y.lo j + z) % 8 = 0) (pw : P.ptr cw = some 5300) (lcw : cw &&& 7 ≠ 1)
    (rep : ∀ κ s, RepOk S P main j z (down 8 0 (down 8 0 (down coEntryN 0 z))) (h + 3) c κ s (TakeOk S P main j z (down 8 0 (down 8 0 (down coEntryN 0 z))) (h + 2) c κ s))
    (fn : ∀ (κ : Nat → Ans) (s : Stt), (∀ n, S.Y.Good j (κ n)) → S.In j s.mem (s.reg 12) (s.reg 14) → s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0) → ∃ w, FnAt S P main j z h c κ s w) :
    RunOk S P main j z h c := by
  intro κ s A K a
  obtain ⟨ix, o⟩ : ∃ ix, Solo bound kb ix := ⟨42, solo_kb⟩
  have fa : ∀ e, (S.at e).Ok → HpOk (S.at e) j c := fun e h => (bk.at e).hp h
  obtain ⟨w, F0⟩ := fn κ s a.good a.inn a.sp0
  have fsb : A.sb.fs = S.Y.fs j := by rw [a.sb]; rfl
  have dn : down coEntryN 0 z = z - 1776 := by unfold down; rw [show frameBytes coEntryN = 1760 from by decide]; omega
  have z4 : 4000 ≤ down coEntryN 0 z := by rw [dn]; omega
  have z5 : down 8 0 (down coEntryN 0 z) = z - 1776 - 176 := by unfold down; rw [show frameBytes 8 = 160 from by decide]; unfold down at dn; rw [dn]; omega
  have cc : ∀ y, CcW (S.Y.fs j) y → (S.Y.env j κ).O y := (a.bs.cx md a.runs).cc
  have ft : ∀ {m}, m ≤ 7 → Fits 8 m (down coEntryN 0 z) := fun h => fits8 hF z4 h
  have ks : ∀ {K2 : Nat → Bool} v, spilled v = false → K2 v = false → (K2 v || spilled v) = false := fun v h h' => by rw [h, h']; rfl
  have G0 := a.got hS bk
  -- to the first call
  obtain ⟨A1, K1, sg1, f1, g0, g1, sm1, m1, k0, na1, r1⟩ := run_a (E := S.Y.env j κ) (gc := S.gc) hF z4 (by rw [fsb]; exact cc) a.st a.r0 a.r1 ⟨a.r17, rfl⟩ ⟨a.r18, rfl⟩ a.r19 (by rw [fsb]; exact a.na)
  rw [fsb] at m1 na1
  have G1 : Got S j c κ s (bas0 S s) [] S.e _root_.id A1.s.mem A1.w (A1.s.reg 17) (A1.s.reg 18) := by rw [f1.r17.2, f1.r18.2, sm1.w]; exact G0.cc bk m1
  have sb1 : A1.sb = S.sb j := sm1.sb.trans a.sb
  have fit : ∀ {B : Act}, B.stack = [] → Fits coRunF.n B.stack.length (down coEntryN 0 z) := fun e => by rw [e]; exact ft (Nat.zero_le _)
  have dn1 : ∀ {B : Act}, B.stack = [] → down coRunF.n B.stack.length (down coEntryN 0 z) = down 8 0 (down coEntryN 0 z) := fun e => by rw [e]; rfl
  rcases push_S (P := P) (A := A1.sub coRunF.n) (K := fun v => K1 v || spilled v) (z := down 8 0 (down coEntryN 0 z)) (show Cur S j c κ s [] A1.s.mem A1.w (A1.s.reg 17) (A1.s.reg 18) from G1.cur) H hb hc bk md (by rw [z5]; omega) sb1 rfl rfl
      (by rw [z5]; omega) (ks 0 rfl k0.1) (ks 17 rfl f1.r17.1) (ks 18 rfl f1.r18.1) ⟨ks 19 rfl f1.r19.1, f1.r19.2⟩ na1 (fun _ => .of (by show A1.s.reg 0 &&& 15 ≠ 15; rw [k0.2]; decide)) with
    ⟨R, q1, q2, q3, q4⟩ | ⟨e1, ρ1, s2, K2, w2, q, k16, k17, k18, k19, stp⟩
  · exact .inl ⟨R, r1 _ (.callX hF (fit f1.st) rfl (by rw [dn1 f1.st]; exact q1) q2), q2, q3, q4⟩
  have G2 : Got S j c κ s (bas0 S s) [] e1 ρ1 s2.mem w2 (s2.reg 17) (s2.reg 18) := G1.stp (stp _ fun x hx => by
    obtain rfl := List.mem_singleton.mp hx
    exact ups_slot (i := 1) (by decide) ((f1.sl 1 (by decide)).trans (congrArg some g1)))
  have hT := G2.cur.ok
  have ra1 : ∀ x : UInt64, x &&& 7 ≠ 1 → ρ1 x = x := fun x hx => G2.cor.low hx
  -- the list that was
  obtain ⟨A3, K3, sg3, f3, t3, t3', sm3, m3, r3⟩ := run_b (E := S.Y.env j κ) (P := P) (gc := S.gc) hF z4 (A := (A1.mv ρ1).back s2 (S.sb j) w2) cc ((f1.mv ρ1).back ⟨k17, rfl⟩ ⟨k18, rfl⟩ k19) (show kBack K1 K2 16 = false from k16.1)
  have m3 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A3.s.mem y.toNat = s2.mem y.toNat := m3
  have sb3 : A3.sb = S.sb j := sm3.sb
  have fs3 : A3.sb.fs = S.Y.fs j := by rw [sb3]; rfl
  have hd3 : A3.hd = h + 2 := sm3.hd.trans (sm1.hd.trans a.hd)
  have hd30 : A3.hd0 = h + 2 := sm3.hd0.trans (sm1.hd0.trans a.hd0)
  have G3 : Got S j c κ s (bas0 S s) [] e1 ρ1 A3.s.mem A3.w (s2.reg 17) (s2.reg 18) := by rw [show A3.w = w2 from sm3.w]; exact G2.cc bk m3
  have s30 : sg3 0 = S.id j := (t3 0 (by decide)).trans ((congrArg ρ1 g0).trans (ra1 _ (hS.id j).ra))
  have s31 : sg3 1 = ρ1 (val1 S s) := (t3 1 (by decide)).trans (congrArg ρ1 g1)
  -- the function
  have h0' : S.h0 ≤ (s.reg 12).toNat := by rw [← a.va]; exact a.runs.all.2.lo
  have R3 := G3.cur.runs.all
  obtain ⟨elv, lw⟩ := el_go hS G3.cur.ok bk h0' a.inn.all R3 G3.cor j κ F0.el
  have T3 := G3.tr
  obtain ⟨cl, L, F3⟩ := R3.fv hT j κ
  have H3 := G3.cur.hb (bk.at e1) md
  have E3 : Elt (S.Y.env j κ) S.gc ((S.at e1).W j) S.G ((S.at e1).gp j) c A3 K3 sg3 (s2.reg 17) (s2.reg 18) cl e1.vf L (ρ1 w) :=
    .of (by rw [fs3]; exact H3.cx) G3.cur.st bound_kf (by rw [fs3, s30]; exact F3) (by rw [s30]; exact hS.id j) f3 (by rw [s30]; exact elv) (T3.nn lw F0.nn)
  have fk : ∀ {A' : Act} {K' : Nat → Bool} {m : Nat} {sg' : Nat → UInt64} {va' vl' : UInt64}, Fr A' K' 3 m sg' va' vl' → FrK A' K' k3 m sg' va' vl' := fun f =>
    ⟨f.st, fun i hi => f.sl i (by unfold k3 at hi; simpa using hi), f.r17, f.r18, f.r19⟩
  have hd3' : A3.arm.hd = h + 3 := by show A3.hd + 1 = _; rw [hd3]
  -- from the `setjmp` on to anywhere, but for a longjmp back to it
  have pr : ∀ R, Runs (S.Y.env j κ) P S.gc Progv.coRun 22 (down coEntryN 0 z) A3 K3 R → Runs (S.Y.env j κ) P S.gc Progv.coRun 0 (down coEntryN 0 z) A K (R.mv ρ1) := fun R hR =>
    r1 _ (.callG (b := S.sb j) (w := w2) hF (fit f1.st) rfl (by rw [dn1 f1.st]; exact q) (r3 _ hR))
  have go : ∀ {R}, (R.to ≠ some (h + 3)) → Runs (S.Y.env j κ) P S.gc Progv.coRun 23 (down coEntryN 0 z) A3.arm (kArm K3) R → Runs (S.Y.env j κ) P S.gc Progv.coRun 0 (down coEntryN 0 z) A K (R.mv ρ1) := fun n hR =>
    pr _ (.setjmp hF (fit f3.st) rfl fs3 (by omega) hR (by rw [hd3]; exact n))
  have qn : ∀ {R : Ends} {d : Nat}, R.quits → R.to ≠ some d := fun q => by rw [q.to]; nofun
  -- an error in what is called
  have err : ∀ {m : Nat} {B : Act} {KB : Nat → Bool} {sg4 : Nat → UInt64} {va4 vl4 : UInt64} {e : Ep} {ρ : UInt64 → UInt64} {s5 : Mvmproof.S} {K5 : Nat → Bool} {w5 : List Ev}, (S.at e).Ok → Fr B KB 3 m sg4 va4 vl4 → sg4 0 = S.id j →
      Runs (S.Y.env j κ) P S.gc Progv.coRun 23 (down coEntryN 0 z) A3.arm (kArm K3) (.moved ρ (.thr (h + 3) s5 S.gs K5 B KB w5)) → (∀ v, v = 17 ∨ v = 18 ∨ v = 19 → K5 v = false) → s5.reg 19 = nilWord →
      Past (S.at e) main j c bound κ s s5.mem w5 (s5.reg 17) (s5.reg 18) nilWord → (Flc (S.at e) j c κ s5.mem ∨ TakeOk S P main j z (down 8 0 (down coEntryN 0 z)) (h + 2) c κ s) →
      RunRes S P main j z c κ s A K := by
    intro m B KB sg4 va4 vl4 e ρ s5 K5 w5 hT f4 e0 q1 q2 q3 past tk
    obtain ⟨A5, K5', f5, k5, sb5, hd5, hd5', w5', m5, r5⟩ := land_run (ps := 22) hF (ft (Nat.zero_le _)) rfl (by omega) sb3 (fk f3) (fk f4) (by rw [hd3]; exact q1) q2 q3
    have pre : ∀ R, Runs (S.Y.env j κ) P S.gc Progv.coRun 23 (down coEntryN 0 z) A5 K5' R → Runs (S.Y.env j κ) P S.gc Progv.coRun 0 (down coEntryN 0 z) A K ((R.mv ρ).mv ρ1) := fun R hR => pr _ (r5 _ hR)
    rcases fail_run (S := S.at e) hT H hb hc hF (z' := down coEntryN 0 z) ⟨by rw [dn]; omega, by rw [dn]; omega⟩ hh md (bk.at e) hq (by show (S.Y.lo j + _) % 8 = 0; rw [dn]; omega) pw lcw a.good a.ent a.sp a.sp0 (rep κ s) f5 k5 e0 sb5 (hd5.trans hd3) (hd5'.trans hd30)
      (by rw [m5, w5']; exact past) (by rw [m5]; exact tk) with ⟨R, q1, q2, q3, q4⟩ | ⟨e', ρ', s7, K7, w7, hT', q1, q2, q3, q4, p7⟩
    · exact .inl ⟨R, by have := pre _ q1; rwa [q2.mv, q2.mv] at this, q2, q3, q4⟩
    · exact .inr ⟨e', _, s7, K7, w7, hT', pre _ q1, q2, q3, by rw [q4]; exact ⟨by decide, .of (by decide)⟩, by rw [q4]; exact p7⟩
  have ent : ∀ {A4 : Act} {K4 Ki : Nat → Bool} {m : Nat} {sg4 : Nat → UInt64} {va4 vl4 : UInt64} {b : Bas} {e : Ep} {ρ : UInt64 → UInt64} {ar : List UInt64} {ce : Option UInt64}, Fr A4 K4 3 m sg4 va4 vl4 → (∀ v, v ≠ 4 → K4 v = false → Ki v = false) →
      A4.sb = S.sb j → A4.hd = h + 3 → (∀ i, i < 4 → K4 i = false ∧ A4.s.reg i = ρ (ar.getD i nilWord)) → readZ A4.s.mem (S.Y.fs j + nargsA) 4 = UInt64.ofNat ar.length → (∀ e, ce = some e → A4.cenv = some (ρ e)) →
      Got S j c κ s b (ar ++ ce.toList) e ρ A4.s.mem A4.w va4 vl4 → AtU S j z (h + 3) c κ s b ar 4 ce e ρ (A4.sub 8) (fun v => Ki v || spilled v) := by
    intro A4 K4 Ki m sg4 va4 vl4 b e ρ ar ce f4 ki sb4 hd4 r na ce4 G4
    exact
      { good := a.good, ent := a.ent, inn := a.inn, al := al, sp := a.sp, sp0 := a.sp0, st := rfl
        r := fun i hi => ⟨ks i (by obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
                                   all_goals rfl) (ki i (by omega) (r i hi).1), (r i hi).2⟩
        r17 := ks 17 rfl (ki _ (by decide) f4.r17.1), r18 := ks 18 rfl (ki _ (by decide) f4.r18.1), r19 := ⟨ks 19 rfl (ki _ (by decide) f4.r19.1), f4.r19.2⟩
        na := na, cenv := ce4, sb := sb4, hd := hd4, hd0 := hd4
        got := by
          show Got S j c κ s b _ e ρ A4.s.mem A4.w (A4.s.reg 17) (A4.s.reg 18)
          rw [f4.r17.2, f4.r18.2]; exact G4 }
  -- from the look at the function on
  have disp : ∀ {A5 : Act} {K5 : Nat → Bool} {sg5 : Nat → UInt64} {va5 vl5 w' : UInt64} {b : Bas} {X : List UInt64} {e : Ep} {ρ σ : UInt64 → UInt64}, (S.at b.e).Ok → Fr A5 K5 3 0 sg5 va5 vl5 → sg5 0 = S.id j → A5.sb = S.sb j → A5.hd = h + 3 → A5.hd0 = h + 2 →
      Got S j c κ s b X e ρ A5.s.mem A5.w va5 vl5 → Ag A5 K5 (ρ b.v) (ρ w') → Lk b.e.ob (b.v :: X) ((S.at b.e).Um c b.n) b.m w' → Good1 S P main j z h c κ s b w' →
      (∀ R, Runs (S.Y.env j κ) P S.gc Progv.coRun 125 (down coEntryN 0 z) A5 K5 R → Runs (S.Y.env j κ) P S.gc Progv.coRun 23 (down coEntryN 0 z) A3.arm (kArm K3) (R.mv σ)) →
      RunRes S P main j z c κ s A K := by
    intro A5 K5 sg5 va5 vl5 w' b X e ρ σ hB f5 s50 sb5 hd5 hd50 G5 ag lw' ⟨g, pre, ce, fw, ok⟩ rr
    have fs5 : A5.sb.fs = S.Y.fs j := by rw [sb5]; rfl
    obtain ⟨fw', lks⟩ := G5.tr.fnC fw lw'
    obtain ⟨pc, A4, K4, Ki, site, f4, sm4, m4, u, ue, na4, r4⟩ := run_s (E := S.Y.env j κ) (P := P) (gc := S.gc) hF z4 (by rw [fs5]; exact cc) f5 ag (by rw [fs5]; exact fw')
    rw [fs5] at m4 na4
    have sb4 : A4.sb = S.sb j := sm4.sb.trans sb5
    have hd4 : A4.hd = h + 3 := sm4.hd.trans hd5
    have hd40 : A4.hd0 = h + 2 := sm4.hd0.trans hd50
    have em : pre.map ρ ++ [ρ b.v] = (pre ++ [b.v]).map ρ := by rw [List.map_append]; rfl
    rw [em] at u na4
    have E4 := ent (b := b) (e := e) (ρ := ρ) (ar := pre ++ [b.v]) (ce := ce) f4 site.ki sb4 hd4 (fun i hi => ⟨(u i hi).1, (u i hi).2.trans (getD_mv G5.nil _ i)⟩) (by rw [na4, List.length_map]) (fun x hx => ue _ (by rw [hx]; rfl))
      (by
        rw [sm4.w]
        refine (G5.sub fun x hx => ?_).cc bk m4
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact lks x (List.mem_append_left _ hx)
          · obtain rfl := List.mem_singleton.mp hx; exact .kn (by simp)
        · exact lks x (List.mem_append_right _ hx))
    rcases ok _ _ _ _ E4 with ⟨R, q1, q2, q3, q4⟩ | ⟨e, ρ2, s5, K5, w5, hT, q1, q2, q3, q4, past⟩ | ⟨e, ρ2, s5, K5, B, KB, w5, hT, q1, q2, q3, past, tk⟩
    · refine .inl ⟨R, ?_, q2, q3, q4⟩
      have := rr _ (r4 _ (site.quit _ q1 q2))
      rw [q2.mv] at this
      have := go (qn q2) this
      rwa [q2.mv] at this
    -- an error
    rotate_left
    · exact err hT (f4.mv ρ2) ((congrArg ρ2 s50).trans (hS.fix a.good q1 (.inl (hS.id j).ra))) (rr _ (r4 _ (site.thr _ _ _ _ _ _ _ _ q1))) q2 q3 past tk
    -- the value
    obtain ⟨zT, dT, -⟩ := fa e hT
    have zU : Zok (S.at e) j (Zb keys c) := (fa e hT).zz
    obtain ⟨k, l, R5, ok, le, en, rs, lv, hQ⟩ := past.ex
    have ind : ∀ {v}, v ≠ 4 → K4 v = false → Ki v = false := fun h h' => site.ki _ h h'
    have f4' : Fr A4 Ki 3 0 sg5 va5 vl5 := ⟨f4.st, f4.sl, ⟨ind (by decide) f4.r17.1, f4.r17.2⟩, ⟨ind (by decide) f4.r18.1, f4.r18.2⟩, ⟨ind (by decide) f4.r19.1, f4.r19.2⟩⟩
    have f5 : Fr ((A4.mv ρ2).back s5 (S.sb j) w5) (kBack Ki K5) 3 0 (fun i => ρ2 (sg5 i)) (s5.reg 17) (s5.reg 18) := (f4'.mv ρ2).back ⟨q2 17 (by simp), rfl⟩ ⟨q2 18 (by simp), rfl⟩ ⟨q2 19 (by simp), q3⟩
    obtain ⟨A6, K6, f6, k6, sm6, m6, r6⟩ := run_d (E := S.Y.env j κ) (P := P) (gc := S.gc) hF z4 (by exact (past.bs.cx md R5).cc) site.at_ f5 (show kBack _ K5 16 = false from q2 16 (by simp))
    have m6 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A6.s.mem y.toNat = s5.mem y.toNat := m6
    have fs6 : A6.sb.fs = S.Y.fs j := by rw [sm6.sb]; rfl
    have b6 := past.bs.keep fun y h _ => m6 y h
    have R6 := R5.area hT zU fun y h _ => m6 y h
    have st6 : Bind.Stk keys c A6.s.mem bound := stk_off past.st past.bs.bs (Nat.le_of_lt bound_n) fun y h => m6 y ((hT.O (zU.V y h)).2 j)
    have H6 := hb_of hT md R6 b6 st6 dT zU.nb zT.vb
    obtain ⟨s7, K7, r7, v16, v17, v18, v19, m7, ck7⟩ := exitF_run coExit (E := S.Y.env j κ) (P := P) (gc := S.gc) hF z4 H hb hc (by rw [fs6]; exact H6) o f6 k6.1 fs6 (by rw [sm6.hd, sm6.hd0]; show A4.hd = A4.hd0 + 1; omega)
    have m7 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y → ¬ Rg (c.ex.toNat / 2 + 16 * ix + 8) 8 y → s7.mem y.toNat = A6.s.mem y.toNat := by rw [← fs6]; exact m7
    have mz : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zb keys c y → s7.mem y.toNat = s5.mem y.toNat := fun y h1 h2 => (m7 y h1 (H6.zb o h2).1 (H6.zb o h2).2).trans (m6 y h1)
    have nz : ∀ y, ¬ (S.at e).W j y → ¬ Zb keys c y := fun y h1 h2 => h1 (hT.VW (zU.V y h2))
    have e16 : s7.reg 16 = s5.reg 16 := v16.2.trans (k6.2.trans rfl)
    have fin := r7
    rw [show A6.sb = S.sb j from sm6.sb, show A6.w = w5 from sm6.w] at fin
    refine .inr ⟨e, _, s7, K7, w5, hT, go (R := .moved _ (.ret _ _ _ _)) (by nofun) (rr _ (r4 _ (site.ret _ _ _ _ _ _ q1 (r6 _ fin)))), fun x hx => ?_, v19.2, by rw [e16]; exact q4, ?_⟩
    · rcases hx with rfl | rfl | rfl | rfl
      · exact v16.1
      · exact v17.1
      · exact v18.1
      · exact v19.1
    · rw [v17.2, v18.2, e16]
      exact
        { bs := past.bs.keep fun y h h' => mz y h (nz y h')
          st := H6.st.put H6.cx.bs H6.len o.1 (fun y hy y1 y2 => m7 y ((hT.O (zU.V y hy)).2 j) y1 y2) ck7
          ex := ⟨k, l, R5.area hT zU mz, ok, le, en, rs.area hT zU mz, zU.live hT mz lv,
            fun t M' ht hM => hQ t M' ht fun q h1 h2 h3 h4 h5 => (hM q h1 h2 h3 h4 h5).trans (wrs_pt (writeN_pt (mz q h1 h3)))⟩ }
  have G3a : Got S j c κ s (bas0 S s) [] e1 ρ1 A3.s.mem A3.w (s2.reg 17) (s2.reg 18) := G3
  rcases F0.fn with gd | ⟨sy, ro⟩
  · -- it is a function
    have ⟨g, pre, ce, fw, _⟩ := gd
    obtain ⟨A5, K5, f5, sm5, m5, ag, r5⟩ := run_n (E := S.Y.env j κ) (P := P) (gc := S.gc) hF z4 H E3 (by rw [fs3]; exact (T3.fnC fw lw).1.noSym)
    rw [fs3] at m5
    rw [s31] at ag
    exact disp (σ := _root_.id) hS f5 s30 (sm5.sb.trans sb3) (sm5.hd.trans hd3') (sm5.hd0.trans hd30) (by rw [show A5.w = A3.w from sm5.w]; exact G3.cc bk m5) ag lw gd fun R hR => r5 _ (hS.still hF f5.st (ft (Nat.zero_le _)) (by rw [dn]; omega) hR)
  -- it is a symbol
  obtain ⟨A5, K5, sg5, f5, t5, n5, t5', sm5, m5, u0, na5, r5⟩ := run_y (E := S.Y.env j κ) (P := P) (gc := S.gc) hF z4 H E3 (by rw [fs3]; exact T3.sym sy lw)
  rw [fs3] at m5 na5
  have l5 : A5.stack.length = 4 := by rw [f5.st]; rfl
  have ft5 : Fits coRunF.n A5.stack.length (down coEntryN 0 z) := by rw [l5]; exact ft (by decide)
  have dn5 : down 8 4 (down coEntryN 0 z) = down coRunF.n A5.stack.length (down coEntryN 0 z) := by rw [l5]; rfl
  have sb5 : A5.sb = S.sb j := sm5.sb.trans sb3
  have hi5 : coRunF.body[119]? = some (.call symResolve) := rfl
  have E5 := ent (Ki := K5) (b := bas0 S s) (e := e1) (ρ := ρ1) (ar := [w]) (ce := none) f5 (fun _ _ h => h) sb5 (sm5.hd.trans hd3') (fun i hi => ⟨(u0 i hi).1, (u0 i hi).2.trans (getD_mv G3.nil [w] i)⟩) na5 (fun e h => nomatch h)
    (by rw [show A5.w = A3.w from sm5.w]; exact (G3.sub fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact lw).cc bk m5)
  rcases ro _ _ _ _ E5 with ⟨R, q1, q2, q3, q4⟩ | ⟨e6, ρ6, s6, K6, w6, q1, q2, q3, G6, gd⟩ | ⟨e, ρ, s6, K6, B, KB, w6, hT, q1, q2, q3, past, tk⟩
  · exact .inl ⟨R, by have := go (qn q2) (r5 _ (.callX hF ft5 hi5 (by rw [← dn5]; exact q1) q2)); rwa [q2.mv] at this, q2, q3, q4⟩
  rotate_left
  · exact err hT (f5.mv ρ) ((congrArg ρ ((t5 0 (by decide)).trans s30)).trans (hS.fix a.good q1 (.inl (hS.id j).ra))) (r5 _ (.callGT hF ft5 hi5 (by rw [← dn5]; exact q1))) q2 q3 past tk
  have nil6 : ρ6 nilWord = nilWord := hS.fix a.good q1 (.inr rfl)
  have f6 : Fr ((A5.mv ρ6).back s6 (S.sb j) w6) (kBack K5 K6) 3 4 (fun i => ρ6 (sg5 i)) (s6.reg 17) (s6.reg 18) := (f5.mv ρ6).back ⟨q2 17 (by simp), rfl⟩ ⟨q2 18 (by simp), rfl⟩ ⟨q2 19 (by simp), q3⟩
  obtain ⟨A7, K7, f7, sm7, m7, ag, r7⟩ := run_r (E := S.Y.env j κ) (P := P) (gc := S.gc) hF z4 (by exact cc) f6 (show kBack _ K6 16 = false from q2 16 (by simp)) (fun i hi => (congrArg ρ6 (n5 i hi)).trans nil6)
  have m7 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A7.s.mem y.toNat = s6.mem y.toNat := m7
  have ag : Ag A7 K7 (ρ6 (ρ1 (val1 S s))) (s6.reg 16) := by rw [← s31, ← t5']; exact ag
  exact disp (σ := ρ6) G6.cur.ok f7 ((congrArg ρ6 ((t5 0 (by decide)).trans s30)).trans (hS.fix a.good q1 (.inl (hS.id j).ra))) sm7.sb (sm7.hd.trans (sm5.hd.trans hd3')) (sm7.hd0.trans (sm5.hd0.trans hd30)) (by rw [show A7.w = w6 from sm7.w]; exact G6.cc bk m7) ag
    (.kn (by simp)) gd fun R hR => r5 _ (.callG (b := S.sb j) (w := w6) hF ft5 hi5 (by rw [← dn5]; exact q1) (r7 R hR))

/-! ## The condition on the resolver -/
section
variable {E : Env} {gc : Bool} {W W' : UInt64 → Prop} {G : Gc} {p : Gp} {fs : UInt64} {M : Nat → UInt8} (hW : ∀ y, W' y → W y)
include hW

/-- The invariant is of less if more may change; so it is so of less. -/
theorem _root_.Mvmproof.Co.GI.weak (h : GI E gc W G p fs M) (c2 : ∀ i : Nat, i < 8 → W' (p.c2 + 7 + i.toUInt64)) : GI E gc W' G p fs M := by
  have k : ∀ {a n v}, Wd E W fs M a n v → Wd E W' fs M a n v := fun h => Wd.wk h fun y _ q => hW y q
  have kc : ∀ {o k' c}, Cell E W p fs M o k' c → Cell E W' p fs M o k' c := fun h => ⟨k h.at_, h.nn, h.tag, k h.car, h.hp⟩
  have ka : ∀ {a v}, Car E W p.ob fs M a v → Car E W' p.ob fs M a v := fun h => ⟨h.nn, h.tag, k h.at_, h.hp⟩
  have kd : ∀ {a v}, Cdr E W p.ob fs M a v → Cdr E W' p.ob fs M a v := fun h => ⟨h.nn, h.tag, k h.at_, h.hp⟩
  have kh : ∀ {c b}, Chain E W p.ob fs M c b → Chain E W' p.ob fs M c b := fun h => by
    induction h with
    | hit a => exact .hit (ka a)
    | next a b n d _ ih => exact .next (ka a) (ka b) n (kd d) ih
  have kt : Tab E W' p.ob fs M p.c2 := by
    obtain ⟨⟨ht, d0, d1, d2, d3, d4, d5, h, v, L, b, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩, st⟩ := h.tab
    exact ⟨⟨ht, d0, d1, d2, d3, d4, d5, h, v, L, b, k a0, kd a1, kd a2, kd a3, kd a4, kd a5, kd a6, ka a7, ka a8, a9, a10, a11, k a12, a13, a14, k a15, kh a16.1, a16.2⟩, k st⟩
  refine ⟨h.arm.imp fun v h => ⟨h.1, k h.2⟩, k h.cv, h.obj, h.len.imp fun _ h => ⟨k h.1, h.2⟩, kc h.s1, k h.v1, kc h.s2, c2, ?_, fun y hy => h.w y (hW y hy),
    fun g M'' h'' => h.st g M'' fun y h0 h1 h2 => h'' y h0 h1 fun q => h2 (hW y q), h.ctl,
    k h.on, kt, ⟨k h.win.1, h.win.2⟩, fun x a b => ⟨k (h.top x a b).1, (h.top x a b).2⟩, k h.pg.1, h.pg.2⟩
  rcases h.me with ⟨h1, h2⟩ | h1
  · refine .inl ⟨k h1, ?_⟩
    rcases h2 with ⟨a, b⟩ | ⟨a, ⟨v, b, c⟩, d, e⟩
    · exact .inl ⟨a, k b⟩
    · exact .inr ⟨a, ⟨v, b, k c⟩, k d, k e⟩
  · exact .inr ⟨h1.md, h1.lo, h1.hi, k h1.self, h1.ext.imp fun _ h => ⟨h.1, k h.2⟩, k h1.wide, h1.wf, k h1.f1, k h1.f2⟩
theorem _root_.Mvmproof.Co.GCo.weak (h1 : GCo E W p fs M) : GCo E W' p fs M := by
  have k : ∀ {a n v}, Wd E W fs M a n v → Wd E W' fs M a n v := fun h => Wd.wk h fun y _ q => hW y q
  exact ⟨h1.md, h1.lo, h1.hi, k h1.self, h1.ext.imp fun _ h => ⟨h.1, k h.2⟩, k h1.wide, h1.wf, k h1.f1, k h1.f2⟩
end

section
variable {P : Prog} {main j : ι} {z z' h : Nat} {c : Bc} {κ : Nat → Ans} {s : Stt} {b : Bas} {e : Ep} {ρ : UInt64 → UInt64} {M : Nat → UInt8} {w : List Ev} {va vl : UInt64}

/-- What does what is asked with the words of a time does it with those of a later. -/
theorem UserOk.later {g n : Nat} {ar : List UInt64} {ce : Option UInt64} (G : Got S j c κ s b (ar ++ ce.toList) e ρ M w va vl) (u : UserOk S P main j z z' h c κ s b g ar n ce) :
    UserOk S P main j z z' h c κ s ⟨e, M, va.toNat, ρ b.v⟩ g (ar.map ρ) n (ce.map ρ) := by
  intro e2 ρ2 B KB a
  refine u e2 (fun x => ρ2 (ρ x)) B KB
    { good := a.good, ent := a.ent, inn := a.inn, al := a.al, sp := a.sp, sp0 := a.sp0, st := a.st, r := fun i hi => ⟨(a.r i hi).1, (a.r i hi).2.trans (congrArg ρ2 (getD_mv G.nil ar i))⟩, r17 := a.r17, r18 := a.r18, r19 := a.r19
      na := by rw [a.na, List.length_map], cenv := fun x hx => a.cenv _ (by rw [hx]; rfl), sb := a.sb, hd := a.hd, hd0 := a.hd0
      got := G.trans ⟨rfl, rfl, rfl, rfl⟩ (by
        have := a.got
        rwa [show ar.map ρ ++ (ce.map ρ).toList = (ar ++ ce.toList).map ρ by rw [List.map_append]; cases ce <;> rfl] at this) }
theorem Good1.later {X : List UInt64} {r : UInt64} (hB : (S.at b.e).Ok) (G : Got S j c κ s b X e ρ M w va vl) (lr : Lk b.e.ob (b.v :: X) ((S.at b.e).Um c b.n) b.m r) (g : Good1 S P main j z h c κ s b r) :
    Good1 S P main j z h c κ s ⟨e, M, va.toNat, ρ b.v⟩ (ρ r) := by
  obtain ⟨g, pre, ce, fw, ok⟩ := g
  obtain ⟨fw', lk⟩ := G.tr.fnC fw lr
  refine ⟨g, pre.map ρ, ce.map ρ, fw', ?_⟩
  have := UserOk.later (G.sub (X' := pre ++ [b.v] ++ ce.toList) fun x hx => ?_) ok
  · rwa [List.map_append] at this
  · rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact lk x (List.mem_append_left _ hx)
      · obtain rfl := List.mem_singleton.mp hx; exact .kn (by simp)
    · exact lk x (List.mem_append_right _ hx)
end

/-- **The condition on the resolver holds of a symbol that is in the cache** when the coroutine is entered, if what is there is a function that does what is asked of one. -/
theorem hit_res {P : Prog} {main j : ι} {z h : Nat} {c : Bc} {κ : Nat → Ans} {s : Stt} {cl v w r : UInt64} (hS : S.Ok) (H : Fns P) (hR : P.fn symResolve = some Symb.symResF) (hA : P.fn Symb.arefSlowN = some Symb.arefSlowF) (hA1 : P.fn Symb.arefSlow1N = some Symb.arefSlow1F)
    (hz : 4000 ≤ z) (md : (S.gp j).md = 2) (bk : BcOk S j c) (h0 : S.h0 ≤ (s.reg 12).toNat) (hv : Gvc (S.Y.env j κ) (S.W j) (S.gp j) (S.Y.fs j) s.mem 935 Symb.kc cl v)
    (fr : Free (S.Y.env j κ) (S.gp j) (S.Y.fs j) s.mem Symb.kc) (nm : ∀ a, a = shrW ((Symb.kc &&& 8190) + (S.gp j).wf) 1 → ¬ S.Wm c (s.reg 12).toNat a ∧ ¬ S.G.hb a ∧ ¬ S.Ch a)
    (hit : Symb.Hit (S.Y.env j κ) (S.Wm c (s.reg 12).toNat) S.e.ob (S.Y.fs j) s.mem v w r) (gd : Good1 S P main j z h c κ s (bas0 S s) r) : ResOk S P main j z h c κ s w := by
  intro e ρ A K a
  have fsb : A.sb.fs = S.Y.fs j := by rw [a.sb]; rfl
  have g := a.got
  have hT := g.cur.ok
  have T := g.tr
  have cx := (g.cur.hb (bk.at e) md).cx
  obtain ⟨hv', lv⟩ := gvc_go hS g.cur.ok bk h0 a.inn.all g.cur.runs.all g.cor j κ hv (i := 116) (by decide) rfl (by decide)
  obtain ⟨hit', lr⟩ := T.hit hit lv (.kn (by simp))
  have fr' : Free (S.Y.env j κ) ((S.at e).gp j) (S.Y.fs j) A.s.mem Symb.kc := by
    obtain ⟨n1, n2, n3⟩ := nm _ rfl
    have w0 : Wd (S.Y.env j κ) (S.Wm c (s.reg 12).toNat) (S.Y.fs j) s.mem (shrW ((Symb.kc &&& 8190) + (S.gp j).wf) 1) 1 0 := ⟨fun i hi => by
      obtain rfl : i = 0 := by omega
      have := fr.2.2.1 0 hi
      rw [show ((0 : Nat).toUInt64) = 0 from rfl, UInt64.add_zero] at this ⊢
      exact ⟨this.1, this.2, n1⟩, fr.2.2.2⟩
    exact ⟨fr.1, fr.2.1, fr.2.2.1, (T.st w0 fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [show ((0 : Nat).toUInt64) = 0 from rfl, UInt64.add_zero]; exact ⟨n2, n3⟩).eq⟩
  have dn : 1000 ≤ down 8 4 (down coEntryN 0 z) := by unfold down; rw [show frameBytes coEntryN = 1760 from by decide, show frameBytes 8 = 160 from by decide]; omega
  let W' : UInt64 → Prop := fun y => (S.at e).Wm c (A.s.reg 17).toNat y ∧ ¬ CcW (S.Y.fs j) y
  have hW : ∀ y, W' y → (S.at e).W j y := fun y h => wm_w hT (bk.at e) g.cur.runs.all.2.lo h.1 h.2
  have wk : ∀ {a n v}, Wd (S.Y.env j κ) ((S.at e).Wm c (A.s.reg 17).toNat) (S.Y.fs j) A.s.mem a n v → Wd (S.Y.env j κ) W' (S.Y.fs j) A.s.mem a n v := fun h => Wd.wk h fun y _ q => q.1
  obtain ⟨s1, K1, q1, q2, q3, q4, q5, q6⟩ := Symb.hit_ok (E := S.Y.env j κ) (gc := S.gc) (p := (S.at e).gp j) (z := down 8 4 (down coEntryN 0 z)) (W := W') H hR hA hA1 dn
    (by rw [fsb]; exact cx.g.weak hW fun i hi => ⟨.inr (.inr ⟨_, .inr (.inl rfl), i, hi, rfl⟩), (cx.g.w _ (cx.g.v2 i hi)).2.1⟩) (by rw [fsb]; exact cx.co.weak hW)
    (by rw [fsb]; exact ⟨⟨wk hv'.cell.at_, hv'.cell.nn, hv'.cell.tag, wk hv'.cell.car, hv'.cell.hp⟩, wk hv'.val, hv'.nu⟩)
    (by rw [fsb]; exact fr') (by rw [fsb]; exact hit') a.st (a.hd.trans a.hd0.symm) (a.r 0 (by decide)) ⟨a.r17, rfl⟩ ⟨a.r18, rfl⟩ a.r19 (by rw [fsb]; exact a.na) (by rw [fsb]; exact cx.cc)
  rw [fsb] at q6
  have g1 := g.cc bk q6
  rw [a.sb] at q1
  refine .inr (.inl ⟨e, _root_.id, s1, K1, A.w, hT.still (S := S.at e) (R := .ret s1 K1 (S.sb j) A.w) hR a.st ?_ ?_ q1, fun x hx => ?_, q5.2, ?_, ?_⟩)
  · unfold Fits; have : frameBytes Symb.symResF.n ≤ 600 := by decide
    omega
  · have := a.al
    show (S.Y.lo j + down 8 4 (down coEntryN 0 z)) % 8 = 0
    unfold down; rw [show frameBytes coEntryN = 1760 from by decide, show frameBytes 8 = 160 from by decide]; omega
  · rcases hx with rfl | rfl | rfl | rfl
    · exact q2.1
    · exact q3.1
    · exact q4.1
    · exact q5.1
  · rw [q3.2, q4.2]; exact .refl g1.cur bk g1.sw g1.val _
  · rw [q2.2, q3.2]; have := gd.later hS g1 lr; exact this
end Mvmproof.Co.Entry
