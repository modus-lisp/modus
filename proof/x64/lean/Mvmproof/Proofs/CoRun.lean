import Mvmproof.Proofs.CoCont
import Mvmproof.Proofs.CoDisp
import Mvmproof.Proofs.CoSym

/-!
# `%co-run`

`run_ok`: `%co-run` does what the middle of `%co-entry` asks of it (`RunOk`), if the function it finds in `*co-fns*` does what `UserOk` says.  `UserOk` is the assumption on the user's function.
-/
namespace Mvmproof.Co.Entry
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Progv Mvmproof.Co.Catch
variable {ι : Type} [DecidableEq ι] {S : Sys ι}

/-- What memory was when the coroutine was entered it still is, but for what a switch and `%co-entry` write, the binding stack and the new objects: these are the bytes that are not. -/
def Mv (S : Sys ι) (c : Bc) (s : Stt) (y : UInt64) : Prop := Zh c (s.reg 12).toNat S.h1 y ∨ ∃ a, SwW S a ∧ El a y

/-- Where the coroutine is before the user's function runs: nothing has switched, only new objects, the binding stack and the bytes `Z` are not what they were. -/
structure Got (S : Sys ι) (j : ι) (c : Bc) (κ : Nat → Ans) (s : Stt) (Z : UInt64 → Prop) (M : Nat → UInt8) (va vl : UInt64) : Prop where
  up : (s.reg 12).toNat ≤ va.toNat
  runs : S.Runs1 j s.mem M va vl
  bs : Bs S j c κ M
  bnd : Bind.Stk keys c M bound
  m : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zh c (s.reg 12).toNat S.h1 y → ¬ Z y → M y.toNat = Co.wrs (begW S.G S.c2 (S.id j)) s.mem y.toNat

theorem Got.cc {j : ι} {c : Bc} {κ : Nat → Ans} {s : Stt} {Z : UInt64 → Prop} {M M' : Nat → UInt8} {va vl : UInt64} (hS : S.Ok) (zh : Zok S (Zh c S.h0 S.h1)) (h : Got S j c κ s Z M va vl)
    (hm : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → M' y.toNat = M y.toNat) : Got S j c κ s Z M' va vl where
  up := h.up
  runs := h.runs.area hS zh fun y h _ => hm y h
  bs := h.bs.keep fun y h _ => hm y h
  bnd := stk_off h.bnd h.bs.bs (Nat.le_of_lt bound_n) fun y hy => hm y ((hS.O (zh.V y (.inl hy))).2 j)
  m := fun y h1 h2 h3 => (hm y h1).trans (h.m y h1 h2 h3)

/-- What is counted on is so then too. -/
theorem Got.mv {j : ι} {c : Bc} {κ : Nat → Ans} {s : Stt} {Z : UInt64 → Prop} {M : Nat → UInt8} {va vl : UInt64} (h : Got S j c κ s Z M va vl) :
    ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ (Mv S c s y ∨ Z y) → M y.toNat = s.mem y.toNat := fun y h1 h2 =>
  (h.m y h1 (fun q => h2 (.inl (.inl q))) fun q => h2 (.inr q)).trans (wrs_in (W := fun y => ∃ a, SwW S a ∧ El a y) (fun q => h2 (.inl (.inr q))) (by
    simp only [begW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun i hi => ⟨_, .inr (.inr ⟨j, .inl rfl⟩), i, hi, rfl⟩, fun i hi => ⟨_, .inr (.inl rfl), i, hi, rfl⟩⟩))

/-- How a function is entered with the arguments `ar` before anything has switched: `d` handlers armed, the environment in place if it is a closure.  The first `n` argument registers are known: those past
the arguments are NIL. -/
structure AtU (S : Sys ι) (j : ι) (z d : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (ar : List UInt64) (n : Nat) (ce : Option UInt64) (Z : UInt64 → Prop) (A : Act) (K : Nat → Bool) : Prop where
  good : ∀ n, S.Y.Good j (κ n)
  ent : Entered S.P j κ s []
  sp : (s.reg 4).toNat = S.Y.lo j + z
  sp0 : s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0)
  st : A.stack = []
  r : ∀ i, i < n → K i = false ∧ A.s.reg i = ar.getD i nilWord
  r17 : K 17 = false
  r18 : K 18 = false
  r19 : K 19 = false ∧ A.s.reg 19 = nilWord
  na : readZ A.s.mem (S.Y.fs j + nargsA) 4 = UInt64.ofNat ar.length
  cenv : ∀ e, ce = some e → A.cenv = some e
  sb : A.sb = S.sb j
  w : A.w = []
  hd : A.hd = d
  hd0 : A.hd0 = d
  got : Got S j c κ s Z A.s.mem (A.s.reg 17) (A.s.reg 18)

/-- What the user's function, the program's `g`, may do: it ends the run, or switches away for good, or returns a value, its bindings undone, or ends in an error it does not handle: a longjmp to the last of the
three handlers over it, which is `%co-run`'s, its bindings undone.  `z'`: the stack it has. -/
def Fin1 (S : Sys ι) (P : Prog) (main j : ι) (z z' h : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (g : Nat) (A : Act) (K : Nat → Bool) : Prop :=
  Quit S P j z' κ s g 0 A K ∨
  (∃ s1 K1 w, Runs (S.Y.env j κ) P S.gc g 0 z' A K (.ret s1 K1 (S.sb j) w) ∧ (∀ v, v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 → K1 v = false) ∧ s1.reg 19 = nilWord ∧
    s1.reg 16 ≠ 195932341 ∧ Past S main j c bound κ s s1.mem w (s1.reg 17) (s1.reg 18) (s1.reg 16)) ∨
  Throws S P main j z' (h + 3) c κ s g 0 A K (TakeOk S P main j z (down 8 0 (down coEntryN 0 z)) (h + 2) c κ s)

/-- **What is asked of the user's function**, entered in the state `s` of the coroutine with the arguments `ar`. -/
def UserOk (S : Sys ι) (P : Prog) (main j : ι) (z z' h : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (g : Nat) (ar : List UInt64) (n : Nat) (ce : Option UInt64) (Z : UInt64 → Prop) : Prop :=
  ∀ A K, AtU S j z (h + 3) c κ s ar n ce Z A K → Fin1 S P main j z z' h c κ s g A K

/-- The first value, which `%co-run` calls the function with. -/
def val1 (S : Sys ι) (s : Stt) : UInt64 := readZ s.mem (S.c2 + 7) 8

/-- `w`, in the state memory `M` is in, is a function (`FnC`) that does what is asked. -/
def Good1 (S : Sys ι) (P : Prog) (main j : ι) (z h : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (W Z : UInt64 → Prop) (M : Nat → UInt8) (w : UInt64) : Prop :=
  ∃ g pre ce, FnC (S.Y.env j κ) P W (S.Y.fs j) M w g pre ce ∧ UserOk S P main j z (down 8 0 (down coEntryN 0 z)) h c κ s g (pre ++ [val1 S s]) 4 ce Z

/-- **What is asked of `%native-sym-resolve`** when the function is given as the symbol `w`: the same, but what it returns is a function that does what is asked of one, and it switches to nobody before.
(`hit_res`: for a symbol that is in the cache it is so.) -/
def ResOk (S : Sys ι) (P : Prog) (main j : ι) (z h : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (w : UInt64) : Prop :=
  ∀ A K, AtU S j z (h + 3) c κ s [w] 4 none (fun _ => False) A K →
    Quit S P j (down 8 4 (down coEntryN 0 z)) κ s symResolve 0 A K ∨
    (∃ s1 K1 Z, Runs (S.Y.env j κ) P S.gc symResolve 0 (down 8 4 (down coEntryN 0 z)) A K (.ret s1 K1 (S.sb j) []) ∧ (∀ v, v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 → K1 v = false) ∧ s1.reg 19 = nilWord ∧
      Got S j c κ s Z s1.mem (s1.reg 17) (s1.reg 18) ∧ Good1 S P main j z h c κ s (fun _ => False) Z s1.mem (s1.reg 16)) ∨
    Throws S P main j (down 8 4 (down coEntryN 0 z)) (h + 3) c κ s symResolve 0 A K (TakeOk S P main j z (down 8 0 (down coEntryN 0 z)) (h + 2) c κ s)

/-- What a coroutine finds in `*co-fns*` when it is entered: at its id a function that does what `UserOk` says, or a symbol the resolver makes one of. -/
structure FnAt (S : Sys ι) (P : Prog) (main j : ι) (z h : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (cl v L w : UInt64) : Prop where
  fv : Fv (S.Y.env j κ) S.gc (S.W j) (S.gp j) (S.Y.fs j) s.mem (S.id j) cl v L
  el : Wd (S.Y.env j κ) (Mv S c s) (S.Y.fs j) s.mem (v + shlW (S.id j) 2 + 7) 8 w
  nn : w ≠ nilWord
  fn : Good1 S P main j z h c κ s (Mv S c s) (fun _ => False) s.mem w ∨ IsSym (S.Y.env j κ) (Mv S c s) (S.Y.fs j) s.mem w ∧ ResOk S P main j z h c κ s w

/-- **`%co-run`.** -/
theorem run_ok {P : Prog} {main j : ι} {z h : Nat} {c : Bc} {cw : UInt64} (hS : S.Ok) (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) (hF : P.fn Progv.coRun = some coRunF)
    (hz : 8000 ≤ z) (hh : h + 2 < 512) (md : (S.gp j).md = 2) (zh : Zok S (Zh c S.h0 S.h1)) (dis : ∀ y, S.Hp y → ¬ Zb keys c y)
    (nb : ∀ y, S.Hp y → y ≠ 0xDEAD0000 ∧ y ≠ 0xDEAD1000) (pw : P.ptr cw = some 5146)
    (rep : ∀ κ s, RepOk S P main j z (down 8 0 (down 8 0 (down coEntryN 0 z))) (h + 3) c κ s (TakeOk S P main j z (down 8 0 (down 8 0 (down coEntryN 0 z))) (h + 2) c κ s))
    (fn : ∀ κ s, (∀ n, S.Y.Good j (κ n)) → Entered S.P j κ s [] → s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0) → ∃ cl v L w, FnAt S P main j z h c κ s cl v L w) :
    RunOk S P main j z h c := by
  intro κ s A K a
  obtain ⟨ix, o⟩ : ∃ ix, Solo bound kb ix := ⟨31, solo_kb⟩
  have zz : Zok S (Zb keys c) := ⟨fun y h => zh.V y (.inl h), fun a h i hi q => zh.off a h i hi (.inl q)⟩
  have nil : SwOk S.Y S.P j κ s [] := fun _ _ _ _ _ ⟨_, _, p, _⟩ _ => by simp at p
  obtain ⟨cl, v, L, w, F0⟩ := fn κ s a.good a.ent a.sp0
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
    ⟨s', K', q⟩ | ⟨lt, s2, K2, q, k16, k17, k18, k19, H2, m2_⟩
  · refine .inl ⟨.stop .collect s' K' A1.w, r1 _ (.callX hF (fit f1.st) rfl (by rw [dn1 f1.st]; exact q) trivial), trivial, ?_, fun _ _ _ e => nomatch e⟩
    show SwOk S.Y S.P j κ s A1.w; rw [w1]; exact nil
  have H2 : Hb (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) c S.h0 S.h1 bound (S.Y.fs j) s2.mem (A.s.reg 17 + 16) (A.s.reg 18) := by rw [← fs1]; exact H2
  have m2 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zh c S.h0 S.h1 y → s2.mem y.toNat = A1.s.mem y.toNat := fun y h1 h2 => by
    rw [← fs1] at h1
    have a := H1.rm.lo; have b := H1.rm.hi
    exact m2_ y h1 (fun q => h2 (.inl q)) fun q => h2 (.inr (by unfold Rg at q; omega))
  have m2' : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zh c (s.reg 12).toNat S.h1 y → s2.mem y.toNat = A1.s.mem y.toNat := fun y h1 h2 => by
    rw [← fs1] at h1
    rw [← a.va] at h2
    have a := H1.rm.lo; have b := H1.rm.hi
    exact m2_ y h1 (fun q => h2 (.inl q)) fun q => h2 (.inr (by unfold Rg at q; omega))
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
  have h0' : S.h0 ≤ (s.reg 12).toNat := by rw [← a.va]; exact H1.rm.lo
  have bW : ∀ q ∈ begW S.G S.c2 (S.id j), SwW S q.1 := by
    simp only [begW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inr (.inr ⟨j, .inl rfl⟩), .inr (.inl rfl)⟩
  have zh' : ∀ {y}, Zh c (s.reg 12).toNat S.h1 y → Zh c S.h0 S.h1 y := fun q => q.imp id fun ⟨q1, q2⟩ => ⟨by omega, q2⟩
  have am : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zh c (s.reg 12).toNat S.h1 y → A3.s.mem y.toNat = Co.wrs (begW S.G S.c2 (S.id j)) s.mem y.toNat := fun y h1 h2 =>
    (m3 y h1).trans ((m2' y h1 h2).trans ((m1 y h1).trans (a.m y h1 fun h => h2 (.inl h))))
  have mw : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ S.W j y → A3.s.mem y.toNat = s.mem y.toNat := fun y h1 h2 =>
    (am y h1 fun q => zw y h2 (zh' q)).trans (wrs_in (W := S.V) (fun h => h2 (hS.VW h)) fun q hq => (bW q hq).v hS)
  have mv : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Mv S c s y → A3.s.mem y.toNat = s.mem y.toNat := fun y h1 h2 =>
    (am y h1 fun q => h2 (.inl q)).trans (wrs_in (W := fun y => ∃ a, SwW S a ∧ El a y) (fun q => h2 (.inr q)) fun q hq i hi => ⟨q.1, bW q hq, i, hi, rfl⟩)
  have s30 : sg3 0 = S.id j := (t3 0 (by decide)).trans g0
  have s31 : sg3 1 = val1 S s := (t3 1 (by decide)).trans g1
  have va3 : (s.reg 12).toNat ≤ (A.s.reg 17 + 16).toNat := by
    have b := H1.rm.va_
    rw [← a.va, nt_add (by have : (16 : UInt64).toNat = 16 := rfl; omega)]; exact Nat.le_add_right _ _
  have G3 : Got S j c κ s (fun _ => False) A3.s.mem (A.s.reg 17 + 16) (A.s.reg 18) := ⟨va3, R3, b3, st3, fun y h1 h2 _ => am y h1 h2⟩
  have E3 : Elt (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) c A3 K3 sg3 (A.s.reg 17 + 16) (A.s.reg 18) cl v L w :=
    .of (by rw [fs3]; exact H3.cx) st3 bound_kf (by rw [fs3, s30]; exact F0.fv.keep mw) (by rw [s30]; exact hS.id j) f3 (by rw [s30]; exact (F0.el.keep mv).eq) F0.nn
  have fk : ∀ {A' : Act} {K' : Nat → Bool} {m : Nat} {sg' : Nat → UInt64} {va' vl' : UInt64}, Fr A' K' 3 m sg' va' vl' → FrK A' K' k3 m sg' va' vl' := fun f =>
    ⟨f.st, fun i hi => f.sl i (by unfold k3 at hi; simpa using hi), f.r17, f.r18, f.r19⟩
  have hd3' : A3.arm.hd = h + 3 := by show A3.hd + 1 = _; rw [hd3]
  -- from the `setjmp` on to anywhere, but for a longjmp back to it
  have go : ∀ {R}, (∀ s g Kt B KB w, R ≠ .thr (h + 3) s g Kt B KB w) → Runs (S.Y.env j κ) P S.gc Progv.coRun 23 (down coEntryN 0 z) A3.arm (kArm K3) R → Runs (S.Y.env j κ) P S.gc Progv.coRun 0 (down coEntryN 0 z) A K R := fun n hR => by
    refine r1 _ (.call (b := A1.sb) hF (fit f1.st) rfl (by rw [dn1 f1.st]; exact q) (r3 _ (.setjmp hF (fit f3.st) rfl fs3 (by omega) hR ?_)))
    rw [hd3]; exact n
  have qn : ∀ {R : Ends} {d : Nat}, R.quits → ∀ s g Kt B KB w, R ≠ .thr d s g Kt B KB w := fun q s g Kt B KB w e => by rw [e] at q; exact q
  -- an error in what is called at `pc`
  have err : ∀ {pc m : Nat} {A4 : Act} {K4 : Nat → Bool} {sg4 : Nat → UInt64} {va4 vl4 : UInt64} {s5 : Mvmproof.S} {K5 : Nat → Bool} {w5 : List Ev}, Fr A4 K4 3 m sg4 va4 vl4 → sg4 0 = sg3 0 →
      (∀ R, Runs (S.Y.env j κ) P S.gc Progv.coRun pc (down coEntryN 0 z) A4 K4 R → Runs (S.Y.env j κ) P S.gc Progv.coRun 23 (down coEntryN 0 z) A3.arm (kArm K3) R) →
      Runs (S.Y.env j κ) P S.gc Progv.coRun pc (down coEntryN 0 z) A4 K4 (.thr (h + 3) s5 S.gs K5 A4 K4 w5) → (∀ v, v = 17 ∨ v = 18 ∨ v = 19 → K5 v = false) → s5.reg 19 = nilWord →
      Past S main j c bound κ s s5.mem w5 (s5.reg 17) (s5.reg 18) nilWord → (Flt (S.Y.env j κ) (S.W j) (S.Y.fs j) s5.mem ∨ TakeOk S P main j z (down 8 0 (down coEntryN 0 z)) (h + 2) c κ s) →
      (∃ R, Runs (S.Y.env j κ) P S.gc Progv.coRun 0 (down coEntryN 0 z) A K R ∧ R.quits ∧ SwOk S.Y S.P j κ s R.log ∧ ∀ l, Entered S.P j κ s l → Lives S.P j l → R ≠ .off l) ∨
      ∃ s1 K1 w, Runs (S.Y.env j κ) P S.gc Progv.coRun 0 (down coEntryN 0 z) A K (.ret s1 K1 (S.sb j) w) ∧ (∀ v, v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 → K1 v = false) ∧ s1.reg 19 = nilWord ∧
        s1.reg 16 ≠ 195932341 ∧ Past S main j c bound κ s s1.mem w (s1.reg 17) (s1.reg 18) (s1.reg 16) := by
    intro pc m A4 K4 sg4 va4 vl4 s5 K5 w5 f4 e0 r4 q1 q2 q3 past tk
    obtain ⟨A5, K5', f5, k5, sb5, -, hd5, hd5', w5', m5, r5⟩ := land_run (ps := 22) (pc := pc) hF (ft (Nat.zero_le _)) rfl (by omega) sb3 (fk f3) (fk f4) r4 (by rw [hd3]; exact q1) q2 q3
    have pre : ∀ R, Runs (S.Y.env j κ) P S.gc Progv.coRun 23 (down coEntryN 0 z) A5 K5' R → Runs (S.Y.env j κ) P S.gc Progv.coRun 0 (down coEntryN 0 z) A K R := fun R hR =>
      r1 _ (.call (b := A1.sb) hF (fit f1.st) rfl (by rw [dn1 f1.st]; exact q) (r3 _ (r5 _ hR)))
    rcases fail_run hS H hb hc hF (z' := down coEntryN 0 z) ⟨by rw [dn]; omega, by rw [dn]; omega⟩ hh md zh dis nb pw a.good a.ent a.sp a.sp0 (rep κ s) f5 k5 (e0.trans s30) sb5 (hd5.trans hd3) (hd5'.trans hd30)
      (by rw [m5, w5']; exact past) (by rw [m5]; exact tk) with ⟨R, q1, q2, q3, q4⟩ | ⟨s7, K7, w7, q1, q2, q3, q4, p7⟩
    · exact .inl ⟨R, pre _ q1, q2, q3, q4⟩
    · exact .inr ⟨s7, K7, w7, pre _ q1, q2, q3, by rw [q4]; decide, by rw [q4]; exact p7⟩
  have ent : ∀ {A4 : Act} {K4 Ki : Nat → Bool} {m : Nat} {sg4 : Nat → UInt64} {va4 vl4 : UInt64} {ar : List UInt64} {ce : Option UInt64} {Z : UInt64 → Prop}, Fr A4 K4 3 m sg4 va4 vl4 → (∀ v, v ≠ 4 → K4 v = false → Ki v = false) →
      A4.sb = S.sb j → A4.w = [] → A4.hd = h + 3 → (∀ i, i < 4 → K4 i = false ∧ A4.s.reg i = ar.getD i nilWord) → readZ A4.s.mem (S.Y.fs j + nargsA) 4 = UInt64.ofNat ar.length → (∀ e, ce = some e → A4.cenv = some e) →
      Got S j c κ s Z A4.s.mem va4 vl4 → AtU S j z (h + 3) c κ s ar 4 ce Z (A4.enter A4.stack) (fun v => Ki v || spilled v) := by
    intro A4 K4 Ki m sg4 va4 vl4 ar ce Z f4 ki sb4 w4 hd4 r na ce4 G4
    exact
      { good := a.good, ent := a.ent, sp := a.sp, sp0 := a.sp0, st := rfl
        r := fun i hi => ⟨ks i (by obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
                                   all_goals rfl) (ki i (by omega) (r i hi).1), (r i hi).2⟩
        r17 := ks 17 rfl (ki _ (by decide) f4.r17.1), r18 := ks 18 rfl (ki _ (by decide) f4.r18.1), r19 := ⟨ks 19 rfl (ki _ (by decide) f4.r19.1), f4.r19.2⟩
        na := na, cenv := ce4, sb := sb4, w := w4, hd := hd4, hd0 := hd4
        got := by
          show Got S j c κ s Z A4.s.mem (A4.s.reg 17) (A4.s.reg 18)
          rw [f4.r17.2, f4.r18.2]; exact G4 }
  -- from the look at the function on
  have disp : ∀ {A5 : Act} {K5 : Nat → Bool} {sg5 : Nat → UInt64} {va5 vl5 w' : UInt64} {W' Z : UInt64 → Prop}, Fr A5 K5 3 0 sg5 va5 vl5 → (∀ i, i < 3 → sg5 i = sg3 i) → A5.sb = S.sb j → A5.w = [] → A5.hd = h + 3 → A5.hd0 = h + 2 →
      Got S j c κ s Z A5.s.mem va5 vl5 → Ag A5 K5 (val1 S s) w' → Good1 S P main j z h c κ s W' Z A5.s.mem w' →
      (∀ R, Runs (S.Y.env j κ) P S.gc Progv.coRun 125 (down coEntryN 0 z) A5 K5 R → Runs (S.Y.env j κ) P S.gc Progv.coRun 23 (down coEntryN 0 z) A3.arm (kArm K3) R) →
      (∃ R, Runs (S.Y.env j κ) P S.gc Progv.coRun 0 (down coEntryN 0 z) A K R ∧ R.quits ∧ SwOk S.Y S.P j κ s R.log ∧ ∀ l, Entered S.P j κ s l → Lives S.P j l → R ≠ .off l) ∨
      ∃ s1 K1 w, Runs (S.Y.env j κ) P S.gc Progv.coRun 0 (down coEntryN 0 z) A K (.ret s1 K1 (S.sb j) w) ∧ (∀ v, v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 → K1 v = false) ∧ s1.reg 19 = nilWord ∧
        s1.reg 16 ≠ 195932341 ∧ Past S main j c bound κ s s1.mem w (s1.reg 17) (s1.reg 18) (s1.reg 16) := by
    intro A5 K5 sg5 va5 vl5 w' W' Z f5 s5e sb5 w5e hd5 hd50 G5 ag ⟨g, pre, ce, fw, ok⟩ rr
    have fs5 : A5.sb.fs = S.Y.fs j := by rw [sb5]; rfl
    obtain ⟨pc, A4, K4, Ki, site, f4, sm4, m4, u, ue, na4, r4⟩ := run_s (E := S.Y.env j κ) (P := P) (gc := S.gc) hF z4 (by rw [fs5, ← fsb]; exact cc) f5 ag (by rw [fs5]; exact fw)
    rw [fs5] at m4 na4
    have sb4 : A4.sb = S.sb j := sm4.sb.trans sb5
    have w4 : A4.w = [] := sm4.w.trans w5e
    have hd4 : A4.hd = h + 3 := sm4.hd.trans hd5
    have hd40 : A4.hd0 = h + 2 := sm4.hd0.trans hd50
    have E4 := ent f4 site.ki sb4 w4 hd4 u na4 ue (G5.cc hS zh m4)
    rcases ok _ _ E4 with ⟨R, q1, q2, q3, q4⟩ | ⟨s5, K5, w5, q1, q2, q3, q4, past⟩ | ⟨s5, K5, B, KB, w5, q1, q2, q3, past, tk⟩
    · exact .inl ⟨R, go (qn q2) (rr _ (r4 _ (site.quit _ q1 q2))), q2, q3, q4⟩
    -- an error
    rotate_left
    · exact err f4 (s5e 0 (by decide)) (fun R hR => rr _ (r4 _ hR)) (site.thr _ _ _ _ _ _ _ q1) q2 q3 past tk
    -- the value
    obtain ⟨k, l, cl', fv, L', R5, ok, le, en, rs, lv, Fv', ze, hQ⟩ := past.ex
    have ind : ∀ {v}, v ≠ 4 → K4 v = false → Ki v = false := fun h h' => site.ki _ h h'
    have f4' : Fr A4 Ki 3 0 sg5 va5 vl5 := ⟨f4.st, f4.sl, ⟨ind (by decide) f4.r17.1, f4.r17.2⟩, ⟨ind (by decide) f4.r18.1, f4.r18.2⟩, ⟨ind (by decide) f4.r19.1, f4.r19.2⟩⟩
    have f5 : Fr (A4.back s5 (S.sb j) w5) (kBack Ki K5) 3 0 sg5 (s5.reg 17) (s5.reg 18) := f4'.back ⟨q2 17 (by simp), rfl⟩ ⟨q2 18 (by simp), rfl⟩ ⟨q2 19 (by simp), q3⟩
    obtain ⟨A6, K6, f6, k6, sm6, m6, r6⟩ := run_d (E := S.Y.env j κ) (P := P) (gc := S.gc) hF z4 (by exact (past.bs.cx md R5).cc) site.at_ f5 (show kBack _ K5 16 = false from q2 16 (by simp))
    have m6 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A6.s.mem y.toNat = s5.mem y.toNat := m6
    have fs6 : A6.sb.fs = S.Y.fs j := by rw [sm6.sb]; rfl
    have b6 := past.bs.keep fun y h _ => m6 y h
    have R6 := R5.area hS zh fun y h _ => m6 y h
    have st6 : Bind.Stk keys c A6.s.mem bound := stk_off past.st past.bs.bs (Nat.le_of_lt bound_n) fun y h => m6 y ((hS.O (zz.V y h)).2 j)
    have H6 := hb_of hS md R6 b6 st6 dis
    obtain ⟨s7, K7, r7, v16, v17, v18, v19, m7⟩ := exitF_run coExit (E := S.Y.env j κ) (P := P) (gc := S.gc) hF z4 H hb hc (by rw [fs6]; exact H6) o f6 k6.1 fs6 (by rw [sm6.hd, sm6.hd0]; show A4.hd = A4.hd0 + 1; omega)
    have m7 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Rg (c.ex.toNat / 2 + 8 * c.cw.toNat) 1024 y → ¬ Rg (c.ex.toNat / 2 + 16 * ix + 8) 8 y → s7.mem y.toNat = A6.s.mem y.toNat := by rw [← fs6]; exact m7
    have mz : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zb keys c y → s7.mem y.toNat = s5.mem y.toNat := fun y h1 h2 => (m7 y h1 (H6.zb o h2).1 (H6.zb o h2).2).trans (m6 y h1)
    have nz : ∀ y, ¬ S.W j y → ¬ Zb keys c y := fun y h1 h2 => h1 (hS.VW (zz.V y h2))
    have e16 : s7.reg 16 = s5.reg 16 := v16.2.trans (k6.2.trans rfl)
    refine .inr ⟨s7, K7, w5, go (fun _ _ _ _ _ _ e => nomatch e) (rr _ (r4 _ (site.ret _ _ _ _ _ q1 (r6 _ ?_)))), fun x hx => ?_, v19.2, by rw [e16]; exact q4, ?_⟩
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
            fun t M' ht hM => hQ t M' ht fun q h1 h2 h3 h4 => (hM q h1 h2 h3 h4).trans (wrs_pt (writeN_pt (mz q h1 h3)))⟩ }
  rcases F0.fn with ⟨g, pre, ce, fw, ok⟩ | ⟨sy, ro⟩
  · -- it is a function
    have fw3 := fw.keep mv
    obtain ⟨A5, K5, f5, sm5, m5, ag, r5⟩ := run_n (E := S.Y.env j κ) (P := P) (gc := S.gc) hF z4 H E3 (by rw [fs3]; exact fw3.noSym)
    rw [fs3] at m5
    rw [s31] at ag
    exact disp f5 (fun _ _ => rfl) (sm5.sb.trans sb3) (sm5.w.trans w3) (sm5.hd.trans hd3') (sm5.hd0.trans hd30) (G3.cc hS zh m5) ag ⟨g, pre, ce, fw3.keep fun y h _ => m5 y h, ok⟩ r5
  -- it is a symbol
  obtain ⟨A5, K5, sg5, f5, t5, n5, t5', sm5, m5, u0, na5, r5⟩ := run_y (E := S.Y.env j κ) (P := P) (gc := S.gc) hF z4 H E3 (by obtain ⟨y1, y2, hd, y3, y4⟩ := sy; rw [fs3]; exact ⟨y1, y2, hd, y3.keep mv, y4⟩)
  rw [fs3] at m5 na5
  have l5 : A5.stack.length = 4 := by rw [f5.st]; rfl
  have ft5 : Fits coRunF.n A5.stack.length (down coEntryN 0 z) := by rw [l5]; exact ft (by decide)
  have dn5 : down 8 4 (down coEntryN 0 z) = down coRunF.n A5.stack.length (down coEntryN 0 z) := by rw [l5]; rfl
  have sb5 : A5.sb = S.sb j := sm5.sb.trans sb3
  have hi5 : coRunF.body[119]? = some (.call symResolve) := rfl
  have E5 := ent (Ki := K5) (ar := [w]) (ce := none) f5 (fun _ _ h => h) sb5 (sm5.w.trans w3) (sm5.hd.trans hd3') u0 na5 (fun e h => nomatch h) (G3.cc hS zh m5)
  rcases ro _ _ E5 with ⟨R, q1, q2, q3, q4⟩ | ⟨s6, K6, Z, q1, q2, q3, G6, gd⟩ | ⟨s6, K6, B, KB, w6, q1, q2, q3, past, tk⟩
  · exact .inl ⟨R, go (qn q2) (r5 _ (.callX hF ft5 hi5 (by rw [← dn5]; exact q1) q2)), q2, q3, q4⟩
  rotate_left
  · exact err f5 (t5 0 (by decide)) r5 (.callT hF ft5 hi5 (by rw [← dn5]; exact q1)) q2 q3 past tk
  have f6 : Fr (A5.back s6 (S.sb j) []) (kBack K5 K6) 3 4 sg5 (s6.reg 17) (s6.reg 18) := f5.back ⟨q2 17 (by simp), rfl⟩ ⟨q2 18 (by simp), rfl⟩ ⟨q2 19 (by simp), q3⟩
  obtain ⟨A7, K7, f7, sm7, m7, ag, r7⟩ := run_r (E := S.Y.env j κ) (P := P) (gc := S.gc) hF z4 (by show ∀ y, CcW (S.Y.fs j) y → _; rw [← fsb]; exact cc) f6 (show kBack _ K6 16 = false from q2 16 (by simp)) n5
  have m7 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A7.s.mem y.toNat = s6.mem y.toNat := m7
  have ag : Ag A7 K7 (val1 S s) (s6.reg 16) := by rw [← s31, ← t5']; exact ag
  obtain ⟨g, pre, ce, fw, ok⟩ := gd
  exact disp f7 t5 sm7.sb sm7.w (sm7.hd.trans (sm5.hd.trans hd3')) (sm7.hd0.trans (sm5.hd0.trans hd30)) (G6.cc hS zh m7) ag ⟨g, pre, ce, fw.keep fun y h _ => m7 y h, ok⟩
    fun R hR => r5 R (.call hF ft5 hi5 (by rw [← dn5]; exact q1) (r7 R hR))

/-- **The condition on the resolver holds of a symbol that is in the cache** when the coroutine is entered, if what is there is a function that does what is asked of one. -/
theorem hit_res {P : Prog} {main j : ι} {z h : Nat} {c : Bc} {κ : Nat → Ans} {s : Stt} {cl v w r : UInt64} (hS : S.Ok) (H : Fns P) (hR : P.fn symResolve = some Symb.symResF) (hA : P.fn Symb.arefSlowN = some Symb.arefSlowF)
    (hz : 4000 ≤ z) (md : (S.gp j).md = 2) (zh : Zok S (Zh c S.h0 S.h1)) (h0 : S.h0 ≤ (s.reg 12).toNat) (hv : Gvc (S.Y.env j κ) (S.W j) (S.gp j) (S.Y.fs j) s.mem 911 Symb.kc cl v)
    (fr : Free (S.Y.env j κ) (S.gp j) (S.Y.fs j) s.mem Symb.kc) (nm : ¬ Mv S c s (shrW ((Symb.kc &&& 8190) + (S.gp j).wf) 1)) (hit : Symb.Hit (S.Y.env j κ) (Mv S c s) (S.Y.fs j) s.mem v w r)
    (gd : Good1 S P main j z h c κ s (Mv S c s) (fun _ => False) s.mem r) : ResOk S P main j z h c κ s w := by
  intro A K a
  have fsb : A.sb.fs = S.Y.fs j := by rw [a.sb]; rfl
  have g := a.got
  have mv : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Mv S c s y → A.s.mem y.toNat = s.mem y.toNat := fun y h1 h2 => g.mv y h1 fun q => h2 (q.resolve_right id)
  have mw : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ S.W j y → A.s.mem y.toNat = s.mem y.toNat := fun y h1 h2 => mv y h1 fun q => h2 (by
    rcases q with q | ⟨a, q, i, hi, rfl⟩
    · exact hS.VW (zh.V y (q.imp id fun ⟨q1, q2⟩ => ⟨by omega, q2⟩))
    · exact hS.VW (q.v hS i hi))
  have cx := g.bs.cx md g.runs
  have fr' : Free (S.Y.env j κ) (S.gp j) (S.Y.fs j) A.s.mem Symb.kc := ⟨fr.1, fr.2.1, fr.2.2.1, by
    rw [← fr.2.2.2]
    exact readZ_congr fun i hi => by
      obtain rfl : i = 0 := by omega
      have e := (fr.2.2.1 0 (by decide)).2
      rw [show ((0 : Nat).toUInt64) = 0 from rfl, UInt64.add_zero] at e ⊢
      exact mv _ e nm⟩
  have dn : 1000 ≤ down 8 4 (down coEntryN 0 z) := by unfold down; rw [show frameBytes coEntryN = 1504 from by decide, show frameBytes 8 = 160 from by decide]; omega
  obtain ⟨s1, K1, q1, q2, q3, q4, q5, q6⟩ := Symb.hit_ok (E := S.Y.env j κ) (gc := S.gc) (z := down 8 4 (down coEntryN 0 z)) H hR hA dn (by rw [fsb]; exact cx.g) (by rw [fsb]; exact cx.co) (by rw [fsb]; exact hv.keep mw)
    (by rw [fsb]; exact fr') (by rw [fsb]; exact hit.keep mv) a.st (a.hd.trans a.hd0.symm) (a.r 0 (by decide)) ⟨a.r17, rfl⟩ ⟨a.r18, rfl⟩ a.r19 (by rw [fsb]; exact a.na) (by rw [fsb]; exact cx.cc)
  rw [fsb] at q6
  obtain ⟨g', pre, ce, fw, ok⟩ := gd
  refine .inr (.inl ⟨s1, K1, fun _ => False, by rw [← a.sb, ← a.w]; exact q1, fun x hx => ?_, q5.2, ?_, g', pre, ce, ?_, ok⟩)
  · rcases hx with rfl | rfl | rfl | rfl
    · exact q2.1
    · exact q3.1
    · exact q4.1
    · exact q5.1
  · rw [q3.2, q4.2]; exact g.cc hS zh q6
  · rw [q2.2]; exact ((fw.keep mv).weak fun _ q => q.elim).keep fun y h _ => q6 y h
end Mvmproof.Co.Entry
