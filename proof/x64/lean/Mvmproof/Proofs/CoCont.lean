import Mvmproof.Proofs.CoClos

/-!
# `%contained`

`contained_ok`: `%contained` calls the closure that reports an error under a handler of its own, and returns whether the closure does or ends in an error itself; the bindings are undone.
What is asked of the closure's body is `RepOk`.
-/
namespace Mvmproof.Co.Catch
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co Mvmproof.Co.Bind Mvmproof.Co.Entry Mvmproof.Co.Progv

/-! ## Where a longjmp lands

The frame may have `m` words pushed where the call is that it comes out of: they are dropped. -/
section
variable {ι : Type} [DecidableEq ι] {S : Sys ι} {P : Prog} {j : ι} {κ : Nat → Ans} {F : Fn} {f ps z' m : Nat} {kn : Nat → Bool} {sg sg3 : Nat → UInt64} {va vl va4 vl4 : UInt64} {A3 B : Act} {K3 KB : Nat → Bool}

/-- `ρ`: what the collections since the `setjmp` made of a word. -/
theorem land_run (hF : P.fn f = some F) (fit : Fits F.n 0 z') (i0 : F.body[ps]? = some .setjmp) (h5 : A3.hd < 512) (sb3 : A3.sb = S.sb j) (f3 : FrK A3 K3 kn 0 sg3 va vl) (f4 : FrK B KB kn m sg va4 vl4)
    {ρ : UInt64 → UInt64} {s1 : Mvmproof.S} {K1 : Nat → Bool} {w : List Ev}
    (q : Runs (S.Y.env j κ) P S.gc f (ps + 1) z' A3.arm (kArm K3) (.moved ρ (.thr (A3.hd + 1) s1 S.gs K1 B KB w))) (k1 : ∀ v, v = 17 ∨ v = 18 ∨ v = 19 → K1 v = false) (r19 : s1.reg 19 = nilWord) :
    ∃ A5 K5, FrK A5 K5 kn 0 sg (s1.reg 17) (s1.reg 18) ∧ (K5 16 = false ∧ A5.s.reg 16 = tWord) ∧ A5.sb = S.sb j ∧ A5.hd = A3.hd ∧ A5.hd0 = A3.hd0 ∧ A5.w = w ∧ A5.s.mem = s1.mem ∧
      ∀ R, Runs (S.Y.env j κ) P S.gc f (ps + 1) z' A5 K5 R → Runs (S.Y.env j κ) P S.gc f ps z' A3 K3 (R.mv ρ) := by
  have e3 : A3.stack = [] := f3.st
  refine ⟨(A3.mv ρ).land s1 S.gs B w, kLand K1 KB, ⟨?_, f4.sl, ⟨k1 17 (by simp), rfl⟩, ⟨k1 18 (by simp), rfl⟩, ⟨k1 19 (by simp), r19⟩⟩, ⟨rfl, rfl⟩, ?_, rfl, rfl, rfl, rfl, fun R hR =>
    .caughtG hF (by rw [e3]; exact fit) i0 (by rw [sb3]; rfl) h5 q (by rw [e3]; exact Nat.zero_le _) hR⟩
  · show B.stack.drop (B.stack.length - (A3.stack.map _).length) = _; rw [e3]; exact List.drop_length
  · show (⟨A3.sb.fs, S.gs⟩ : Bases) = _; rw [sb3]; rfl
end

/-! ## The stretches -/
def k1 (i : Nat) : Bool := decide (i < 1)
def k2 (i : Nat) : Bool := decide (i < 2)
/-- Up to the word in V0, and the list that was, in slot 1. -/
def ct0 : Run := seg_lit% Sy.run [] (sumOf []) containedF 200 0 (Sy.enter containedF 1) []
def ct1 : Run := seg_lit% Sy.run [] (sumOf []) containedF 2 19 (syK 8 [(16, .x 16)] k1 0) []
/-- To the closure's call. -/
def ct2 : Run := seg_lit% Sy.run [] (sumOf []) containedF 200 22 (syK 8 [(16, .k nilWord)] k2 0) [false, false, true, false, false]
def ct3 : Run := seg_lit% Sy.run [] (sumOf []) containedF 1 63 (syK 8 [(16, .x 16)] k2 0) []
def ct6 : Run := seg_lit% Sy.run [] (sumOf []) containedF 2 86 (syG 8 [(16, .x 16)] 2 0) []
def ct7 : Run := seg_lit% Sy.run [] (sumOf [(barrierPop, popS)]) containedF 5 90 (syG 8 [] 2 2) []
def ct8 : Run := seg_lit% Sy.run [] (sumOf []) containedF 200 96 (syG 8 [] 0 1) []
def ctp : Run := seg_lit% Sy.run [] (sumOf [(barrierPop, popS)]) containedF 5 22 (syK 8 [(16, .k tWord)] k2 0) []
def ctc : Run := seg_lit% Sy.run [] (sumOf [(gvRefFill, refVS)]) containedF 18 103 (syK 8 [] k2 0) [false, true]
def cta : Run := seg_lit% Sy.run [] (sumOf [(gvSetC, setCVS)]) containedF 24 150 (syK 8 [] (knR k2 3) 0) [false, true]
def crp : Run := seg_lit% Sy.run [] (sumOf [(barrierPop, popS)]) coRunF 5 23 (syK 8 [(16, .k tWord)] k3 0) []
def crc : Run := seg_lit% Sy.run [] (sumOf [(gvRefFill, refVS)]) coRunF 18 178 (syK 8 [] k3 0) [false, true]
def cra : Run := seg_lit% Sy.run [] (sumOf [(gvSetC, setCVS)]) coRunF 17 225 (syK 8 [] (knR k3 4) 0) [false, true]
theorem coCatch : CatchF coRunF 23 176 225 269 k3 2 4 18 17 crp crc cra := ⟨rfl, rfl, rfl, rfl, fun i h => by unfold k3 at h; simp at h; omega, by decide, by kernel_rfl, by decide +kernel, by kernel_rfl, by decide +kernel, by kernel_rfl, by decide +kernel⟩
theorem ctCatch : CatchF containedF 22 101 150 201 k2 1 3 18 24 ctp ctc cta := ⟨rfl, rfl, rfl, rfl, fun i h => by unfold k2 at h; simp at h; omega, by decide, by kernel_rfl, by decide +kernel, by kernel_rfl, by decide +kernel, by kernel_rfl, by decide +kernel⟩
theorem ctExit : ExitF containedF 85 201 2 1 ct6 ct7 ct8 := ⟨rfl, by decide, rfl, rfl, rfl, rfl, rfl, by kernel_rfl, by decide +kernel, by kernel_rfl, by decide +kernel, by kernel_rfl, by decide +kernel⟩

theorem ct0_ : ct0.1 = 16 ∧ ct0.2.2.1 = [] ∧ ct0.2.1.st = [] ∧ ct0.2.1.m = .mem 0 ∧ ct0.2.2.2 ≤ 4000 ∧ Kp ct0 ∧ gr ct0.2.1.sl 0 = some (.x 0) := by decide +kernel
theorem ct1_ : ct1.1 = 21 ∧ ct1.2.2.1 = [] ∧ ct1.2.1.st = [] ∧ ct1.2.1.m = .mem 0 ∧ ct1.2.2.2 ≤ 4000 ∧ Kp ct1 ∧ gr ct1.2.1.sl 0 = some (.x 100) ∧ gr ct1.2.1.sl 1 = some (.x 16) := by decide +kernel
def csR : List C := [.nl (.x 100) (.k nilWord) false, .jc .bne true (.shl (.and (.x 100) (.k 15)) 1) (.k 18) false, .rd (.sub (.x 100) (.k 9)) 8, .ob (.x 100),
  .jc .bne true (.shl (.and (.ld (.mem 0) (.sub (.x 100) (.k 9)) 8) (.k 255)) 1) (.k 160) true, .jc .bne true (.shl (.and (.x 100) (.k 15)) 1) (.k 18) false, .rd (.sub (.x 100) (.k 9)) 8, .ob (.x 100),
  .jc .bne true (.shl (.and (.ld (.mem 0) (.sub (.x 100) (.k 9)) 8) (.k 255)) 1) (.k 164) false, .rd (.add (.x 100) (.k 15)) 8, .rd (.add (.x 100) (.k 7)) 8]
theorem ct2_ : ct2.1 = 60 ∧ ct2.2.2.1 = csR ∧ ct2.2.1.st = [] ∧ ct2.2.1.m = .mem 0 ∧ ct2.2.2.2 ≤ 4000 ∧ Kp ct2 ∧ (gr ct2.2.1.sl 0 = some (.x 100) ∧ gr ct2.2.1.sl 1 = some (.x 101)) ∧
    gr ct2.2.1.r 4 = some (.ld (.mem 0) (.add (.x 100) (.k 7)) 8) ∧ gr ct2.2.1.r 5 = some (.ld (.mem 0) (.add (.x 100) (.k 15)) 8) := by decide +kernel
theorem ct3_ : ct3.1 = 85 ∧ ct3.2.2.1 = [] ∧ ct3.2.1.st = [] ∧ ct3.2.1.m = .mem 0 ∧ ct3.2.2.2 ≤ 4000 ∧ Kp ct3 ∧ (gr ct3.2.1.sl 0 = some (.x 100) ∧ gr ct3.2.1.sl 1 = some (.x 101)) ∧ gr ct3.2.1.r 16 = some (.x 16) := by decide +kernel

/-! ## The closure, as it is found -/
section
variable {ι : Type} [DecidableEq ι] {S : Sys ι} {P : Prog} {main j : ι} {c : Bc} {κ : Nat → Ans} {s : Stt} {w cw id cd env va vl v : UInt64} {M M' : Nat → UInt8} {W : UInt64 → Prop} {ws : List Ev}

/-- What `%contained` asks of the word it is given. -/
theorem Clo.csR (h : Clo (S.Y.env j κ) W S.e.ob (S.Y.fs j) M w cw id cd env) (hS : S.Ok) {ρ : Val} (r0 : (ρ.x 100).1 = w) (m0 : (ρ.m 0).2 = M) :
    ∀ q ∈ Catch.csR, q.holds ρ (S.Y.env j κ) S.gc (S.Y.fs j) := by
  have t9 : w &&& 15 = 9 := h.vc.tag
  have rd : ∀ {a v}, Wd (S.Y.env j κ) W (S.Y.fs j) M a 8 v → ∀ i : Nat, i < 8 → (S.Y.env j κ).O (a + i.toUInt64) ∧ ¬ CcW (S.Y.fs j) (a + i.toUInt64) := fun h i hi => ⟨(h.1 i hi).1, (h.1 i hi).2.1⟩
  have hn : (w == nilWord) = false := beq_eq_false_iff_ne.mpr fun e => by
    have := congrArg (fun w => (w &&& 15).toNat) e
    rw [t9] at this; exact absurd this (by decide)
  have ob : isObj w nilWord = true := by
    have x : w ≠ nilWord + 0x1008 := fun e => hS.nb _ (by have := h.vc.hp; rwa [e] at this)
    unfold isObj
    rw [show (w &&& 0xF) = 9 from t9]
    simpa using x
  have hh : readZ M (w - 9) 8 = 594 := h.vc.hdr.eq
  simp only [Catch.csR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, r0, m0, t9, hh, hn, ob]
  and_intros <;> first | exact trivial | exact rd h.vc.hdr | exact rd h.env | exact rd h.code | decide
theorem Clo.cc (h : Clo (S.Y.env j κ) W S.e.ob (S.Y.fs j) M w cw id cd env) (hM : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → M' y.toNat = M y.toNat) : Clo (S.Y.env j κ) W S.e.ob (S.Y.fs j) M' w cw id cd env :=
  Clo.mono (fun _ q => q) (fun y _ hy => hM y hy) h

/-- What `Past` says of the running coroutine. -/
theorem _root_.Mvmproof.Co.Entry.Past.cur (h : Past S main j c bound κ s M ws va vl v) (hS : S.Ok) : ∃ l, Cur S j c κ s l M ws va vl := by
  obtain ⟨k, l, R, sw, le, en, -⟩ := h.ex
  exact ⟨l, hS, R, h.bs, h.st, sw, le, en⟩
end

/-! ## The function -/
section
variable {ι : Type} [DecidableEq ι]

/-- **What is asked of the body of the closure that reports the error** (the program's function 5454), called with the list `(id condition)` as its environment: it ends the run, or switches away for good, or returns, or
ends in an error itself, which goes to `%contained`; `tk` is what is asked of `%take-pending-fault` when a machine fault is pending then. -/
def RepOk (S : Sys ι) (P : Prog) (main j : ι) (z z' d : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (tk : Prop) : Prop := ∀ e, (S.at e).Ok → ∀ A K, AtC (S.at e) main j z z' d 0 c κ s A K →
  (∃ env cd, A.cenv = some env ∧ Lst (S.Y.env j κ) ((S.at e).Wm c (A.s.reg 17).toNat) e.ob (S.Y.fs j) A.s.mem env (S.id j) cd) → Quit S P j z' κ s 5454 0 A K ∨ Rets S P main j z' c κ s 5454 0 A K ∨ Throws S P main j z' d c κ s 5454 0 A K tk

variable {S : Sys ι} {P : Prog} {main j : ι} {c : Bc} {κ : Nat → Ans} {s : Stt} {z z' d : Nat} {A : Act} {K : Nat → Bool} {w cw cd env : UInt64}

theorem FrK.arm {kn : Nat → Bool} {m : Nat} {sg : Nat → UInt64} {va vl : UInt64} (h : FrK A K kn m sg va vl) : FrK A.arm (kArm K) kn m sg va vl :=
  ⟨h.st, h.sl, ⟨by simp [kArm, h.r17.1], h.r17.2⟩, ⟨by simp [kArm, h.r18.1], h.r18.2⟩, ⟨by simp [kArm, h.r19.1], h.r19.2⟩⟩

/-- Up to the closure's handler: its frame is pushed. -/
theorem ct_head (hF : P.fn contained = some containedF) (hS : S.Ok) (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) (md : (S.gp j).md = 2) (bk : BcOk S j c) (hq : QgcOk S j c) (hz : 4000 ≤ z') (h5 : d < 512) (a : AtC S main j z z' d 1 c κ s A K)
    (r0 : K 0 = false ∧ A.s.reg 0 = w) (cl : Clo (S.Y.env j κ) (S.Wm c (A.s.reg 17).toNat) S.e.ob (S.Y.fs j) A.s.mem w cw (S.id j) cd env) (lw : cw &&& 7 ≠ 1) :
    Quit S P j z' κ s contained 0 A K ∨ ∃ e ρ A4 K4 w4 cd4 env4, (S.at e).Ok ∧ FrK A4 K4 k1 0 (fun _ => w4) (A4.s.reg 17) (A4.s.reg 18) ∧ K4 16 = false ∧ A4.sb = S.sb j ∧ A4.hd = d ∧ A4.hd0 = d ∧ Past (S.at e) main j c bound κ s A4.s.mem A4.w (A4.s.reg 17) (A4.s.reg 18) nilWord ∧
      Clo (S.Y.env j κ) ((S.at e).Wm c (A4.s.reg 17).toNat) e.ob (S.Y.fs j) A4.s.mem w4 cw (S.id j) cd4 env4 ∧ ∀ R, Runs (S.Y.env j κ) P S.gc contained 19 z' A4 K4 R → Runs (S.Y.env j κ) P S.gc contained 0 z' A K (R.mv ρ) := by
  obtain ⟨l, C⟩ := a.past.cur hS
  have fs : A.sb.fs = S.Y.fs j := by rw [a.sb]; rfl
  have cc : ∀ y, CcW (S.Y.fs j) y → (S.Y.env j κ).O y := (C.hb bk md).cx.cc
  have ft : ∀ {m}, m ≤ 7 → Fits containedF.n m z' := fun hm => by unfold Fits; rw [show containedF.n = 8 from rfl, show frameBytes 8 = 160 from by decide]; omega
  -- the entry
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ct0_
  obtain ⟨A1, K1, f1, sm1, -, m1, r1, -, -⟩ := seg_K (E := S.Y.env j κ) (gc := S.gc) (z := z') (Λ := Lp fun _ => 0) (k' := k1) (m' := 0) (sg' := fun _ => w) (va := A.s.reg 17) (vl := A.s.reg 18) hF nosum (by rw [fs]; exact cc)
    (Rep1.enter (F := containedF) (m := 1) (by decide) a.st (fun i hi => by
      rcases hi with hi | rfl | rfl
      · obtain rfl : i = 0 := by omega
        exact ⟨r0.1, rfl⟩
      · exact ⟨a.r17, rfl⟩
      · exact ⟨a.r18, rfl⟩) a.r19.1 a.r19.2 (k := 1) (by rw [fs]; exact a.na) fun _ _ => rfl) rfl rfl (t := ct0) (fuel := 200) (pc := 0) (or := []) (by kernel_rfl) (Nat.le_trans a5 hz) a6.1 a6.2.1 a6.2.2
    (by rw [a2]; exact fun _ h => nomatch h) (fun i hi => by
      obtain rfl : i = 0 := by unfold k1 at hi; simp at hi; omega
      exact ⟨.x 0, a7, r0.2⟩) ⟨[], a3, rfl⟩
  rw [a1] at r1
  rw [fs] at m1
  -- the word in V0
  obtain ⟨A2, eA2⟩ : ∃ A2 : Act, A2 = { A1 with s := A1.s.set 0 32891369 } := ⟨_, rfl⟩
  have f2 : FrK A2 (kAfter (.li 0 32891369) K1) k1 0 (fun _ => w) (A.s.reg 17) (A.s.reg 18) := by
    rw [eA2]; exact ⟨f1.st, f1.sl, ⟨kli (by decide) f1.r17.1, f1.r17.2⟩, ⟨kli (by decide) f1.r18.1, f1.r18.2⟩, ⟨kli (by decide) f1.r19.1, f1.r19.2⟩⟩
  have sm2 : Entry.Same A1 A2 := by rw [eA2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have m2 : A2.s.mem = A1.s.mem := by rw [eA2]; rfl
  have r2 : ∀ R, Runs (S.Y.env j κ) P S.gc contained 17 z' A2 (kAfter (.li 0 32891369) K1) R → Runs (S.Y.env j κ) P S.gc contained 16 z' A1 K1 R := fun R hR =>
    .var (o := .li 0 32891369) hF (by rw [f1.st]; exact ft (by simp)) rfl trivial ⟨by show okReg 0; decide, fun v hv => by simp [uses] at hv, nofun, nofun, fun _ => nofun, fun _ => trivial⟩ rfl (by rw [eA2] at hR; exact hR)
  have eA2' := eA2
  clear eA2
  have k20 : kAfter (.li 0 32891369) K1 0 = false := by unfold kAfter kdef; simp [defs, kO, clob]
  obtain ⟨K2, eK2⟩ : ∃ K2, K2 = kAfter (.li 0 32891369) K1 := ⟨_, rfl⟩
  rw [← eK2] at f2 r2 k20
  have fs2 : A2.sb.fs = S.Y.fs j := by rw [sm2.sb, sm1.sb, fs]
  obtain ⟨A3, f3, m3, sm3, e3, -, na3, r3⟩ := nargsK (E := S.Y.env j κ) (P := P) (gc := S.gc) (n := 1) (a := 17) (z := z') hF (ft (Nat.zero_le _)) (by rw [fs2]; exact cc) (by decide) rfl f2
  rw [fs2] at m3 na3
  have r30 : A3.s.reg 0 = 32891369 := by rw [e3, eA2']; rfl
  have sq3 := (sm1.trans sm2).trans sm3
  have fits : ∀ {B : Act}, B.stack = [] → Fits containedF.n B.stack.length z' := fun e => by rw [e]; exact ft (Nat.zero_le _)
  have G3 : Go S j c κ s l P z' contained (fun _ => True) S.e _root_.id 0 A K 18 A3 K2 := C.go bk a.al hF (fits a.st)
    (fun y hy => (m3 y hy).trans ((congrFun m2 _).trans ((m1 y hy).trans (by rw [a4]; rfl)))) sq3 f3.r17.2 f3.r18.2 fun R hR => r1 _ (r2 _ (r3 _ hR))
  have ks : ∀ v, spilled v = false → K2 v = false → (K2 v || spilled v) = false := fun v h h' => by rw [h, h']; rfl
  have dn1 : down containedF.n A3.stack.length z' = down 8 0 z' := by rw [show A3.stack = [] from f3.st]; rfl
  have dz : down 8 0 z' = z' - 176 := by unfold down; rw [show frameBytes 8 = 160 from by decide]; omega
  have sb3 : A3.sb = S.sb j := sq3.sb.trans a.sb
  -- the list of handlers, one longer
  rcases push_S (P := P) (A := A3.sub containedF.n) (K := fun v => K2 v || spilled v) (z := down 8 0 z') (show Cur S j c κ s l A3.s.mem A3.w (A3.s.reg 17) (A3.s.reg 18) from G3.cur) H hb hc bk md (by have := a.al; rw [dz]; omega) sb3 rfl rfl
      (by rw [dz]; omega) (ks 0 rfl k20) (ks 17 rfl f3.r17.1) (ks 18 rfl f3.r18.1) ⟨ks 19 rfl f3.r19.1, f3.r19.2⟩ na3 (fun _ => .of (by show A3.s.reg 0 &&& 15 ≠ 15; rw [r30]; decide)) with
    ⟨R, q1, q2, q3, q4⟩ | ⟨e, ρ, s4, K4, w4, q, k16, k17, k18, k19, stp⟩
  · exact .inl (G3.quit ⟨R, .callX hF (fits f3.st) rfl (by rw [dn1]; exact q1) q2, q2, q3, q4⟩)
  obtain ⟨A4, K4', eA4, eK4⟩ : ∃ A4 K4', A4 = (A3.mv ρ).back s4 (S.sb j) w4 ∧ K4' = kBack K2 K4 := ⟨_, _, rfl, rfl⟩
  have f4 : FrK A4 K4' k1 0 (fun _ => ρ w) (A4.s.reg 17) (A4.s.reg 18) := by rw [eA4, eK4]; exact (f3.mv ρ).back ⟨k17, rfl⟩ ⟨k18, rfl⟩ k19
  have st := stp [w] fun x hx => by
    obtain rfl := List.mem_singleton.mp hx
    exact ups_slot (i := 0) (by decide) (f3.sl 0 rfl)
  have st3 := G3.stp [w] fun _ _ => trivial
  have cl3 := (st3.tr j j κ).clo cl (.kn (by simp)) lw
  have cl4 := (st.tr j j κ).clo cl3 (.kn (by simp)) lw
  rw [show ρ (_root_.id (S.id j)) = S.id j from st.low (hS.id j).ra] at cl4
  have m4 : A4.s.mem = s4.mem := by rw [eA4]; rfl
  have rg : ∀ v, v = 17 ∨ v = 18 → A4.s.reg v = s4.reg v := fun v hv => by rw [eA4]; rcases hv with rfl | rfl <;> rfl
  have w4' : A4.w = w4 := by rw [eA4]; rfl
  refine .inr ⟨e, ρ, A4, K4', ρ w, ρ cd, ρ env, st.cur.ok, f4, by rw [eK4]; exact k16.1, by rw [eA4]; rfl, by rw [eA4]; exact sq3.hd.trans a.hd, by rw [eA4]; exact sq3.hd0.trans a.hd0, ?_, ?_, fun R hR => ?_⟩
  · rw [m4, w4', rg 17 (by simp), rg 18 (by simp)]; exact st.past main hq (st3.past main hq a.past)
  · rw [m4, rg 17 (by simp)]; exact cl4
  · have := G3.runs _ (.callG (b := S.sb j) (w := w4) hF (fits f3.st) rfl (by rw [dn1]; exact q) (by rw [eA4, eK4] at hR; exact hR))
    rwa [Ends.mv_mv] at this

/-- From there on. -/
theorem ct_tail {A4 : Act} {K4 : Nat → Bool} (hF : P.fn contained = some containedF) (hS : S.Ok) (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) (md : (S.gp j).md = 2) (fa : ∀ e, (S.at e).Ok → HpOk (S.at e) j c) (hz : 4000 ≤ z') (h5 : d < 512) (al : (S.Y.lo j + z') % 8 = 0) (good : ∀ n, S.Y.Good j (κ n)) (ent : Entered S.P j κ s [])
    (sp : (s.reg 4).toNat = S.Y.lo j + z) (sp0 : s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0)) (zz : z' ≤ z)
    (f4 : FrK A4 K4 k1 0 (fun _ => w) (A4.s.reg 17) (A4.s.reg 18)) (k416 : K4 16 = false) (sb4 : A4.sb = S.sb j) (hd4 : A4.hd = d) (hd4' : A4.hd0 = d) (pa4 : Past S main j c bound κ s A4.s.mem A4.w (A4.s.reg 17) (A4.s.reg 18) nilWord)
    (cl4 : Clo (S.Y.env j κ) (S.Wm c (A4.s.reg 17).toNat) S.e.ob (S.Y.fs j) A4.s.mem w cw (S.id j) cd env) (pw : P.ptr cw = some 5454) (rep : RepOk S P main j z (down 8 0 z') (d + 1) c κ s (TakeOk S P main j z (down 8 0 z') d c κ s)) :
    Quit S P j z' κ s contained 19 A4 K4 ∨ Rets S P main j z' c κ s contained 19 A4 K4 := by
  obtain ⟨zh, dis, nb⟩ := fa S.e hS
  have fs4 : A4.sb.fs = S.Y.fs j := by rw [sb4]; rfl
  have cc : ∀ y, CcW (S.Y.fs j) y → (S.Y.env j κ).O y := (pa4.hb hS md zh dis).cx.cc
  have ft : ∀ {m}, m ≤ 7 → Fits containedF.n m z' := fun hm => by unfold Fits; rw [show containedF.n = 8 from rfl, show frameBytes 8 = 160 from by decide]; omega
  have ks : ∀ {K2 : Nat → Bool} v, spilled v = false → K2 v = false → (K2 v || spilled v) = false := fun v h h' => by rw [h, h']; rfl
  have fit : ∀ {B : Act}, B.stack = [] → Fits containedF.n B.stack.length z' := fun e => by rw [e]; exact ft (Nat.zero_le _)
  have dn1 : ∀ {B : Act}, B.stack = [] → down containedF.n B.stack.length z' = down 8 0 z' := fun e => by rw [e]; rfl
  have dz : down 8 0 z' = z' - 176 := by unfold down; rw [show frameBytes 8 = 160 from by decide]; omega
  -- the list that was
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := ct1_
  obtain ⟨A5, K5, f5, sm5, -, m5, r5, -, -⟩ := seg_K (E := S.Y.env j κ) (gc := S.gc) (z := z') (k' := k2) (m' := 0) (sg' := upd (fun _ => w) 1 (A4.s.reg 16)) hF nosum (by rw [fs4]; exact cc)
    (f4.rep (F := containedF) (Λ := Lp fun _ => w) Lp.slot (l := [(16, .x 16)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨k416, rfl⟩)) f4.r17.2 f4.r18.2 (t := ct1) (fuel := 2) (pc := 19) (or := []) (by kernel_rfl)
    (Nat.le_trans b5 hz) b6.1 b6.2.1 b6.2.2 (by rw [b2]; exact fun _ h => nomatch h) (fun i hi => by
      have : i < 2 := by unfold k2 at hi; simpa using hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ⟨_, b7, congrArg Prod.fst (rv_slot (Λ := Lp fun _ => w) (i := 0) Lp.slot)⟩
      · exact ⟨_, b8, rfl⟩) ⟨[], b3, rfl⟩
  rw [b1] at r5
  rw [fs4] at m5
  have M5 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A5.s.mem y.toNat = A4.s.mem y.toNat := fun y hy => (m5 y hy).trans (by rw [b4]; rfl)
  obtain ⟨sg, esg⟩ : ∃ sg, sg = upd (fun _ => w) 1 (A4.s.reg 16) := ⟨_, rfl⟩
  rw [← esg] at f5
  have sg0 : sg 0 = w := by rw [esg]; rfl
  have sq5 := sm5
  have sb5 : A5.sb = S.sb j := sq5.sb.trans sb4
  have fs5 : A5.arm.sb.fs = S.Y.fs j := by show A5.sb.fs = _; rw [sb5]; rfl
  have hd5 : A5.hd = d := sq5.hd.trans hd4
  have pa5 := pa4.cc hS md zh dis M5
  have cl5 := Clo.cc cl4 M5
  -- armed; to the call
  obtain ⟨c1, c2, c3, c4, c5, c6, ⟨c7, c8⟩, c9, c0⟩ := ct2_
  obtain ⟨A6, K6, f6, sm6, -, m6, r6, g6, -⟩ := seg_K (E := S.Y.env j κ) (gc := S.gc) (z := z') (k' := k2) (m' := 0) (sg' := sg) (A := A5.arm) hF nosum (by rw [fs5]; exact cc)
    (f5.arm.rep (F := containedF) (Λ := Lp sg) Lp.slot (l := [(16, .k nilWord)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨by simp [kArm], rfl⟩)) f5.r17.2 f5.r18.2 (t := ct2) (fuel := 200) (pc := 22) (or := [false, false, true, false, false])
    (by kernel_rfl) (Nat.le_trans c5 hz) c6.1 c6.2.1 c6.2.2 (by rw [c2, fs5]; exact Clo.csR cl5 hS ((congrArg Prod.fst (rv_slot (Λ := Lp sg) (i := 0) Lp.slot)).trans sg0) rfl) (fun i hi => by
      have : i < 2 := by unfold k2 at hi; simpa using hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ⟨_, c7, congrArg Prod.fst (rv_slot (Λ := Lp sg) (i := 0) Lp.slot)⟩
      · exact ⟨_, c8, congrArg Prod.fst (rv_slot (Λ := Lp sg) (i := 1) Lp.slot)⟩) ⟨[], c3, rfl⟩
  rw [c1] at r6
  rw [fs5] at m6
  have x0 : ((rv (Lp sg) A5.arm).x 100).1 = w := (congrArg Prod.fst (rv_slot (Λ := Lp sg) (i := 0) Lp.slot)).trans sg0
  have g4 := g6 4 _ c9; have g5 := g6 5 _ c0
  have g4' : A6.s.reg 4 = cw := g4.2.trans (by simp only [T.w, T.ev, x0]; exact cl5.code.eq)
  have g5' : A6.s.reg 5 = env := g5.2.trans (by simp only [T.w, T.ev, x0]; exact cl5.env.eq)
  -- the environment, no arguments
  obtain ⟨A7, K7, eA7, eK7⟩ : ∃ (A7 : Act) (K7 : Nat → Bool), A7 = { A6 with cenv := some (A6.s.reg 5) } ∧ K7 = (fun v => K6 v || spilled 5 && v == 16) := ⟨_, _, rfl, rfl⟩
  have k7 : ∀ {v}, K6 v = false → K7 v = false := fun h => by rw [eK7]; simp [h, spilled]
  have f7 : FrK A7 K7 k2 0 sg (A4.s.reg 17) (A4.s.reg 18) := by rw [eA7]; exact ⟨f6.st, f6.sl, ⟨k7 f6.r17.1, f6.r17.2⟩, ⟨k7 f6.r18.1, f6.r18.2⟩, ⟨k7 f6.r19.1, f6.r19.2⟩⟩
  have r7 : ∀ R, Runs (S.Y.env j κ) P S.gc contained 61 z' A7 K7 R → Runs (S.Y.env j κ) P S.gc contained 60 z' A6 K6 R := fun R hR =>
    .setCenv hF (fit f6.st) rfl (by decide) g5.1 (by rw [eA7, eK7] at hR; exact hR)
  have sm7 : Entry.Same A6 A7 := by rw [eA7]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have m7 : A7.s = A6.s := by rw [eA7]
  have ce7 : A7.cenv = some env := by rw [eA7, ← g5']
  clear eA7 eK7
  have sq7 := sm6.trans sm7
  have fs7 : A7.sb.fs = S.Y.fs j := by rw [sq7.sb]; exact fs5
  obtain ⟨A8, f8, m8, sm8, r8e, ce8, na8, r8⟩ := nargsK (E := S.Y.env j κ) (P := P) (gc := S.gc) (n := 0) (a := 61) (z := z') hF (ft (Nat.zero_le _)) (by rw [fs7]; exact cc) (by decide) rfl f7
  rw [fs7] at m8 na8
  have sq8 := sq7.trans sm8
  have M8 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A8.s.mem y.toNat = A5.s.mem y.toNat := fun y hy => (m8 y hy).trans ((congrFun (congrArg _ m7) _).trans ((m6 y hy).trans (by rw [c4]; rfl)))
  have pa8 := pa5.cc hS md zh dis M8
  have cl8 := Clo.cc cl5 M8
  have w8 : A8.w = A4.w := sq8.w.trans sq5.w
  have sb8 : A8.sb = S.sb j := sq8.sb.trans sb5
  have hd8 : A8.hd = d + 1 := by rw [sq8.hd]; show A5.hd + 1 = _; rw [hd5]
  have k84 : K7 4 = false := k7 g4.1
  have pt : P.ptr (tgt false (A8.s.reg 4)) = some 5454 := by show P.ptr (A8.s.reg 4) = _; rw [r8e, m7, g4']; exact pw
  have r08 : ∀ R, (R.to ≠ some (d + 1)) → Runs (S.Y.env j κ) P S.gc contained 62 z' A8 K7 R → Runs (S.Y.env j κ) P S.gc contained 19 z' A4 K4 R := fun R n hR =>
    (r5 _ (.setjmp hF (fit f5.st) rfl (by rw [sb5]; rfl) (by omega) (r6 _ (r7 _ (r8 _ hR))) (by rw [hd5]; exact n)))
  have ind : ∀ {v}, v ≠ 4 → K7 v = false → indK 4 K7 v = false := fun h h' => by unfold indK; simp [h, h', spilled]
  have s8 : A8.stack = [] := f8.st
  have h17 : ((fun v => indK 4 K7 v || spilled v) 17) = false := ks 17 rfl (ind (by decide) f8.r17.1)
  have h18 : ((fun v => indK 4 K7 v || spilled v) 18) = false := ks 18 rfl (ind (by decide) f8.r18.1)
  have h19 : ((fun v => indK 4 K7 v || spilled v) 19) = false := ks 19 rfl (ind (by decide) f8.r19.1)
  have zz8 : down 8 0 z' ≤ z := by have := zz; rw [dz]; omega
  have p8 : Past S main j c bound κ s A8.s.mem A8.w (A8.s.reg 17) (A8.s.reg 18) nilWord := by rw [w8, f8.r17.2, f8.r18.2]; exact pa8
  have E8 : AtC S main j z (down 8 0 z') (d + 1) 0 c κ s (A8.sub containedF.n) (fun v => indK 4 K7 v || spilled v) := by
    constructor
    · exact good
    · exact ent
    · exact sp
    · exact sp0
    · have := al; rw [dz]; omega
    · rfl
    · exact h17
    · exact h18
    · exact ⟨h19, f8.r19.2⟩
    · exact na8
    · exact sb8
    · exact hd8
    · exact hd8
    · exact zz8
    · exact p8
  have nt : ∀ {R : Ends} {d : Nat}, R.quits → R.to ≠ some d := fun q => by rw [q.to]; nofun
  rcases rep S.e hS _ _ E8 ⟨env, cd, ce8.trans ce7, by show Lst _ (S.Wm c (A8.s.reg 17).toNat) _ _ _ _ _ _; rw [f8.r17.2]; exact cl8.lst⟩ with ⟨R, q1, q2, q3, q4⟩ | ⟨e, ρ, s9, K9, w9, hT, q1, q2, q3, pa9⟩ | ⟨e, ρ, s9, K9, B, KB, w9, hT, q1, q2, q3, pa9, tk⟩
  -- it does not come back
  · exact .inl ⟨R, r08 _ (nt q2) (.callIndX hF (fit f8.st) rfl (by decide) k84 pt (by rw [dn1 f8.st]; exact q1) q2), q2, q3, q4⟩
  -- it returns
  · obtain ⟨zT, dT, -⟩ := fa e hT
    have f8' : FrK A8 (indK 4 K7) k2 0 sg (A4.s.reg 17) (A4.s.reg 18) := ⟨f8.st, f8.sl, ⟨ind (by decide) f8.r17.1, f8.r17.2⟩, ⟨ind (by decide) f8.r18.1, f8.r18.2⟩, ⟨ind (by decide) f8.r19.1, f8.r19.2⟩⟩
    obtain ⟨A9, K9', eA9, eK9⟩ : ∃ A9 K9', A9 = (A8.mv ρ).back s9 (S.sb j) w9 ∧ K9' = kBack (indK 4 K7) K9 := ⟨_, _, rfl, rfl⟩
    have f9 : FrK A9 K9' k2 0 (fun i => ρ (sg i)) (s9.reg 17) (s9.reg 18) := by rw [eA9, eK9]; exact (f8'.mv ρ).back ⟨q2 17 (by simp), rfl⟩ ⟨q2 18 (by simp), rfl⟩ ⟨q2 19 (by simp), q3⟩
    have k916 : K9' 16 = false := by rw [eK9]; exact q2 16 (by simp)
    have r9 : ∀ s1 K1 b1 w1, Runs (S.Y.env j κ) P S.gc contained 63 z' A9 K9' (.ret s1 K1 b1 w1) → Runs (S.Y.env j κ) P S.gc contained 19 z' A4 K4 (.moved ρ (.ret s1 K1 b1 w1)) := fun _ _ _ _ hR =>
      r08 _ (by nofun) (.callIndG (R := .ret _ _ _ _) (b := S.sb j) (w := w9) hF (fit f8.st) rfl (by decide) k84 pt (by rw [dn1 f8.st]; exact q1) (by rw [eA9, eK9] at hR; exact hR))
    have sb9 : A9.sb = S.sb j := by rw [eA9]; rfl
    have hd9 : A9.hd = d + 1 ∧ A9.hd0 = d := by rw [eA9]; exact ⟨hd8, sq8.hd0.trans (sq5.hd0.trans hd4')⟩
    have w9' : A9.w = w9 := by rw [eA9]; rfl
    have m9 : A9.s.mem = s9.mem := by rw [eA9]; rfl
    clear eA9 eK9
    have fs9 : A9.sb.fs = S.Y.fs j := by rw [sb9]; rfl
    obtain ⟨d1, d2, d3, d4, d5, d6, ⟨d7, d8⟩, d9⟩ := ct3_
    obtain ⟨A10, K10, f10, sm10, -, m10, r10, g10, -⟩ := seg_K (E := S.Y.env j κ) (gc := S.gc) (z := z') (k' := k2) (m' := 0) (sg' := fun i => ρ (sg i)) hF nosum (by rw [fs9]; exact cc)
      (f9.rep (F := containedF) (Λ := Lp fun i => ρ (sg i)) Lp.slot (l := [(16, .x 16)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨k916, rfl⟩)) f9.r17.2 f9.r18.2 (t := ct3) (fuel := 1) (pc := 63) (or := []) (by kernel_rfl)
      (Nat.le_trans d5 hz) d6.1 d6.2.1 d6.2.2 (by rw [d2]; exact fun _ h => nomatch h) (fun i hi => by
        have : i < 2 := by unfold k2 at hi; simpa using hi
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact ⟨_, d7, congrArg Prod.fst (rv_slot (Λ := Lp fun i => ρ (sg i)) (i := 0) Lp.slot)⟩
        · exact ⟨_, d8, congrArg Prod.fst (rv_slot (Λ := Lp fun i => ρ (sg i)) (i := 1) Lp.slot)⟩) ⟨[], d3, rfl⟩
    rw [d1] at r10
    rw [fs9] at m10
    have pa10 : Past (S.at e) main j c bound κ s A10.s.mem w9 (s9.reg 17) (s9.reg 18) nilWord := pa9.cc hT md zT dT fun y hy => (m10 y hy).trans (by rw [d4]; exact congrFun m9 _)
    have hh10 := pa10.hb hT md zT dT
    have sb10 : A10.sb = S.sb j := sm10.sb.trans sb9
    have fs10 : A10.sb.fs = S.Y.fs j := by rw [sb10]; rfl
    have F10 : Fr A10 K10 2 0 (fun i => ρ (sg i)) (s9.reg 17) (s9.reg 18) := ⟨f10.st, fun i hi => f10.sl i (by unfold k2; simpa using hi), f10.r17, f10.r18, f10.r19⟩
    obtain ⟨s11, K11, r11, v16, v17, v18, v19, m11, ck11⟩ := exitF_run ctExit (E := S.Y.env j κ) (P := P) (gc := S.gc) hF hz H hb hc (by rw [fs10]; exact hh10) solo_kb F10 (g10 16 _ d9).1 fs10 (by rw [sm10.hd, sm10.hd0, hd9.1, hd9.2])
    rw [fs10] at m11
    refine .inr ⟨e, ρ, s11, K11, w9, hT, r9 _ _ _ _ (r10 _ (by rw [← sb10, ← w9', ← sm10.w]; exact r11)), fun x hx => ?_, v19.2, by rw [v17.2, v18.2]; exact pa10.cell hT md zT dT solo_kb m11 ck11⟩
    rcases hx with rfl | rfl | rfl | rfl
    · exact v16.1
    · exact v17.1
    · exact v18.1
    · exact v19.1
  -- it ends in an error
  · have r67 := r6 _ (r7 _ (r8 _ (.callIndGT hF (fit f8.st) rfl (by decide) k84 pt (by rw [dn1 f8.st]; exact q1))))
    obtain ⟨A9, K9', f9, k9, sb9, hd9, hd9', w9', m9, r9⟩ := land_run (ps := 21) hF (ft (Nat.zero_le _)) rfl (by omega) sb5 f5 (f8.mv ρ) (by rw [hd5]; exact r67) q2 q3
    rcases catch_run (S := S.at e) ctCatch hF hT H hb hc md fa ⟨hz, zz⟩ al good ent sp sp0 f9 k9 sb9 (hd9.trans hd5) (by rw [m9, w9']; exact pa9) (by rw [m9]; exact tk) with ⟨R, q1, q2, q3, q4⟩ | ⟨e', ρ', A10, K10, sg', va', vl', hT', -, f10, -, -, k10, sb10, hd10, hd10', pa10, r10⟩
    · exact .inl ⟨R, (r5 _ (by have := r9 _ q1; rwa [q2.mv] at this)), q2, q3, q4⟩
    · have sb10 : A10.sb = S.sb j := sb10
      have fin : Runs (S.Y.env j κ) P S.gc contained 201 z' A10 K10 (.ret A10.s K10 (S.sb j) A10.w) := by rw [← sb10]; exact .ret hF (fit f10.st) rfl (by rw [hd10, hd10', hd9, hd9', sq5.hd, sq5.hd0, hd4, hd4'])
      refine .inr ⟨e', _, A10.s, K10, A10.w, hT', (r5 _ (r9 _ (r10 _ fin))), fun x hx => ?_, f10.r19.2, by rw [f10.r17.2, f10.r18.2]; exact pa10⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact k10.1
      · exact f10.r17.1
      · exact f10.r18.1
      · exact f10.r19.1

theorem contained_ok (hF : P.fn contained = some containedF) (hS : S.Ok) (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) (md : (S.gp j).md = 2) (bk : BcOk S j c) (hq : QgcOk S j c) (hz : 4000 ≤ z') (h5 : d < 512) (a : AtC S main j z z' d 1 c κ s A K)
    (r0 : K 0 = false ∧ A.s.reg 0 = w) (cl : Clo (S.Y.env j κ) (S.Wm c (A.s.reg 17).toNat) S.e.ob (S.Y.fs j) A.s.mem w cw (S.id j) cd env) (lw : cw &&& 7 ≠ 1) (pw : P.ptr cw = some 5454)
    (rep : RepOk S P main j z (down 8 0 z') (d + 1) c κ s (TakeOk S P main j z (down 8 0 z') d c κ s)) :
    Quit S P j z' κ s contained 0 A K ∨ Rets S P main j z' c κ s contained 0 A K := by
  rcases ct_head hF hS H hb hc md bk hq hz h5 a r0 cl lw with q | ⟨e, ρ, A4, K4, w4, cd4, env4, hT, f4, k4, sb4, hd4, hd4', pa4, cl4, r4⟩
  · exact .inl q
  rcases ct_tail (S := S.at e) hF hT H hb hc md (fun e' h => ((bk.at e).at e').hp h) hz h5 a.al a.good a.ent a.sp a.sp0 a.zz f4 k4 sb4 hd4 hd4' pa4 cl4 pw rep with ⟨R, q1, q2, q3, q4⟩ | ⟨e', ρ', s1, K1, w1, hT', q1, q2, q3, q4⟩
  · exact .inl ⟨R, by have := r4 _ q1; rwa [q2.mv] at this, q2, q3, q4⟩
  · exact .inr ⟨e', _, s1, K1, w1, hT', r4 _ q1, q2, q3, q4⟩
end

/-! ## The way of an error in `%co-run` -/
variable {ι : Type} [DecidableEq ι] {S : Sys ι}

def crt : Run := seg_lit% Sy.run [] (sumOf []) coRunF 200 287 (syK 8 [] kE 0) []
theorem crt_ : crt.1 = 295 ∧ crt.2.2.1 = [] ∧ crt.2.1.st = [] ∧ crt.2.1.m = .mem 0 ∧ crt.2.2.2 ≤ 4000 ∧ Kp crt ∧ gr crt.2.1.r 16 = some (.k nilWord) := by decide +kernel

/-- **When the user's function ends in an error**: from where the longjmp lands, the error is reported and `%co-run` returns NIL. -/
theorem fail_run {P : Prog} {main j : ι} {z z' d : Nat} {c : Bc} {κ : Nat → Ans} {s : Stt} {A : Act} {K : Nat → Bool} {sg : Nat → UInt64} {va vl cw : UInt64} (hS : S.Ok) (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2)
    (hF : P.fn Progv.coRun = some coRunF) (hz : 4400 ≤ z' ∧ z' ≤ z) (h5 : d < 512) (md : (S.gp j).md = 2) (bk : BcOk S j c) (hq : QgcOk S j c) (al : (S.Y.lo j + z') % 8 = 0)
    (pw : P.ptr cw = some 5454) (lw : cw &&& 7 ≠ 1) (good : ∀ n, S.Y.Good j (κ n)) (ent : Entered S.P j κ s []) (sp : (s.reg 4).toNat = S.Y.lo j + z) (sp0 : s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0))
    (rep : RepOk S P main j z (down 8 0 (down 8 0 z')) (d + 1) c κ s (TakeOk S P main j z (down 8 0 (down 8 0 z')) d c κ s))
    (h : FrK A K k3 0 sg va vl) (r16 : K 16 = false ∧ A.s.reg 16 = tWord) (s0 : sg 0 = S.id j) (sb : A.sb = S.sb j) (hd : A.hd = d) (hd0 : A.hd0 = d)
    (pa : Past S main j c bound κ s A.s.mem A.w va vl nilWord) (tk : Flc S j c κ A.s.mem ∨ TakeOk S P main j z (down 8 0 z') d c κ s) :
    Quit S P j z' κ s Progv.coRun 23 A K ∨ ∃ e ρ s1 K1 w, (S.at e).Ok ∧ Runs (S.Y.env j κ) P S.gc Progv.coRun 23 z' A K (.moved ρ (.ret s1 K1 (S.sb j) w)) ∧ (∀ v, v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 → K1 v = false) ∧ s1.reg 19 = nilWord ∧
      s1.reg 16 = nilWord ∧ Past (S.at e) main j c bound κ s s1.mem w (s1.reg 17) (s1.reg 18) nilWord := by
  have hC : P.fn contained = some containedF := hc (contained, containedF) (by simp [Catch.all])
  have fa : ∀ e, (S.at e).Ok → HpOk (S.at e) j c := fun e h => (bk.at e).hp h
  have ft : ∀ {m}, m ≤ 7 → Fits coRunF.n m z' := fun h => fits8 hF (by omega) h
  have dz : down 8 0 z' = z' - 176 := by unfold down; rw [show frameBytes 8 = 160 from by decide]; omega
  -- the condition
  rcases catch_run coCatch hF hS H hb hc md fa ⟨by omega, hz.2⟩ al good ent sp sp0 h r16 sb hd pa tk with q | ⟨e, ρ, A1, K1, sg1, va1, vl1, hT, fx, f1, e1, nc, -, sb1, hd1, hd1', pa1, r1⟩
  · exact .inl q
  -- the closure
  obtain ⟨l, C1⟩ := Past.cur (S := S.at e) pa1 hT
  have h17 := f1.r17.2; have h18 := f1.r18.2
  rw [← h17, ← h18] at C1 f1 pa1
  rcases clo_run (S := S.at e) C1 (bk.at e) md al sb1 hF (by omega) (show FrK A1 K1 kE 0 sg1 _ _ from f1) pw lw (by rw [e1 0 rfl, s0, fx _ (.inl (hS.id j).ra)]; exact ⟨(hS.id j).ra, .of (hS.id j).nm⟩) nc with ⟨R, q1, q2, q3, q4⟩ | ⟨e2, ρ2, A2, K2, env, G2, f2, r0, na, cl⟩
  · exact .inl ⟨R, by have := r1 _ q1; rwa [q2.mv] at this, q2, q3, q4⟩
  have st2 := G2.stp [] fun _ h => nomatch h
  have pa2 := st2.past main hq pa1
  have hT2 : (S.at e2).Ok := st2.cur.ok
  rw [e1 0 rfl, s0, fx _ (.inl (hS.id j).ra), st2.low (hS.id j).ra] at cl
  have s2 : A2.stack = [] := f2.st
  have fit2 : Fits coRunF.n A2.stack.length z' := by rw [s2]; exact ft (Nat.zero_le _)
  have dn : down coRunF.n A2.stack.length z' = down 8 0 z' := by rw [s2]; rfl
  have ks : ∀ v, spilled v = false → K2 v = false → ((fun v => K2 v || spilled v) v) = false := fun v h h' => by show (K2 v || spilled v) = false; rw [h, h']; rfl
  have sb2 : A2.sb = S.sb j := G2.sb.trans sb1
  have hd2 : A2.hd = d := G2.hd.trans (hd1.trans hd)
  have hd2' : A2.hd0 = d := G2.hd0.trans (hd1'.trans hd0)
  have E2 : AtC (S.at e2) main j z (down 8 0 z') d 1 c κ s (A2.sub coRunF.n) (fun v => K2 v || spilled v) := by
    constructor
    · exact good
    · exact ent
    · exact sp
    · exact sp0
    · show (S.Y.lo j + _) % 8 = 0; rw [dz]; omega
    · rfl
    · exact ks 17 rfl f2.r17.1
    · exact ks 18 rfl f2.r18.1
    · exact ⟨ks 19 rfl f2.r19.1, f2.r19.2⟩
    · exact na
    · exact sb2
    · exact hd2
    · exact hd2
    · rw [dz]; omega
    · exact pa2
  -- the report
  rcases contained_ok (S := S.at e2) hC hT2 H hb hc md (bk.at e2) hq (by rw [dz]; omega) h5 E2 ⟨ks 0 rfl r0, rfl⟩ cl lw pw rep with ⟨R, q1, q2, q3, q4⟩ | ⟨e', ρ', s3, K3, w3, hT', q1, q2, q3, pa3⟩
  · exact .inl ⟨R, by have := r1 _ (G2.runs _ (.callX hF fit2 rfl (by rw [dn]; exact q1) q2)); rwa [q2.mv, q2.mv] at this, q2, q3, q4⟩
  obtain ⟨A3, K3', eA, eK⟩ : ∃ A3 K3', A3 = (A2.mv ρ').back s3 (S.sb j) w3 ∧ K3' = kBack K2 K3 := ⟨_, _, rfl, rfl⟩
  have f3 : FrK A3 K3' kE 0 (fun i => ρ' (ρ2 (sg1 i))) (s3.reg 17) (s3.reg 18) := by rw [eA, eK]; exact (f2.mv ρ').back ⟨q2 17 (by simp), rfl⟩ ⟨q2 18 (by simp), rfl⟩ ⟨q2 19 (by simp), q3⟩
  have r3 : ∀ R, Runs (S.Y.env j κ) P S.gc Progv.coRun 287 z' A3 K3' R → Runs (S.Y.env j κ) P S.gc Progv.coRun 23 z' A K (((R.mv ρ').mv ρ2).mv ρ) := fun R hR =>
    r1 _ (G2.runs _ (.callG (b := S.sb j) (w := w3) hF fit2 rfl (by rw [dn]; exact q1) (by rw [eA, eK] at hR; exact hR)))
  have sb3 : A3.sb = S.sb j := by rw [eA]; rfl
  have w3' : A3.w = w3 := by rw [eA]; rfl
  have m3 : A3.s.mem = s3.mem := by rw [eA]; rfl
  have h3 : A3.hd = d ∧ A3.hd0 = d := by rw [eA]; exact ⟨hd2, hd2'⟩
  clear eA eK
  have fs3 : A3.sb.fs = S.Y.fs j := by rw [sb3]; rfl
  -- NIL
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := crt_
  obtain ⟨A4, K4, f4, sm4, ft4, m4, r4, g4, -⟩ := seg_K (E := S.Y.env j κ) (gc := S.gc) (z := z') (k' := fun _ => false) (m' := 0) (sg' := fun i => ρ' (ρ2 (sg1 i))) hF nosum (by rw [fs3]; exact (pa3.hb hT' md (fa e' hT').zh (fa e' hT').dis).cx.cc)
    (f3.rep (F := coRunF) (Λ := Lp fun i => ρ' (ρ2 (sg1 i))) Lp.slot (l := []) (fun q hq => nomatch hq)) f3.r17.2 f3.r18.2 (t := crt) (fuel := 200) (pc := 287) (or := []) (by kernel_rfl) (Nat.le_trans a5 (by omega)) a6.1 a6.2.1 a6.2.2
    (by rw [a2]; exact fun _ h => nomatch h) (fun i hi => nomatch hi) ⟨[], a3, rfl⟩
  rw [a1] at r4
  rw [fs3] at m4
  have k16 := g4 16 _ a7
  have fin : Runs (S.Y.env j κ) P S.gc Progv.coRun 295 z' A4 K4 (.ret A4.s K4 (S.sb j) w3) := by
    rw [← sb3, ← w3', ← sm4.sb, ← sm4.w]; exact .ret hF (by rw [f4.st]; exact ft4) rfl (by rw [sm4.hd, sm4.hd0, h3.1, h3.2])
  refine .inr ⟨e', _, A4.s, K4, w3, hT', r3 _ (r4 _ fin), fun x hx => ?_, f4.r19.2, k16.2, by
    rw [f4.r17.2, f4.r18.2]; exact pa3.cc hT' md (fa e' hT').zh (fa e' hT').dis fun y hy => (m4 y hy).trans (by rw [a4]; exact congrFun m3 _)⟩
  rcases hx with rfl | rfl | rfl | rfl
  · exact k16.1
  · exact f4.r17.1
  · exact f4.r18.1
  · exact f4.r19.1
end Mvmproof.Co.Catch
