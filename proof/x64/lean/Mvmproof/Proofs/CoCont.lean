import Mvmproof.Proofs.CoClos

/-!
# `%contained`

`contained_ok`: `%contained` calls the closure that reports an error under a handler of its own, and returns whether the closure does or ends in an error itself; the bindings are undone.
What is asked of the closure's body is `RepOk`.
-/
namespace Mvmproof.Co.Catch
variable [Gca]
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
variable {ι : Type} [DecidableEq ι] {S : Sys ι} {P : Prog} {main j : ι} {c : Bc} {κ : Nat → Ans} {s : Stt} {b cw id cd : UInt64} {M M' : Nat → UInt8}

theorem Clo.keep (h : Clo S M b cw id cd) (hM : ∀ y : UInt64, S.Hp y → y.toNat < b.toNat + 64 → M' y.toNat = M y.toNat) : Clo S M' b cw id cd :=
  { h with w := fun p hp => (readZ_congr fun i hi => by
      have hp' : p.1 ≤ 56 := by
        simp only [clW, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have h1 := h.hi; have h0 := h.lo; have b6 := h.sm
      have e1 : (b + UInt64.ofNat p.1).toNat = b.toNat + p.1 := by rw [nt_add (by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']; omega
      have e2 : (b + UInt64.ofNat p.1 + i.toUInt64).toNat = b.toNat + p.1 + i := by rw [nt_add (by rw [toU32 (by omega)]; omega), toU32 (by omega), e1]
      exact hM _ ⟨by omega, by omega⟩ (by omega)).trans (h.w p hp) }

/-- What `%contained` asks of the word it is given. -/
theorem Clo.csR (h : Clo S M b cw id cd) (nb : ∀ y, S.Hp y → y ≠ 0xDEAD0000 ∧ y ≠ 0xDEAD1000) (own : ∀ y, S.Hp y → (S.Y.env j κ).O y ∧ ¬ CcW (S.Y.fs j) y) {ρ : Val} (r0 : (ρ.x 100).1 = b + 41) (m0 : (ρ.m 0).2 = M) :
    ∀ q ∈ Catch.csR, q.holds ρ (S.Y.env j κ) S.gc (S.Y.fs j) := by
  have h1 := h.hi; have h0 := h.lo; have b6 := h.sm; have ha := h.al
  have n : ∀ {k : UInt64} {x : Nat}, k.toNat = x → x ≤ 64 → (b + k).toNat = b.toNat + x := fun e l => by rw [nt_add (by rw [e]; omega), e]
  have n41 : (b + 41).toNat = b.toNat + 41 := n rfl (by decide)
  have n32 : (b + 32).toNat = b.toNat + 32 := n rfl (by decide)
  have rd : ∀ (k : UInt64) (x : Nat), k.toNat = x → x ≤ 56 → ∀ i : Nat, i < 8 → (S.Y.env j κ).O (b + k + i.toUInt64) ∧ ¬ CcW (S.Y.fs j) (b + k + i.toUInt64) := fun k x e l i hi => by
    have e1 := n e (by omega)
    have e2 : (b + k + i.toUInt64).toNat = b.toNat + x + i := by rw [nt_add (by rw [toU32 (by omega)]; omega), toU32 (by omega), e1]
    exact own _ ⟨by omega, by omega⟩
  have t9 : (b + 41) &&& 15 = 9 := UInt64.toNat_inj.mp (by rw [and15, n41]; show _ = 9; omega)
  have hn : (b + 41 == nilWord) = false := beq_eq_false_iff_ne.mpr fun e => by
    have := congrArg (fun w => (w &&& 15).toNat) e
    rw [t9] at this; exact absurd this (by decide)
  have ob : isObj (b + 41) nilWord = true := by
    have x : b + 41 ≠ nilWord + 0x1008 := fun e => (nb (b + 32) ⟨by rw [n32]; omega, by rw [n32]; omega⟩).2 (by
      have e' : b + 32 = b + 41 - 9 := by rw [show (41 : UInt64) = 32 + 9 from rfl, ← UInt64.add_assoc, UInt64.add_sub_cancel]
      rw [e', e]; rfl)
    unfold isObj
    rw [show ((b + 41) &&& 0xF) = 9 from t9]
    simpa using x
  have e9 : b + 41 - 9 = b + 32 := by rw [show (41 : UInt64) = 32 + 9 from rfl, ← UInt64.add_assoc, UInt64.add_sub_cancel]
  have e7 : b + 41 + 7 = b + 48 := by rw [UInt64.add_assoc]; rfl
  have e15 : b + 41 + 15 = b + 56 := by rw [UInt64.add_assoc]; rfl
  have hh : readZ M (b + 32) 8 = 594 := h.w (32, 594) (by simp [clW])
  simp only [Catch.csR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, C.holds, T.w, T.ev, ccOf, ccV, Option.map_some, Option.some.injEq, ite_true, r0, m0, t9, e9, e7, e15, hh, hn, ob]
  and_intros <;> first | exact trivial | exact rd 32 32 rfl (by decide) | exact rd 56 56 rfl (by decide) | exact rd 48 48 rfl (by decide) | decide
theorem Clo.code (h : Clo S M b cw id cd) : readZ M (b + 41 + 7) 8 = cw := by rw [show b + 41 + 7 = b + 48 by rw [UInt64.add_assoc]; rfl]; exact h.w (48, cw) (by simp [clW])
theorem Clo.env (h : Clo S M b cw id cd) : readZ M (b + 41 + 15) 8 = b + 17 := by rw [show b + 41 + 15 = b + 56 by rw [UInt64.add_assoc]; rfl]; exact h.w (56, b + 17) (by simp [clW])
end

/-! ## The function -/
section
variable {ι : Type} [DecidableEq ι]

/-- **What is asked of the body of the closure that reports the error** (the program's function 5146), called with the list `(id condition)` as its environment: it ends the run, or switches away for good, or returns, or
ends in an error itself, which goes to `%contained`; `tk` is what is asked of `%take-pending-fault` when a machine fault is pending then. -/
def RepOk (S : Sys ι) (P : Prog) (main j : ι) (z z' d : Nat) (c : Bc) (κ : Nat → Ans) (s : Stt) (tk : Prop) : Prop := ∀ e, (S.at e).Ok → ∀ A K, AtC (S.at e) main j z z' d 0 c κ s A K →
  (∃ b cw cd, A.cenv = some (b + 17) ∧ Clo (S.at e) A.s.mem b cw (S.id j) cd ∧ b.toNat + 64 ≤ (A.s.reg 17).toNat) → Quit S P j z' κ s 5146 0 A K ∨ Rets S P main j z' c κ s 5146 0 A K ∨ Throws S P main j z' d c κ s 5146 0 A K tk

variable {S : Sys ι} {P : Prog} {main j : ι} {c : Bc} {κ : Nat → Ans} {s : Stt} {z z' d : Nat} {A : Act} {K : Nat → Bool} {b cw cd : UInt64}

theorem FrK.arm {kn : Nat → Bool} {m : Nat} {sg : Nat → UInt64} {va vl : UInt64} (h : FrK A K kn m sg va vl) : FrK A.arm (kArm K) kn m sg va vl :=
  ⟨h.st, h.sl, ⟨by simp [kArm, h.r17.1], h.r17.2⟩, ⟨by simp [kArm, h.r18.1], h.r18.2⟩, ⟨by simp [kArm, h.r19.1], h.r19.2⟩⟩

theorem contained_ok (hF : P.fn contained = some containedF) (hS : S.Ok) (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2) (md : (S.gp j).md = 2) (fa : ∀ e, (S.at e).Ok → HpOk (S.at e) c) (hz : 4000 ≤ z') (h5 : d < 512) (a : AtC S main j z z' d 1 c κ s A K) (r0 : K 0 = false ∧ A.s.reg 0 = b + 41)
    (cl : Clo S A.s.mem b cw (S.id j) cd) (bv : b.toNat + 64 ≤ (A.s.reg 17).toNat) (pw : P.ptr cw = some 5146) (rep : RepOk S P main j z (down 8 0 z') (d + 1) c κ s (TakeOk S P main j z (down 8 0 z') d c κ s)) :
    Quit S P j z' κ s contained 0 A K ∨ Rets S P main j z' c κ s contained 0 A K := by
  obtain ⟨zh, dis, nb⟩ := fa S.e hS
  have fs : A.sb.fs = S.Y.fs j := by rw [a.sb]; rfl
  obtain ⟨va, eva⟩ : ∃ va, va = A.s.reg 17 := ⟨_, rfl⟩
  obtain ⟨vl, evl⟩ : ∃ vl, vl = A.s.reg 18 := ⟨_, rfl⟩
  have pa := a.past
  rw [← eva, ← evl] at pa
  rw [← eva] at bv
  have hh := pa.hb hS md dis
  have cc : ∀ y, CcW (S.Y.fs j) y → (S.Y.env j κ).O y := hh.cx.cc
  have own : ∀ y, S.Hp y → (S.Y.env j κ).O y ∧ ¬ CcW (S.Y.fs j) y := fun y h => ⟨(hh.cx.g.w y (hh.rm.w y h.1 h.2)).1, (hh.cx.g.w y (hh.rm.w y h.1 h.2)).2.1⟩
  have ft : ∀ {m}, m ≤ 7 → Fits containedF.n m z' := fun hm => by unfold Fits; rw [show containedF.n = 8 from rfl, show frameBytes 8 = 160 from by decide]; omega
  -- the entry
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ct0_
  obtain ⟨A1, K1, f1, sm1, -, m1, r1, -, -⟩ := seg_K (E := S.Y.env j κ) (gc := S.gc) (z := z') (Λ := Lp fun _ => 0) (k' := k1) (m' := 0) (sg' := fun _ => b + 41) (va := va) (vl := vl) hF nosum (by rw [fs]; exact cc)
    (Rep1.enter (F := containedF) (m := 1) (by decide) a.st (fun i hi => by
      rcases hi with hi | rfl | rfl
      · obtain rfl : i = 0 := by omega
        exact ⟨r0.1, rfl⟩
      · exact ⟨a.r17, rfl⟩
      · exact ⟨a.r18, rfl⟩) a.r19.1 a.r19.2 (k := 1) (by rw [fs]; exact a.na) fun _ _ => rfl) eva.symm evl.symm (t := ct0) (fuel := 200) (pc := 0) (or := []) (by kernel_rfl) (Nat.le_trans a5 hz) a6.1 a6.2.1 a6.2.2
    (by rw [a2]; exact fun _ h => nomatch h) (fun i hi => by
      obtain rfl : i = 0 := by unfold k1 at hi; simp at hi; omega
      exact ⟨.x 0, a7, r0.2⟩) ⟨[], a3, rfl⟩
  rw [a1] at r1
  rw [fs] at m1
  -- the word in V0
  obtain ⟨A2, eA2⟩ : ∃ A2 : Act, A2 = { A1 with s := A1.s.set 0 32546713 } := ⟨_, rfl⟩
  have f2 : FrK A2 (kAfter (.li 0 32546713) K1) k1 0 (fun _ => b + 41) va vl := by
    rw [eA2]; exact ⟨f1.st, f1.sl, ⟨kli (by decide) f1.r17.1, f1.r17.2⟩, ⟨kli (by decide) f1.r18.1, f1.r18.2⟩, ⟨kli (by decide) f1.r19.1, f1.r19.2⟩⟩
  have sm2 : Entry.Same A1 A2 := by rw [eA2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have m2 : A2.s.mem = A1.s.mem := by rw [eA2]; rfl
  have r2 : ∀ R, Runs (S.Y.env j κ) P S.gc contained 17 z' A2 (kAfter (.li 0 32546713) K1) R → Runs (S.Y.env j κ) P S.gc contained 16 z' A1 K1 R := fun R hR =>
    .var (o := .li 0 32546713) hF (by rw [f1.st]; exact ft (by simp)) rfl trivial ⟨by show okReg 0; decide, fun v hv => by simp [uses] at hv, nofun, nofun, fun _ => nofun, fun _ => trivial⟩ rfl (by rw [eA2] at hR; exact hR)
  clear eA2
  have k20 : kAfter (.li 0 32546713) K1 0 = false := by unfold kAfter kdef; simp [defs, kO, clob]
  obtain ⟨K2, eK2⟩ : ∃ K2, K2 = kAfter (.li 0 32546713) K1 := ⟨_, rfl⟩
  rw [← eK2] at f2 r2 k20
  have fs2 : A2.sb.fs = S.Y.fs j := by rw [sm2.sb, sm1.sb, fs]
  obtain ⟨A3, f3, m3, sm3, -, -, na3, r3⟩ := nargsK (E := S.Y.env j κ) (P := P) (gc := S.gc) (n := 1) (a := 17) (z := z') hF (ft (Nat.zero_le _)) (by rw [fs2]; exact cc) (by decide) rfl f2
  rw [fs2] at m3 na3
  have sq3 := (sm1.trans sm2).trans sm3
  have fs3 : A3.sb.fs = S.Y.fs j := by rw [sq3.sb, fs]
  have M3 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A3.s.mem y.toNat = A.s.mem y.toNat := fun y hy => (m3 y hy).trans ((congrFun m2 _).trans ((m1 y hy).trans (by rw [a4]; rfl)))
  have pa3 := pa.cc hS md zh dis M3
  have hh3 := pa3.hb hS md dis
  have cl3 : Clo S A3.s.mem b cw (S.id j) cd := cl.keep fun y hy _ => M3 y (own y hy).2
  have ks : ∀ {K2 : Nat → Bool} v, spilled v = false → K2 v = false → (K2 v || spilled v) = false := fun v h h' => by rw [h, h']; rfl
  have fit : ∀ {B : Act}, B.stack = [] → Fits containedF.n B.stack.length z' := fun e => by rw [e]; exact ft (Nat.zero_le _)
  have dn1 : ∀ {B : Act}, B.stack = [] → down containedF.n B.stack.length z' = down 8 0 z' := fun e => by rw [e]; rfl
  have dz : down 8 0 z' = z' - 176 := by unfold down; rw [show frameBytes 8 = 160 from by decide]; omega
  have w3 : A3.w = A.w := sq3.w
  have sb3 : A3.sb = S.sb j := sq3.sb.trans a.sb
  -- the list of handlers, one longer
  rcases push_ok (E := S.Y.env j κ) (P := P) (gc := S.gc) (A := A3.sub containedF.n) (K := fun v => K2 v || spilled v) (z := down 8 0 z') (x := A3.s.reg 0) H hb hc (by show Hb _ _ _ _ _ _ _ _ _ A3.sb.fs _ _ _; rw [fs3]; exact hh3) solo_kb rfl rfl
      (by rw [dz]; omega) ⟨ks 0 rfl k20, rfl⟩ ⟨ks 17 rfl f3.r17.1, f3.r17.2⟩ ⟨ks 18 rfl f3.r18.1, f3.r18.2⟩ ⟨ks 19 rfl f3.r19.1, f3.r19.2⟩ (by show readZ A3.s.mem (A3.sb.fs + nargsA) 4 = 1; rw [fs3]; exact na3) with
    ⟨s', K', q⟩ | ⟨lt, s4, K4, q, k16, k17, k18, k19, H4, m4⟩
  · refine .inl ⟨.stop .collect s' K' A3.w, r1 _ (r2 _ (r3 _ (.callX hF (fit f3.st) rfl (by rw [dn1 f3.st]; exact q) trivial))), trivial, ?_, fun _ _ _ e => nomatch e⟩
    show SwOk S.Y S.P j κ s A3.w; rw [w3]; exact pa.ok
  have H4 : Hb (S.Y.env j κ) S.gc (S.W j) S.G (S.gp j) c S.h0 S.h1 bound (S.Y.fs j) s4.mem (va + 16) vl := by rw [← fs3]; exact H4
  have m4 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → ¬ Zb keys c y → ¬ Rg va.toNat 16 y → s4.mem y.toNat = A3.s.mem y.toNat := by rw [← fs3]; exact m4
  have lo := hh.rm.lo; have hi := hh.rm.hi; have v1 := hh.rm.va_
  have n16 : (va + 16).toNat = va.toNat + 16 := nt_add (by show _ + 16 < _; omega)
  have pa4 : Past S main j c bound κ s s4.mem A.w (va + 16) vl nilWord := (pa3.mem hS zh (fun y y1 y2 y3 => m4 y y1 y2 fun q => y3 (by unfold Rg at q; omega)) H4.st).up hS lt (by decide)
  have cl4 : Clo S s4.mem b cw (S.id j) cd := cl3.keep fun y hy hl => m4 y (own y hy).2 (dis y hy) fun q => by unfold Rg at q; omega
  obtain ⟨A4, K4', eA4, eK4⟩ : ∃ A4 K4', A4 = A3.back s4 A3.sb A3.w ∧ K4' = kBack K2 K4 := ⟨_, _, rfl, rfl⟩
  have f4 : FrK A4 K4' k1 0 (fun _ => b + 41) (va + 16) vl := by rw [eA4, eK4]; exact f3.back k17 k18 k19
  have k416 : K4' 16 = false := by rw [eK4]; exact k16.1
  have r4 : ∀ R, Runs (S.Y.env j κ) P S.gc contained 19 z' A4 K4' R → Runs (S.Y.env j κ) P S.gc contained 0 z' A K R := fun R hR =>
    r1 _ (r2 _ (r3 _ (.call (b := A3.sb) hF (fit f3.st) rfl (by rw [dn1 f3.st]; exact q) (by rw [eA4, eK4] at hR; exact hR))))
  have sm4 : Entry.Same A A4 := by rw [eA4]; exact sq3.trans ⟨rfl, rfl, rfl, rfl, rfl⟩
  have m4' : A4.s.mem = s4.mem := by rw [eA4]; rfl
  clear eA4 eK4
  have fs4 : A4.sb.fs = S.Y.fs j := by rw [sm4.sb, fs]
  -- the list that was
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := ct1_
  obtain ⟨A5, K5, f5, sm5, -, m5, r5, -, -⟩ := seg_K (E := S.Y.env j κ) (gc := S.gc) (z := z') (k' := k2) (m' := 0) (sg' := upd (fun _ => b + 41) 1 (A4.s.reg 16)) hF nosum (by rw [fs4]; exact cc)
    (f4.rep (F := containedF) (Λ := Lp fun _ => b + 41) Lp.slot (l := [(16, .x 16)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨k416, rfl⟩)) f4.r17.2 f4.r18.2 (t := ct1) (fuel := 2) (pc := 19) (or := []) (by kernel_rfl)
    (Nat.le_trans b5 hz) b6.1 b6.2.1 b6.2.2 (by rw [b2]; exact fun _ h => nomatch h) (fun i hi => by
      have : i < 2 := by unfold k2 at hi; simpa using hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ⟨_, b7, congrArg Prod.fst (rv_slot (Λ := Lp fun _ => b + 41) (i := 0) Lp.slot)⟩
      · exact ⟨_, b8, rfl⟩) ⟨[], b3, rfl⟩
  rw [b1] at r5
  rw [fs4] at m5
  have M5 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A5.s.mem y.toNat = s4.mem y.toNat := fun y hy => (m5 y hy).trans (by rw [b4]; exact congrFun m4' _)
  obtain ⟨sg, esg⟩ : ∃ sg, sg = upd (fun _ => b + 41) 1 (A4.s.reg 16) := ⟨_, rfl⟩
  rw [← esg] at f5
  have sg0 : sg 0 = b + 41 := by rw [esg]; rfl
  have sq5 := sm4.trans sm5
  have sb5 : A5.sb = S.sb j := sq5.sb.trans a.sb
  have fs5 : A5.arm.sb.fs = S.Y.fs j := by show A5.sb.fs = _; rw [sb5]; rfl
  have hd5 : A5.hd = d := sq5.hd.trans a.hd
  have pa5 := pa4.cc hS md zh dis M5
  have cl5 : Clo S A5.s.mem b cw (S.id j) cd := cl4.keep fun y hy _ => M5 y (own y hy).2
  -- armed; to the call
  obtain ⟨c1, c2, c3, c4, c5, c6, ⟨c7, c8⟩, c9, c0⟩ := ct2_
  obtain ⟨A6, K6, f6, sm6, -, m6, r6, g6, -⟩ := seg_K (E := S.Y.env j κ) (gc := S.gc) (z := z') (k' := k2) (m' := 0) (sg' := sg) (A := A5.arm) hF nosum (by rw [fs5]; exact cc)
    (f5.arm.rep (F := containedF) (Λ := Lp sg) Lp.slot (l := [(16, .k nilWord)]) (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨by simp [kArm], rfl⟩)) f5.r17.2 f5.r18.2 (t := ct2) (fuel := 200) (pc := 22) (or := [false, false, true, false, false])
    (by kernel_rfl) (Nat.le_trans c5 hz) c6.1 c6.2.1 c6.2.2 (by rw [c2, fs5]; exact cl5.csR nb own ((congrArg Prod.fst (rv_slot (Λ := Lp sg) (i := 0) Lp.slot)).trans sg0) rfl) (fun i hi => by
      have : i < 2 := by unfold k2 at hi; simpa using hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ⟨_, c7, congrArg Prod.fst (rv_slot (Λ := Lp sg) (i := 0) Lp.slot)⟩
      · exact ⟨_, c8, congrArg Prod.fst (rv_slot (Λ := Lp sg) (i := 1) Lp.slot)⟩) ⟨[], c3, rfl⟩
  rw [c1] at r6
  rw [fs5] at m6
  have x0 : ((rv (Lp sg) A5.arm).x 100).1 = b + 41 := (congrArg Prod.fst (rv_slot (Λ := Lp sg) (i := 0) Lp.slot)).trans sg0
  have g4 := g6 4 _ c9; have g5 := g6 5 _ c0
  have g4' : A6.s.reg 4 = cw := g4.2.trans (by simp only [T.w, T.ev, x0]; exact cl5.code)
  have g5' : A6.s.reg 5 = b + 17 := g5.2.trans (by simp only [T.w, T.ev, x0]; exact cl5.env)
  -- the environment, no arguments
  obtain ⟨A7, K7, eA7, eK7⟩ : ∃ (A7 : Act) (K7 : Nat → Bool), A7 = { A6 with cenv := some (A6.s.reg 5) } ∧ K7 = (fun v => K6 v || spilled 5 && v == 16) := ⟨_, _, rfl, rfl⟩
  have k7 : ∀ {v}, K6 v = false → K7 v = false := fun h => by rw [eK7]; simp [h, spilled]
  have f7 : FrK A7 K7 k2 0 sg (va + 16) vl := by rw [eA7]; exact ⟨f6.st, f6.sl, ⟨k7 f6.r17.1, f6.r17.2⟩, ⟨k7 f6.r18.1, f6.r18.2⟩, ⟨k7 f6.r19.1, f6.r19.2⟩⟩
  have r7 : ∀ R, Runs (S.Y.env j κ) P S.gc contained 61 z' A7 K7 R → Runs (S.Y.env j κ) P S.gc contained 60 z' A6 K6 R := fun R hR =>
    .setCenv hF (fit f6.st) rfl (by decide) g5.1 (by rw [eA7, eK7] at hR; exact hR)
  have sm7 : Entry.Same A6 A7 := by rw [eA7]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have m7 : A7.s = A6.s := by rw [eA7]
  have ce7 : A7.cenv = some (b + 17) := by rw [eA7, ← g5']
  clear eA7 eK7
  have sq7 := sm6.trans sm7
  have fs7 : A7.sb.fs = S.Y.fs j := by rw [sq7.sb]; exact fs5
  obtain ⟨A8, f8, m8, sm8, r8e, ce8, na8, r8⟩ := nargsK (E := S.Y.env j κ) (P := P) (gc := S.gc) (n := 0) (a := 61) (z := z') hF (ft (Nat.zero_le _)) (by rw [fs7]; exact cc) (by decide) rfl f7
  rw [fs7] at m8 na8
  have sq8 := sq7.trans sm8
  have M8 : ∀ y : UInt64, ¬ CcW (S.Y.fs j) y → A8.s.mem y.toNat = A5.s.mem y.toNat := fun y hy => (m8 y hy).trans ((congrFun (congrArg _ m7) _).trans ((m6 y hy).trans (by rw [c4]; rfl)))
  have pa8 := pa5.cc hS md zh dis M8
  have cl8 : Clo S A8.s.mem b cw (S.id j) cd := cl5.keep fun y hy _ => M8 y (own y hy).2
  have w8 : A8.w = A.w := sq8.w.trans sq5.w
  have sb8 : A8.sb = S.sb j := sq8.sb.trans sb5
  have hd8 : A8.hd = d + 1 := by rw [sq8.hd]; show A5.hd + 1 = _; rw [hd5]
  have k84 : K7 4 = false := k7 g4.1
  have pt : P.ptr (tgt false (A8.s.reg 4)) = some 5146 := by show P.ptr (A8.s.reg 4) = _; rw [r8e, m7, g4']; exact pw
  have r08 : ∀ R, (R.to ≠ some (d + 1)) → Runs (S.Y.env j κ) P S.gc contained 62 z' A8 K7 R → Runs (S.Y.env j κ) P S.gc contained 0 z' A K R := fun R n hR =>
    r4 _ (r5 _ (.setjmp hF (fit f5.st) rfl (by rw [sb5]; rfl) (by omega) (r6 _ (r7 _ (r8 _ hR))) (by rw [hd5]; exact n)))
  have ind : ∀ {v}, v ≠ 4 → K7 v = false → indK 4 K7 v = false := fun h h' => by unfold indK; simp [h, h', spilled]
  have s8 : A8.stack = [] := f8.st
  have h17 : ((fun v => indK 4 K7 v || spilled v) 17) = false := ks 17 rfl (ind (by decide) f8.r17.1)
  have h18 : ((fun v => indK 4 K7 v || spilled v) 18) = false := ks 18 rfl (ind (by decide) f8.r18.1)
  have h19 : ((fun v => indK 4 K7 v || spilled v) 19) = false := ks 19 rfl (ind (by decide) f8.r19.1)
  have zz8 : down 8 0 z' ≤ z := by have := a.zz; rw [dz]; omega
  have p8 : Past S main j c bound κ s A8.s.mem A8.w (A8.s.reg 17) (A8.s.reg 18) nilWord := by rw [w8, f8.r17.2, f8.r18.2]; exact pa8
  have E8 : AtC S main j z (down 8 0 z') (d + 1) 0 c κ s (A8.sub containedF.n) (fun v => indK 4 K7 v || spilled v) := by
    constructor
    · exact a.good
    · exact a.ent
    · exact a.sp
    · exact a.sp0
    · have := a.al; rw [dz]; omega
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
  rcases rep S.e hS _ _ E8 ⟨b, cw, cd, ce8.trans ce7, cl8, by show _ ≤ (A8.s.reg 17).toNat; rw [f8.r17.2, n16]; omega⟩ with ⟨R, q1, q2, q3, q4⟩ | ⟨e, ρ, s9, K9, w9, hT, q1, q2, q3, pa9⟩ | ⟨e, ρ, s9, K9, B, KB, w9, hT, q1, q2, q3, pa9, tk⟩
  -- it does not come back
  · exact .inl ⟨R, r08 _ (nt q2) (.callIndX hF (fit f8.st) rfl (by decide) k84 pt (by rw [dn1 f8.st]; exact q1) q2), q2, q3, q4⟩
  -- it returns
  · obtain ⟨zT, dT, -⟩ := fa e hT
    have f8' : FrK A8 (indK 4 K7) k2 0 sg (va + 16) vl := ⟨f8.st, f8.sl, ⟨ind (by decide) f8.r17.1, f8.r17.2⟩, ⟨ind (by decide) f8.r18.1, f8.r18.2⟩, ⟨ind (by decide) f8.r19.1, f8.r19.2⟩⟩
    obtain ⟨A9, K9', eA9, eK9⟩ : ∃ A9 K9', A9 = (A8.mv ρ).back s9 (S.sb j) w9 ∧ K9' = kBack (indK 4 K7) K9 := ⟨_, _, rfl, rfl⟩
    have f9 : FrK A9 K9' k2 0 (fun i => ρ (sg i)) (s9.reg 17) (s9.reg 18) := by rw [eA9, eK9]; exact (f8'.mv ρ).back ⟨q2 17 (by simp), rfl⟩ ⟨q2 18 (by simp), rfl⟩ ⟨q2 19 (by simp), q3⟩
    have k916 : K9' 16 = false := by rw [eK9]; exact q2 16 (by simp)
    have r9 : ∀ s1 K1 b1 w1, Runs (S.Y.env j κ) P S.gc contained 63 z' A9 K9' (.ret s1 K1 b1 w1) → Runs (S.Y.env j κ) P S.gc contained 0 z' A K (.moved ρ (.ret s1 K1 b1 w1)) := fun _ _ _ _ hR =>
      r08 _ (by nofun) (.callIndG (R := .ret _ _ _ _) (b := S.sb j) (w := w9) hF (fit f8.st) rfl (by decide) k84 pt (by rw [dn1 f8.st]; exact q1) (by rw [eA9, eK9] at hR; exact hR))
    have sb9 : A9.sb = S.sb j := by rw [eA9]; rfl
    have hd9 : A9.hd = d + 1 ∧ A9.hd0 = d := by rw [eA9]; exact ⟨hd8, sq8.hd0.trans (sq5.hd0.trans a.hd0)⟩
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
    have hh10 := pa10.hb hT md dT
    have sb10 : A10.sb = S.sb j := sm10.sb.trans sb9
    have fs10 : A10.sb.fs = S.Y.fs j := by rw [sb10]; rfl
    have F10 : Fr A10 K10 2 0 (fun i => ρ (sg i)) (s9.reg 17) (s9.reg 18) := ⟨f10.st, fun i hi => f10.sl i (by unfold k2; simpa using hi), f10.r17, f10.r18, f10.r19⟩
    obtain ⟨s11, K11, r11, v16, v17, v18, v19, m11⟩ := exitF_run ctExit (E := S.Y.env j κ) (P := P) (gc := S.gc) hF hz H hb hc (by rw [fs10]; exact hh10) solo_kb F10 (g10 16 _ d9).1 fs10 (by rw [sm10.hd, sm10.hd0, hd9.1, hd9.2])
    rw [fs10] at m11
    refine .inr ⟨e, ρ, s11, K11, w9, hT, r9 _ _ _ _ (r10 _ (by rw [← sb10, ← w9', ← sm10.w]; exact r11)), fun x hx => ?_, v19.2, by rw [v17.2, v18.2]; exact pa10.cell hT md zT dT solo_kb m11⟩
    rcases hx with rfl | rfl | rfl | rfl
    · exact v16.1
    · exact v17.1
    · exact v18.1
    · exact v19.1
  -- it ends in an error
  · have r67 := r6 _ (r7 _ (r8 _ (.callIndGT hF (fit f8.st) rfl (by decide) k84 pt (by rw [dn1 f8.st]; exact q1))))
    obtain ⟨A9, K9', f9, k9, sb9, hd9, hd9', w9', m9, r9⟩ := land_run (ps := 21) hF (ft (Nat.zero_le _)) rfl (by omega) sb5 f5 (f8.mv ρ) (by rw [hd5]; exact r67) q2 q3
    rcases catch_run (S := S.at e) ctCatch hF hT H hb hc md fa ⟨hz, a.zz⟩ a.al a.good a.ent a.sp a.sp0 f9 k9 sb9 (hd9.trans hd5) (by rw [m9, w9']; exact pa9) (by rw [m9]; exact tk) with ⟨R, q1, q2, q3, q4⟩ | ⟨e', ρ', A10, K10, sg', va', vl', hT', -, f10, -, k10, sb10, hd10, hd10', pa10, r10⟩
    · exact .inl ⟨R, r4 _ (r5 _ (by have := r9 _ q1; rwa [q2.mv] at this)), q2, q3, q4⟩
    · have sb10 : A10.sb = S.sb j := sb10
      have fin : Runs (S.Y.env j κ) P S.gc contained 201 z' A10 K10 (.ret A10.s K10 (S.sb j) A10.w) := by rw [← sb10]; exact .ret hF (fit f10.st) rfl (by rw [hd10, hd10', hd9, hd9', sq5.hd, sq5.hd0, a.hd, a.hd0])
      refine .inr ⟨e', _, A10.s, K10, A10.w, hT', r4 _ (r5 _ (r9 _ (r10 _ fin))), fun x hx => ?_, f10.r19.2, by rw [f10.r17.2, f10.r18.2]; exact pa10⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact k10.1
      · exact f10.r17.1
      · exact f10.r18.1
      · exact f10.r19.1
end

/-! ## The way of an error in `%co-run` -/
variable {ι : Type} [DecidableEq ι] {S : Sys ι}

def crt : Run := seg_lit% Sy.run [] (sumOf []) coRunF 200 287 (syK 8 [] kE 0) []
theorem crt_ : crt.1 = 295 ∧ crt.2.2.1 = [] ∧ crt.2.1.st = [] ∧ crt.2.1.m = .mem 0 ∧ crt.2.2.2 ≤ 4000 ∧ Kp crt ∧ gr crt.2.1.r 16 = some (.k nilWord) := by decide +kernel

/-- **When the user's function ends in an error**: from where the longjmp lands, the error is reported and `%co-run` returns NIL. -/
theorem fail_run {P : Prog} {main j : ι} {z z' d : Nat} {c : Bc} {κ : Nat → Ans} {s : Stt} {A : Act} {K : Nat → Bool} {sg : Nat → UInt64} {va vl cw : UInt64} (hS : S.Ok) (H : Fns P) (hb : BFns P) (hc : ∀ x ∈ Catch.all, P.fn x.1 = some x.2)
    (hF : P.fn Progv.coRun = some coRunF) (hz : 4400 ≤ z' ∧ z' ≤ z) (h5 : d < 512) (md : (S.gp j).md = 2) (fa : ∀ e, (S.at e).Ok → HpOk (S.at e) c) (al : (S.Y.lo j + z') % 8 = 0)
    (pw : P.ptr cw = some 5146) (good : ∀ n, S.Y.Good j (κ n)) (ent : Entered S.P j κ s []) (sp : (s.reg 4).toNat = S.Y.lo j + z) (sp0 : s.reg 4 = Mvmproof.read64 s.mem (S.G.save (S.id j) + 0))
    (rep : RepOk S P main j z (down 8 0 (down 8 0 z')) (d + 1) c κ s (TakeOk S P main j z (down 8 0 (down 8 0 z')) d c κ s))
    (h : FrK A K k3 0 sg va vl) (r16 : K 16 = false ∧ A.s.reg 16 = tWord) (s0 : sg 0 = S.id j) (sb : A.sb = S.sb j) (hd : A.hd = d) (hd0 : A.hd0 = d)
    (pa : Past S main j c bound κ s A.s.mem A.w va vl nilWord) (tk : Flt (S.Y.env j κ) (S.W j) (S.Y.fs j) A.s.mem ∨ TakeOk S P main j z (down 8 0 z') d c κ s) :
    Quit S P j z' κ s Progv.coRun 23 A K ∨ ∃ e ρ s1 K1 w, (S.at e).Ok ∧ Runs (S.Y.env j κ) P S.gc Progv.coRun 23 z' A K (.moved ρ (.ret s1 K1 (S.sb j) w)) ∧ (∀ v, v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 → K1 v = false) ∧ s1.reg 19 = nilWord ∧
      s1.reg 16 = nilWord ∧ Past (S.at e) main j c bound κ s s1.mem w (s1.reg 17) (s1.reg 18) nilWord := by
  have hC : P.fn contained = some containedF := hc (contained, containedF) (by simp [Catch.all])
  have ft : ∀ {m}, m ≤ 7 → Fits coRunF.n m z' := fun h => fits8 hF (by omega) h
  have dz : down 8 0 z' = z' - 176 := by unfold down; rw [show frameBytes 8 = 160 from by decide]; omega
  -- the condition
  rcases catch_run coCatch hF hS H hb hc md fa ⟨by omega, hz.2⟩ al good ent sp sp0 h r16 sb hd pa tk with q | ⟨e, ρ, A1, K1, sg1, va1, vl1, hT, fx, f1, e1, -, sb1, hd1, hd1', pa1, r1⟩
  · exact .inl q
  -- the closure
  obtain ⟨zT, dT, nT⟩ := fa e hT
  rcases clo_run (S := S.at e) (z' := z') hF hT md zT dT (by omega) (show FrK A1 K1 kE 0 sg1 va1 vl1 from f1) sb1 pa1 pw with ⟨s', K', q⟩ | ⟨A2, K2, f2, r0, sm2, pa2, cl, na, r2⟩
  · exact .inl ⟨.stop .collect s' K' A1.w, r1 _ q, trivial, pa1.ok, fun _ _ _ e => nomatch e⟩
  rw [e1 0 rfl, s0, fx _ (.inl (hS.id j).ra)] at cl
  have s2 : A2.stack = [] := f2.st
  have fit2 : Fits coRunF.n A2.stack.length z' := by rw [s2]; exact ft (Nat.zero_le _)
  have dn : down coRunF.n A2.stack.length z' = down 8 0 z' := by rw [s2]; rfl
  have ks : ∀ v, spilled v = false → K2 v = false → ((fun v => K2 v || spilled v) v) = false := fun v h h' => by show (K2 v || spilled v) = false; rw [h, h']; rfl
  have sb2 : A2.sb = S.sb j := sm2.sb.trans sb1
  have hd2 : A2.hd = d := sm2.hd.trans (hd1.trans hd)
  have hd2' : A2.hd0 = d := sm2.hd0.trans (hd1'.trans hd0)
  have lo := (pa1.hb hT md dT).rm.lo; have hi := cl.hi; have sm := cl.sm
  have n64 : (va1 + 64).toNat = va1.toNat + 64 := nt_add (by show _ + 64 < _; omega)
  have E2 : AtC (S.at e) main j z (down 8 0 z') d 1 c κ s (A2.sub coRunF.n) (fun v => K2 v || spilled v) := by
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
    · show Past (S.at e) main j c bound κ s A2.s.mem A2.w (A2.s.reg 17) (A2.s.reg 18) nilWord
      rw [f2.r17.2, f2.r18.2]; exact pa2
  -- the report
  rcases contained_ok (S := S.at e) hC hT H hb hc md fa (by rw [dz]; omega) h5 E2 ⟨ks 0 rfl r0.1, r0.2⟩ cl (by show _ ≤ (A2.s.reg 17).toNat; rw [f2.r17.2, n64]; exact Nat.le_refl _) pw rep with ⟨R, q1, q2, q3, q4⟩ | ⟨e', ρ', s3, K3, w3, hT', q1, q2, q3, pa3⟩
  · exact .inl ⟨R, by have := r1 _ (r2 _ (.callX hF fit2 rfl (by rw [dn]; exact q1) q2)); rwa [q2.mv] at this, q2, q3, q4⟩
  obtain ⟨A3, K3', eA, eK⟩ : ∃ A3 K3', A3 = (A2.mv ρ').back s3 (S.sb j) w3 ∧ K3' = kBack K2 K3 := ⟨_, _, rfl, rfl⟩
  have f3 : FrK A3 K3' kE 0 (fun i => ρ' (sg1 i)) (s3.reg 17) (s3.reg 18) := by rw [eA, eK]; exact (f2.mv ρ').back ⟨q2 17 (by simp), rfl⟩ ⟨q2 18 (by simp), rfl⟩ ⟨q2 19 (by simp), q3⟩
  have r3 : ∀ R, Runs (S.Y.env j κ) P S.gc Progv.coRun 287 z' A3 K3' R → Runs (S.Y.env j κ) P S.gc Progv.coRun 23 z' A K ((R.mv ρ').mv ρ) := fun R hR =>
    r1 _ (r2 _ (.callG (b := S.sb j) (w := w3) hF fit2 rfl (by rw [dn]; exact q1) (by rw [eA, eK] at hR; exact hR)))
  have sb3 : A3.sb = S.sb j := by rw [eA]; rfl
  have w3' : A3.w = w3 := by rw [eA]; rfl
  have m3 : A3.s.mem = s3.mem := by rw [eA]; rfl
  have h3 : A3.hd = d ∧ A3.hd0 = d := by rw [eA]; exact ⟨hd2, hd2'⟩
  clear eA eK
  have fs3 : A3.sb.fs = S.Y.fs j := by rw [sb3]; rfl
  -- NIL
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := crt_
  obtain ⟨A4, K4, f4, sm4, ft4, m4, r4, g4, -⟩ := seg_K (E := S.Y.env j κ) (gc := S.gc) (z := z') (k' := fun _ => false) (m' := 0) (sg' := fun i => ρ' (sg1 i)) hF nosum (by rw [fs3]; exact (pa3.hb hT' md (fa e' hT').dis).cx.cc)
    (f3.rep (F := coRunF) (Λ := Lp fun i => ρ' (sg1 i)) Lp.slot (l := []) (fun q hq => nomatch hq)) f3.r17.2 f3.r18.2 (t := crt) (fuel := 200) (pc := 287) (or := []) (by kernel_rfl) (Nat.le_trans a5 (by omega)) a6.1 a6.2.1 a6.2.2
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
