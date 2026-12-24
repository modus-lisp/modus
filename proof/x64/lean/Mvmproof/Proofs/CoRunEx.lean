import Mvmproof.Proofs.CoEx

/-!
# Two computations that switch, with the real code

Main calls the real `coroutine-transfer` with the coroutine and a value, and returns what comes back.  The coroutine does what
the end of `%co-entry` does, with the real functions: 3 in its state word, a value in `*co-value*`, itself marked running, and
`%co-enter` on main.  `ex_weave`: from the memory of `CoEx.lean`, that is a `Weave`; so all the conditions can be met at once.
-/
namespace Mvmproof.Co.Ex
open Mvmproof Mvmproof.Co

def mainN : Nat := 1000000
def coN : Nat := 1000001
def mainF : Fn := ⟨0, [.op (.li 0 2), .op (.li 1 84), .tls (.setNargs 2), .call coTransfer, .ret]⟩
def coF : Fn := ⟨0, [.op (.li 0 20496), .op (.li 1 6), .tls (.setNargs 2), .call coSet, .op (.li 0 512458890), .op (.li 1 86), .op (.li 2 800), .tls (.setNargs 3), .call gvSetC,
  .op (.li 0 2), .tls (.setNargs 1), .call coRunning, .op (.li 0 0), .tls (.setNargs 1), .call coEnter, .ret]⟩

/-- Where a context saved in `coroutine-transfer` goes on. -/
def ipW : UInt64 := 0x9000
def prog : Prog where
  fn f := if f = mainN then some mainF else if f = coN then some coF else (Co.all.find? (·.1 == f)).map (·.2)
  ptr _ := none
  lab w := if w = ipW then some (coTransfer, 169) else none

theorem prog_fns : Fns prog := by
  unfold Fns
  simp only [Co.all, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def ent (f : Nat) : Nat := if f = mainN then 0x8000 else if f = coN then 0x7000 else 0
def D (j : Bool) : Strand := ⟨if j then coN else mainN, 0x10000, 0, [⟨0, 0, 0, 0⟩]⟩
def m0 : X where
  rip := 0x8000
  reg p := if p = 4 then 0x60010000 else if p = 12 then va0 else if p = 15 then nilWord else 0
  zf := false
  sf := false
  cf := false
  of := false
  mem := M0
  gs := 0x21000000

def eM := seg_lit% Sy.run [] (fun _ => none) mainF 3000 0 (syAt mainF [] 0) []
def eC := seg_lit% Sy.run [] s9 coF 3000 0 (syAt coF [] 0) []

variable {gc : Bool}

theorem mem8 {j : Bool} {a : UInt64} {M M' : Nat → UInt8} (h : In8 (S gc).V a) (hm : ∀ y : UInt64, ¬ CcW (Y.fs j) y → M' y.toNat = M y.toNat) : readZ M' a 8 = readZ M a 8 :=
  In8.rd h fun y hy => hm y ((S_ok.O hy).2 j)

theorem main_once {κ : Nat → Ans} (hκ : ∀ n, Y.Good false (κ n)) : ∃ e, Once Y (S gc).P prog gc (D false) false κ m0.stt e := by
  have hF : prog.fn mainN = some mainF := rfl
  let A : Act := m0.stt.act 0
  have r0 : Rep1 (Λv {} A.sb A.s.reg A.s.mem) A mainF.n (syAt mainF [] 0) A spilled := Rep1.mid rfl (fun _ h => nomatch h) ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ (fun _ h => absurd h (Nat.not_lt_zero _)) fun _ _ => rfl
  have cO : ∀ y, CcW A.sb.fs y → (Y.env false κ).O y := (all_ok (gc := gc) false false κ).cc
  obtain ⟨A1, K1, R1, f1, r1⟩ := seg_goes (z := 0x10000) (gc := gc) (E := Y.env false κ) hF (sum := fun _ => none) (fun _ _ h => nomatch h) Λv.ok cO r0 (r := eM) (pc := 0) (fuel := 3000) (or := []) (by kernel_rfl)
    (by decide) (fun _ h => nomatch h)
  have st1 : A1.stack = [] := List.length_eq_zero_iff.mp R1.st.len
  have w1 : A1.w = [] := R1.w
  have hd1 : A1.hd = A1.hd0 := R1.hd.trans R1.hd0.symm
  have b0 := R1.r 0 _ rfl; have b1 := R1.r 1 _ rfl; have b17 := R1.r 17 _ rfl; have b18 := R1.r 18 _ rfl; have b19 := R1.r 19 _ rfl
  have na := R1.na _ rfl
  have m1 : ∀ y : UInt64, ¬ CcW (Y.fs false) y → A1.s.mem y.toNat = M0 y.toNat := fun y hy => R1.m y hy
  have dz : down mainF.n A1.stack.length 0x10000 = 65424 := by rw [st1]; decide
  have run1 : (S gc).Runs1 false M0 A1.s.mem va0 := by
    refine ⟨all_ok.keep S_ok fun y _ h1 _ => m1 y (h1 false), (mem8 S_ok.sw.cur m1).trans (show readZ M0 G.cur 8 = shrW 0 1 by decide +kernel), fun k _ => ⟨fun h => ?_, fun o ho => ?_⟩⟩
    · have e := mem8 (gc := gc) (S_ok.sw.state _ ((S_ok (gc := gc)).id k)) m1
      unfold Sys.live at h ⊢; rw [← e]; exact h
    · rw [← readZ_8, ← readZ_8]; exact mem8 (gc := gc) (S_ok.sw.save _ ((S_ok (gc := gc)).id k) o ho) m1
  have lv : (S gc).live A1.s.mem true := by
    have e := mem8 (gc := gc) (S_ok.sw.state _ ((S_ok (gc := gc)).id true)) m1
    unfold Sys.live; rw [e]; exact .inl (show readZ M0 (G.state 2) 8 = 1 by decide +kernel)
  obtain ⟨c, M1, alt⟩ := transfer_keeps (S := S gc) S_ok prog_fns (j := false) (k := true) hκ (A := A1.enter A1.stack) (K := fun v => K1 v || spilled v)
    (z := down mainF.n A1.stack.length 0x10000) (v := 84) (va := va0) (sp := 0x6000FEE8) (bp := 0x6000FF88) (ip := ipW) (M0 := M0) (s := m0.stt)
    rfl rfl (by rw [dz]; decide) (by show A1.sb = _; rw [R1.sb]; rfl) ⟨by rw [b0.1]; rfl, b0.2⟩ ⟨by rw [b1.1]; rfl, b1.2⟩ ⟨by rw [b17.1]; rfl, b17.2⟩ (by rw [b18.1]; rfl) ⟨by rw [b19.1]; rfl, b19.2⟩
    (by show readZ A1.s.mem (A1.sb.fs + nargsA) 4 = 2; rw [R1.sb]; exact na) run1 (by decide) lv (by decide) rfl (by rw [dz]; show (0x6000FF88 : UInt64).toNat + 8 = 0x60000000 + 65424; decide) (by decide) (show (0x6000FF88 : UInt64).toNat < 0x60020000 ∧ 0x60020000 < 2 ^ 61 by decide) (fun M' h _ => by
      have n : ∀ i : Nat, i < 8 → ∀ j, ¬ CcW (Y.fs j) (G.state 0 + i.toUInt64) := fun i hi => (S_ok (gc := gc).O (S_ok.sw.state 0 ⟨by decide, by decide⟩ i hi)).2
      refine (readZ_congr fun i hi => h _ (n i hi false) (n i hi true)).trans ((left_st ctl_ok clr_ok ((S_ok (gc := gc)).id false) ((S_ok (gc := gc)).id true) 0 ⟨by decide, by decide⟩).trans ?_)
      exact (mem8 (gc := gc) (S_ok.sw.state 0 ⟨by decide, by decide⟩) m1).trans (show readZ M0 (G.state 0) 8 = 2 by decide +kernel))
  have cX : ∀ R, R.quits → Runs (Y.env false κ) prog gc coTransfer 0 (down mainF.n A1.stack.length 0x10000) (A1.enter A1.stack) (fun v => K1 v || spilled v) R →
      Runs (Y.env false κ) prog gc mainN 0 0x10000 A spilled R := fun R q hR => r1 R (.callX hF f1 rfl hR q)
  rw [show (A1.enter A1.stack).w = [] from w1] at alt
  rcases alt with h | ⟨a, r, M, b, lvs, h1, h2⟩
  · exact ⟨_, cX (.off _) trivial h, .inl ⟨c, M1, rfl⟩⟩
  · by_cases he : Entered (S gc).P false κ m0.stt [.away a r M b, .call c M1]
    · obtain ⟨s', K', run, -⟩ := h2 he
      exact ⟨_, r1 _ (.call hF f1 rfl run (.ret hF (by show Fits 0 A1.stack.length _; exact f1) rfl hd1)), .inr ⟨a, r, M, b, c, M1, rfl, lvs, fun h => nomatch h⟩⟩
    · exact ⟨_, cX (.off _) trivial h1, .inr ⟨a, r, M, b, c, M1, rfl, lvs, fun _ h => absurd h he⟩⟩

/-- What the coroutine writes before it calls `%co-enter`. -/
def cw : List (UInt64 × UInt64) := [(G.state 2, 3), (0x30000011 + 7, 86), (shrW (G.scan 2) 1, 0)]

theorem co_once {κ : Nat → Ans} (hκ : ∀ n, Y.Good true (κ n)) {s : Stt} (hE : Entered (S gc).P true κ s []) : ∃ e, Once Y (S gc).P prog gc (D true) true κ s e := by
  have hF : prog.fn coN = some coF := rfl
  obtain ⟨⟨all, cur, _, q⟩, hsb, hnil⟩ := hE
  let A : Act := s.act 0
  have hsb : A.sb = ⟨fs1, 0x21000000⟩ := hsb
  have g : GA (Y.env true κ) gc ((S gc).W true) G (gp true) A.sb s.mem (s.reg 12) := by rw [hsb]; exact all true true κ
  have gc' : GI (Y.env true κ) gc ((S gc).W true) G (gp true) A.sb.fs s.mem := g.gi
  have g1 := gc'.put (g.sw.state 2 ⟨by decide, by decide⟩) 3
  have g2 := g1.put (a := (gp true).c2 + 7) (S_ok (gc := gc).v2 |> fun h i hi => S_ok.VW (h i hi)) 86
  have co : ∀ {M}, GI (Y.env true κ) gc ((S gc).W true) G (gp true) A.sb.fs M → GCo (Y.env true κ) ((S gc).W true) (gp true) A.sb.fs M := fun h => by
    rcases h.me with ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact h
  let Λ := Lam (Y.env true κ) gc ((S gc).W true) G (gp true)
  have r0 : Rep1 (Λv Λ A.sb A.s.reg A.s.mem) A coF.n (syAt coF [] 0) A spilled := Rep1.mid rfl (fun _ h => nomatch h) ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, hnil⟩ (fun _ h => absurd h (Nat.not_lt_zero _)) fun _ _ => rfl
  obtain ⟨A1, K1, R1, f1, r1⟩ := seg_goes (z := 0x10000) (gc := gc) (E := Y.env true κ) hF (s9_ok prog_fns) Λv.ok g.cc r0 (r := eC) (pc := 0) (fuel := 3000) (or := []) (by kernel_rfl)
    (by decide) (by
      seg_prep [eC, Λ]
      exact ⟨gc', g.sw.state 2 ⟨by decide, by decide⟩, trivial, trivial, trivial, trivial, trivial, g1, co g1, g2, (g.sw.scan 2 ⟨by decide, by decide⟩).1, trivial, trivial⟩)
  have st1 : A1.stack = [] := List.length_eq_zero_iff.mp R1.st.len
  have w1 : A1.w = [] := R1.w
  have b0 := R1.r 0 _ rfl; have b17 := R1.r 17 _ rfl; have b18 := R1.r 18 _ rfl; have b19 := R1.r 19 _ rfl
  have na := R1.na _ rfl
  have m1 : ∀ y : UInt64, ¬ CcW (Y.fs true) y → A1.s.mem y.toNat = wrs cw s.mem y.toNat := fun y hy => R1.m y (by rw [hsb]; exact hy)
  have inV : ∀ q ∈ cw, In8 (S gc).V q.1 := by
    simp only [cw, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨S_ok.sw.state 2 ⟨by decide, by decide⟩, S_ok.v2, (S_ok.sw.scan 2 ⟨by decide, by decide⟩).1⟩
  have far : ∀ {a : UInt64}, In8 (S gc).V a → (∀ q ∈ cw, Dj q.1 a) → readZ A1.s.mem a 8 = readZ s.mem a 8 := fun h h' => (mem8 h m1).trans (wrs_rd h')
  have dz : down coF.n A1.stack.length 0x10000 = 65424 := by rw [st1]; decide
  have djs : ∀ {a : UInt64}, a.toNat + 8 ≤ 2 ^ 64 ∧ (0x31002810 ≤ a.toNat ∨ a.toNat + 8 ≤ 0x31002808) ∧ (0x30000020 ≤ a.toNat ∨ a.toNat + 8 ≤ 0x30000018) ∧ (0x31001438 ≤ a.toNat ∨ a.toNat + 8 ≤ 0x31001430) →
      ∀ q ∈ cw, Dj q.1 a := fun h => by
    have e1 : (G.state 2).toNat = 0x31002808 := by decide
    have e2 : ((0x30000011 : UInt64) + 7).toNat = 0x30000018 := by decide
    have e3 : (shrW (G.scan 2) 1).toNat = 0x31001430 := by decide
    simp only [cw, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨dj_nat (by omega) h.1 (by omega), dj_nat (by omega) h.1 (by omega), dj_nat (by omega) h.1 (by omega)⟩
  have run1 : (S gc).Runs1 true s.mem A1.s.mem (s.reg 12) := by
    refine ⟨all.keep S_ok fun y _ h1 h2 => (m1 y (h1 true)).trans (wrs_in (fun h => h2 true (S_ok.VW h)) inV), (far S_ok.sw.cur (djs (a := G.cur) (by decide))).trans cur, fun k hk => ?_⟩
    cases k
    · refine ⟨fun h => ?_, fun o ho => ?_⟩
      · have e := far (S_ok (gc := gc).sw.state _ ((S_ok (gc := gc)).id false)) (djs (a := G.state 0) (by decide))
        unfold Sys.live at h ⊢; rw [← e]; exact h
      · rw [← readZ_8, ← readZ_8]
        refine far (S_ok (gc := gc).sw.save _ ((S_ok (gc := gc)).id false) o ho) (djs (a := G.save 0 + o) ?_)
        simp only [ctxOffs, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl <;> decide
    · exact absurd rfl hk
  have v3 : readZ A1.s.mem (G.state 2) 8 = 3 := (mem8 (gc := gc) (S_ok.sw.state 2 ⟨by decide, by decide⟩) m1).trans (wrs_set (l := []) (l' := cw.drop 1) (by
    simp only [cw, List.drop, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨dj_nat (by decide) (by decide) (by decide), dj_nat (by decide) (by decide) (by decide)⟩))
  have v86 : readZ A1.s.mem (0x30000011 + 7) 8 = 86 := (mem8 (gc := gc) S_ok.v2 m1).trans (wrs_set (l := cw.take 1) (l' := cw.drop 2) (by
    simp only [cw, List.drop, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact dj_nat (by decide) (by decide) (by decide)))
  have lv0 : (S gc).live A1.s.mem false := .inr ((far (S_ok (gc := gc).sw.state 0 ⟨by decide, by decide⟩) (djs (a := G.state 0) (by decide))).trans (q rfl))
  obtain ⟨c, M1, alt⟩ := finish_keeps (S := S gc) S_ok prog_fns (j := true) (k := false) hκ (A := A1.enter A1.stack) (K := fun v => K1 v || spilled v)
    (z := down coF.n A1.stack.length 0x10000) (va := s.reg 12) (M0 := s.mem)
    rfl (by rw [dz]; decide) (by show A1.sb = _; rw [R1.sb]; exact hsb) ⟨by rw [b0.1]; rfl, b0.2⟩ ⟨by rw [b17.1]; rfl, b17.2⟩ (by rw [b18.1]; rfl) ⟨by rw [b19.1]; rfl, b19.2⟩
    (by show readZ A1.s.mem (A1.sb.fs + nargsA) 4 = 1; rw [R1.sb]; exact na) run1 (by decide) lv0
    (by unfold Sys.live; rw [show readZ (A1.enter A1.stack).s.mem ((S gc).G.state ((S gc).id true)) 8 = 3 from v3]; decide)
    (by rw [show readZ (A1.enter A1.stack).s.mem ((S gc).c2 + 7) 8 = 86 from v86]; decide) (fun _ _ => nofun)
  have cX : ∀ R, R.quits → Runs (Y.env true κ) prog gc coEnter 0 (down coF.n A1.stack.length 0x10000) (A1.enter A1.stack) (fun v => K1 v || spilled v) R →
      Runs (Y.env true κ) prog gc coN 0 0x10000 A spilled R := fun R q hR => r1 R (.callX hF f1 rfl hR q)
  rw [show (A1.enter A1.stack).w = [] from w1] at alt
  rcases alt with h | ⟨a, r, M, b, lvs, nl, h1⟩
  · exact ⟨_, cX (.off _) trivial h, .inl ⟨c, M1, rfl⟩⟩
  · exact ⟨_, cX (.off _) trivial h1, .inr ⟨a, r, M, b, c, M1, rfl, lvs, fun _ _ => nl⟩⟩

open Classical in
noncomputable def R (gc : Bool) (j : Bool) (κ : Nat → Ans) (s : Stt) : Ends := if h : ∃ e, Once Y (S gc).P prog gc (D j) j κ s e then h.choose else .off []

theorem R_once {j : Bool} {κ : Nat → Ans} {s : Stt} (h : ∃ e, Once Y (S gc).P prog gc (D j) j κ s e) : Once Y (S gc).P prog gc (D j) j κ s (R gc j κ s) := by
  have e : R gc j κ s = h.choose := dite_eq_left h
  rw [e]; exact h.choose_spec

theorem Y_ok : Y.Ok where
  stk {j k x} hn h h' := by
    unfold Lay.stk Y at h h'
    cases j <;> cases k <;> first | exact hn rfl | (simp only [ite_true, Bool.false_eq_true, ite_false] at h h'; omega)
  win {j k x} hn h h' := by
    rw [win_iff] at h h'
    cases j <;> cases k <;> first | exact hn rfl | exact h.apart (by decide) h'
  sw {j k x} h h' := by
    rw [win_iff] at h'
    have h : Rng [(Y.lo j, Y.hi j - Y.lo j)] x.toNat := ⟨_, List.mem_singleton_self _, h.1, by have := h.1; have := h.2; dsimp only; omega⟩
    cases j <;> cases k <;> exact h.apart (by decide) h'
  ts h := absurd h id

/-- **It is a `Weave`.** -/
theorem ex_weave : Weave Y prog gc ent ent D (R gc) false m0 := by
  have e0 : Entered (S gc).P false (fun _ => ⟨0, fun _ => none, fun _ => none, fun _ => 0, 0, 0⟩) m0.stt [] :=
    ⟨⟨all_ok, by show readZ M0 G.cur 8 = shrW 0 1; decide +kernel, by show readZ M0 (0x30000011 + 7) 8 ≠ 195932341; decide +kernel, nofun⟩, rfl, rfl⟩
  refine protoWeave (T := (S gc).P) Y_ok S_ok.proto (fun _ a ha i hi => O_iff.mpr ?_) (fun j => ?_) (fun j => ⟨rfl, Nat.zero_le _, ?_, ?_, ?_⟩) (fun j => obeys_once fun κ s h1 h2 h3 h4 => R_once ?_) e0 rfl (.inl rfl) fun k hk _ => ?_
  · have : cfgWords.all (fun a => (List.range 8).all fun i => !rng tr (a + i.toUInt64).toNat) = true := by decide +kernel
    have := List.all_eq_true.mp (List.all_eq_true.mp this a ha) i (List.mem_range.mpr hi)
    rw [← rng_iff]; simpa using this
  · cases j <;> decide
  · cases j <;> decide +kernel
  · intro i hi; exact absurd hi (by simp [D])
  · intro f hf
    have hf : f = ⟨0, 0, 0, 0⟩ := by simpa [D] using hf.symm
    subst hf
    have e : ∀ o ∈ [(0 : UInt64), 8, 16, 24], Mvmproof.read64 M0 (Y.fs j + hArmed + o) = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      cases j <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
    show (⟨_, _, _, _⟩ : Hfr) = _
    have e' := e 0 (by simp)
    rw [UInt64.add_zero] at e'
    rw [show m0.mem = M0 from rfl, e', e 8 (by simp), e 16 (by simp), e 24 (by simp)]
  · cases j
    · rw [h4 rfl]; exact main_once h1
    · exact co_once h1 h2
  · cases k
    · exact absurd rfl hk
    · refine ⟨?_, .inl ?_⟩
      · show (Mvmproof.read64 M0 (G.save 2 + 0)).toNat = 0x50000000 + 0x10000; decide +kernel
      · show (Mvmproof.read64 M0 (G.save 2 + 0x28)).toNat = 0x7000; decide +kernel
end Mvmproof.Co.Ex
