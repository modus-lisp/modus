import Mvmproof.Proofs.CoEx

/-!
# Two computations that switch, with the real code

Main calls the real `coroutine-transfer` with the coroutine and a value, and returns what comes back.  The coroutine starts in `%co-entry`:
its real beginning and its real end, at their places in the function; for the 30,128 instructions between (the bindings, `handler-case`, the user's
function) there is a branch to the end, so it returns NIL.  `ex_weave`: from the memory of `CoEx.lean`, that is a `Weave`; so all the conditions can be
met at once, those of `start_keeps` with them.
-/
namespace Mvmproof.Co.Ex
open Mvmproof Mvmproof.Co Mvmproof.Co.Entry

def mainN : Nat := 1000000
def mainF : Fn := ⟨0, [.op (.li 0 2), .op (.li 1 84), .tls (.setNargs 2), .call coTransfer, .ret]⟩
/-- `%co-entry` with its middle left out. -/
def begL : List Ins := match coEntryP with | (_, l) :: _ => l | _ => []
def endL : List Ins := match coEntryP with | [_, (_, l)] => l | _ => []
def midL : List Ins := .br .br 30235 :: List.replicate 30127 (.skip true)
def coF : Fn := ⟨coEntryN, begL ++ (midL ++ endL)⟩

theorem coF_is : EntryFn coF where
  n := rfl
  at_ pc i h := by
    have e : coEntryP = [(0, begL), (30235, endL)] := rfl
    have l0 : begL.length = 107 := rfl
    have l1 : midL.length = 30128 := by unfold midL; rw [List.length_cons, List.length_replicate]
    rw [e] at h
    show (begL ++ (midL ++ endL))[pc]? = some i
    unfold partAt at h
    split at h
    · rename_i h1
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, l0] at h1
      rw [List.getElem?_append_left (by omega)]; exact h
    · unfold partAt at h
      split at h
      · rename_i h1
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h1
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), l0, l1, show pc - 107 - 30128 = pc - 30235 by omega]; exact h
      · cases h
theorem coF_mid : coF.body[107]? = some (.br .br 30235) := by
  show (begL ++ (midL ++ endL))[107]? = _
  rw [List.getElem?_append_right (show begL.length ≤ 107 from Nat.le_of_eq rfl)]; rfl

/-- Where a context saved in `coroutine-transfer` goes on. -/
def ipW : UInt64 := 0x9000
def prog : Prog where
  fn f := if f = mainN then some mainF else if f = coEntry then some coF else if f = coSetState then some coSetStateF else (Co.all.find? (·.1 == f)).map (·.2)
  ptr _ := none
  lab w := if w = ipW then some (coTransfer, 169) else none

theorem prog_fns : Fns prog := by
  unfold Fns
  simp only [Co.all, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def ent (f : Nat) : Nat := if f = mainN then 0x8000 else if f = coEntry then 0x7000 else 0
def D (j : Bool) : Strand := ⟨if j then coEntry else mainN, 0x10000, 0, [⟨0, 0, 0, 0⟩]⟩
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
      have n : ∀ {a : UInt64}, In8 (S gc).V a → readZ M' a 8 = readZ (left G (gp false) 0 2 84 0x6000FEE8 0x6000FF88 ipW A1.s.mem) a 8 := fun ha =>
        readZ_congr fun i hi => h _ ((S_ok (gc := gc).O (ha i hi)).2 false) ((S_ok (gc := gc).O (ha i hi)).2 true)
      refine ⟨(n (S_ok.sw.state 0 ⟨by decide, by decide⟩)).trans ((left_st ctl_ok clr_ok ((S_ok (gc := gc)).id false) ((S_ok (gc := gc)).id true) 0 ⟨by decide, by decide⟩).trans ?_),
        (n (S_ok.sw.last 2 ⟨by decide, by decide⟩)).trans (left_last ctl_ok clr_ok ((S_ok (gc := gc)).id false) ((S_ok (gc := gc)).id true))⟩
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

/-- The middle, as it is here: straight to the end, NIL the result. -/
theorem co_mid : MidOk (S gc) prog false true 0x10000 0 := by
  intro κ s A K va u _ E _ _ B w0 _ _ hm _
  obtain ⟨⟨-, -, -, q⟩, -, -⟩ := id E
  obtain ⟨q1, q2⟩ := q rfl
  have hF : prog.fn coEntry = some coF := rfl
  have k0 : ∀ {v}, K v = false → kAfter .br K v = false := fun h => kA0 (o := .br) rfl (fun _ => rfl) h
  have rd : ∀ {a : UInt64} {m : Nat}, In8 (S gc).V a → IsAt a m → CA + 0x2800 ≤ m ∧ m + 8 ≤ CA + 0x2C00 ∧ (m + 8 ≤ CA + 0x2808 ∨ CA + 0x2810 ≤ m) → readZ A.s.mem a 8 = readZ s.mem a 8 := fun h1 h2 h3 =>
    (In8.rd h1 fun y hy => hm y (((S_ok (gc := gc)).O hy).2 true)).trans (wrs_rd (by
      have a1 : IsAt (G.state 2) (CA + 0x2808) := ⟨by decide⟩
      have a2 : IsAt (0x30000011 + 7 : UInt64) 0x30000018 := ⟨by decide⟩
      simp only [CA] at h3 a1
      show ∀ q ∈ [(G.state 2, (2 : UInt64)), (0x30000011 + 7, nilWord)], _
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨a1.dj h2 (by omega), a2.dj h2 (by omega)⟩))
  have s0 : readZ A.s.mem (G.state 0) 8 = 2 := (rd (a := G.state 0) (S_ok.sw.state 0 ⟨by decide, by decide⟩) (m := CA + 0x2800) ⟨by decide⟩ (by decide)).trans q1
  have l2 : readZ A.s.mem (G.last 2) 8 = 0 := (rd (a := G.last 2) (S_ok.sw.last 2 ⟨by decide, by decide⟩) (m := CA + 0x2A08) ⟨by decide⟩ (by decide)).trans q2
  refine .inr ⟨{ A with s := A.s }, kAfter .br K, va, nilWord, [], false, fun R _ hR => .brJump hF (by rw [B.st]; exact B.fit) coF_mid rfl trivial (by simp [uses]) rfl hR,
    by rw [show ({ A with s := A.s } : Act).w = [] from w0]; exact fun _ _ _ _ _ ⟨_, _, h, _⟩ _ => (by simp at h), ⟨[], w0, fun _ h => nomatch h⟩, E,
    ⟨⟨B.st, B.fit, B.r17.imp_left k0, k0 B.r18, B.r19.imp_left k0⟩, B.sb, B.s0, B.s1, B.s2, B.runs⟩, by decide, ⟨nofun, l2.trans (show (0 : UInt64) = shrW 0 1 by decide), .inl (.inr s0)⟩, .inr s0, fun t M' ht _ => ?_⟩
  cases t
  · exact nofun
  · exact absurd rfl ht

theorem co_keeps {κ : Nat → Ans} {s : Stt} (hκ : ∀ n, Y.Good true (κ n)) (h2 : Entered (S gc).P true κ s []) (h3 : (s.reg 4).toNat = Y.lo true + (D true).z)
    (h5 : s.reg 4 = Mvmproof.read64 s.mem (G.save 2 + 0)) :
    ∃ e, KeepsP Y (S gc).P prog gc (D true) true κ s e :=
  have hs : prog.fn coSetState = some coSetStateF := rfl
  have hF : prog.fn coEntry = some coF := rfl
  start_keeps (S := S gc) (main := false) (j := true) (z := 0x10000) (F := coF) (d := D true) S_ok prog_fns hs hF coF_is (by decide) rfl rfl (by decide) co_mid rfl rfl hκ h2 h3 h5

open Classical in
noncomputable def R (gc : Bool) (j : Bool) (κ : Nat → Ans) (s : Stt) : Ends := if h : ∃ e, KeepsP Y (S gc).P prog gc (D j) j κ s e then h.choose else .off []

theorem R_keeps {j : Bool} {κ : Nat → Ans} {s : Stt} (h : ∃ e, KeepsP Y (S gc).P prog gc (D j) j κ s e) : KeepsP Y (S gc).P prog gc (D j) j κ s (R gc j κ s) := by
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
  refine protoWeave (T := (S gc).P) Y_ok S_ok.proto (fun _ a ha i hi => O_iff.mpr ?_) (fun j => ?_) (fun j => ⟨rfl, Nat.zero_le _, ?_, ?_, ?_⟩) (fun j => obeys_keeps fun κ s h1 h2 h3 h4 => R_keeps ?_) e0 rfl (.inl rfl) fun k hk _ => ?_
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
    · rw [h4.1 rfl] at h2 ⊢; obtain ⟨e, he⟩ := main_once (gc := gc) h1; exact ⟨e, he.keeps h2⟩
    · exact co_keeps h1 h2 h3 (h4.2 nofun)
  · cases k
    · exact absurd rfl hk
    · refine ⟨?_, .inl ?_⟩
      · show (Mvmproof.read64 M0 (G.save 2 + 0)).toNat = 0x50000000 + 0x10000; decide +kernel
      · show (Mvmproof.read64 M0 (G.save 2 + 0x28)).toNat = 0x7000; decide +kernel
end Mvmproof.Co.Ex
