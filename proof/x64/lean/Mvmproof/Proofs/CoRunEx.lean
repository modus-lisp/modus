import Mvmproof.Proofs.CoMidEx
import Mvmproof.Proofs.CoWrap

/-!
# Two computations that switch, with the real code

Main calls the real `coroutine-transfer` with the coroutine and a value, and returns what comes back.  The coroutine starts in `%co-entry`: its real instructions at their places,
the 67 saves, bindings and unbindings among them, and `progv` with its handler; it calls the real `%co-run`, and that a function of the user's.  In `*co-fns*` is a symbol, which the real `%native-sym-resolve`
finds in its cache, with a closure made since the last collection; this ends in an error: the longjmp lands in `%co-run`, that calls the real `%contained` to report it, and returns NIL.
`ex_weave`: from the memory of `CoEx.lean`, that is a `Weave`; so all the conditions can be met at once, those of `start_keeps`, `mid_ok`, `body_ok` and `run_ok` with them.  `gen_ok` and `icl_ok`: a generic function and an interpreter's closure in the same memory do
what `run_ok` asks of the function too, by `gf_ok` and `ic_ok`.  At every heap check there may be a collection, any that does what is asked of one (`Moved`).
-/
namespace Mvmproof.Co.Ex
variable [Gca]
open Mvmproof Mvmproof.Co Mvmproof.Co.Entry Mvmproof.Co.Bind Mvmproof.Co.Progv

def mainN : Nat := 1000000
def mainF : Fn := ⟨0, [.op (.li 0 2), .op (.li 1 84), .tls (.setNargs 2), .call coTransfer, .ret]⟩
def begL : List Ins := match coEntryP with | (_, l) :: _ => l | _ => []
def endL : List Ins := match coEntryP with | [_, (_, l)] => l | _ => []
/-- What of `%co-entry` is followed, in order. -/
def exP : List (Nat × List Ins) := (0, begL) :: (Mid.headP ++ (saves.flatMap saveP ++ (Mid.armP ++ (binds.flatMap (bindP dynbindC) ++ (preP ++ ((13244, [.call Progv.coRun]) :: (postP ++ (Mid.outP ++
  (unbinds.flatMap (bindP dynunbindC) ++ (Mid.mvsP ++ (Mid.fnsP ++ [(32121, endL)])))))))))))
/-- The stretches `l` at their places from `p` on, `skip`s between. -/
def fill : Nat → List (Nat × List Ins) → List Ins
  | _, [] => []
  | p, (a, is) :: l => List.replicate (a - p) (.skip true) ++ (is ++ fill (a + is.length) l)
def srt : Nat → List (Nat × List Ins) → Bool
  | _, [] => true
  | p, (a, is) :: l => Nat.ble p a && srt (a + is.length) l
theorem fill_at : ∀ {l : List (Nat × List Ins)} {p : Nat}, srt p l = true → ∀ q ∈ l, ∀ (k : Nat) (i : Ins), q.2[k]? = some i → p ≤ q.1 ∧ (fill p l)[q.1 + k - p]? = some i
  | [], _, _, _, h, _, _, _ => nomatch h
  | (a, is) :: l, p, hs, q, hq, k, i, hk => by
    rw [srt, Bool.and_eq_true, Nat.ble_eq] at hs
    unfold fill
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp hk
      dsimp only at hk hl ⊢
      refine ⟨hs.1, ?_⟩
      rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate, show a + k - p - (a - p) = k by omega, List.getElem?_append_left hl]; exact hk
    · obtain ⟨h1, h2⟩ := fill_at hs.2 q hq k i hk
      refine ⟨by omega, ?_⟩
      rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate, List.getElem?_append_right (by omega), show q.1 + k - p - (a - p) - is.length = q.1 + k - (a + is.length) by omega]
      exact h2
def coF : Fn := ⟨coEntryN, fill 0 exP⟩
theorem ex_srt : srt 0 exP = true := by kernel_rfl
theorem coF_holds : Holds coF exP := fun q hq k i hk => (fill_at ex_srt q hq k i hk).2
theorem coF_is : EntryFn coF where
  n := rfl
  at_ := Holds.at_ (l := coEntryP) (coF_holds.sub fun q hq => by
    have e : coEntryP = [(0, begL), (32121, endL)] := rfl
    rw [e] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    unfold exP
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    rcases hq with h | h <;> simp only [h, true_or, or_true])
theorem coF_mid : MidFn coF := by
  have k : ∀ {l}, (∀ q ∈ l, q ∈ exP) → Holds coF l := fun h => coF_holds.sub h
  unfold exP at k
  refine ⟨k ?_, k ?_, k ?_, k ?_, k ?_, k ?_⟩ <;> intro q hq <;> simp only [List.mem_cons, List.mem_append]
  · simp only [rowsP, List.mem_append] at hq
    rcases hq with h | h | h <;> simp only [h, true_or, or_true]
  all_goals simp only [hq, true_or, or_true]
theorem coF_progv : ProgvFn coF := by
  have k : ∀ {l}, (∀ q ∈ l, q ∈ exP) → Holds coF l := fun h => coF_holds.sub h
  have k1 : Holds coF [(13244, [.call Progv.coRun])] := k fun q hq => by
    obtain rfl := List.mem_singleton.mp hq
    unfold exP; simp only [List.mem_cons, List.mem_append, true_or, or_true]
  unfold exP at k
  refine ⟨k ?_, k ?_, k1 _ (List.mem_singleton_self _) 0 _ rfl⟩ <;> intro q hq <;> simp only [List.mem_cons, List.mem_append]
  all_goals simp only [hq, true_or, or_true]

/-- The user's function: with 84 (which is what main sends) it sets `*current-condition*`, to NIL, and ends in an error, else it returns what its closure has. -/
def usrN : Nat := 1000001
def usrF : Fn := ⟨0, [.op (.cmpImm 0 84), .br .bne 8, .op (.li 0 Catch.kcc), .op (.mov 1 19), .op (.li 2 2), .tls (.setNargs 3), .call gvSetC, .longjmp, .getCenv 16, .ret]⟩
/-- What reports the error, and the word that is its code's address. -/
def repF : Fn := ⟨0, [.op (.mov 16 19), .ret]⟩
def repW : UInt64 := 0x9203
/-- Where a context saved in `coroutine-transfer` goes on. -/
def ipW : UInt64 := 0x9000
def prog : Prog where
  fn f := if f = mainN then some mainF else if f = coEntry then some coF else if f = coSetState then some coSetStateF else if f = usrN then some usrF else if f = 5300 then some repF else if f = Progv.coRun then some coRunF else if f = gfDispatch then some repF else if f = callInterp then some repF else ((Co.all ++ (Bind.all ++ (pvs ++ (Catch.all ++ Symb.all)))).find? (·.1 == f)).map (·.2)
  ptr w := if w = codeW then some usrN else if w = repW then some 5300 else none
  lab w := if w = ipW then some (coTransfer, 169) else none

theorem prog_fns : Fns prog := by
  unfold Fns
  simp only [Co.all, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem prog_bfns : BFns prog := by
  unfold BFns
  simp only [Bind.all, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem prog_pfns : PFns prog := by
  unfold PFns
  simp only [pvs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem prog_cfns : ∀ x ∈ Catch.all, prog.fn x.1 = some x.2 := by
  simp only [Catch.all, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def ent (f : Nat) : Nat := if f = mainN then 0x8000 else if f = coEntry then 0x7000 else 0
def D (j : Bool) : Strand := ⟨if j then coEntry else mainN, if j then 0x10000 else 65256, 0, [⟨0, 0, 0⟩]⟩
def m0 : X where
  rip := 0x8000
  reg p := if p = 4 then 0x60010000 else if p = 12 then va0 else if p = 14 then vl0 else if p = 15 then nilWord else 0
  zf := false
  sf := false
  cf := false
  of := false
  mem := M0
  gs := 0x66000000

def eM := seg_lit% Sy.run [] (fun _ => none) mainF 3000 0 (syAt mainF [] 0) []

variable {gc : Bool}

theorem S_ok0 : (S gc).Ok := S_ok
theorem mem8 {j : Bool} {a : UInt64} {M M' : Nat → UInt8} (h : In8 (S gc).V a) (hm : ∀ y : UInt64, ¬ CcW (Y.fs j) y → M' y.toNat = M y.toNat) : readZ M' a 8 = readZ M a 8 :=
  In8.rd h fun y hy => hm y ((S_ok0.O hy).2 j)

theorem left_s {M : Nat → UInt8} {v sp bp ip : UInt64} {y : UInt64} (h : ¬ Rng vs y.toNat) : left G (gp false) 0 2 v sp bp ip M y.toNat = M y.toNat :=
  wrs_in (W := fun y => Rng vs y.toNat) h (trs_in sw_s v2_s ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)

theorem main_once {κ : Nat → Ans} (hκ : ∀ n, (Y gc).Good false (κ n)) : ∃ e, Once (Y gc) (S gc).P prog gc (D false) false κ m0.stt e := by
  have hF : prog.fn mainN = some mainF := rfl
  let A : Act := m0.stt.act 0
  have r0 : Rep1 (Λv {} A.sb A.s.reg A.s.mem) A mainF.n (syAt mainF [] 0) A spilled := Rep1.mid rfl (fun _ h => nomatch h) ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ (fun _ h => absurd h (Nat.not_lt_zero _)) fun _ _ => rfl
  have cO : ∀ y, CcW A.sb.fs y → ((Y gc).env false κ).O y := ((all_ok (gc := gc)).1 false false κ).cc
  obtain ⟨A1, K1, R1, f1, r1⟩ := seg_goes (z := 65256) (gc := gc) (E := (Y gc).env false κ) hF (sum := fun _ => none) (fun _ _ h => nomatch h) Λv.ok cO r0 (r := eM) (pc := 0) (fuel := 3000) (or := []) (by kernel_rfl)
    (by decide) (fun _ h => nomatch h)
  have st1 : A1.stack = [] := List.length_eq_zero_iff.mp R1.st.len
  have w1 : A1.w = [] := R1.w
  have hd1 : A1.hd = A1.hd0 := R1.hd.trans R1.hd0.symm
  have b0 := R1.r 0 _ rfl; have b1 := R1.r 1 _ rfl; have b17 := R1.r 17 _ rfl; have b18 := R1.r 18 _ rfl; have b19 := R1.r 19 _ rfl
  have na := R1.na _ rfl
  have m1 : ∀ y : UInt64, ¬ CcW (Y.fs false) y → A1.s.mem y.toNat = M0 y.toNat := fun y hy => R1.m y hy
  have dz : down mainF.n A1.stack.length 65256 = 65144 := by rw [st1]; decide
  have run1 : (S gc).Runs1 false M0 A1.s.mem va0 ((A1.sub mainF.n).s.reg 18) := by
    rw [show (A1.sub mainF.n).s.reg 18 = vl0 from b18.2]
    refine ⟨all_ok.keep S_ok0 false (fun y hb => m1 y (all_ok.nbc S_ok0 hb false)) fun y _ h1 _ => m1 y (h1 false), ⟨(mem8 S_ok0.sw.cur m1).trans (show readZ M0 G.cur 8 = shrW 0 1 by decide +kernel), (mem8 S_ok0.sw.rtop m1).trans (show readZ M0 G.rtop 8 = shrW (shlW (G.top 0) 1) 1 by decide +kernel),
      tab0.keep S_ok0 fun hx ht => mem8 (S_ok0.twV hx ht) m1⟩, fun k _ => ⟨fun h => ?_, fun o ho => ?_, S_ok0.par_eq fun ht => mem8 (S_ok0.scan k ht) m1⟩, fun k hk => (S_ok0 (gc := gc)).bdk (bd0 k) fun y _ h => m1 y (h false)⟩
    · have e := mem8 (gc := gc) (S_ok0.sw.state _ ((S_ok0 (gc := gc)).id k)) m1
      unfold Sys.live at h ⊢; rw [← e]; exact h
    · rw [← readZ_8, ← readZ_8]; exact mem8 (gc := gc) (S_ok0.sw.save _ ((S_ok0 (gc := gc)).id k) o ho) m1
  have lv : (S gc).live A1.s.mem true := by
    have e := mem8 (gc := gc) (S_ok0.sw.state _ ((S_ok0 (gc := gc)).id true)) m1
    unfold Sys.live; rw [e]; exact .inl (show readZ M0 (G.state 2) 8 = 1 by decide +kernel)
  obtain ⟨c, M1, alt⟩ := transfer_keeps (S := S gc) S_ok0 prog_fns (j := false) (k := true) hκ (A := A1.sub mainF.n) (K := fun v => K1 v || spilled v)
    (z := down mainF.n A1.stack.length 65256) (v := 84) (va := va0) (sp := 0x6000FEE8) (bp := 0x6000FF88) (ip := ipW) (M0 := M0) (s := m0.stt)
    rfl rfl (by rw [dz]; decide) (by show A1.sb = _; rw [R1.sb]; rfl) ⟨by rw [b0.1]; rfl, b0.2⟩ ⟨by rw [b1.1]; rfl, b1.2⟩ ⟨by rw [b17.1]; rfl, b17.2⟩ (by rw [b18.1]; rfl) ⟨by rw [b19.1]; rfl, b19.2⟩
    (by show readZ A1.s.mem (A1.sb.fs + nargsA) 4 = 2; rw [R1.sb]; exact na) run1 nofun (by decide) lv ⟨by decide, .of (by decide)⟩ rfl (by rw [dz]; show (0x6000FF88 : UInt64).toNat + 8 = 0x60000118 + 65144; decide) (by decide) (show (0x6000FF88 : UInt64).toNat < 0x60020000 ∧ 0x60020000 < 2 ^ 61 by decide) (by rw [dz]; show (0x60000118 + 65144) % 8 = 0; decide) (fun M' h _ => by
      have n : ∀ {a : UInt64}, In8 (S gc).V a → readZ M' a 8 = readZ (left G (gp false) 0 2 84 0x6000FEE8 0x6000FF88 ipW A1.s.mem) a 8 := fun ha =>
        readZ_congr fun i hi => h _ ((S_ok0 (gc := gc).O (ha i hi)).2 false) ((S_ok0 (gc := gc).O (ha i hi)).2 true)
      refine ⟨⟨rfl, fun _ _ h => h⟩, (n (S_ok0.sw.state 0 ⟨by decide, by decide⟩)).trans ((left_st ctl_ok clr_ok ((S_ok0 (gc := gc)).id false) ((S_ok0 (gc := gc)).id true) 0 ⟨by decide, by decide⟩).trans ?_),
        (n (S_ok0.sw.last 2 ⟨by decide, by decide⟩)).trans (left_last ctl_ok clr_ok ((S_ok0 (gc := gc)).id false) ((S_ok0 (gc := gc)).id true)), fun y hy => ?_, by decide⟩
      · exact (mem8 (gc := gc) (S_ok0.sw.state 0 ⟨by decide, by decide⟩) m1).trans (show readZ M0 (G.state 0) 8 = 2 by decide +kernel)
      · have n0 : ¬ CcW (Y.fs false) y := fun h => hy (Rng.app (.inr (Rng.app (.inl (cc_iff.mp h)))))
        have n1 : ¬ CcW (Y.fs true) y := fun h => hy (Rng.app (.inr (Rng.app (.inr (Rng.app (.inl (cc_iff.mp h)))))))
        exact (h y n0 n1).trans ((left_s fun h => hy (Rng.app (.inr (Rng.app (.inr (Rng.app (.inr h))))))).trans (m1 y n0)))
  have cX : ∀ R, R.quits → Runs ((Y gc).env false κ) prog gc coTransfer 0 (down mainF.n A1.stack.length 65256) (A1.sub mainF.n) (fun v => K1 v || spilled v) R →
      Runs ((Y gc).env false κ) prog gc mainN 0 65256 A spilled R := fun R q hR => r1 R (.callX hF f1 rfl hR q)
  rw [show (A1.sub mainF.n).w = [] from w1] at alt
  rcases alt with h | ⟨a, r, M, b, lvs, h1, h2⟩
  · exact ⟨_, cX (.off _) trivial h, .inl ⟨c, M1, rfl⟩⟩
  · by_cases he : Entered (S gc).P false κ m0.stt [.away a r M b, .call c M1]
    · obtain ⟨s', K', e, -, run, -⟩ := h2 he
      exact ⟨_, r1 _ (.callG (R := .ret _ _ _ _) hF f1 rfl run (.ret hF (by show Fits 0 (A1.stack.map _).length _; rw [List.length_map]; exact f1) rfl hd1)), .inr ⟨a, r, M, b, c, M1, rfl, lvs, fun h => nomatch h⟩⟩
    · exact ⟨_, cX (.off _) trivial h1, .inr ⟨a, r, M, b, c, M1, rfl, lvs, fun _ h => absurd h he⟩⟩

section
variable {oo : Obj} [Oo oo]
instance {s : Stt} : Oo (bas0 (S gc oo) s).e.ob := ‹Oo oo›
section
variable {κ : Nat → Ans} {s : Stt} {b : Bas} {X : List UInt64} {e : Ep} {ρ : UInt64 → UInt64} {M : Nat → UInt8} {w : List Ev} {va vl : UInt64}

/-- Nothing has switched, and the bindings are as `%co-entry` left them: so it may go back, with any value. -/
theorem past_ (I : (S gc oo).In true s.mem (s.reg 12) (s.reg 14)) (g : Got (S gc oo) true bc κ s b X e ρ M w va vl) (v : UInt64) : Past ((S gc oo).at e) false true bc bound κ s M w va vl v := by
  obtain ⟨-, q1, q2, -, -⟩ := I.q rfl
  have rd : ∀ {a : UInt64} {m : Nat}, SwW0 (S gc oo) a → IsAt a m → CA + 0x2800 ≤ m ∧ m + 8 ≤ CA + 0x2C00 ∧ (m + 8 ≤ CA + 0x2808 ∨ CA + 0x2810 ≤ m) → readZ M a 8 = readZ s.mem a 8 := fun h1 h2 h3 =>
    (g.sw _ h1).trans (wrs_rd (by
      have a1 : IsAt (G.state 2) (CA + 0x2808) := ⟨by decide⟩
      have a2 : IsAt (0x30000011 + 7 : UInt64) 0x30000018 := ⟨by decide⟩
      simp only [CA] at h3 a1
      show ∀ q ∈ [(G.state 2, (2 : UInt64)), (0x30000011 + 7, nilWord)], _
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨a1.dj h2 (by omega), a2.dj h2 (by omega)⟩))
  have t0 : readZ M (G.state 0) 8 = 2 := (rd (a := G.state 0) (.inr ⟨false, .inl rfl⟩) (m := CA + 0x2800) ⟨by decide⟩ (by decide)).trans q1
  have l2 : readZ M (G.last 2) 8 = 0 := (rd (a := G.last 2) (.inr ⟨true, .inr (.inl rfl)⟩) (m := CA + 0x2A08) ⟨by decide⟩ (by decide)).trans q2
  have C := g.cur
  exact ⟨C.bs, C.st, false, [], C.runs, C.sw, C.le, C.en, ⟨nofun, l2.trans (show (0 : UInt64) = shrW 0 1 by decide), .inl (.inr t0)⟩, .inr t0, fun t M' ht _ => by
    cases t
    · exact nofun
    · exact absurd rfl ht⟩

/-- What is nowhere near an object stays, whatever the collections. -/
theorem stay_ (I : (S gc oo).In true s.mem (s.reg 12) (s.reg 14)) (g : Got (S gc oo) true bc κ s (bas0 (S gc oo) s) X e ρ M w va vl) {a : UInt64} {n : Nat} {v : UInt64} (h : gm a n v = true ∧ good a n v = true ∧ still a n = true) :
    Wd ((Y gc).env true κ) (((S gc oo).at e).W true) (Y.fs true) M a n v := by
  obtain ⟨h1, h2, h3⟩ := h
  have hT := g.cur.ok
  have st := still_ok (gc := gc) (oo := oo) h3
  have w := g.tr.st (gm_ok I.q h1) st
  refine ⟨fun i hi => ⟨(w.1 i hi).1, (w.1 i hi).2.1, fun q => ?_⟩, w.2⟩
  have g0 := (good_ok (gc := gc) (oo := oo) (i := true) (j := true) (κ := κ) h2).1 i hi
  rcases q with ⟨q | q, nc⟩
  · rcases q with q | q | q
    · exact g0.2.2 ⟨.inl (.inl q), nc⟩
    · exact (st i hi).1 (hT.old q).1
    · exact (st i hi).1 (hT.new q)
  · exact g0.2.2 ⟨.inr q, nc⟩
end

/-- Its error, up to the longjmp. -/
def uer : Run := seg_lit% Sy.run [] (sumOf [(gvSetC, setCVS)]) usrF 5 2 (Catch.syK 0 [] (fun _ => false) 0) [false, true]
theorem uer_ : uer.1 = 7 ∧ (∀ q ∈ uer.2.2.1, q ∈ Catch.accK Catch.kcc) ∧ uer.2.1.st = [] ∧ uer.2.1.m = .wr (.wr (.mem 0) (.shr (.x 33) 1) (.x 38) 2) (.shr (.x 37) 1) (.k nilWord) 8 ∧ uer.2.2.2 ≤ 4000 ∧ Catch.Kp uer := by decide +kernel

/-- The user's function does what is asked of it. -/
theorem usr_ok {κ : Nat → Ans} {s : Stt} : UserOk (S gc oo) prog false true 0x10000 (down 8 0 (down coEntryN 0 0x10000)) 0 bc κ s (bas0 (S gc oo) s) usrN [val1 (S gc oo) s] 4 (some envW) := by
  intro e ρ A K a
  obtain ⟨z', dz⟩ : ∃ z', z' = down 8 0 (down coEntryN 0 0x10000) := ⟨_, rfl⟩
  rw [← dz]
  have ft : Fits usrF.n A.stack.length z' := by rw [a.st, dz]; show Fits 0 0 _; unfold Fits; decide
  have hF : prog.fn usrN = some usrF := rfl
  have hT := a.got.cur.ok
  have past := past_ a.inn a.got
  -- the comparison
  obtain ⟨A1, eA1⟩ : ∃ A1 : Act, A1 = { A with s := { A.s with cc := some (CC.cmp (A.s.reg 0) 84), v := none } } := ⟨_, rfl⟩
  have k1 : kAfter (.cmpImm 0 84) K = K := funext fun v => by unfold kAfter kdef; simp [defs, kO]
  have k2 : kAfter .bne K = K := funext fun v => by unfold kAfter kdef; simp [defs, kO]
  have g1 : A1.s.reg = A.s.reg ∧ A1.s.mem = A.s.mem ∧ A1.stack = A.stack ∧ A1.sb = A.sb ∧ A1.w = A.w ∧ A1.hd = A.hd ∧ A1.hd0 = A.hd0 ∧ A1.cenv = A.cenv := by rw [eA1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have cc1 : A1.s.cc = some (CC.cmp (A.s.reg 0) 84) := by rw [eA1]
  have r1 : ∀ R, Runs ((Y gc).env true κ) prog gc usrN 1 z' A1 K R → Runs ((Y gc).env true κ) prog gc usrN 0 z' A K R := fun R hR =>
    .op (o := .cmpImm 0 84) hF ft rfl rfl ⟨by show okReg 0; decide, fun v hv => by obtain rfl : v = 0 := (by simpa [uses] using hv); exact (a.r 0 (by decide)).1, nofun, nofun, fun _ => nofun, fun _ => trivial⟩ (fun _ _ _ h => nomatch h) rfl (by
      rw [k1]; rw [eA1] at hR; exact hR)
  clear eA1
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := g1
  have ft1 : Fits usrF.n A1.stack.length z' := by rw [g3]; exact ft
  by_cases e84 : A.s.reg 0 = 84
  -- the error
  · have h1 : Catch.FrK A1 K (fun _ => false) 0 (fun _ => 0) (A.s.reg 17) (A.s.reg 18) := ⟨g3.trans a.st, fun _ h => (nomatch h), ⟨a.r17, congrFun g1 17⟩, ⟨a.r18, congrFun g1 18⟩, ⟨a.r19.1, (congrFun g1 19).trans a.r19.2⟩⟩
    have p1 : Past ((S gc oo).at e) false true bc bound κ s A1.s.mem A1.w (A.s.reg 17) (A.s.reg 18) nilWord := by rw [g2, g5]; exact past _
    have H := bc_ok.at e |>.hp hT
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := uer_
    obtain ⟨A2, K2, f2, sm2, ft2, p2, m2, ⟨-, n2⟩, r2, -⟩ := Catch.acc_seg (S := (S gc oo).at e) (F := usrF) (f := usrN) (z' := z') (P := prog) Catch.solo_cc Catch.kcc_in hF hT rfl H.zh H.dis (Catch.fns1 prog_fns prog_bfns prog_cfns _).2 h1
      (by rw [g4, a.sb]; rfl) p1 (l := []) (fun q hq => nomatch hq) (fuel := 5) (pc := 2) (or := [false, true]) (t := uer) (by kernel_rfl) u1 u2 u3 (.inr ⟨_, u4⟩) (Nat.le_trans u5 (by rw [dz]; decide)) u6 (k' := fun _ => false) (sg' := fun _ => 0) (fun _ h => nomatch h)
    refine .inr (.inr ⟨e, _root_.id, A2.s, K2, A2, K2, A2.w, hT, S_ok.still hF a.st (by rw [dz]; unfold Fits; decide) (by rw [dz]; show (0x63000000 + _) % 8 = 0; decide) (R := .thr _ _ _ _ _ _ _) ?_, fun v hv => ?_, f2.r19.2, by rw [f2.r17.2, f2.r18.2]; exact p2, .inl ⟨?_, ?_⟩⟩)
    · have r : Runs ((Y gc).env true κ) prog gc usrN 7 z' A2 K2 (.thr A2.hd A2.s A2.sb.gs K2 A2 K2 A2.w) := .longjmp hF (by rw [f2.st]; exact ft2) rfl (by rw [sm2.sb, g4, a.sb]; rfl) (by rw [sm2.hd, g6, a.hd]; decide)
      rw [sm2.hd, g6, a.hd, sm2.sb, g4, a.sb] at r
      exact r1 _ (.brNext hF ft1 rfl rfl trivial (fun v hv => nomatch hv) (by
        show branch A1.s (A1.s.cc.map (! ·.eq)) = _
        rw [cc1, e84]; rfl) (by rw [k2]; exact r2 _ r))
    · rcases hv with rfl | rfl | rfl
      · exact f2.r17.1
      · exact f2.r18.1
      · exact f2.r19.1
    · have f : Catch.Flt ((Y gc).env true κ) (((S gc oo).at e).W true) (Y.fs true) A1.s.mem := by
        rw [g2]; exact ⟨stay_ a.inn a.got (by decide +kernel), by decide, by decide, stay_ a.inn a.got (by decide +kernel)⟩
      exact f.keep m2
    · unfold Catch.CcN; rw [n2 _ u4]; exact .of (show nilWord &&& 15 ≠ 15 by decide)
  -- a value
  let s1 : Mvmproof.S := A1.s.set 16 (ρ envW)
  let K1 := kAfter (.li 16 (ρ envW)) K
  have kk : ∀ v, v ≠ 16 → K v = false → K1 v = false := fun v h h' => by show kAfter _ K v = false; unfold kAfter kdef; simp [defs, kO, clob, h, h']
  have run : Runs ((Y gc).env true κ) prog gc usrN 0 z' A K (.ret s1 K1 ((S gc oo).sb true) A.w) := by
    have r := Runs.getCenv (E := (Y gc).env true κ) (P := prog) (gc := gc) (f := usrN) (pc := 8) (z := z') (A := A1) (K := K) (F := usrF) (d := 16) hF ft1 rfl (by decide) (g8.trans (a.cenv _ rfl)) rfl
      (.ret hF (by exact ft1) rfl (by show A1.hd = A1.hd0; rw [g6, g7]; exact a.hd.trans a.hd0.symm))
    rw [← a.sb, ← g4, ← g5]
    refine r1 _ (.brJump hF ft1 rfl rfl trivial (fun v hv => nomatch hv) (by
        show branch A1.s (A1.s.cc.map (! ·.eq)) = _
        rw [cc1]
        show branch A1.s (some (!(A.s.reg 0 == 84))) = _
        rw [beq_eq_false_iff_ne.mpr e84]; rfl) (by rw [k2]; exact r))
  refine .inr (.inl ⟨e, _root_.id, s1, K1, A.w, hT, S_ok.still hF a.st (by rw [dz]; unfold Fits; decide) (by rw [dz]; show (0x63000000 + _) % 8 = 0; decide) run, fun v hv => ?_, by show A1.s.reg 19 = _; rw [g1]; exact a.r19.2,
    ⟨a.got.tr.ne (k := 195932341) (k' := envW) (by decide) (.kn (by simp)) (by decide), a.got.tr.nf (.kn (by simp)) (.of (by decide))⟩, by
    show Past _ false true bc bound κ s A1.s.mem A.w (A1.s.reg 17) (A1.s.reg 18) (ρ envW)
    rw [g1, g2]; exact past _⟩)
  rcases hv with rfl | rfl | rfl | rfl
  · show kAfter _ K 16 = false; unfold kAfter kdef; simp [defs, kO, clob, spilled]
  · exact kk 17 (by decide) a.r17
  · exact kk 18 (by decide) a.r18
  · exact kk 19 (by decide) a.r19.1

/-- So does what reports the error: it returns. -/
theorem rep_ok {κ : Nat → Ans} {s : Stt} {tk : Prop} : Catch.RepOk (S gc oo) prog false true 0x10000 (down 8 0 (down 8 0 (down coEntryN 0 0x10000))) 3 bc κ s tk := by
  intro e hT A K a _
  have f0 : Fits repF.n 0 (down 8 0 (down 8 0 (down coEntryN 0 0x10000))) := by show Fits 0 0 _; unfold Fits; decide
  have ft : Fits repF.n A.stack.length (down 8 0 (down 8 0 (down coEntryN 0 0x10000))) := by rw [a.st]; exact f0
  have hF : prog.fn 5300 = some repF := rfl
  have kk : ∀ v, v ≠ 16 → K v = false → kAfter (.mov 16 19) K v = false := fun v h h' => by unfold kAfter kdef; simp [defs, kO, clob, h, h']
  refine .inr (.inl ⟨e, _root_.id, A.s.set 16 (A.s.reg 19), kAfter (.mov 16 19) K, A.w, hT, S_ok.still hF a.st f0 a.al (R := .ret _ _ _ _) ?_, fun v hv => ?_, a.r19.2, a.past⟩)
  · rw [show (S gc oo).sb true = A.sb from a.sb.symm]
    exact .op (o := .mov 16 19) hF ft rfl rfl ⟨⟨by decide, by decide⟩, fun v hv => by obtain rfl : v = 19 := (by simpa [uses] using hv); exact a.r19.1, nofun, nofun, fun _ => nofun, fun _ => trivial⟩ (fun _ _ _ h => nomatch h) rfl
      (.ret hF (by exact ft) rfl (a.hd.trans a.hd0.symm))
  · rcases hv with rfl | rfl | rfl | rfl
    · unfold kAfter kdef; simp [defs, kO, clob, spilled]
    · exact kk 17 (by decide) a.r17
    · exact kk 18 (by decide) a.r18
    · exact kk 19 (by decide) a.r19.1

section
variable {κ : Nat → Ans} {s : Stt}

/-- The closure is that function's. -/
theorem clo_ok {e : Ep} (q : (S gc oo).Q e true s.mem (s.reg 12)) : Good1 (S gc oo) prog false true 0x10000 0 bc κ s (bas0 (S gc oo) s) 0x41000009 :=
  ⟨usrN, [], some envW, .clo (hd := 2 * 256 + 82) (code := codeW) (by decide) (by decide) (gm_ok q (by decide +kernel)) (by decide) (gm_ok q (by decide +kernel)) (gm_ok q (by decide +kernel)) rfl (ob_ (by decide +kernel)) (by decide) (by decide), usr_ok⟩

/-- The symbol is in the cache with it. -/
theorem sym_hit {e : Ep} (q : (S gc oo).Q e true s.mem (s.reg 12)) : Symb.Hit ((Y gc).env true κ) ((S gc oo).Wm bc (s.reg 12).toNat) (S gc oo).e.ob (Y.fs true) s.mem 0x35000009 0x34001009 0x41000009 where
  sy := ⟨by decide, by decide⟩
  ex := ⟨5 * 256 + 80, 0xEE, 256 * 256 + 0x32, 0x51000061, gm_ok q (by decide +kernel), by decide, by decide, gm_ok q (by decide +kernel), by decide, ⟨by decide, by decide, by decide⟩, gm_ok q (by decide +kernel), by decide,
    by decide, gm_ok q (by decide +kernel), by decide, by decide, gm_ok q (by decide +kernel), gm_ok q (by decide +kernel), ob_ (by decide +kernel), ob_ (by decide +kernel), ob_ (by decide +kernel)⟩

/-- So the resolver does what is asked of it. -/
theorem res_ok {e : Ep} (q : (S gc oo).Q e true s.mem (s.reg 12)) : ResOk (S gc oo) prog false true 0x10000 0 bc κ s 0x34001009 := by
  have fb : Wd ((Y gc).env true κ) ((S gc oo).Wm bc (s.reg 12).toNat) (Y.fs true) s.mem (shrW ((Symb.kc &&& 8190) + (gp true).wf) 1) 1 0 := gm_ok q (by decide +kernel)
  have fs := still_ok (gc := gc) (oo := oo) (a := shrW ((Symb.kc &&& 8190) + (gp true).wf) 1) (n := 1) (by decide +kernel)
  exact hit_res (cl := 0x30000051) (v := 0x35000009) (r := 0x41000009) S_ok prog_fns rfl rfl rfl (by decide) rfl bc_ok (Nat.le_trans (show 0x41000000 ≤ 0x41000020 by decide) (q rfl).2.2.2.2)
    ⟨⟨enter_w (a := 0x20000009 + 935) q (by decide +kernel), by decide, by decide, enter_w q (by decide +kernel), ob_ (by decide +kernel)⟩, enter_w q (by decide +kernel), by decide⟩
    ⟨by decide, by decide, fun i hi => ⟨(fb.1 i hi).1, (fb.1 i hi).2.1⟩, fb.2⟩ (fun a ha => by
      have h1 := (fb.1 0 (by decide)).2.2
      have h2 := fs 0 (by decide)
      rw [show ((0 : Nat).toUInt64) = 0 from rfl, UInt64.add_zero] at h1 h2
      rw [ha]; exact ⟨h1, h2⟩) (sym_hit q) (clo_ok q)

/-- The symbol is found in `*co-fns*`. -/
theorem fn_at {e : Ep} (q : (S gc oo).Q e true s.mem (s.reg 12)) : FnAt (S gc oo) prog false true 0x10000 0 bc κ s 0x34001009 where
  el := gm_ok (a := 0x34000018) q (by decide +kernel)
  nn := by decide
  fn := .inr ⟨⟨by decide, by decide, ob_ (by decide +kernel), 5 * 256 + 80, gm_ok q (by decide +kernel), by decide⟩, res_ok q⟩

/-! ## The other two kinds -/
/-- A function that returns NIL. -/
theorem nil_ok {f z' n : Nat} {b : Bas} {ar : List UInt64} (hF : prog.fn f = some repF) (hz : 1000 ≤ z') (al : (0x63000000 + z') % 8 = 0) : UserOk (S gc oo) prog false true 0x10000 z' 0 bc κ s b f ar n none := by
  intro e ρ A K a
  have ft : Fits repF.n A.stack.length z' := by rw [a.st]; show Fits 0 0 _; unfold Fits; exact Nat.le_trans (by decide) hz
  have kk : ∀ v, v ≠ 16 → K v = false → kAfter (.mov 16 19) K v = false := fun v h h' => by unfold kAfter kdef; simp [defs, kO, clob, h, h']
  refine .inr (.inl ⟨e, _root_.id, A.s.set 16 (A.s.reg 19), kAfter (.mov 16 19) K, A.w, a.got.cur.ok, S_ok.still hF a.st (by rw [a.st] at ft; exact ft) al (R := .ret _ _ _ _) ?_, fun v hv => ?_, a.r19.2, by show (S gc oo).Vg (A.s.reg 19); rw [a.r19.2]; exact ⟨by decide, .of (by decide)⟩, past_ a.inn a.got _⟩)
  · rw [show (S gc oo).sb true = A.sb from a.sb.symm]
    exact .op (o := .mov 16 19) hF ft rfl rfl ⟨⟨by decide, by decide⟩, fun v hv => by obtain rfl : v = 19 := (by simpa [uses] using hv); exact a.r19.1, nofun, nofun, fun _ => nofun, fun _ => trivial⟩ (fun _ _ _ h => nomatch h) rfl
      (.ret hF (by exact ft) rfl (a.hd.trans a.hd0.symm))
  · rcases hv with rfl | rfl | rfl | rfl
    · unfold kAfter kdef; simp [defs, kO, clob, spilled]
    · exact kk 17 (by decide) a.r17
    · exact kk 18 (by decide) a.r18
    · exact kk 19 (by decide) a.r19.1

/-- The image's vector of constants. -/
theorem cons_v {e : Ep} (q : (S gc oo).Q e true s.mem (s.reg 12)) : Vc ((Y gc).env true κ) ((S gc oo).Wm bc (s.reg 12).toNat) (S gc oo).e.ob (Y.fs true) s.mem 0x36000009 (512 * 256 + 0x32) :=
  ⟨by decide, gm_ok q (by decide +kernel), .inl (by decide), ob_ (by decide +kernel)⟩

/-- **A generic function will do**, its dispatch a function that returns NIL. -/
theorem gen_ok {e : Ep} (q : (S gc oo).Q e true s.mem (s.reg 12)) : Good1 (S gc oo) prog false true 0x10000 0 bc κ s (bas0 (S gc oo) s) 0x34002009 :=
  ⟨Catch.funcallGF, [0x34002009], none, .gen (hd := 4 * 256 + 0x32) (by decide) (by decide) (gm_ok q (by decide +kernel)) (by decide) (ob_ (by decide +kernel)),
    gf_ok (nm := 0x34001009) S_ok bc_ok rfl rfl rfl rfl (by decide) ⟨4 * 256 + 0x32, 0x36000009, _, 0x71000001, ⟨by decide, gm_ok q (by decide +kernel), .inl (by decide), ob_ (by decide +kernel)⟩, by decide, by decide, gm_ok q (by decide +kernel),
      gm_ok q (by decide +kernel), gm_ok q (by decide +kernel), cons_v q, by decide, gm_ok q (by decide +kernel), by decide⟩ (nil_ok rfl (by decide) (by decide))⟩

/-- **So will an interpreter's closure**, the interpreter a function that returns NIL. -/
theorem icl_ok {e : Ep} (q : (S gc oo).Q e true s.mem (s.reg 12)) : Good1 (S gc oo) prog false true 0x10000 0 bc κ s (bas0 (S gc oo) s) 0x51000071 :=
  ⟨Catch.funcallIC, [0x51000071], none, .icl (by decide) (ob_ (by decide +kernel)),
    ic_ok S_ok bc_ok rfl rfl rfl (by decide) (by show (0x63000000 + _) % 8 = 0; decide) ⟨0x36000009, _, 0x71000011, ⟨by decide, by decide, gm_ok q (by decide +kernel), ob_ (by decide +kernel)⟩, gm_ok q (by decide +kernel), cons_v q, by decide,
      gm_ok q (by decide +kernel), by decide⟩ (fun I => I.val.2) fun _ _ A K _ _ _ a _ _ => nil_ok rfl (by decide) (by decide) _ _ A K a⟩
end

/-- In any epoch. -/
theorem bc_at {e : Ep} (hT : ((S gc oo).at e).Ok) : HpOk ((S gc oo).at e) true bc := ((bc_ok (gc := gc) (oo := oo)).at e).hp hT
/-- That it was entered the first time is all it counts on: main counts on nothing. -/
theorem qgc_ok : QgcOk (S gc oo) true bc := fun _ _ _ _ _ _ _ _ _ _ _ _ t M' ht _ => by
  cases t
  · exact nofun
  · exact absurd rfl ht

/-- `%co-run`, by `run_ok`. -/
theorem co_run : RunOk (S gc oo) prog false true 0x10000 0 bc :=
  Mvmproof.Co.Entry.run_ok S_ok prog_fns prog_bfns prog_cfns rfl (by decide) (by decide) rfl bc_ok qgc_ok (by show (0x63000000 + 0x10000) % 8 = 0; decide) (cw := repW) rfl (by decide) (fun _ _ => rep_ok) fun _ _ _ I _ => ⟨_, fn_at I.q⟩

/-- `progv` around it, by `body_ok`. -/
theorem co_body : BodyOk (S gc oo) prog false true 0x10000 0 bc :=
  body_ok (F := coF) S_ok prog_fns prog_pfns rfl rfl coF_progv (by decide) (by decide) rfl (fun _ hT => (bc_at hT).zz) (fun _ _ _ I _ => enter_ok I.q) co_run

/-- The middle, by `mid_ok`. -/
theorem co_mid : MidOk (S gc oo) prog false true 0x10000 0 :=
  mid_ok (F := coF) (c := bc) S_ok prog_fns rfl rfl coF_mid prog_bfns (by decide) (by decide) rfl (fun _ hT => (bc_at hT).zz) bd_ok (fun _ _ _ I _ => enter_ok I.q) co_body
end

theorem co_keeps {κ : Nat → Ans} {s : Stt} (hκ : ∀ n, (Y gc).Good true (κ n)) (h2 : Entered (S gc).P true κ s []) (h3 : (s.reg 4).toNat = Y.lo true + (D true).z)
    (h5 : s.reg 4 = Mvmproof.read64 s.mem (G.save 2 + 0)) :
    ∃ e, KeepsP (Y gc) (S gc).P prog gc (D true) true κ s e :=
  have hs : prog.fn coSetState = some coSetStateF := rfl
  have hF : prog.fn coEntry = some coF := rfl
  start_keeps (S := S gc) (main := false) (j := true) (z := 0x10000) (F := coF) (d := D true) prog_fns hs hF coF_is (by decide) rfl rfl (by decide) (fun e hT κ s A K va vl u hκ E I => by
    obtain ⟨a1, a2⟩ := (I.q rfl).1
    obtain ⟨oo, rfl⟩ : ∃ oo, e = { e0 with ob := oo } := ⟨e.ob, by rw [← a1]⟩
    have : Oo oo := ⟨a2, fun _ _ => hT.ob⟩
    exact co_mid (oo := oo) κ s A K va vl u hκ E I) rfl rfl hκ h2 h3 h5

open Classical in
noncomputable def R (gc : Bool) (j : Bool) (κ : Nat → Ans) (s : Stt) : Ends := if h : ∃ e, KeepsP (Y gc) (S gc).P prog gc (D j) j κ s e then h.choose else .off []

theorem R_keeps {j : Bool} {κ : Nat → Ans} {s : Stt} (h : ∃ e, KeepsP (Y gc) (S gc).P prog gc (D j) j κ s e) : KeepsP (Y gc) (S gc).P prog gc (D j) j κ s (R gc j κ s) := by
  have e : R gc j κ s = h.choose := dite_eq_left h
  rw [e]; exact h.choose_spec

theorem Y_ok {gc : Bool} : (Y gc).Ok where
  stk {j k x} hn h h' := by
    unfold Lay.stk Y Y0 at h h'
    cases j <;> cases k <;> first | exact hn rfl | (simp only [ite_true, Bool.false_eq_true, ite_false] at h h'; omega)
  win {j k x} hn h h' := by
    have h := win_iff.mp h; have h' := win_iff.mp h'
    cases j <;> cases k <;> first | exact hn rfl | exact h.apart (by decide) h'
  sw {j k x} h h' := by
    have w := win_iff.mp h'
    have h : Rng [((Y gc).lo j, (Y gc).hi j - (Y gc).lo j)] x.toNat := ⟨_, List.mem_singleton_self _, h.1, by have := h.1; have := h.2; dsimp only; omega⟩
    cases gc <;> cases j <;> cases k <;> exact h.apart (by decide) w
  ts {j y} h o := by
    have t : Rng tb y.toNat := tab_iff.mp h
    rcases o with o | o
    · have o : Rng [((Y gc).lo j, (Y gc).hi j - (Y gc).lo j)] y.toNat := ⟨_, List.mem_singleton_self _, o.1, by have := o.1; have := o.2; dsimp only; omega⟩
      cases gc <;> cases j <;> exact t.apart (by decide) o
    · exact t.apart (by cases j <;> decide) (win_iff.mp o)
  al j := by cases gc <;> cases j <;> decide
  par {j M M'} h := S_ok0.par_eq (S := S false) (k := j) fun ht => In8.rd (S_ok0.scan j ht) fun y hy => h y (S_ok0.O hy).1
  pal {j M s} h := by
    have h : parOf ((S false).fl j) ((S false).ss j) ((S false).tp j) (Y.lo j) ((S false).G.top ((S false).id j)) M = some s := (S_ok0 (gc := false)).par j M ▸ h
    unfold parOf at h
    split at h
    · rename_i q; obtain rfl := Option.some.inj h; exact ⟨q.2.1, q.2.2.1⟩
    · exact nomatch h

/-- The word above the coroutine's outermost frame is as it should be. -/
theorem tw0 (j : Bool) : (Y gc).lo j + (D j).z ≤ (Y gc).tp j ∧ (Y gc).V j M0 :=
  ⟨by cases gc <;> cases j <;> decide, vt_ (by decide +kernel) j⟩

/-- **It is a `Weave`.** -/
theorem ex_weave : Weave (Y gc) prog gc ent ent D (R gc) false m0 := by
  have e0 : Entered (S gc).P false (fun _ => ⟨0, fun _ => none, fun _ => none, fun _ => 0, 0, 0, _root_.id, 0⟩) m0.stt [] :=
    ⟨⟨e0, S_ok0, all_ok, ⟨by show readZ M0 G.cur 8 = shrW 0 1; decide +kernel, by show readZ M0 G.rtop 8 = shrW (shlW (G.top 0) 1) 1; decide +kernel, tab0⟩, ⟨by show readZ M0 (0x30000011 + 7) 8 ≠ 195932341; decide +kernel, .of (by show readZ M0 (0x30000011 + 7) 8 &&& 15 ≠ 15; decide +kernel)⟩, nofun, bd0⟩, rfl, rfl⟩
  refine protoWeave (T := (S gc).P) Y_ok S_ok0.proto (fun _ a ha i hi => (Y0_O _).mpr ((Y0_O (gc := true) _).mp (O_iff.mpr ?_))) (fun j => ?_) (fun j => ?_) (fun j => ⟨rfl, Nat.zero_le _, ?_, ?_, ?_⟩) tw0 (fun j => obeys_keeps fun κ s h1 h2 h3 h4 => R_keeps ?_) e0 (by cases gc <;> rfl) (.inl rfl) fun k hk _ => ?_
  · have : cfgWords.all (fun a => (List.range 8).all fun i => !rng tr (a + i.toUInt64).toNat) = true := by decide +kernel
    have := List.all_eq_true.mp (List.all_eq_true.mp this a ha) i (List.mem_range.mpr hi)
    rw [← rng_iff]; simpa using this
  · cases gc <;> cases j <;> decide
  · cases gc <;> cases j <;> decide
  · cases gc <;> cases j <;> decide +kernel
  · intro i hi; exact absurd hi (by simp [D])
  · intro f hf
    have hf : f = ⟨0, 0, 0⟩ := by simpa [D] using hf.symm
    subst hf
    have e : ∀ o ∈ [(0 : UInt64), 8, 16], Mvmproof.read64 M0 ((Y gc).fs j + hArmed + o) = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      cases gc <;> cases j <;> refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
    show (⟨_, _, _⟩ : Hfr) = _
    have e' := e 0 (by simp)
    rw [UInt64.add_zero] at e'
    rw [show m0.mem = M0 from rfl, e', e 8 (by simp), e 16 (by simp)]
  · cases j
    · rw [h4.1 rfl] at h2 ⊢; obtain ⟨e, he⟩ := main_once (gc := gc) h1; exact ⟨e, he.keeps h2⟩
    · exact co_keeps h1 h2 h3 (h4.2 nofun)
  · cases k
    · exact absurd rfl hk
    · refine ⟨?_, .inl ?_⟩
      · show (Mvmproof.read64 M0 (G.save 2 + 0)).toNat = 0x63000000 + 0x10000; decide +kernel
      · show (Mvmproof.read64 M0 (G.save 2 + 0x28)).toNat = 0x7000; decide +kernel
end Mvmproof.Co.Ex
