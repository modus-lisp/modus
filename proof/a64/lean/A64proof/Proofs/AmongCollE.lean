import A64proof.Proofs.AmongCollD

/-!
# A whole run that comes back from a collection, 5: how things stand at each moment

* `quiet_f`: a way on which nothing of the others' is touched is a part of the run; so the thread that has waited for all is at step 402, and memory is `W` (`scan_`).
* `rcxS_eq`, `rd_`: what a collection is asked and is about is said by memory and by x24 and x25 alone; so what `rd'` says holds there.
* `Mch`: its machine is that which it would have alone, but for the second thread's word; where the collection begins there is no difference (`mch_`).
* `J`: after how many steps it may be at which place; the others stay in the program, and the second one asleep; the list has nothing until the thread is back, and then the one collection.  `J.turn`, `J.go0`, `J.go1`: so it stays.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoCo
open DemoAm
open DemoSt (env s1 readyS1)
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] b

/-! ## Where it has waited for all -/

theorem own_ms {x y : Sx} {m1 : A} (o : OwnX κ0 code 0x400000 x y) (n : ∀ i, insAt code 0x400000 x.1.1 = some i → isEx i = false) (e : mstep code 0x400000 x.1.1 = some m1) : y.1.1 = m1 := by
  obtain ⟨⟨m, l⟩, v⟩ := x
  have h := Gcr.OwnX.stepK o n fun f => by
    unfold mstep at e
    rw [show fetch code 0x400000 m.pc.toNat = some wClrex from f] at e
    dsimp only at e
    rw [dec_clrex] at e
    dsimp only at e
    rw [ite_eq_right (fun q => absurd q.1 (by decide))] at e
    cases e
  have h' : stepK κ0 code 0x400000 (m, l) = some (m1, l) := stepK_m e
  rw [show stepK κ0 code 0x400000 (m, l) = some y.1 from h] at h'
  rw [Option.some.inj h']
/-- **A way on which it touches nothing of the others' is a part of its run.** -/
theorem quiet_f {D K : Nat → Prop} {k t : Nat} {m' : A} (h : Quiet D K code 0x400000 k (f t).1.1 m') : m' = (f (t + k)).1.1 ∧ ∀ i, i < k → Off D (mtouch code 0x400000 (f (t + i)).1.1) := by
  generalize hm : (f t).1.1 = m at h
  induction h generalizing t with
  | refl => exact ⟨hm.symm, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | @step k m _ _ o n e _ _ ih =>
    subst hm
    obtain ⟨a, b⟩ := ih (own_ms (f_own t) n e)
    rw [show t + (k + 1) = t + 1 + k by omega]
    refine ⟨a, fun i hi => ?_⟩
    cases i with
    | zero => exact o
    | succ i => rw [show t + (i + 1) = t + 1 + i by omega]; exact b i (by omega)

/-- At step 394 it looks at the last record, which is none of the words of the wait. -/
theorem tc394 : mtouch code 0x400000 (b 394).1.1 = [(587282664, 8)] := by decide +kernel
theorem far394 : ∀ i, i < 15 → ¬ Bw ((X'.t fun _ => 0).w i) 587282664 := by unfold Bw; decide +kernel
/-- **When the model says that it has waited for all it is at step 402**, or the few words before; memory is `W`. -/
theorem scan_ {r : Nat → UInt64} {t : Nat} {v : UInt64} (ht : t ≤ 402) (h : (X'.t r).At (.scan 0) v (f t).1.1) : 394 < t ∧ (f t).1.1.mem = W ∧ r 18 = 0x10000000 ∧ r 24 = 0x50000010 ∧ r 25 = 0x50000010 := by
  obtain ⟨j, k, m', q, g⟩ : ∃ j, (X'.t r).To 427 j (f t).1.1 := by
    rcases h with ⟨c, j, e, t, -⟩ | h
    · refine ⟨j, ?_⟩
      unfold Tk.pl at e; split at e <;> first | (cases e; done) | exact t
    · have := h.places; simp at this
  obtain ⟨e, o⟩ := quiet_f q
  have em : m'.mem = (f t).1.1.mem := q.mem fun _ _ h => by cases h
  have g := g m'.mem; rw [_root_.A64proof.A.lay_self] at g
  obtain ⟨R, p, kr, -⟩ := g
  have hP : (X'.t r).P = 0x400404 + 4 * 1158 := congrArg (· + 4 * 1158) spC.2.1
  have pc : m'.pc.toNat = 0x400000 + 4 * 1842 := by rw [ne_pc p.pc (by rw [hP]; omega), hP]
  rw [e] at pc
  have tk : t + k = 402 := by
    have a : t + k ≤ 403 := Nat.le_of_not_lt fun q => by
      have o := o (403 - t) (by omega)
      rw [show t + (403 - t) = 403 by omega, f_b (Nat.le_refl _), tc403] at o
      refine o _ List.mem_cons_self 0 (by decide) ?_
      rintro ⟨i, hi, b⟩
      exact far403 i (by omega) b
    have b := f_b a
    rw [b, pc_b a] at pc
    exact Classical.byContradiction fun n => wdT.1 _ a n (by omega)
  have lo : 394 < t := Nat.lt_of_not_le fun q => by
    have o := o (394 - t) (by omega)
    rw [show t + (394 - t) = 394 by omega, f_b (by decide), tc394] at o
    refine o _ List.mem_cons_self 0 (by decide) ?_
    rintro ⟨i, hi, b⟩
    exact far394 i hi b
  have w := e; rw [tk, f_b (by decide)] at w
  have kr : ∀ i ∈ Tk.krL, i < 31 → i ≠ 17 → (b 402).1.1.rs i = r i := fun i hi h1 h2 => by
    rw [← w, p.reg i (by omega), kr i hi]; exact ite_eq_right h2
  refine ⟨lo, em.symm.trans (by rw [w]; exact mem_W), ?_, ?_, ?_⟩
  · rw [← kr 18 (by decide) (by decide) (by decide)]; exact end_.2.1
  · rw [← kr 24 (by decide) (by decide) (by decide)]; exact end_.2.2.2.1
  · rw [← kr 25 (by decide) (by decide) (by decide)]; exact end_.2.2.2.2

/-! ## What a collection is about -/

section
variable {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M : Nat → UInt8} {code : List UInt32} {base : Nat} {a t : UInt64} {m m' : A}
theorem entM_eq (hm : m'.mem = m.mem) (hr : ∀ i, i < 31 → m'.reg i = m.reg i) {C : Rcx} (n : Nat) : entM m' C t n = entM m C t n := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    have e : C.ev m' t n = C.ev m t n := by
      unfold Rcx.ev
      by_cases c : n < 28
      · rw [ite_eq_left c, ite_eq_left c]
        have q : frO.getD n 0 < 31 := (by decide : ∀ n, n < 28 → frO.getD n 0 < 31) n c
        unfold _root_.A64proof.A.rs
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hr _ q
      · rw [ite_eq_right c, ite_eq_right c, hm]
    show write64 (entM m' C t n) _ _ = write64 (entM m C t n) _ _
    rw [ih, e]
/-- **The collector's run is that of SP, memory, TPIDR_EL0 and the registers**, not of where the machine is. -/
theorem rcxS_eq (hs : m'.sp = m.sp) (hm : m'.mem = m.mem) (ht : m'.tp = m.tp) (hq : m'.q = m.q) (hr : ∀ i, i < 31 → m'.reg i = m.reg i) : rcxS E G PL AL m' M code base a t = rcxS E G PL AL m M code base a t := by
  have e0 : ∀ u M0, rcx0 E G m' u code base a M0 = rcx0 E G m u code base a M0 := fun u M0 => by
    unfold rcx0; rw [hs, ht, hq, hr 24 (by decide), hr 18 (by decide)]
  have e1 : ∀ u, rcxM E G m' u code base a t = rcxM E G m u code base a t := fun u => by
    unfold rcxM; rw [e0]; exact entM_eq hm hr 40
  have e2 : rcx E G m' M code base a t = rcx E G m M code base a t := by
    unfold rcx; rw [e1, e0, hs, ht]
  unfold rcxS; rw [e2, hs, hm, ht]
end
theorem fr_ix : ∀ i, i < 31 → frO.findIdx? (· == i) = none → i = 18 ∨ i = 24 ∨ i = 25 := by decide
theorem gbC_eq {g : Gb} {X : Cll} {r r' : Nat → UInt64} {m m' : A} (hm : m.mem = m'.mem) (h1 : r 18 = r' 18) (h2 : r 24 = r' 24) (h3 : r 25 = r' 25) : g.C X r m = g.C X r' m' := by
  have et : Gb.tm m = Gb.tm m' := by unfold Gb.tm; rw [hm]
  unfold Gb.C nowC
  rw [et, show (Gb.mz X m).mem = (Gb.mz X m').mem from hm]
  refine rcxS_eq rfl ?_ rfl rfl fun i hi => ?_
  · show callM m.mem = callM m'.mem; rw [hm]
  · show (match frO.findIdx? (· == i) with | some j => read64 m.mem (frA _ j) | none => (X.t r).K0 i) = match frO.findIdx? (· == i) with | some j => read64 m'.mem (frA _ j) | none => (X.t r').K0 i
    cases c : frO.findIdx? (· == i) with
    | some j => dsimp only; rw [hm]; rfl
    | none =>
      show (if i = 17 then _ else r i) = if i = 17 then _ else r' i
      rcases fr_ix i hi c with rfl | rfl | rfl
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), h1]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), h2]
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), h3]
/-- **What is asked of the collection there**, by what memory says. -/
theorem rd_ {r : Nat → UInt64} {m : A} (hm : m.mem = W) (h1 : r 18 = 0x10000000) (h2 : r 24 = 0x50000010) (h3 : r 25 = 0x50000010) : gb.Rd L X' r m := by
  have h := rd'
  have r0 : mc.reg 18 = 0x10000000 ∧ mc.reg 24 = 0x50000010 ∧ mc.reg 25 = 0x50000010 := by decide +kernel
  have hm : m.mem = m1.mem := hm
  have eC : gb.C X' r m = gb.C X' mc.reg m1 := gbC_eq hm (h1.trans r0.1.symm) (h2.trans r0.2.1.symm) (h3.trans r0.2.2.symm)
  have ea : Gb.ac X' m = Gb.ac X' m1 := by unfold Gb.ac; rw [hm]
  exact {
    coll := h.coll
    low := h.low
    top := h.top
    al := h.al
    cfg := by rw [hm]; exact h.cfg
    r25 := by rw [h3]; decide
    rs := by rw [hm, h2, ← r0.2.1]; exact h.rs
    ft := by rw [eC]; exact h.ft
    aw := by rw [eC]; exact h.aw
    oe := by rw [eC]; exact h.oe
    os := by rw [eC, ea]; exact h.os
    o5 := by rw [eC, ea]; exact h.o5
    oF := by rw [eC, ea]; exact h.oF
    um := by rw [eC, ea]; exact h.um
    hD := h.hD
    fl := h.fl
    st := h.st
    rp := h.rp }

/-! ## The second thread's word -/

/-- The first thread is where it would be alone after `t` steps, but for that word; at the call, and when it has looked at all records, there is nothing else in that either. -/
structure Mch (t : Nat) (w : Ws) : Prop where
  m : ∃ G, w.m 0 = (f t).1.1.lay Q G
  e : t ≤ 1 ∨ (394 < t ∧ t ≤ 402) → w.m 0 = (f t).1.1
section
variable {t : Nat} {w w' : Ws}
theorem Mch.pc (h : Mch t w) : (w.m 0).pc = (f t).1.1.pc := by obtain ⟨G, e⟩ := h.m; rw [e]; rfl
theorem Mch.mt (h : Mch t w) : mtouch code 0x400000 (w.m 0) = mtouch code 0x400000 (f t).1.1 := by obtain ⟨G, e⟩ := h.m; rw [e]; exact mtouch_lay _
theorem Mch.mem (h : Mch t w) {y : Nat} (q : ¬ Q y) : w.mem y = (f t).1.1.mem y := by
  obtain ⟨G, e⟩ := h.m
  exact (congrFun (congrArg A.mem e) y).trans (lay_out q)
/-- Without what it says: as if the first thread were alone. -/
theorem Mch.alone (h : Mch t w) : (f t).1.1 = { w.m 0 with mem := (f t).1.1.mem } := by obtain ⟨G, e⟩ := h.m; rw [e]; rfl
end
/-- Up to the collection the first thread has not touched it. -/
theorem b_Q {t : Nat} (h : t ≤ 403) {y : Nat} (q : Q y) : (b t).1.1.mem y = s1.mem y := by
  induction t with
  | zero => rw [b_0]; rfl
  | succ t ih =>
    rw [b_s]
    refine (nxt_fr fun i hi _ => ?_).trans (ih (by omega))
    have o := offb_ok (offT t (by omega))
    rw [mt_ins hi] at o
    exact fun p hp k hk e => o p hp k hk (by rw [e]; exact q)
/-- After 394 steps what the second one has written is what was there before. -/
theorem u_394 {y : Nat} (q : Q y) : (u 394).mem y = s1.mem y := by
  refine word_eq (a := 0x24FFFF00) (by decide) ?_ (by unfold Bw; exact q)
  rw [(u_at 394).wd (by decide)]; decide +kernel
theorem mch_ (n : Nat) : Mch (tm n) (rs n) := by
  have T := (thr n).m0
  refine ⟨⟨_, T⟩, fun h => T.trans ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := cnts n
  have lt : tm n ≤ 403 := by omega
  have key : ∀ y, Q y → (u (cn n)).mem y = (f (tm n)).1.1.mem y := fun y q => by
    rw [f_b lt, b_Q lt q]
    rcases h with h | h
    · rw [(u_at (cn n)).w0 (by have := c3 (by omega); omega)]
    · rw [c4 h.1 h.2, u_394 q]
  unfold A64proof.A.lay
  have e : A64proof.lay Q (u (cn n)).mem (f (tm n)).1.1.mem = (f (tm n)).1.1.mem := by
    funext y
    by_cases c : Q y
    · rw [lay_in c]; exact key y c
    · exact lay_out c
  rw [e]

/-! ## How things stand -/

/-- After so many steps it may be there. -/
def Bd (t : Nat) : Pl → Prop
  | .prog => t ≤ 1 ∨ Nb ≤ t
  | .p1 _ _ _ | .look _ _ | .p4 _ _ _ _ _ => 1 ≤ t ∧ t ≤ 53
  | .p2 _ _ _ _ _ => 1 ≤ t ∧ t ≤ 117
  | .flag _ _ _ => 1 ≤ t ∧ t ≤ 402
  | .coll _ _ _ g _ _ _ => g = gb ∧ 1 ≤ t ∧ t ≤ Nb
  | .give _ _ _ g _ _ _ | .p3 _ _ _ g _ _ _ _ _ => g = gb ∧ 404 ≤ t ∧ t ≤ Nb
/-- **How things stand when the first thread has made `t` steps.** -/
structure J (t : Nat) (w : Ws) (x : Tst) : Prop where
  m : Mch t w
  oth : ∀ j, j < 16 → j ≠ 0 → ∃ g, x.R j = .prog g
  sl : (x.s.th 1).pc = .asleep ∧ read64 w.mem (L.ad (.st 1)) = 2
  bd : Bd t x.p
  inn : x.p ≠ .prog → In L env X' (w0.m 0) w x ∧ x.H = []
  pr : x.p = .prog → ∃ g, x.R 0 = .prog g
  h0 : x.p = .prog → t ≤ 1 → x.H = []
  hN : x.p = .prog → Nb ≤ t → ∃ r m1 m m5 m2, x.H = [.gc X' r gb (w0.m 0) m1 m m5 m2] ∧ gb.Kn L X' r m1

theorem pcP : P1 0x400400 = 0x4017FC ∧ (w0.m 0).pc = 0x4017FC ∧ (w0.m 0).reg 30 = 0x400000 ∧ mc.pc = 0x400400 := by decide +kernel
/-- It is at the call after its first step, and when it is in its program at no other time. -/
theorem pcf {t : Nat} (h : t ≤ 1 ∨ Nb ≤ t) : (f t).1.1.pc = P1 0x400400 ↔ t = 1 := by
  constructor
  · intro q
    rw [pcP.1] at q
    rcases h with h | h
    · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · rw [f_0] at q; exact absurd (pcP.2.2.2.symm.trans q) (by decide)
      · rfl
    · by_cases c : t = Nb
      · subst c; rw [f_N] at q; exact absurd q (by decide)
      · rw [(f_gt (by omega)).1] at q; exact absurd q (by decide)
  · rintro rfl; rw [f_1, pcP.1]; exact pcP.2.1
theorem act_0 (w : Ws) : Zr.act w 0 = if (w.m 0).pc = P1 0x400400 then .call X' else .on := by
  show (if (0 : Nat) = 0 ∧ (w.m 0).pc = P1 0x400400 then What.call X' else .on) = _
  by_cases c : (w.m 0).pc = P1 0x400400
  · rw [ite_eq_left ⟨rfl, c⟩, ite_eq_left c]
  · rw [ite_eq_right (fun q => c q.2), ite_eq_right c]
theorem act_1 (w : Ws) {k : Nat} (h : k ≠ 0) : Zr.act w k = .on := ite_eq_right fun c => h c.1
theorem act_no (w : Ws) (k : Nat) (C : Sf) : Zr.act w k ≠ .enter C ∧ Zr.act w k ≠ .leave C ∧ Zr.act w k ≠ .look C := by
  show (ite _ _ _) ≠ _ ∧ (ite _ _ _) ≠ _ ∧ (ite _ _ _) ≠ _
  split <;> exact ⟨nofun, nofun, nofun⟩
/-- What it is at stays the program. -/
theorem nt_pr {w : Ws} {k : Nat} {r : Rl} {g : Gh} (t : (Rl.prog g).Nt (Zr.act w k) r) : ∃ g, r = .prog g := by
  cases t with
  | to t => exact ⟨g, t⟩
  | «fin» n => exact absurd trivial n
  | enter e => exact absurd e (act_no w k _).1
  | leave e => exact absurd e (act_no w k _).2.1
  | look e => exact absurd e (act_no w k _).2.2

section
variable {t : Nat} {w w' : Ws} {x y : Tst}
theorem J.prog (j : J t w x) (N : Nx Zr 0 x w y w') (hp : y.p = .prog) : ∃ g, y.R 0 = .prog g := by
  by_cases c : x.p = .prog
  · obtain ⟨g, hr⟩ := j.pr c
    have t := N.nt (.inr ⟨c, hp⟩)
    rw [hr] at t; exact nt_pr t
  · exact N.pr rfl c hp
theorem J.oth' (j : J t w x) (N : Nx Zr 0 x w y w') : (∀ i, i < 16 → i ≠ 0 → ∃ g, y.R i = .prog g) ∧ (y.s.th 1).pc = .asleep := by
  obtain ⟨r, e⟩ := N.R
  exact ⟨fun i hi n => by rw [e, upt_ne n]; exact j.oth i hi n, (N.pc 1 (by decide)).trans j.sl.1⟩

theorem st1_far : (L.ad (.st 1)).toNat + 8 ≤ 0x24FFFF00 := by decide +kernel
/-- Where the collection begins it does not give the flag back yet. -/
theorem far_f : ∀ i, i < 26 → ¬ Bw ((X'.f fun _ => 0).w i) 0x23013088 := by unfold Bw; decide +kernel
theorem fQ : ∀ i, i < 26 → ((X'.f fun _ => 0).w i).toNat + 8 ≤ 0x24FFFF00 ∨ 0x24FFFF08 ≤ ((X'.f fun _ => 0).w i).toNat := by decide +kernel
theorem no_give (T : Tour L 0 κ0 y w) (I : In L env X' (w0.m 0) w y) (j : Mch t w) (q : t ≤ 403) : match y.p with | .give _ _ _ _ _ _ _ => False | _ => True := by
  have at_ := T.at_
  have is0 := T.all.is 0 (by decide)
  unfold In at I
  generalize y.p = p at at_ I ⊢
  cases p <;> try trivial
  case give X m0 r g m1 m m5 =>
    obtain ⟨⟨rfl, rfl⟩, -⟩ := I
    obtain ⟨-, -, ⟨h, hr, -⟩, -⟩ := at_
    rw [hr] at is0
    obtain ⟨-, -, -, ⟨c, -, t', -⟩, -⟩ := is0
    have hc : c ∈ sfCuts := by obtain ⟨k, m', q', g⟩ := t'; exact (g m'.mem).cut
    have l := (by decide : ∀ c ∈ sfCuts, c < 1000 ∧ Sf.ph c ≤ 26) c hc
    have t' : (X'.f m.reg).To h c { w.m 0 with mem := (f t).1.1.mem } := t'.oth fun y d => by
      obtain ⟨i, hi, b⟩ := Classical.not_not.mp d
      refine (j.mem fun n => ?_).symm
      have q := fQ i (by omega)
      have b : Bw ((X'.f fun _ => 0).w i) y := b
      unfold Bw at b; unfold Q at n; omega
    rw [← j.alone] at t'
    obtain ⟨k, m', q', g⟩ := t'
    obtain ⟨e, o⟩ := quiet_f q'
    have g := g m'.mem; rw [_root_.A64proof.A.lay_self] at g
    obtain ⟨R, H, -⟩ := g
    have hP : (X'.f m.reg).P = 0x400404 + 4 * 3080 := congrArg (· + 4 * 3080) spC.2.1
    have pc := ne_pc H.pc (by rw [hP]; omega)
    rw [hP, e] at pc
    by_cases a : t + k ≤ 403
    · rw [f_b a, pc_b a] at pc
      have := (wdT.2.2 _ a).2; omega
    · have o := o (403 - t) (by omega)
      rw [show t + (403 - t) = 403 by omega, f_b (Nat.le_refl _), tc403] at o
      refine o _ List.mem_cons_self 0 (by decide) ?_
      rintro ⟨i, hi, b⟩
      exact far_f i (by omega) b
/-- **It goes from one thing to the next.** -/
theorem J.turn (j : J t w x) (N : Nx Zr 0 x w y w) (T : Tour L 0 κ0 y w) : J t w y := by
  obtain ⟨oth, sl⟩ := j.oth' N
  have pr := j.prog N
  have gt := Nb_gt
  rcases N.p with ⟨e, e'⟩ | ⟨-, tu⟩
  · exact ⟨j.m, oth, ⟨sl, j.sl.2⟩, by rw [e]; exact j.bd, fun n => by
      obtain ⟨a, b⟩ := j.inn (by rw [← e]; exact n)
      exact ⟨a.go N e, e'.trans b⟩, pr, fun h l => e'.trans (j.h0 (e.symm.trans h) l), fun h l => by rw [e']; exact j.hN (e.symm.trans h) l⟩
  · have b := j.bd
    by_cases c : x.p = .prog
    · -- it calls
      have a0 := act_0 w
      rw [j.m.pc] at a0
      have h0 := j.h0 c
      rw [c] at tu b
      have b : t ≤ 1 ∨ Nb ≤ t := b
      generalize hp : y.p = p at tu; generalize hH : y.H = H at tu; generalize x.H = H' at tu h0
      cases tu with
      | call q =>
        rw [a0] at q
        split at q
        case isFalse => cases q
        rename_i pc
        cases q
        obtain rfl := (pcf b).mp pc
        refine ⟨j.m, oth, ⟨sl, j.sl.2⟩, by rw [hp]; exact ⟨Nat.le_refl _, by decide⟩, fun _ => ⟨?_, hH.trans (h0 (Nat.le_refl _))⟩, pr, fun h => ?_, fun h => ?_⟩
        · unfold In; rw [hp]
          have e : w.m 0 = w0.m 0 := (j.m.e (.inl (Nat.le_refl _))).trans f_1
          exact ⟨⟨rfl, e⟩, fun z _ => congrArg (fun m : A => m.mem z) e⟩
        · rw [hp] at h; cases h
        · rw [hp] at h; cases h
    · obtain ⟨I, h0⟩ := j.inn c
      rcases I.nx N T (fun _ X m0 ρ hp => ⟨rfl, fun v hv => by
          have q := I; unfold In at q; rw [hp] at q
          obtain ⟨⟨-, rfl⟩, -⟩ := q
          exact (gb0 hv).2⟩) with ⟨I', e⟩ | ⟨⟨hp, -⟩, -⟩
      · refine ⟨j.m, oth, ⟨sl, j.sl.2⟩, ?_, fun _ => ⟨I', e.trans h0⟩, pr, fun h => absurd h I'.np, fun h => absurd h I'.np⟩
        have np := I'.np
        have gv := fun q => no_give (t := t) T I' j.m q
        generalize y.p = p at tu np gv ⊢; generalize y.H = H at tu; generalize x.H = H' at tu; generalize x.p = p' at tu b c
        cases tu with
        | call => exact absurd rfl c
        | look => exact b
        | back => exact b
        | wants => exact ⟨b.1, by have := b.2; omega⟩
        | flag => exact ⟨b.1, by have := b.2; omega⟩
        | coll => exact ⟨rfl, b.1, by have := b.2; omega⟩
        | give => exact ⟨b.1, Nat.lt_of_not_le fun q => gv q, b.2.2⟩
        | out => exact b
        | home | none => exact absurd rfl np
      · -- it is back
        have hist := T.hist
        have at0 := f_lt (t := t)
        rw [hp] at tu
        have I := I
        unfold In at I
        rw [h0] at tu
        generalize hH : y.H = H at tu hist; generalize x.p = p' at tu b I
        have m0 := j.m
        cases tu with
        | none =>
          obtain ⟨⟨rfl, rfl⟩, -⟩ := I
          obtain ⟨-, -, pc, -⟩ := hist _ (List.mem_singleton.mpr rfl)
          have b : 1 ≤ t ∧ t ≤ 53 := b
          exact absurd (m0.pc.symm.trans (pc.trans pcP.2.2.1)) (at0 (by omega))
        | home =>
          obtain ⟨⟨rfl, rfl⟩, -, kn, -⟩ := I
          obtain ⟨d, -, -, pc, -⟩ := hist _ (List.mem_singleton.mpr rfl)
          obtain ⟨rfl, b⟩ := b
          have tN : t = Nb := Classical.byContradiction fun n => at0 (by omega) (m0.pc.symm.trans (pc.trans (m5pc kn d)))
          exact ⟨j.m, oth, ⟨sl, j.sl.2⟩, by rw [hp]; exact .inr (by omega), fun n => absurd hp n, pr, fun _ l => by omega, fun _ _ => ⟨_, _, _, _, _, hH, kn⟩⟩

/-- **It makes a step.** -/
theorem J.go0 (j : J t w x) (N : Nx Zr 0 x w y w') (T : Tour L 0 κ0 y w') (e : y.p = x.p ∧ y.H = x.H) (em : Mch (t + 1) w') : J (t + 1) w' y := by
  obtain ⟨oth, sl⟩ := j.oth' N
  have gt := Nb_gt
  have st : read64 w'.mem (L.ad (.st 1)) = 2 := by
    have q := (T.all.is 1 (by decide)).st (by decide); rw [sl] at q; exact q
  have b := j.bd
  have I' : x.p ≠ .prog → In L env X' (w0.m 0) w' y := fun n => (j.inn n).1.go N e.1
  obtain ⟨p54, p118, p403⟩ := pc54
  have f54 := f_b (show 54 ≤ 403 by decide)
  have f118 := f_b (show 118 ≤ 403 by decide)
  have f403 := f_b (show 403 ≤ 403 by decide)
  have pg : x.p = .prog → t = 0 ∨ Nb ≤ t := fun c => by
    rw [c] at b
    rcases b with b | b
    · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · exact .inl rfl
      · refine absurd ?_ (N.act rfl c (e.1.trans c) (j.pr c) X')
        rw [act_0, j.m.pc]; exact ite_eq_left ((pcf (.inl (Nat.le_refl _))).mpr rfl)
    · exact .inr b
  refine ⟨em, oth, ⟨sl, st⟩, ?_, fun n => ⟨I' (by rw [← e.1]; exact n), e.2.trans (j.inn (by rw [← e.1]; exact n)).2⟩, j.prog N, fun h l => e.2.trans (j.h0 (e.1.symm.trans h) (by omega)), fun h l => by
    rw [e.2]; exact j.hN (e.1.symm.trans h) ((pg (e.1.symm.trans h)).resolve_left (by omega))⟩
  rw [← e.1] at b pg I'
  have a54 : t = 53 → (w'.m 0).pc = 0x401A28 := by rintro rfl; rw [em.pc, f54]; exact p54
  have a118 : t = 117 → (w'.m 0).pc = 0x401B8C := by rintro rfl; rw [em.pc, f118]; exact p118
  have a403 : t = 402 → (w'.m 0).pc = 0x401CCC ∧ mtouch code 0x400000 (w'.m 0) = [(0x23013088, 8)] := by rintro rfl; rw [em.pc, em.mt, f403]; exact ⟨p403, tc403⟩
  have aN : t = Nb → (w'.m 0).pc = 0x400004 := by rintro rfl; rw [em.pc]; exact (f_gt (Nat.lt_succ_self _)).1
  have n54 := fun I q => no54 T I (a54 q)
  have n118 := fun I q => no118 T I (a118 q)
  have n403 := fun I q => no403 T I (a403 q).1 (a403 q).2
  have nN := fun I q => noN T I (aN q)
  generalize y.p = p at b pg I' n54 n118 n403 nN ⊢
  cases p with
  | prog =>
    rcases pg rfl with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)
  | p1 | look | p4 => exact ⟨by omega, Nat.lt_of_le_of_ne b.2 (n54 (I' nofun))⟩
  | p2 => exact ⟨by omega, Nat.lt_of_le_of_ne b.2 (n118 (I' nofun))⟩
  | flag => exact ⟨by omega, Nat.lt_of_le_of_ne b.2 (n403 (I' nofun))⟩
  | coll | give | p3 => exact ⟨b.1, by have := b.2.1; omega, Nat.lt_of_le_of_ne b.2.2 (nN (I' nofun))⟩

/-- **The second thread makes one**, or goes from one thing to the next. -/
theorem J.go1 (j : J t w x) (N : Nx Zr 1 x w y w') (T : Tour L 0 κ0 y w') (em : Mch t w') : J t w' y := by
  have e := N.p.resolve_right fun q => absurd q.1 (by decide)
  have mm : ∀ y, ¬ Q y → w'.mem y = w.mem y := fun y q => (em.mem q).trans (j.m.mem q).symm
  obtain ⟨r, eR⟩ := N.R
  have R0 : y.R 0 = x.R 0 := by rw [eR]; exact upt_ne (by decide)
  have oth : ∀ i, i < 16 → i ≠ 0 → ∃ g, y.R i = .prog g := fun i hi n => by
    by_cases c : i = 1
    · subst c
      obtain ⟨g, hr⟩ := j.oth 1 (by decide) (by decide)
      have t := N.nt (.inl (by decide))
      rw [hr] at t; exact nt_pr t
    · rw [eR, upt_ne c]; exact j.oth i hi n
  have st : read64 w'.mem (L.ad (.st 1)) = 2 := (rd_bytes (by decide +kernel) fun y hy => mm y (by unfold Bw at hy; have := st1_far; unfold Q; omega)).trans j.sl.2
  have sl : (y.s.th 1).pc = .asleep := by
    obtain ⟨g, hr⟩ := oth 1 (by decide) (by decide)
    have q := T.all.is 1 (by decide)
    rw [hr] at q
    obtain ⟨a, b, -⟩ := q
    have b : read64 w'.mem (L.ad (.st 1)) = _ := b
    rw [st] at b
    rcases a with a | a | a
    · rw [a] at b; exact absurd b (by decide)
    · exact a
    · rw [a] at b; exact absurd b (by decide)
  exact ⟨em, oth, ⟨sl, st⟩, by rw [e.1]; exact j.bd, fun n => by
      obtain ⟨a, b⟩ := j.inn (by rw [← e.1]; exact n)
      exact ⟨a.go N e.1, e.2.trans b⟩, fun h => by rw [R0]; exact j.pr (e.1.symm.trans h), fun h l => e.2.trans (j.h0 (e.1.symm.trans h) l), fun h l => by rw [e.2]; exact j.hN (e.1.symm.trans h) l⟩
end
end DemoCo
end A64proof
