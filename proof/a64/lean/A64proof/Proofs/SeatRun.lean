import A64proof.Proofs.SeatWay

/-!
# Another thread's run among the others

`Seat` asks for a list of events, and for what had been done when the thread is back from each.  Here that comes from a run (`Pth`) for a thread `c`, not the first one, that polls, finds the flag up, calls the collector and waits there.

* `Pth.In`: when it is in its program.  It is back from a call when it is at the end of the way back (`Pth.Hme`), and from a poll's load at once.
* `Pth.Usr`: **what is asked** of the thread's program and of the others; `Pth.Usr.ok`: so it is such a `Seat`.
* `Pth.Wat`: what is asked of the steps while it waits; `Pth.away`: **where it is all that time**.
* `Pth.returnsO`: **it returns what it would alone**; or it makes no more steps; or it is for ever in one call, and where; or in a trap.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-! ## Away and back -/
section
variable {Ev : Nat → Prop} {Hm : Nat → Nat → Prop} {i j b b' n : Nat}
/-- `b` is the first moment after `i` that is `Hm i`. -/
def Fst (Hm : Nat → Nat → Prop) (i b : Nat) : Prop := i < b ∧ Hm i b ∧ ∀ j, i < j → j < b → ¬ Hm i j
/-- In the program, if `Ev` are the steps that lead out of it and `Hm i` the moments at which it may come back from the one at `i`. -/
inductive Inn (Ev : Nat → Prop) (Hm : Nat → Nat → Prop) : Nat → Prop
  | zero : Inn Ev Hm 0
  | stay {m : Nat} : Inn Ev Hm m → ¬ Ev m → Inn Ev Hm (m + 1)
  | back {l m : Nat} : Inn Ev Hm l → Ev l → Fst Hm l m → Inn Ev Hm m
theorem Fst.eq (h : Fst Hm i b) (h' : Fst Hm i b') : b = b' := by
  rcases Nat.lt_trichotomy b b' with q | q | q
  · exact absurd h.2.1 (h'.2.2 _ h.1 q)
  · exact q
  · exact absurd h'.2.1 (h.2.2 _ h'.1 q)
/-- **It is in the program again only when it has come back.** -/
theorem Inn.again : ∀ {j i : Nat}, Inn Ev Hm j → i < j → Inn Ev Hm i → Ev i → ∃ b, b ≤ j ∧ Fst Hm i b := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro i h lt hi e
    cases h with
    | zero => omega
    | @stay j' h ne =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with q | rfl
      · obtain ⟨b, h1, h2⟩ := ih j' (by omega) h q hi e; exact ⟨b, by omega, h2⟩
      · exact absurd e ne
    | @back i' _ h e' f =>
      rcases Nat.lt_trichotomy i i' with q | rfl | q
      · obtain ⟨b, h1, h2⟩ := ih i' f.1 h q hi e; exact ⟨b, by have := f.1; omega, h2⟩
      · exact ⟨j, Nat.le_refl _, f⟩
      · obtain ⟨b, h1, h2⟩ := ih i lt hi q h e'
        have := f.eq h2; omega
open Classical in
/-- When it is back; the next moment, when it is not in the program, if never. -/
noncomputable def bkOf (Hm : Nat → Nat → Prop) (n : Nat) : Nat := if h : ∃ b, Fst Hm n b then Classical.choose h else n + 1
theorem bkOf_eq (h : Fst Hm n b) : bkOf Hm n = b := by
  have q : ∃ b, Fst Hm n b := ⟨b, h⟩
  unfold bkOf; rw [dite_eq_left q]; exact (Classical.choose_spec q).eq h
theorem Inn.gone (h : Inn Ev Hm i) (e : Ev i) (nb : ∀ b, ¬ Fst Hm i b) (lt : i < j) : ¬ Inn Ev Hm j := fun q => by
  obtain ⟨b, -, f⟩ := q.again lt h e; exact nb b f
theorem Inn.ret (h : Inn Ev Hm i) (e : Ev i) : (i < bkOf Hm i ∧ Inn Ev Hm (bkOf Hm i) ∧ ∀ j, i < j → j < bkOf Hm i → ¬ Inn Ev Hm j) ∨ ∀ j, i < j → ¬ Inn Ev Hm j := by
  by_cases c : ∃ b, Fst Hm i b
  · obtain ⟨b, f⟩ := c
    rw [bkOf_eq f]
    refine .inl ⟨f.1, .back h e f, fun j h1 h2 q => ?_⟩
    obtain ⟨b', h3, f'⟩ := q.again h1 h e
    have := f.eq f'; omega
  · exact .inr fun j lt => h.gone e (fun b f => c ⟨b, f⟩) lt
/-- If it is in the program at `bkOf`, then it is back there. -/
theorem Inn.fst (h : Inn Ev Hm i) (e : Ev i) (q : Inn Ev Hm (bkOf Hm i)) : Fst Hm i (bkOf Hm i) := by
  by_cases c : ∃ b, Fst Hm i b
  · obtain ⟨b, f⟩ := c; rw [bkOf_eq f]; exact f
  · have : bkOf Hm i = i + 1 := by unfold bkOf; rw [dite_eq_right c]
    rw [this] at q
    exact absurd q (h.gone e (fun b f => c ⟨b, f⟩) (Nat.lt_succ_self _))
/-- If it makes from `n` on no step in the program, then it makes none at all from some moment on, or an event is one from which it is never back. -/
theorem Inn.last {St : Nat → Prop} (he : ∀ i, Ev i → St i) (h : ∀ i, n ≤ i → St i → ¬ Inn Ev Hm i) : (∃ n, ∀ i, n ≤ i → ¬ St i) ∨ ∃ i, Inn Ev Hm i ∧ Ev i ∧ ∀ b, ¬ Fst Hm i b := by
  by_cases c : ∃ m, n ≤ m ∧ Inn Ev Hm m
  · obtain ⟨m, h1, h2⟩ := c
    left
    have all : ∀ d, Inn Ev Hm (m + d) := fun d => by
      induction d with
      | zero => exact h2
      | succ d ih => exact .stay ih fun e => h (m + d) (Nat.le_trans h1 (Nat.le_add_right _ _)) (he _ e) ih
    exact ⟨m, fun i hi s => h i (by omega) s (by obtain ⟨d, rfl⟩ : ∃ d, i = m + d := ⟨i - m, by omega⟩; exact all d)⟩
  · right
    have top : ∀ d, d ≤ n → (∀ i, n - d ≤ i → ¬ Inn Ev Hm i) → ∃ i, Inn Ev Hm i ∧ ∀ j, i < j → ¬ Inn Ev Hm j := fun d => by
      induction d with
      | zero =>
        intro _ q
        exact Nat.rec (motive := fun n => (∀ i, n ≤ i → ¬ Inn Ev Hm i) → ∃ i, Inn Ev Hm i ∧ ∀ j, i < j → ¬ Inn Ev Hm j) (fun q => absurd .zero (q 0 (Nat.le_refl _)))
          (fun m ih q => by
            by_cases c : Inn Ev Hm m
            · exact ⟨m, c, fun j hj => q j hj⟩
            · exact ih fun i hi => by
                rcases Nat.lt_or_eq_of_le hi with h | rfl
                · exact q i h
                · exact c) n q
      | succ d ih => exact fun h1 q => ih (by omega) fun i hi => q i (by omega)
    obtain ⟨i, h1, h2⟩ := top 0 (Nat.zero_le _) fun i hi q => c ⟨i, hi, q⟩
    have e : Ev i := Classical.byContradiction fun ne => h2 _ (Nat.lt_succ_self _) (.stay h1 ne)
    exact ⟨i, h1, e, fun b f => h2 b f.1 (.back h1 e f)⟩
end

/-! ## The thread -/
section
variable {L : Wl} {c0 : Nat} {κ : Nat → Ans} {Z : Su} {r : Nat → Ws} {k : Nat → Nat} {c : Nat} {W : Nat → Nat → Prop} {E : Env} {a : UInt64} {code' : List UInt32} {n : Nat}

/-- **A step that is an instruction of the thread's own**, and no LDAXR, STLXR or CLREX. -/
theorem Ws.Own.ins {w w' : Ws} {i : I} (o : w.Own κ L c w') (h : insAt L.code L.base (w.m c) = some i) (nx : isEx i = false) (nc : fetch L.code L.base (w.m c).pc.toNat ≠ some wClrex) : w'.m c = exec i (w.m c) := by
  obtain ⟨y, so, rfl⟩ := o
  have st := OwnX.stepK so (fun j hj => by rw [show insAt L.code L.base (w.m c) = some j from hj] at h; cases h; exact nx) nc
  have st : stepK κ L.code L.base (w.m c, w.lg c) = some y.1 := st
  rw [stepK_m (mstep_ins h)] at st
  exact Ws.put_eq.1.trans (by rw [← Option.some.inj st])

/-- How a poll loads the flag, by LDUR. -/
def ldW : UInt32 := eLdur 2 16 16 0
theorem ldW_dec : decode ldW.toNat = some (.ldur 2 16 16 0) := by decide

namespace Pth
variable (P : Pth L c0 κ Z r k) (c : Nat) (cl : Nat → Cll) (code' : List UInt32) (E : Env) (a : UInt64)

/-- Before step `n` it is at a word that the code it is said to run has not. -/
def Blk (_ : Pth L c0 κ Z r k) (n : Nat) : Prop := ∃ i, ((r n).m c).pc.toNat = L.base + 4 * i ∧ code'[i]? = some 0
/-- It goes with step `n` into something that is one step for it. -/
def Evt (n : Nat) : Prop := k n = c ∧ (((r n).m c).pc = a ∨ P.Blk c code' n)
/-- That is a poll's load. -/
def Plk (_ : Pth L c0 κ Z r k) (n : Nat) : Prop := ((r n).m c).pc ≠ a ∧ ∃ i, ((r n).m c).pc.toNat = L.base + 4 * i ∧ [0, eSubsImm 31 16 0] <+: code'.drop i
/-- **Before step `n` it is back from the call that it made with step `i`**, `cl i` being what that is about: at the end of the way back, its words having become what `ρ` says. -/
def Hme (i n : Nat) (ρ : UInt64 → UInt64) : Prop := ∃ M r' l, (Wt.p4 M r' l).Is L c0 κ (cl i) c E ((r (i + 1)).m c) ρ (P.Y n) (r n) ∧ Done (cl i).D ((cl i).C.Q3 M r' l) ((r n).m c, (r n).lg c) ∧ Fxs E L.base ρ
/-- It may be back: from a call so, from a poll's load with the next step; from a trap nothing is said. -/
def Hm (i n : Nat) : Prop := (((r i).m c).pc = a ∧ ∃ ρ, P.Hme c cl E i n ρ) ∨ (P.Plk c code' a i ∧ n = i + 1)
/-- **It is in its program** before step `n`. -/
def In (n : Nat) : Prop := Inn (P.Evt c code' a) (P.Hm c cl code' E a) n

open Classical in
/-- What an event did. -/
noncomputable def gO (n : Nat) : Gc :=
  let b := bkOf (P.Hm c cl code' E a) n
  if ((r n).m c).pc = a then (if h : ∃ ρ, P.Hme c cl E n b ρ then { gcT ((r b).m c) (Classical.choose h) with stp := True, tr := False } else {})
  else if P.Plk c code' a n then { lk := some (((r (n + 1)).m c).reg 16), n1 := (r (n + 1)).mem } else {}
open Classical in
/-- **The thread's run as a `Seat`.** -/
noncomputable def seat : Seat where
  c := c
  P := P.In c cl code' E a
  S := fun n => P.In c cl code' E a n ∧ P.Evt c code' a n
  bk := bkOf (P.Hm c cl code' E a)
  g := P.gO c cl code' E a
  e := fun n => if ((r n).m c).pc = a then 1 else 0

/-- **What is asked of thread `c`'s program, and of the others while it runs.**  `code'` is the code that it is said to run: with no step at the collector's first word, and blank at the loads of the polls and at the first words of the traps.  `W h` are the bytes that others may write after `h` events. -/
structure Usr (W : Nat → Nat → Prop) : Prop where
  env : E.Ok
  sub : ∀ {κ : Nat → Ans} {x y : A64proof.A × List KEv}, A64proof.stepK κ code' L.base x = some y → A64proof.stepK κ L.code L.base x = some y
  no : ∀ {κ : Nat → Ans} {x : A64proof.A × List KEv}, x.1.pc = a → A64proof.stepK κ code' L.base x = none
  /-- the collector is at `a` -/
  tr : fetch L.code L.base a.toNat = some trampW
  /-- its steps look at none of the others' bytes, and those write no others -/
  off : ∀ n, k n = c → P.In c cl code' E a n → ¬ P.Evt c code' a n → Off (W ((P.seat c cl code' E a).ix n)) (tch L.code L.base ((r n).m c))
  oth : ∀ n, k n ≠ c → P.In c cl code' E a n → ∀ z, ¬ W ((P.seat c cl code' E a).ix n) z → (r (n + 1)).mem z = (r n).mem z
  /-- it has no LDAXR, STLXR or CLREX but in the events, and makes no thread -/
  ex : ∀ n, k n = c → P.In c cl code' E a n → ¬ P.Evt c code' a n → ∀ i, insAt L.code L.base ((r n).m c) = some i → isEx i = false
  clr : ∀ n, k n = c → P.In c cl code' E a n → ¬ P.Evt c code' a n → fetch L.code L.base ((r n).m c).pc.toNat ≠ some wClrex
  svc : ∀ n, k n = c → P.In c cl code' E a n → ¬ P.Evt c code' a n → fetch L.code L.base ((r n).m c).pc.toNat = some wSvc → nrOkA (((r n).m c).reg 8) = true
  /-- at a poll's load the real code has the load; and what others may write before it they may after it -/
  ld : ∀ n, P.In c cl code' E a n → k n = c → P.Plk c code' a n → fetch L.code L.base ((r n).m c).pc.toNat = some ldW ∧ ∀ z, W ((P.seat c cl code' E a).ix n) z → W ((P.seat c cl code' E a).ix (n + 1)) z
  /-- a call is one as `cl` says; its stack and the words that templates read are not the others' to write -/
  cll : ∀ n, P.In c cl code' E a n → k n = c → ((r n).m c).pc = a → (cl n).OkO L c ∧ (cl n).OkV c E ∧ (cl n).HereO c ((r (n + 1)).m c) ∧ ∀ y, Vs E ((cl n).C.sp + 304) y → ¬ W ((P.seat c cl code' E a).ix n) y

variable {P c cl code' E a}

theorem Plk.blk (h : P.Plk c code' a n) : P.Blk c code' n := by
  obtain ⟨-, i, e, t, et⟩ := h
  have := congrArg (·[0]?) et
  simp only [List.cons_append, List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at this
  exact ⟨i, e, this.symm⟩
/-- From a poll's load it is back with the next step. -/
theorem Plk.fst (h : P.Plk c code' a n) : Fst (P.Hm c cl code' E a) n (n + 1) := ⟨Nat.lt_succ_self _, .inr ⟨h, rfl⟩, fun j h1 h2 => by omega⟩
/-- And from a call at the first moment at which it is at the end of the way back. -/
theorem Hme.of (pc : ((r n).m c).pc = a) {b : Nat} (f : Fst (P.Hm c cl code' E a) n b) : ∃ ρ, P.Hme c cl E n b ρ := by
  rcases f.2.1 with h | h
  · exact h.2
  · exact absurd pc h.1.1

open Classical in
theorem gO_call (pc : ((r n).m c).pc = a) {b : Nat} (f : Fst (P.Hm c cl code' E a) n b) : ∃ ρ, P.Hme c cl E n b ρ ∧ P.gO c cl code' E a n = { gcT ((r b).m c) ρ with stp := True, tr := False } := by
  have h := Hme.of pc f
  refine ⟨Classical.choose h, Classical.choose_spec h, ?_⟩
  unfold gO; rw [bkOf_eq f]; dsimp only; rw [ite_eq_left pc, dite_eq_left h]
open Classical in
theorem gO_look (h : P.Plk c code' a n) : P.gO c cl code' E a n = { lk := some (((r (n + 1)).m c).reg 16), n1 := (r (n + 1)).mem } := by
  unfold gO; dsimp only; rw [ite_eq_right h.1, ite_eq_left h]
open Classical in
theorem gO_cases (n : Nat) : (∃ ρ, P.Hme c cl E n (bkOf (P.Hm c cl code' E a) n) ρ ∧ P.gO c cl code' E a n = { gcT ((r (bkOf (P.Hm c cl code' E a) n)).m c) ρ with stp := True, tr := False }) ∨
    (P.Plk c code' a n ∧ P.gO c cl code' E a n = { lk := some (((r (n + 1)).m c).reg 16), n1 := (r (n + 1)).mem }) ∨ P.gO c cl code' E a n = {} := by
  unfold gO; dsimp only
  by_cases pc : ((r n).m c).pc = a
  · rw [ite_eq_left pc]
    by_cases h : ∃ ρ, P.Hme c cl E n (bkOf (P.Hm c cl code' E a) n) ρ
    · rw [dite_eq_left h]; exact .inl ⟨_, Classical.choose_spec h, rfl⟩
    · rw [dite_eq_right h]; exact .inr (.inr rfl)
  · rw [ite_eq_right pc]
    by_cases h : P.Plk c code' a n
    · rw [ite_eq_left h]; exact .inr (.inl ⟨h, rfl⟩)
    · rw [ite_eq_right h]; exact .inr (.inr rfl)

/-- At the collector's first word it goes to word 1278. -/
theorem Usr.tramp (U : P.Usr c cl code' E a W) (k0 : k n = c) (pc : ((r n).m c).pc = a) : (r (n + 1)).m c = { (r n).m c with pc := P1 a } := by
  have o := P.o n; rw [k0] at o
  rw [o.ins (i := .b 1279) (by unfold insAt; rw [pc, U.tr]; exact tramp_dec) rfl (by rw [pc, U.tr]; decide)]
  show ({ (r n).m c with pc := ((r n).m c).pc + UInt64.ofInt (4 * 1279) } : A64proof.A) = _
  rw [pc, show a + UInt64.ofInt (4 * 1279) = P1 a from ?_]
  apply UInt64.toNat_inj.mp
  unfold P1; rw [UInt64.toNat_add, UInt64.toNat_ofNat', show (UInt64.ofInt (4 * 1279)).toNat = 5116 by decide]

open Classical in
/-- **So it is a `Seat`.** -/
theorem Usr.ok (U : P.Usr c cl code' E a W) : (P.seat c cl code' E a).Ok L κ r k code' W E a where
  o := P.o
  sub := U.sub
  no := U.no
  stay := fun n h ns => .stay h fun e => ns ⟨h, e⟩
  ev := fun n s => ⟨s.2.1, s.1⟩
  at_ := fun n k0 h => ⟨fun s => s.2.2, fun q => ⟨h, k0, q⟩⟩
  off := fun n k0 h ns => U.off n k0 h fun e => ns ⟨h, e⟩
  oth := U.oth
  ex := fun n k0 h ns => U.ex n k0 h fun e => ns ⟨h, e⟩
  clr := fun n k0 h ns => U.clr n k0 h fun e => ns ⟨h, e⟩
  svc := fun n k0 h ns => U.svc n k0 h fun e => ns ⟨h, e⟩
  back := fun n s => s.1.ret s.2
  call := fun n s p m gg hm M va tp at_ => by
    have pc : ((r n).m c).pc = a := (congrArg (·.pc) hm).trans at_.pc
    obtain ⟨ρ, ⟨M', r', l', A, d, fx⟩, e⟩ := gO_call pc (s.1.fst s.2 p)
    refine ⟨ite_eq_left pc, fun l => ?_⟩
    obtain ⟨oO, oV, h0, vs⟩ := U.cll n s.1 s.2.1 pc
    have hm' : (r (n + 1)).m c = ({ m with pc := P1 a } : A64proof.A).lay (W ((P.seat c cl code' E a).ix n)) gg := by rw [U.tramp s.2.1 pc]; exact congrArg (fun m : A64proof.A => { m with pc := P1 a }) hm
    have D := did_wait (l := l) U.env oO oV hm' h0 (Wt.home h0 A d) fx vs
    show (P.gO c cl code' E a n).Did E m l _ _
    rw [e]
    exact ⟨D.pc, D.tq, ⟨D.seen.reg, D.seen.sp, D.seen.mem⟩, D.log⟩
  trap := fun n s p m gg hm out at_ tr => by
    have tr : (P.gO c cl code' E a n).tr := tr
    rcases P.gO_cases (c := c) (cl := cl) (code' := code') (E := E) (a := a) n with ⟨ρ, -, e⟩ | ⟨-, e⟩ | e <;> rw [e] at tr <;> exact tr.elim
  wake := fun n s p m gg hm at_ tr => by
    have tr : (P.gO c cl code' E a n).tm := tr
    rcases P.gO_cases (c := c) (cl := cl) (code' := code') (E := E) (a := a) n with ⟨ρ, -, e⟩ | ⟨-, e⟩ | e <;> rw [e] at tr <;> exact tr.elim
  look := fun n s p m gg hm at_ v lk => by
    have hm : (r n).m c = m.lay (W ((P.seat c cl code' E a).ix n)) gg := hm
    have lk : (P.gO c cl code' E a n).lk = some v := lk
    rcases P.gO_cases (c := c) (cl := cl) (code' := code') (E := E) (a := a) n with ⟨ρ, -, e⟩ | ⟨h, e⟩ | e <;> rw [e] at lk
    · cases lk
    · obtain rfl := Option.some.inj lk
      have b : (P.seat c cl code' E a).bk n = n + 1 := bkOf_eq h.fst
      rw [b]
      obtain ⟨f, mo⟩ := U.ld n s.1 s.2.1 h
      have o := P.o n; rw [s.2.1] at o
      have q := o.ins (i := .ldur 2 16 16 0) (by unfold insAt; rw [f]; exact ldW_dec) rfl (by rw [f]; decide)
      have q : (r (n + 1)).m c = ((r n).m c).looked (((r (n + 1)).m c).reg 16) := by
        rw [q]; unfold exec A.wz A.looked; dsimp only; rw [ite_eq_right (by decide)]
        congr 1
      refine ⟨ite_eq_right h.1, (r n).mem, ?_⟩
      show (r (n + 1)).m c = _
      have h1 : ∀ v, ((r n).m c).looked v = (m.looked v).lay (W ((P.seat c cl code' E a).ix (n + 1))) (r n).mem := fun v => by
        have e1 : ∀ z, ((r n).m c).mem z = A64proof.lay (W ((P.seat c cl code' E a).ix (n + 1))) (r n).mem m.mem z := fun z => by
          by_cases w : W ((P.seat c cl code' E a).ix (n + 1)) z
          · rw [lay_in w]; rfl
          · rw [lay_out w, hm]; exact lay_out fun q => w (mo z q)
        have e2 : ((r n).m c).looked v = { (m.looked v) with mem := ((r n).m c).mem } := by rw [hm]; rfl
        rw [e2, funext e1]; rfl
      exact q.trans (h1 _)
    · cases lk

/-- The events leave addresses alone. -/
theorem seat_fix (n : Nat) (w : UInt64) (hw : (E.lo ≤ w.toNat ∧ w.toNat ≤ E.hi) ∨ ∃ b, w.toNat = L.base + 4 * b) : ((P.seat c cl code' E a).g n).ρ w = w := by
  show (P.gO c cl code' E a n).ρ w = w
  rcases P.gO_cases (c := c) (cl := cl) (code' := code') (E := E) (a := a) n with ⟨ρ, ⟨-, -, -, -, -, fx⟩, e⟩ | ⟨-, e⟩ | e <;> rw [e]
  · exact fx w hw
  · rfl
  · rfl

/-! ## Where it is while it waits -/

/-- Before step `n` it is in the call that it made with step `i`. -/
def Wtg (P : Pth L c0 κ Z r k) (c : Nat) (cl : Nat → Cll) (code' : List UInt32) (E : Env) (a : UInt64) (i n : Nat) : Prop :=
  (P.In c cl code' E a i ∧ k i = c ∧ ((r i).m c).pc = a) ∧ i < n ∧ ∀ j, i < j → j < n → ¬ P.Hm c cl code' E a i j

/-- **What is asked of the steps while it waits**, and of what the thread is about to do. -/
structure Wat (P : Pth L c0 κ Z r k) (c : Nat) (cl : Nat → Cll) (code' : List UInt32) (E : Env) (a : UInt64) : Prop where
  ok : L.Ok
  hκ : ∀ j M, (κ j).put M = M
  start : (∃ g, (P.X 0).R c = .prog g) ∧ ((P.X 0).s.th c).pc = .run
  /-- in its program it makes steps of its own, but at the traps -/
  on : ∀ n, k n = c → P.In c cl code' E a n → (((r n).m c).pc = a ∨ ¬ P.Blk c code' n ∨ P.Plk c code' a n) → Z.act (r n) c = .on
  /-- in a call it looks at the flag at the end of the first piece, and there only -/
  aks : ∀ i n y ρ (wt : Wt), P.Wtg c cl code' E a i n → k n = c → P.Bt n y → wt.Is L c0 κ (cl i) c E ((r (i + 1)).m c) ρ y (r n) → wt.Aks L (cl i) c E Z ((r (i + 1)).m c) y (r n)
  /-- a collection by the first thread meanwhile sees its stack -/
  sees : ∀ i n y X0 m0 r' g m1 n' l, P.Wtg c cl code' E a i n → P.Bt n y → y.p = .coll X0 m0 r' g m1 n' l → g.Sees (cl i) c E L X0 r' m1
  /-- and while none is on the others write only what is theirs -/
  oth : ∀ i n, P.Wtg c cl code' E a i n → k n ≠ c → (P.Y n).p.Fr → ∀ z, ¬ (cl i).D z → (r (n + 1)).mem z = (r n).mem z
end Pth

/-- It runs, in its program. -/
def Tst.Pc (x : Tst) (c : Nat) : Prop := (∃ g, x.R c = .prog g) ∧ (x.s.th c).pc = .run

section
variable {w w' : Ws} {j : Nat} {x y z : Tst} {X : Cll} {m0 : A64proof.A} {ρ : UInt64 → UInt64} {wt : Wt}
theorem Nx.keep (N : Nx Z j y w x w') (n0 : c ≠ 0) (on : j = c → Z.act w c = .on) (h : y.Pc c) : x.Pc c := by
  obtain ⟨⟨g, hr⟩, hp⟩ := h
  by_cases hj : j = c
  · subst hj
    have nt := N.nt (.inl n0)
    have ot := N.ot n0
    rw [hr, on rfl] at nt
    rw [hr] at ot
    have e : x.R j = .prog g := by
      generalize x.R j = rx at nt
      cases nt with
      | to t => exact t
      | «fin» np => exact absurd trivial np
      | enter e | leave e | look e => cases e
    exact ⟨⟨g, e⟩, ((ot.1 trivial).1 (by rw [e]; trivial)).2.trans hp⟩
  · obtain ⟨r', e⟩ := N.R
    exact ⟨⟨g, by rw [e, upt_ne (Ne.symm hj)]; exact hr⟩, (N.pc c (Ne.symm hj)).trans hp⟩
theorem Tns.keep (T : Tns L c0 κ Z j w w' y z) (n0 : c ≠ 0) (on : j = c → Z.act w c = .on) (h : y.Pc c) : z.Pc c := by
  induction T with
  | nil => exact h
  | cons _ N _ _ ih => exact ih (N.keep n0 on h)
/-- `Wt.turn`, any number of times. -/
theorem Wt.tns (o : X.OkO L c) (v : X.OkV c E) (T : Tns L c0 κ Z j w w' x z) : ∀ {ρ : UInt64 → UInt64} {wt : Wt}, wt.Is L c0 κ X c E m0 ρ x w → Fxs E L.base ρ → Tour L c0 κ x w →
    (∀ y ρ (wt : Wt), Tns L c0 κ Z j w w' x y → Tns L c0 κ Z j w w' y z → j = c → wt.Is L c0 κ X c E m0 ρ y w → wt.Aks L X c E Z m0 y w) →
    (∀ y X0 m0' r g m1 n l, Tns L c0 κ Z j w w' x y → Tns L c0 κ Z j w w' y z → y.p = .coll X0 m0' r g m1 n l → g.Sees X c E L X0 r m1) → ∃ ρ' wt', Wt.Is L c0 κ X c E m0 ρ' z w wt' ∧ Fxs E L.base ρ' := by
  induction T with
  | nil => exact fun A fx _ _ _ => ⟨_, _, A, fx⟩
  | cons aq N B T ih =>
    intro ρ wt A fx Tx q s
    obtain ⟨ρ', wt', A', fx'⟩ := Wt.turn o v A fx Tx B N (fun e => q _ _ _ .nil (.cons aq N B T) e A) aq fun X0 m0' r g m1 n l e => s _ X0 m0' r g m1 n l .nil (.cons aq N B T) e
    exact ih A' fx' B (fun y ρ wt T1 T2 => q y ρ wt (.cons aq N B T1) T2) fun y X0 m0' r g m1 n l T1 T2 => s y X0 m0' r g m1 n l (.cons aq N B T1) T2
end

namespace Pth
variable {P : Pth L c0 κ Z r k} {cl : Nat → Cll} {i : Nat}
/-- From its program, at a step that is none into a trap, it goes on running. -/
theorem Wat.next (A : P.Wat c cl code' E a) (n0 : c ≠ 0) (h : P.In c cl code' E a n) (q : k n = c → (((r n).m c).pc = a ∨ ¬ P.Blk c code' n ∨ P.Plk c code' a n)) {y : Tst} (b : P.Bt n y) (hy : y.Pc c) : (P.X (n + 1)).Pc c :=
  have on := fun e => A.on n e h (q e)
  (P.go n).keep n0 on (b.2.keep n0 on hy)
/-- **In its program it runs.** -/
theorem Wat.inn (A : P.Wat c cl code' E a) (n0 : c ≠ 0) (h : P.In c cl code' E a n) : ∃ y, P.Bt n y ∧ y.Pc c := by
  induction h with
  | zero => exact ⟨_, ⟨.nil, P.tn 0⟩, A.start⟩
  | @stay m h ne ih =>
    obtain ⟨y, b, hy⟩ := ih
    exact ⟨_, ⟨.nil, P.tn _⟩, A.next n0 h (fun e => .inr (.inl fun q => ne ⟨e, .inr q⟩)) b hy⟩
  | @back l m h e f ih =>
    rcases f.2.1 with ⟨-, ρ, M, r', l', S, -⟩ | ⟨q, rfl⟩
    · exact ⟨_, ⟨P.tn _, .nil⟩, S.1.pr, S.1.run⟩
    · obtain ⟨y, b, hy⟩ := ih
      exact ⟨_, ⟨.nil, P.tn _⟩, A.next n0 h (fun _ => .inr (.inr q)) b hy⟩

/-- **While it is in a call it is in one of the places that are known**, whatever the others do: on its way to the flag, looking at it or parked, on its way back; or it goes on to a collection of its own.  And its words have become what `ρ` says. -/
theorem away (U : P.Usr c cl code' E a W) (A : P.Wat c cl code' E a) : ∀ {n : Nat}, P.Wtg c cl code' E a i n → ∃ ρ wt, Wt.Is L c0 κ (cl i) c E ((r (i + 1)).m c) ρ (P.Y n) (r n) wt ∧ Fxs E L.base ρ := by
  have toY : ∀ {n ρ wt}, P.Wtg c cl code' E a i n → Wt.Is L c0 κ (cl i) c E ((r (i + 1)).m c) ρ (P.X n) (r n) wt → Fxs E L.base ρ → ∃ ρ wt, Wt.Is L c0 κ (cl i) c E ((r (i + 1)).m c) ρ (P.Y n) (r n) wt ∧ Fxs E L.base ρ := fun {n ρ wt} h I fx => by
    obtain ⟨oO, oV, -⟩ := U.cll i h.1.1 h.1.2.1 h.1.2.2
    exact Wt.tns oO oV (P.tn n) I fx (P.tX n) (fun y ρ wt T1 T2 e I => A.aks i n y ρ wt h e ⟨T1, T2⟩ I) fun y X0 m0 r' g m1 n' l T1 T2 e => A.sees i n y X0 m0 r' g m1 n' l h ⟨T1, T2⟩ e
  intro n h
  obtain ⟨d, rfl⟩ : ∃ d, n = i + 1 + d := ⟨n - (i + 1), by have := h.2.1; omega⟩
  induction d with
  | zero =>
    obtain ⟨oO, oV, h0, -⟩ := U.cll i h.1.1 h.1.2.1 h.1.2.2
    obtain ⟨y, b, hy⟩ := A.inn oO.c0 h.1.1
    obtain ⟨⟨g, hr⟩, hp⟩ := A.next oO.c0 h.1.1 (fun _ => .inl h.1.2.2) b hy
    exact toY h (Wt.start oO oV (P.tX (i + 1)) hr hp h0) .id
  | succ d ih =>
    have h' : P.Wtg c cl code' E a i (i + 1 + d) := ⟨h.1, Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_add_right _ _), fun j h1 h2 => h.2.2 j h1 (Nat.lt_succ_of_lt h2)⟩
    obtain ⟨ρ, wt, I, fx⟩ := ih h'
    obtain ⟨oO, oV, -⟩ := U.cll i h.1.1 h.1.2.1 h.1.2.2
    obtain ⟨ρ', wt', I', fx'⟩ := Wt.go A.ok A.hκ oO oV I fx (P.tY _) (P.tX _) (P.go _) (P.sp _) (P.o _) (fun e => A.aks i _ _ ρ wt h' e ⟨P.tn _, .nil⟩ I) (P.aY _)
      (fun X0 m0 r' g m1 n' l e => A.sees i _ _ X0 m0 r' g m1 n' l h' ⟨P.tn _, .nil⟩ e) (A.oth i _ h')
      fun M r' l e dn => h.2.2 (i + 1 + d) h'.2.1 (Nat.lt_succ_self _) (.inl ⟨h.1.2.2, ρ, M, r', l, by rw [← e]; exact I, dn, fx⟩)
    exact toY h I' fx'

variable {B : Prog} {ent obj : Nat → Nat} {adr : Nat → Nat → Nat} {cch : Nat → Nat → Cache} {f z hd : Nat} {F : Fn} {s t : Mvmproof.S} {up : List (Option UInt64)} {ce : Option UInt64} {Lh : List Hfr} {ws ws' : List Mvmproof.Ev}
  {K Kr : Nat → Bool} {gs : List Nat} {l0 : List KEv}

/-- **Where a thread is that does not come to the end of its program's run**: it makes no more steps at all; or it is for ever in the call that it made with step `i`; or it went with step `i` into a trap, of which nothing is said. -/
def Stays (P : Pth L c0 κ Z r k) (c : Nat) (cl : Nat → Cll) (code' : List UInt32) (E : Env) (a : UInt64) : Prop :=
  (∃ n, ∀ i, n ≤ i → k i ≠ c) ∨ (∃ i, ((r i).m c).pc = a ∧ ∀ n, i < n → ∃ ρ wt, Wt.Is L c0 κ (cl i) c E ((r (i + 1)).m c) ρ (P.Y n) (r n) wt ∧ Fxs E L.base ρ) ∨
    ∃ i, k i = c ∧ P.In c cl code' E a i ∧ P.Blk c code' i ∧ ¬ P.Plk c code' a i

theorem stays (U : P.Usr c cl code' E a W) (A : P.Wat c cl code' E a) (h : ∀ i, n ≤ i → k i = c → ¬ P.In c cl code' E a i) : P.Stays c cl code' E a := by
  rcases Inn.last (St := fun i => k i = c) (fun _ e => e.1) h with q | ⟨i, h1, e, nb⟩
  · exact .inl q
  by_cases pc : ((r i).m c).pc = a
  · refine .inr (.inl ⟨i, pc, fun n lt => away U A ⟨⟨h1, e.1, pc⟩, lt, fun j h1 h2 q => ?_⟩⟩)
    obtain ⟨b, hb, mn⟩ := least (p := fun j => i < j ∧ P.Hm c cl code' E a i j) ⟨h1, q⟩
    exact nb b ⟨hb.1, hb.2, fun j h1 h2 q => mn j h2 ⟨h1, q⟩⟩
  · exact .inr (.inr ⟨i, e.1, h1, e.2.resolve_left pc, fun q => nb _ q.fst⟩)

/-- **A compiled function's run in a thread that others stop**: what its bytecode's run returns it returns, however often it finds the flag up, calls the collector and waits while the first thread moves its words; or it is in one of the places of `Stays`. -/
theorem returnsO (U : P.Usr c cl code' E a W) (A : P.Wat c cl code' E a) (hP : Placed B code' L.base ent obj adr cch) (hf : B.fn f = some F)
    (h : Runs ((P.seat c cl code' E a).env r k κ E l0.length) B f 0 z (start s up ce hd hd ws) K (.ret t Kr ws' gs))
    (hp : B.pad f = none ∧ ((r 0).m c).pc.toNat = L.base + 4 * ent f ∨ ((r 0).m c).pc.toNat = L.base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce ((r 0).m c)) (hz : ((r 0).m c).sp.toNat = E.lo + z) (htp : ((r 0).m c).tp = tpOf ((P.seat c cl code' E a).env r k κ E l0.length) ws) (hW : Win E.fs Lh ((r 0).m c).mem) (hL : Lh.length = hd + 1)
    (hlog : LogOkA E.O ws l0) (h28 : ((r 0).m c).reg 28 = a) :
    (∃ n m l, Back ((P.seat c cl code' E a).env r k κ E l0.length) gs Lh t Kr ws' ((r 0).m c) m l ∧ (P.seat c cl code' E a).Run W r m n) ∨ P.Stays c cl code' E a :=
  (Seat.returns U.ok A.hκ (fun n _ => seat_fix n) .zero hP hf h hp hE hz htp hW hL hlog h28).imp id fun ⟨_, q⟩ => stays U A q
end Pth
end
end A64proof.Gcr
