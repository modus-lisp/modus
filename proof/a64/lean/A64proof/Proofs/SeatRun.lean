import A64proof.Proofs.SeatNap

/-!
# Another thread's run among the others

`Seat` asks for a list of events, and for what had been done when the thread is back from each.  Here that comes from a run (`Pth`) for a thread `c`, not the first one, that polls, finds the flag up, calls the collector and waits there, or finds no room and collects its own heap; or that makes blocking calls, and sleeps while others collect.

* `kno`: what its program knows of memory.  `Pth.In`: when it is in its program.  It is back from a call when it is at the end of the way back (`Pth.Hme`), from a trap when it is at the trap's end (`Pth.Hmt`), and from a poll's load at once.
* `Pth.Usr`: **what is asked** of the thread's program and of the others; `Pth.Usr.ok`: so it is such a `Seat`.
* `Pth.Wat`: what is asked of the steps while it waits or sleeps; `Pth.away`, `Pth.Wat.walk`: **where it is all that time**; `Pth.Wat.woke`: **what has become of its words** when it is out of a blocking call.
* `Pth.returnsO`: **it returns what it would alone**; or it makes no more steps; or it is for ever in one call, or one trap, and where.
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

/-! ## What the program knows of memory -/
section
open Classical in
/-- Memory as the program knows it; that, when the last event began; and which that was.  A step of its program does `st` to it; a load of the flag does nothing (`Lk`); from any other event it finds what is there, but where `Kp` says that it still has what it had. -/
noncomputable def kno (Ev I Lk : Nat → Prop) (Kp : Nat → Nat → Prop) (M : Nat → Nat → UInt8) (st : Nat → (Nat → UInt8) → Nat → UInt8) : Nat → (Nat → UInt8) × (Nat → UInt8) × Nat
  | 0 => (M 0, M 0, 0)
  | n + 1 => let q := kno Ev I Lk Kp M st n
    if I n then if Ev n then if Lk n then q else (A64proof.lay (Kp n) q.1 (M (n + 1)), q.1, n) else (st n q.1, q.2) else (A64proof.lay (Kp q.2.2) q.2.1 (M (n + 1)), q.2)
variable {Ev I Lk : Nat → Prop} {Kp : Nat → Nat → Prop} {M : Nat → Nat → UInt8} {st : Nat → (Nat → UInt8) → Nat → UInt8} {n : Nat}
open Classical in
theorem kno_own (h : I n) (e : ¬ Ev n) : kno Ev I Lk Kp M st (n + 1) = (st n (kno Ev I Lk Kp M st n).1, (kno Ev I Lk Kp M st n).2) := by
  show (if I n then _ else _) = _; rw [ite_eq_left h, ite_eq_right e]
open Classical in
theorem kno_lk (h : I n) (e : Ev n) (l : Lk n) : kno Ev I Lk Kp M st (n + 1) = kno Ev I Lk Kp M st n := by
  show (if I n then _ else _) = _; rw [ite_eq_left h, ite_eq_left e, ite_eq_left l]
open Classical in
theorem kno_off (h : ¬ I n) : kno Ev I Lk Kp M st (n + 1) = (A64proof.lay (Kp (kno Ev I Lk Kp M st n).2.2) (kno Ev I Lk Kp M st n).2.1 (M (n + 1)), (kno Ev I Lk Kp M st n).2) := by
  show (if I n then _ else _) = _; rw [ite_eq_right h]
open Classical in
theorem kno_bk (h : I n) (e : Ev n) (l : ¬ Lk n) : ∀ d, (∀ i, n < i → i < n + 1 + d → ¬ I i) →
    kno Ev I Lk Kp M st (n + 1 + d) = (A64proof.lay (Kp n) (kno Ev I Lk Kp M st n).1 (M (n + 1 + d)), (kno Ev I Lk Kp M st n).1, n)
  | 0, _ => by show (if I n then _ else _) = _; rw [ite_eq_left h, ite_eq_left e, ite_eq_right l]
  | d + 1, q => by
    have ih := kno_bk h e l d fun i h1 h2 => q i h1 (by omega)
    refine (kno_off (q (n + 1 + d) (by omega) (by omega))).trans ?_
    rw [ih]; rfl
end

/-! ## The thread -/
/-- Two beginnings of the same list. -/
theorem pfx1 {u v l : List UInt32} (h : u <+: l) (h' : v <+: l) (i : Nat) (hu : i < u.length) (hv : i < v.length) : u[i]? = v[i]? := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨t', e⟩ := h'
  have : (v ++ t')[i]? = (u ++ t)[i]? := congrArg (fun l : List UInt32 => l[i]?) e
  rw [List.getElem?_append_left hu, List.getElem?_append_left hv] at this
  exact this.symm
theorem trapT_ne : (trapT false)[4]? ≠ (trapT true)[4]? ∧ (trapT false)[1]? ≠ [0, eSubsImm 31 16 0][1]? ∧ (trapT true)[1]? ≠ [0, eSubsImm 31 16 0][1]? := by decide +kernel
theorem trapT_len (out : Bool) : 4 < (trapT out).length := by cases out <;> decide +kernel
/-- A machine is what its program knows, but for the bytes that are not as that knows them. -/
theorem lay_ne (m : A64proof.A) (V : Nat → UInt8) : m = ({ m with mem := V } : A64proof.A).lay (fun y => m.mem y ≠ V y) m.mem := by
  show m = ({ m with mem := A64proof.lay (fun y => m.mem y ≠ V y) m.mem V } : A64proof.A)
  rw [show A64proof.lay (fun y => m.mem y ≠ V y) m.mem V = m.mem from funext fun y => by
    by_cases q : m.mem y ≠ V y
    · exact lay_in (D := fun y => m.mem y ≠ V y) q
    · exact (lay_out (D := fun y => m.mem y ≠ V y) q).trans (Classical.not_not.mp q).symm]
section
variable {L : Wl} {c0 : Nat} {κ : Nat → Ans} {Z : Su} {r : Nat → Ws} {k : Nat → Nat} {c : Nat} {E : Env} {a : UInt64} {code' : List UInt32} {n : Nat}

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
variable (P : Pth L c0 κ Z r k) (c : Nat) (cl : Nat → Cll) (ts : Nat → Sf) (code' : List UInt32) (E : Env) (a : UInt64)

/-- Before step `n` it is at a word that the code it is said to run has not. -/
def Blk (_ : Pth L c0 κ Z r k) (n : Nat) : Prop := ∃ i, ((r n).m c).pc.toNat = L.base + 4 * i ∧ code'[i]? = some 0
/-- It goes with step `n` into something that is one step for it. -/
def Evt (n : Nat) : Prop := k n = c ∧ (((r n).m c).pc = a ∨ P.Blk c code' n)
/-- That is a poll's load. -/
def Plk (_ : Pth L c0 κ Z r k) (n : Nat) : Prop := ((r n).m c).pc ≠ a ∧ ∃ i, ((r n).m c).pc.toNat = L.base + 4 * i ∧ [0, eSubsImm 31 16 0] <+: code'.drop i
/-- Or trap 0x542, or 0x543 (`out`). -/
def Trp (_ : Pth L c0 κ Z r k) (out : Bool) (n : Nat) : Prop := ((r n).m c).pc ≠ a ∧ ∃ i, ((r n).m c).pc.toNat = L.base + 4 * i ∧ trapT out <+: code'.drop i
/-- **Before step `n` it is back from the call that it made with step `i`**, `cl i` being what that is about: at the end of the way back, with a collection of its own heap or without, its words having become what `ρ` says. -/
def Hme (i n : Nat) (ρ : UInt64 → UInt64) : Prop := (∃ ρ0 wt, Wt.Is L c0 κ (cl i) c E ((r (i + 1)).m c) ρ0 (P.Y n) (r n) wt ∧ wt.Dn (cl i) c E (r n)) ∧ Wt.Hm (cl i) E ((r (i + 1)).m c) ρ ((r n).m c) ∧ Fxs E L.base ρ
/-- **Or from the trap that it went into then**, `ts i`: at the end, asleep or running; and the words that templates read are as they were. -/
def Hmt (i n : Nat) : Prop := (∃ y, P.Bt n y ∧ (∃ g, y.R c = .prog g) ∧ (y.s.th c).pc = if (ts i).u = 0 then .asleep else .run) ∧ TrEnd (ts i) ((r n).m c) ∧ ((ts i).u = 1 → ∀ z, Vsb E z → (r n).mem z = (r i).mem z)
/-- It may be back: from a call so, from a trap so, from a poll's load with the next step. -/
def Hm (i n : Nat) : Prop := (((r i).m c).pc = a ∧ ∃ ρ, P.Hme c cl E i n ρ) ∨ (P.Plk c code' a i ∧ n = i + 1) ∨ ((∃ out, P.Trp c code' a out i) ∧ P.Hmt c ts E i n)
/-- **It is in its program** before step `n`. -/
def In (n : Nat) : Prop := Inn (P.Evt c code' a) (P.Hm c cl ts code' E a) n

/-- What step `n` makes of memory as the program knows it. -/
def stv (_ : Pth L c0 κ Z r k) (n : Nat) (V : Nat → UInt8) : Nat → UInt8 :=
  if k n = c then match A64proof.stepK κ L.code L.base ({ (r n).m c with mem := V }, (r n).lg c) with | some y => y.1.mem | none => V else V
/-- **What the program knows of memory** before step `n`.  Out of trap 0x542 it still has its stack as it was, and the words that templates read: what others have made of it meanwhile it is told when it is out of 0x543. -/
noncomputable def kn : Nat → (Nat → UInt8) × (Nat → UInt8) × Nat :=
  kno (P.Evt c code' a) (P.In c cl ts code' E a) (P.Plk c code' a) (fun n y => P.Trp c code' a false n ∧ (((ts n).sp.toNat ≤ y ∧ y < E.hi) ∨ Vsb E y)) (fun n => (r n).mem) (P.stv c)
/-- The SP that it has published, if it is asleep. -/
noncomputable def nsp (n : Nat) : UInt64 := (ts (P.kn c cl ts code' E a n).2.2).sp
/-- **What trap 0x543 makes of its words**, gone into with step `i` and out of it before step `n`. -/
def Wk (i n : Nat) (ρ : UInt64 → UInt64) : Prop :=
  Wds E (ts i).sp ρ (P.kn c cl ts code' E a i).1 (r n).mem ∧ (ρ (((r i).m c).reg 26) = ((r i).m c).reg 26 ∧ ρ (((r i).m c).reg 29) = ((r i).m c).reg 29) ∧ Fxs E L.base ρ

open Classical in
/-- What an event did, `b` being when the thread is back. -/
noncomputable def gOb (n b : Nat) : Gc :=
  if ((r n).m c).pc = a then (if h : ∃ ρ, P.Hme c cl E n b ρ then { gcT ((r b).m c) (Classical.choose h) with stp := True, tr := False } else {})
  else if P.Plk c code' a n then { lk := some (((r (n + 1)).m c).reg 16), n1 := (r (n + 1)).mem }
  else if P.Trp c code' a false n then gcT { (r b).m c with mem := (P.kn c cl ts code' E a b).1 } id
  else if h : P.Trp c code' a true n ∧ ∃ ρ, P.Wk c cl ts code' E a n b ρ then { gcT ((r b).m c) (Classical.choose h.2) with tr := False, tm := True } else {}
/-- What an event did. -/
noncomputable def gO (n : Nat) : Gc := P.gOb c cl ts code' E a n (bkOf (P.Hm c cl ts code' E a) n)
open Classical in
/-- **The thread's run as a `Seat`.** -/
noncomputable def seat : Seat where
  c := c
  P := P.In c cl ts code' E a
  S := fun n => P.In c cl ts code' E a n ∧ P.Evt c code' a n
  bk := bkOf (P.Hm c cl ts code' E a)
  g := P.gO c cl ts code' E a
  e := fun n => if ((r n).m c).pc = a then 1 else 0
  V := fun n => (P.kn c cl ts code' E a n).1

/-- **What is asked of thread `c`'s program, and of the others while it runs.**  `code'` is the code that it is said to run: with no step at the collector's first word, and blank at the loads of the polls and at the first words of the traps. -/
structure Usr : Prop where
  env : E.Ok
  sub : ∀ {κ : Nat → Ans} {x y : A64proof.A × List KEv}, A64proof.stepK κ code' L.base x = some y → A64proof.stepK κ L.code L.base x = some y
  no : ∀ {κ : Nat → Ans} {x : A64proof.A × List KEv}, x.1.pc = a → A64proof.stepK κ code' L.base x = none
  /-- the collector is at `a` -/
  tr : fetch L.code L.base a.toNat = some trampW
  /-- its steps load no byte that is not as the program knows it -/
  off : ∀ n, k n = c → P.In c cl ts code' E a n → ¬ P.Evt c code' a n → Off (fun y => (r n).mem y ≠ (P.kn c cl ts code' E a n).1 y) (lch L.code L.base ((r n).m c))
  /-- it has no LDAXR, STLXR or CLREX but in the events, and makes no thread -/
  ex : ∀ n, k n = c → P.In c cl ts code' E a n → ¬ P.Evt c code' a n → ∀ i, insAt L.code L.base ((r n).m c) = some i → isEx i = false
  clr : ∀ n, k n = c → P.In c cl ts code' E a n → ¬ P.Evt c code' a n → fetch L.code L.base ((r n).m c).pc.toNat ≠ some wClrex
  svc : ∀ n, k n = c → P.In c cl ts code' E a n → ¬ P.Evt c code' a n → fetch L.code L.base ((r n).m c).pc.toNat = some wSvc → nrOkA (((r n).m c).reg 8) = true
  /-- at a poll's load the real code has the load -/
  ld : ∀ n, P.In c cl ts code' E a n → k n = c → P.Plk c code' a n → fetch L.code L.base ((r n).m c).pc.toNat = some ldW
  /-- a call is one as `cl` says; its stack and the words that templates read are then as the program knows them -/
  cll : ∀ n, P.In c cl ts code' E a n → k n = c → ((r n).m c).pc = a → (cl n).OkO L c ∧ (cl n).OkV c E ∧ (cl n).HereO c ((r (n + 1)).m c) ∧ ∀ y, Vs E ((cl n).C.sp + 304) y → (r n).mem y = (P.kn c cl ts code' E a n).1 y
  /-- and a trap is one as `ts` says; the stack only where it goes to sleep -/
  trp : ∀ n out, P.In c cl ts code' E a n → k n = c → P.Trp c code' a out n → TrAt (ts n) out ((r n).m c) ∧ (E.lo ≤ (ts n).sp.toNat ∧ (E.hi - (ts n).sp.toNat) % 8 = 0) ∧
    (∀ y, (out = false ∧ (ts n).sp.toNat ≤ y ∧ y < E.hi) ∨ Vsb E y → (r n).mem y = (P.kn c cl ts code' E a n).1 y) ∧
    -- it writes none of them
    ∀ z, (((ts n).sp.toNat ≤ z ∧ z < E.hi) ∨ Vsb E z) → (ts n).Kp z

variable {P c cl ts code' E a}

theorem first0 {u : UInt32} {t : List UInt32} {i : Nat} (h : (u :: t) <+: code'.drop i) : code'[i]? = some u := by
  obtain ⟨t', et⟩ := h
  have := congrArg (·[0]?) et
  simp only [List.cons_append, List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at this
  exact this.symm
theorem Plk.blk (h : P.Plk c code' a n) : P.Blk c code' n := by
  obtain ⟨-, i, e, t⟩ := h; exact ⟨i, e, first0 t⟩
theorem Trp.blk {out : Bool} (h : P.Trp c code' a out n) : P.Blk c code' n := by
  obtain ⟨-, i, e, t⟩ := h; exact ⟨i, e, first0 t⟩
/-- A word is the first of one of the three. -/
theorem Trp.nplk {out : Bool} (h : P.Trp c code' a out n) : ¬ P.Plk c code' a n := fun ⟨_, i', e', t'⟩ => by
  obtain ⟨-, i, e, t⟩ := h
  obtain rfl : i = i' := by omega
  have := pfx1 t t' 1 (Nat.lt_of_le_of_lt (by decide) (trapT_len out)) (by decide)
  cases out
  · exact trapT_ne.2.1 this
  · exact trapT_ne.2.2 this
theorem Trp.one {out out' : Bool} (h : P.Trp c code' a out n) (h' : P.Trp c code' a out' n) : out = out' := by
  obtain ⟨-, i, e, t⟩ := h
  obtain ⟨-, i', e', t'⟩ := h'
  obtain rfl : i = i' := by omega
  have := pfx1 t t' 4 (trapT_len out) (trapT_len out')
  cases out <;> cases out' <;> first | rfl | exact absurd this trapT_ne.1 | exact absurd this.symm trapT_ne.1
/-- From a poll's load it is back with the next step. -/
theorem Plk.fst (h : P.Plk c code' a n) : Fst (P.Hm c cl ts code' E a) n (n + 1) := ⟨Nat.lt_succ_self _, .inr (.inl ⟨h, rfl⟩), fun j h1 h2 => by omega⟩
/-- And from a call at the first moment at which it is at the end of the way back. -/
theorem Hme.of (pc : ((r n).m c).pc = a) {b : Nat} (f : Fst (P.Hm c cl ts code' E a) n b) : ∃ ρ, P.Hme c cl E n b ρ := by
  rcases f.2.1 with h | h | ⟨⟨_, h⟩, -⟩
  · exact h.2
  · exact absurd pc h.1.1
  · exact absurd pc h.1
theorem Hmt.of {out : Bool} (t : P.Trp c code' a out n) {b : Nat} (f : P.Hm c cl ts code' E a n b) : P.Hmt c ts E n b := by
  rcases f with h | h | h
  · exact absurd h.1 t.1
  · exact absurd h.1 t.nplk
  · exact h.2

open Classical in
theorem gO_call (pc : ((r n).m c).pc = a) {b : Nat} (f : Fst (P.Hm c cl ts code' E a) n b) : ∃ ρ, P.Hme c cl E n b ρ ∧ P.gO c cl ts code' E a n = { gcT ((r b).m c) ρ with stp := True, tr := False } := by
  have h := Hme.of pc f
  refine ⟨Classical.choose h, Classical.choose_spec h, ?_⟩
  unfold gO; rw [bkOf_eq f]; unfold gOb; rw [ite_eq_left pc, dite_eq_left h]
open Classical in
theorem gO_cases (n : Nat) : (∃ ρ, P.Hme c cl E n (bkOf (P.Hm c cl ts code' E a) n) ρ ∧ P.gO c cl ts code' E a n = { gcT ((r (bkOf (P.Hm c cl ts code' E a) n)).m c) ρ with stp := True, tr := False }) ∨
    (P.Plk c code' a n ∧ P.gO c cl ts code' E a n = { lk := some (((r (n + 1)).m c).reg 16), n1 := (r (n + 1)).mem }) ∨
    (P.Trp c code' a false n ∧ P.gO c cl ts code' E a n = gcT { (r (bkOf (P.Hm c cl ts code' E a) n)).m c with mem := (P.kn c cl ts code' E a (bkOf (P.Hm c cl ts code' E a) n)).1 } id) ∨
    (P.Trp c code' a true n ∧ ∃ ρ, P.Wk c cl ts code' E a n (bkOf (P.Hm c cl ts code' E a) n) ρ ∧ P.gO c cl ts code' E a n = { gcT ((r (bkOf (P.Hm c cl ts code' E a) n)).m c) ρ with tr := False, tm := True }) ∨ P.gO c cl ts code' E a n = {} := by
  unfold gO gOb
  by_cases pc : ((r n).m c).pc = a
  · rw [ite_eq_left pc]
    by_cases h : ∃ ρ, P.Hme c cl E n (bkOf (P.Hm c cl ts code' E a) n) ρ
    · rw [dite_eq_left h]; exact .inl ⟨_, Classical.choose_spec h, rfl⟩
    · rw [dite_eq_right h]; exact .inr (.inr (.inr (.inr rfl)))
  rw [ite_eq_right pc]
  by_cases h : P.Plk c code' a n
  · rw [ite_eq_left h]; exact .inr (.inl ⟨h, rfl⟩)
  rw [ite_eq_right h]
  by_cases h : P.Trp c code' a false n
  · rw [ite_eq_left h]; exact .inr (.inr (.inl ⟨h, rfl⟩))
  rw [ite_eq_right h]
  by_cases h : P.Trp c code' a true n ∧ ∃ ρ, P.Wk c cl ts code' E a n (bkOf (P.Hm c cl ts code' E a) n) ρ
  · rw [dite_eq_left h]; exact .inr (.inr (.inr (.inl ⟨h.1, _, Classical.choose_spec h.2, rfl⟩)))
  · rw [dite_eq_right h]; exact .inr (.inr (.inr (.inr rfl)))

open Classical in
theorem gO_tm (t : P.Trp c code' a true n) (W : ∃ ρ, P.Wk c cl ts code' E a n (bkOf (P.Hm c cl ts code' E a) n) ρ) : (P.gO c cl ts code' E a n).tm := by
  unfold gO gOb
  rw [ite_eq_right t.1, ite_eq_right t.nplk, ite_eq_right (fun q => by cases t.one q), dite_eq_left ⟨t, W⟩]; trivial
open Classical in
theorem gO_tr (t : P.Trp c code' a false n) : (P.gO c cl ts code' E a n).tr := by
  unfold gO gOb
  rw [ite_eq_right t.1, ite_eq_right t.nplk, ite_eq_left t]; trivial

/-- At the collector's first word it goes to word 1278. -/
theorem Usr.tramp (U : P.Usr c cl ts code' E a) (k0 : k n = c) (pc : ((r n).m c).pc = a) : (r (n + 1)).m c = { (r n).m c with pc := P1 a } := by
  have o := P.o n; rw [k0] at o
  rw [o.ins (i := .b 1279) (by unfold insAt; rw [pc, U.tr]; exact tramp_dec) rfl (by rw [pc, U.tr]; decide)]
  show ({ (r n).m c with pc := ((r n).m c).pc + UInt64.ofInt (4 * 1279) } : A64proof.A) = _
  rw [pc, show a + UInt64.ofInt (4 * 1279) = P1 a from ?_]
  apply UInt64.toNat_inj.mp
  unfold P1; rw [UInt64.toNat_add, UInt64.toNat_ofNat', show (UInt64.ofInt (4 * 1279)).toNat = 5116 by decide]

/-- What the program knows when it is back from a call or a trap. -/
theorem kn_bk (h : P.In c cl ts code' E a n) (e : P.Evt c code' a n) (np : ¬ P.Plk c code' a n) {b : Nat} (lt : n < b) (nb : ∀ i, n < i → i < b → ¬ P.In c cl ts code' E a i) :
    P.kn c cl ts code' E a b = (A64proof.lay (fun y => P.Trp c code' a false n ∧ (((ts n).sp.toNat ≤ y ∧ y < E.hi) ∨ Vsb E y)) (P.kn c cl ts code' E a n).1 (r b).mem, (P.kn c cl ts code' E a n).1, n) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = n + 1 + d := ⟨b - (n + 1), by omega⟩
  exact kno_bk h e np d nb
theorem kn_ret (h : P.In c cl ts code' E a n) (e : P.Evt c code' a n) (np : ¬ P.Plk c code' a n) (p : P.In c cl ts code' E a (bkOf (P.Hm c cl ts code' E a) n)) :
    P.kn c cl ts code' E a (bkOf (P.Hm c cl ts code' E a) n) =
      (A64proof.lay (fun y => P.Trp c code' a false n ∧ (((ts n).sp.toNat ≤ y ∧ y < E.hi) ∨ Vsb E y)) (P.kn c cl ts code' E a n).1 (r (bkOf (P.Hm c cl ts code' E a) n)).mem, (P.kn c cl ts code' E a n).1, n) := by
  rcases Inn.ret h e with ⟨lt, -, nb⟩ | q
  · exact kn_bk h e np lt nb
  · exact absurd p (q _ (h.fst e p).1)
theorem kn_mem (h : P.In c cl ts code' E a n) (e : P.Evt c code' a n) (np : ¬ P.Plk c code' a n) (nt : ¬ P.Trp c code' a false n) (p : P.In c cl ts code' E a (bkOf (P.Hm c cl ts code' E a) n)) :
    (P.kn c cl ts code' E a (bkOf (P.Hm c cl ts code' E a) n)).1 = (r (bkOf (P.Hm c cl ts code' E a) n)).mem := by
  rw [kn_ret h e np p]; funext y
  have q : ¬ (P.Trp c code' a false n ∧ (((ts n).sp.toNat ≤ y ∧ y < E.hi) ∨ Vsb E y)) := fun q => nt q.1
  exact lay_out (D := fun y => P.Trp c code' a false n ∧ (((ts n).sp.toNat ≤ y ∧ y < E.hi) ∨ Vsb E y)) q

open Classical in
/-- **So it is a `Seat`.** -/
theorem Usr.ok (U : P.Usr c cl ts code' E a) : (P.seat c cl ts code' E a).Ok L κ r k code' E a where
  o := P.o
  sub := U.sub
  no := U.no
  stay := fun n h ns => .stay h fun e => ns ⟨h, e⟩
  ev := fun n s => ⟨s.2.1, s.1⟩
  at_ := fun n k0 h => ⟨fun s => s.2.2, fun q => ⟨h, k0, q⟩⟩
  v0 := rfl
  own := fun n k0 h ns y e => by
    have k0 : k n = c := k0
    show (P.kn c cl ts code' E a (n + 1)).1 = _
    rw [show P.kn c cl ts code' E a (n + 1) = _ from kno_own h fun e => ns ⟨h, e⟩]
    show P.stv c n (P.kn c cl ts code' E a n).1 = _
    have e : A64proof.stepK κ L.code L.base ({ (r n).m c with mem := (P.kn c cl ts code' E a n).1 }, (r n).lg c) = some y := e
    unfold stv; rw [ite_eq_left k0, e]
  oth := fun n k0 h => by
    have k0 : k n ≠ c := k0
    show (P.kn c cl ts code' E a (n + 1)).1 = _
    rw [show P.kn c cl ts code' E a (n + 1) = _ from kno_own h fun e => k0 e.1]
    show P.stv c n _ = _
    exact ite_eq_right k0
  off := fun n k0 h ns => U.off n k0 h fun e => ns ⟨h, e⟩
  ex := fun n k0 h ns => U.ex n k0 h fun e => ns ⟨h, e⟩
  clr := fun n k0 h ns => U.clr n k0 h fun e => ns ⟨h, e⟩
  svc := fun n k0 h ns => U.svc n k0 h fun e => ns ⟨h, e⟩
  back := fun n s => s.1.ret s.2
  call := fun n s p M va tp at_ => by
    have pc : ((r n).m c).pc = a := at_.pc
    obtain ⟨ρ, ⟨-, hm, fx⟩, e⟩ := gO_call pc (s.1.fst s.2 p)
    refine ⟨ite_eq_left pc, fun l => ?_⟩
    obtain ⟨oO, oV, h0, vs⟩ := U.cll n s.1 s.2.1 pc
    have v : (P.seat c cl ts code' E a).vw r (bkOf (P.Hm c cl ts code' E a) n) = (r (bkOf (P.Hm c cl ts code' E a) n)).m c := by
      show ({ (r _).m c with mem := (P.kn c cl ts code' E a _).1 } : A64proof.A) = _
      rw [kn_mem s.1 s.2 (fun q => q.1 pc) (fun q => q.1 pc) p]; rfl
    have hm' : (r (n + 1)).m c = ({ (P.seat c cl ts code' E a).vw r n with pc := P1 a } : A64proof.A).lay (fun y => (r n).mem y ≠ (P.kn c cl ts code' E a n).1 y) (r n).mem := by
      rw [U.tramp s.2.1 pc]; exact lay_ne { (r n).m c with pc := P1 a } (P.kn c cl ts code' E a n).1
    have D := did_wait (l := l) U.env oO oV hm' h0 hm fx fun y h q => q (vs y h)
    show (P.gO c cl ts code' E a n).Did E _ l ((P.seat c cl ts code' E a).vw r (bkOf (P.Hm c cl ts code' E a) n)) (l2 ((P.seat c cl ts code' E a).vw r (bkOf (P.Hm c cl ts code' E a) n)) l)
    rw [e, v]
    exact ⟨D.pc, D.tq, ⟨D.seen.reg, D.seen.sp, D.seen.mem⟩, D.log⟩
  trap := fun n s p out at_ tr => by
    have tr : (P.gO c cl ts code' E a n).tr := tr
    rcases P.gO_cases (c := c) (cl := cl) (ts := ts) (code' := code') (E := E) (a := a) n with ⟨ρ, -, e⟩ | ⟨-, e⟩ | ⟨t, e⟩ | ⟨-, ρ, -, e⟩ | e
    case inr.inr.inl =>
      obtain ⟨i, e1, t1, lt⟩ := at_.at_
      obtain rfl : false = out := t.one (⟨t.1, i, e1, t1⟩ : P.Trp c code' a out n)
      refine ⟨ite_eq_right t.1, fun l => ?_⟩
      obtain ⟨ta, ⟨lo, -⟩, ag, -⟩ := U.trp n false s.1 s.2.1 t
      obtain ⟨-, en, -⟩ := Hmt.of t (s.1.fst s.2 p).2.1
      have kb := kn_ret s.1 s.2 t.nplk p
      show (P.gO c cl ts code' E a n).DidT E false _ l _ _
      rw [e]
      have sp : ((r n).m c).sp = (ts n).sp := by obtain ⟨_, _, st⟩ := ta.st; exact st.sp
      refine didR (m1 := (r n).m c) (D := fun y => (r n).mem y ≠ (P.kn c cl ts code' E a n).1 y) (gs := (r n).mem) U.env ta ?_ en ⟨_, i, e1, lt⟩ (by show _ ≤ ((r n).m c).sp.toNat; rw [sp]; exact lo) fun x hx => ?_
      · exact lay_ne ((r n).m c) (P.kn c cl ts code' E a n).1
      · have g : (r n).mem x.toNat = (P.kn c cl ts code' E a n).1 x.toNat := ag _ (hx.imp (fun h => ⟨rfl, h⟩) fun h => ⟨x, h, rfl⟩)
        refine ⟨fun q => q g, ?_⟩
        show (P.kn c cl ts code' E a (bkOf (P.Hm c cl ts code' E a) n)).1 x.toNat = (r n).mem x.toNat
        rw [kb]
        exact (lay_in (D := fun y => P.Trp c code' a false n ∧ (((ts n).sp.toNat ≤ y ∧ y < E.hi) ∨ Vsb E y)) ⟨t, hx.imp id fun h => ⟨x, h, rfl⟩⟩).trans g.symm
    all_goals rw [e] at tr; exact tr.elim
  wake := fun n s p at_ tr => by
    have tr : (P.gO c cl ts code' E a n).tm := tr
    rcases P.gO_cases (c := c) (cl := cl) (ts := ts) (code' := code') (E := E) (a := a) n with ⟨ρ, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨t, ρ, ⟨wd, ⟨f26, f29⟩, -⟩, e⟩ | e
    case inr.inr.inr.inl =>
      refine ⟨ite_eq_right t.1, fun l => ?_⟩
      obtain ⟨i, e1, t1, lt⟩ := at_.at_
      obtain ⟨ta, ⟨lo, al⟩, ag, -⟩ := U.trp n true s.1 s.2.1 t
      obtain ⟨-, en, vs⟩ := Hmt.of t (s.1.fst s.2 p).2.1
      have km := kn_mem s.1 s.2 t.nplk (fun q => by cases t.one q) p
      have v : (P.seat c cl ts code' E a).vw r (bkOf (P.Hm c cl ts code' E a) n) = (r (bkOf (P.Hm c cl ts code' E a) n)).m c := by
        show ({ (r _).m c with mem := (P.kn c cl ts code' E a _).1 } : A64proof.A) = _
        rw [km]; rfl
      have sp : ((r n).m c).sp = (ts n).sp := by obtain ⟨_, _, st⟩ := ta.st; exact st.sp
      show (P.gO c cl ts code' E a n).DidM E _ l ((P.seat c cl ts code' E a).vw r (bkOf (P.Hm c cl ts code' E a) n)) (⟨clkCall false, (P.kn c cl ts code' E a (bkOf (P.Hm c cl ts code' E a) n)).1⟩ :: l)
      rw [e, v, km]
      refine didM (C := ts n) (m1 := (r n).m c) (D := fun y => (r n).mem y ≠ (P.kn c cl ts code' E a n).1 y) (gs := (r n).mem) U.env ta ?_ en ⟨_, i, e1, lt⟩ (by show _ ≤ ((r n).m c).sp.toNat; rw [sp]; exact lo)
        (by show (E.hi - ((r n).m c).sp.toNat) % 8 = 0; rw [sp]; exact al) (by show Wds E ((r n).m c).sp ρ _ _; rw [sp]; exact wd) f26 f29 fun x hx => ?_
      · exact lay_ne ((r n).m c) (P.kn c cl ts code' E a n).1
      · exact (vs ta.u _ ⟨x, hx, rfl⟩).trans (ag _ (.inr ⟨x, hx, rfl⟩))
    all_goals rw [e] at tr; exact tr.elim
  look := fun n s p at_ v lk => by
    have lk : (P.gO c cl ts code' E a n).lk = some v := lk
    rcases P.gO_cases (c := c) (cl := cl) (ts := ts) (code' := code') (E := E) (a := a) n with ⟨ρ, -, e⟩ | ⟨h, e⟩ | ⟨-, e⟩ | ⟨-, ρ, -, e⟩ | e
    case inr.inl =>
      rw [e] at lk
      obtain rfl := Option.some.inj lk
      have b : (P.seat c cl ts code' E a).bk n = n + 1 := bkOf_eq h.fst
      rw [b]
      have f := U.ld n s.1 s.2.1 h
      have o := P.o n; rw [s.2.1] at o
      have q := o.ins (i := .ldur 2 16 16 0) (by unfold insAt; rw [f]; exact ldW_dec) rfl (by rw [f]; decide)
      have q : (r (n + 1)).m c = ((r n).m c).looked (((r (n + 1)).m c).reg 16) := by
        rw [q]; unfold exec A.wz A.looked; dsimp only; rw [ite_eq_right (by decide)]
        congr 1
      refine ⟨ite_eq_right h.1, ?_⟩
      show ({ (r (n + 1)).m c with mem := (P.kn c cl ts code' E a (n + 1)).1 } : A64proof.A) = ({ (r n).m c with mem := (P.kn c cl ts code' E a n).1 } : A64proof.A).looked _
      rw [show P.kn c cl ts code' E a (n + 1) = P.kn c cl ts code' E a n from kno_lk s.1 s.2 h]
      exact congrArg (fun m : A64proof.A => { m with mem := (P.kn c cl ts code' E a n).1 }) q
    all_goals rw [e] at lk; cases lk

/-- The events leave addresses alone. -/
theorem seat_fix (n : Nat) (w : UInt64) (hw : (E.lo ≤ w.toNat ∧ w.toNat ≤ E.hi) ∨ ∃ b, w.toNat = L.base + 4 * b) : ((P.seat c cl ts code' E a).g n).ρ w = w := by
  show (P.gO c cl ts code' E a n).ρ w = w
  rcases P.gO_cases (c := c) (cl := cl) (ts := ts) (code' := code') (E := E) (a := a) n with ⟨ρ, ⟨-, -, fx⟩, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, ρ, ⟨-, -, fx⟩, e⟩ | e <;> rw [e]
  · exact fx w hw
  · rfl
  · rfl
  · exact fx w hw
  · rfl
/-! ## Where it is while it waits -/

/-- Before step `n` it is in the call that it made with step `i`. -/
def Wtg (P : Pth L c0 κ Z r k) (c : Nat) (cl : Nat → Cll) (ts : Nat → Sf) (code' : List UInt32) (E : Env) (a : UInt64) (i n : Nat) : Prop :=
  (P.In c cl ts code' E a i ∧ k i = c ∧ ((r i).m c).pc = a) ∧ i < n ∧ ∀ j, i < j → j < n → ¬ P.Hm c cl ts code' E a i j
/-- It has published the SP `S`, or is about to: it is in a trap, or asleep between two. -/
def Slp (P : Pth L c0 κ Z r k) (c : Nat) (cl : Nat → Cll) (ts : Nat → Sf) (code' : List UInt32) (E : Env) (a : UInt64) (n : Nat) (y : Tst) (S : UInt64) : Prop :=
  (∃ C g, y.R c = .sf C g ∧ S = C.sp) ∨ ((∃ g, y.R c = .prog g) ∧ (y.s.th c).pc = .asleep ∧ S = P.nsp c cl ts code' E a n)

/-- **What is asked of the steps while it waits or sleeps**, and of what the thread is about to do.  `Rw`: the words that a blocking call may leave in the stack while others collect. -/
structure Wat (P : Pth L c0 κ Z r k) (c : Nat) (cl : Nat → Cll) (ts : Nat → Sf) (code' : List UInt32) (E : Env) (a : UInt64) (Rw : UInt64 → Prop) : Prop where
  ok : L.Ok
  hκ : ∀ j M, (κ j).put M = M
  cn : c ≠ 0
  c16 : c < 16
  start : (∃ g, (P.X 0).R c = .prog g) ∧ ((P.X 0).s.th c).pc = .run
  /-- in its program it makes steps of its own, but at the traps, where it goes into those; and it calls the collector while it runs only -/
  on : ∀ n, k n = c → P.In c cl ts code' E a n → (((r n).m c).pc = a ∨ ¬ P.Blk c code' n ∨ P.Plk c code' a n) → Z.act (r n) c = .on
  trp : ∀ n out, k n = c → P.In c cl ts code' E a n → P.Trp c code' a out n → Z.act (r n) c = goW (ts n) out
  cal : ∀ n y, k n = c → P.In c cl ts code' E a n → ((r n).m c).pc = a → P.Bt n y → (y.s.th c).pc ≠ .asleep
  /-- in a call it looks at the flag at the end of the first piece, and there only -/
  aks : ∀ i n y ρ (wt : Wt), P.Wtg c cl ts code' E a i n → k n = c → P.Bt n y → wt.Is L c0 κ (cl i) c E ((r (i + 1)).m c) ρ y (r n) → wt.Aks L (cl i) c E Z ((r (i + 1)).m c) y (r n)
  /-- a collection by the first thread meanwhile sees its stack -/
  sees : ∀ i n y X0 m0 r' g m1 n' l, P.Wtg c cl ts code' E a i n → P.Bt n y → y.p = .coll X0 m0 r' g m1 n' l → g.Sees (cl i) c E L X0 r' m1
  /-- and while none is on the others write only what is theirs -/
  oth : ∀ i n, P.Wtg c cl ts code' E a i n → k n ≠ c → (P.Y n).p.Fr → ∀ z, ¬ (cl i).D z → (r (n + 1)).mem z = (r n).mem z
  /-- the same while it sleeps, for its stack from the SP on that it has published, and for the word with that; and in trap 0x543 for the words that templates read -/
  nsn : ∀ n y S X0 m0 r' g m1 n' l, P.Slp c cl ts code' E a n y S → P.Bt n y → y.p = .coll X0 m0 r' g m1 n' l → g.SeesN S c E Rw L X0 r' m1
  nsv : ∀ n y C g' X0 m0 r' g m1 n' l, y.R c = .sf C g' → C.u = 1 → P.Bt n y → y.p = .coll X0 m0 r' g m1 n' l → g.SeesV E L X0 r' m1
  nth : ∀ n S, P.Slp c cl ts code' E a n (P.Y n) S → k n ≠ c → (P.Y n).p.Fr → ∀ z, ((S.toNat ≤ z ∧ z < E.hi) ∨ Bw (L.ad (.mi c 1)) z ∨ (∃ C g, (P.Y n).R c = .sf C g ∧ C.u = 1 ∧ Vsb E z)) → (r (n + 1)).mem z = (r n).mem z
  /-- its own steps between the two traps leave each word of that stack alone; or it stores one of `Rw` there, and no collection is on -/
  own : ∀ n, k n = c → P.In c cl ts code' E a n → (¬ P.Blk c code' n ∨ P.Plk c code' a n) → ((P.Y n).s.th c).pc = .asleep → ∀ u : UInt64, (P.nsp c cl ts code' E a n).toNat ≤ u.toNat → (u.toNat - (P.nsp c cl ts code' E a n).toNat) % 8 = 0 → u.toNat + 8 ≤ E.hi →
    (∀ z, Bw u z → (r (n + 1)).mem z = (r n).mem z ∧ (P.kn c cl ts code' E a (n + 1)).1 z = (P.kn c cl ts code' E a n).1 z) ∨
      ((P.Y n).p.Fr ∧ read64 (r (n + 1)).mem u = read64 (P.kn c cl ts code' E a (n + 1)).1 u ∧ Rw (read64 (P.kn c cl ts code' E a (n + 1)).1 u))
  /-- it goes into trap 0x543 with SP where it was at 0x542; and NIL and the frame's address are no objects that move -/
  sm : ∀ n, k n = c → P.In c cl ts code' E a n → P.Trp c code' a true n → (ts n).sp = P.nsp c cl ts code' E a n ∧ ∀ i, i = 26 ∨ i = 29 → Rw (((r n).m c).reg i) ∨ (E.lo ≤ (((r n).m c).reg i).toNat ∧ (((r n).m c).reg i).toNat ≤ E.hi)
end Pth

/-- It runs, in its program. -/
def Tst.Pc (x : Tst) (c : Nat) : Prop := (∃ g, x.R c = .prog g) ∧ (x.s.th c).pc = .run
/-- **It is in its program**, and runs; or it sleeps, and its words have become what some `ρ` says. -/
def Poz (L : Wl) (c : Nat) (E : Env) (Rw : UInt64 → Prop) (S : UInt64) (V : Nat → UInt8) (y : Tst) (w : Ws) : Prop :=
  (∃ g, y.R c = .prog g) ∧ ((y.s.th c).pc = .run ∨ ((y.s.th c).pc = .asleep ∧ E.lo ≤ S.toNat ∧ ∃ ρ, Nm L c E Rw S V ρ y w))

section
variable {w w' : Ws} {j : Nat} {x y z : Tst} {X : Cll} {m0 : A64proof.A} {ρ : UInt64 → UInt64} {wt : Wt}
theorem Nx.prg (N : Nx Z j y w x w') (n0 : c ≠ 0) (on : j = c → Z.act w c = .on) (h : ∃ g, y.R c = .prog g) : (∃ g, x.R c = .prog g) ∧ (x.s.th c).pc = (y.s.th c).pc := by
  obtain ⟨g, hr⟩ := h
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
    exact ⟨⟨g, e⟩, ((ot.1 trivial).1 (by rw [e]; trivial)).2⟩
  · obtain ⟨r', e⟩ := N.R
    exact ⟨⟨g, by rw [e, upt_ne (Ne.symm hj)]; exact hr⟩, N.pc c (Ne.symm hj)⟩
theorem Nx.keep (N : Nx Z j y w x w') (n0 : c ≠ 0) (on : j = c → Z.act w c = .on) (h : y.Pc c) : x.Pc c :=
  have q := N.prg n0 on h.1
  ⟨q.1, q.2.trans h.2⟩
theorem Tns.keep (T : Tns L c0 κ Z j w w' y z) (n0 : c ≠ 0) (on : j = c → Z.act w c = .on) (h : y.Pc c) : z.Pc c := by
  induction T with
  | nil => exact h
  | cons _ N _ _ ih => exact ih (N.keep n0 on h)
theorem Tns.tour (T : Tns L c0 κ Z j w w' x y) (A : Tour L c0 κ x w) : Tour L c0 κ y w := by
  induction T with
  | nil => exact A
  | cons _ _ B _ ih => exact ih B
/-- `Wt.turn`, any number of times. -/
theorem Wt.tns (o : X.OkO L c) (v : X.OkV c E) (T : Tns L c0 κ Z j w w' x z) : ∀ {ρ : UInt64 → UInt64} {wt : Wt}, wt.Is L c0 κ X c E m0 ρ x w → Fxs E L.base ρ → Tour L c0 κ x w →
    (∀ y ρ (wt : Wt), Tns L c0 κ Z j w w' x y → Tns L c0 κ Z j w w' y z → j = c → wt.Is L c0 κ X c E m0 ρ y w → wt.Aks L X c E Z m0 y w) →
    (∀ y X0 m0' r g m1 n l, Tns L c0 κ Z j w w' x y → Tns L c0 κ Z j w w' y z → y.p = .coll X0 m0' r g m1 n l → g.Sees X c E L X0 r m1) → X.HereO c m0 → ∃ ρ' wt', Wt.Is L c0 κ X c E m0 ρ' z w wt' ∧ Fxs E L.base ρ' := by
  induction T with
  | nil => exact fun A fx _ _ _ _ => ⟨_, _, A, fx⟩
  | cons aq N B T ih =>
    intro ρ wt A fx Tx q s h0
    obtain ⟨ρ', wt', A', fx'⟩ := Wt.turn o v A fx Tx B N (fun e => q _ _ _ .nil (.cons aq N B T) e A) aq (fun X0 m0' r g m1 n l e => s _ X0 m0' r g m1 n l .nil (.cons aq N B T) e) h0
    exact ih A' fx' B (fun y ρ wt T1 T2 => q y ρ wt (.cons aq N B T1) T2) (fun y X0 m0' r g m1 n l T1 T2 => s y X0 m0' r g m1 n l (.cons aq N B T1) T2) h0
end


namespace Pth
variable {P : Pth L c0 κ Z r k} {cl : Nat → Cll} {ts : Nat → Sf} {i : Nat} {Rw : UInt64 → Prop} {y z : Tst}
theorem Bt.tour (b : P.Bt n y) : Tour L c0 κ y (r n) := b.1.tour (P.tX n)
/-- **Along what a thread goes through before step `n`**: what goes on from one thing to the next holds at the end. -/
theorem Bt.ind {Q : Tst → Prop} (q : ∀ y x, P.Bt n y → P.Bt n x → Asks L c0 Z y (r n) (k n) (r (n + 1)) → Nx Z (k n) y (r n) x (r n) → Q y → Q x) (T : Tns L c0 κ Z (k n) (r n) (r (n + 1)) y z) : P.Bt n y → P.Bt n z → Q y → Q z := by
  induction T with
  | nil => exact fun _ _ h => h
  | @cons y x z a N B T ih =>
    intro b bz h
    have bx : P.Bt n x := ⟨b.1.trans (.cons a N B .nil), T.trans bz.2⟩
    exact ih bx bz (q y x b bx a N h)

/-! ### What the program knows, and the SP that it has published -/
theorem kn_nx (h : P.In c cl ts code' E a n) (q : ¬ P.Evt c code' a n ∨ P.Plk c code' a n) : P.nsp c cl ts code' E a (n + 1) = P.nsp c cl ts code' E a n ∧ (k n ≠ c → (P.kn c cl ts code' E a (n + 1)).1 = (P.kn c cl ts code' E a n).1) := by
  unfold nsp
  by_cases e : P.Evt c code' a n
  · rw [show P.kn c cl ts code' E a (n + 1) = P.kn c cl ts code' E a n from kno_lk h e (q.resolve_left fun q => q e)]
    exact ⟨rfl, fun _ => rfl⟩
  · rw [show P.kn c cl ts code' E a (n + 1) = _ from kno_own h e]
    exact ⟨rfl, fun k0 => ite_eq_right k0⟩
theorem nsp_bk (h : P.In c cl ts code' E a n) (e : P.Evt c code' a n) (np : ¬ P.Plk c code' a n) {b : Nat} (lt : n < b) (nb : ∀ i, n < i → i < b → ¬ P.In c cl ts code' E a i) : P.nsp c cl ts code' E a b = (ts n).sp := by
  unfold nsp; rw [kn_bk h e np lt nb]
theorem Trp.evt {out : Bool} (t : P.Trp c code' a out n) (kc : k n = c) : P.Evt c code' a n := ⟨kc, .inr t.blk⟩

/-! ### In a trap -/
abbrev Nt (P : Pth L c0 κ Z r k) (c : Nat) (cl : Nat → Cll) (ts : Nat → Sf) (code' : List UInt32) (E : Env) (a : UInt64) (Rw : UInt64 → Prop) (i : Nat) (x : Tst) (w : Ws) : Prop := Ntr L c E Rw (ts i) (P.kn c cl ts code' E a i).1 (r i).mem x w
abbrev Nh (P : Pth L c0 κ Z r k) (c : Nat) (cl : Nat → Cll) (ts : Nat → Sf) (code' : List UInt32) (E : Env) (a : UInt64) (Rw : UInt64 → Prop) (i : Nat) (x : Tst) (w : Ws) : Prop := Nhm L c E Rw (ts i) (P.kn c cl ts code' E a i).1 (r i).mem x w
theorem _root_.A64proof.Gcr.Nhm.hmt (n0 : c ≠ 0) (b : P.Bt n y) (h : P.Nh c cl ts code' E a Rw i y (r n)) : P.Hmt c ts E i n :=
  ⟨⟨y, b, h.r, h.pc⟩, h.te, fun u z hz => by
    have fr := run_fr b.tour n0 (h.pc.trans (ite_eq_right (by omega)))
    have := h.vb u z hz
    rwa [bm_fr fr] at this⟩

/-- **What is the case at a trap**, at which the thread is before step `i`. -/
theorem Wat.nsh (A : P.Wat c cl ts code' E a Rw) {j : Nat} {g' : Gh} (b : P.Bt j y) (hr : y.R c = .sf (ts i) g') {X0 : Cll} {m0 : A64proof.A} {r' : Nat → UInt64} {g : Gb} {m1 : A64proof.A} {n' : Nat} {l : List KEv} (e : y.p = .coll X0 m0 r' g m1 n' l) :
    g.SeesN (ts i).sp c E Rw L X0 r' m1 ∧ ((ts i).u = 1 → g.SeesV E L X0 r' m1) :=
  ⟨A.nsn _ _ _ _ _ _ _ _ _ _ (.inl ⟨_, _, hr, rfl⟩) b e, fun u => A.nsv _ _ _ _ _ _ _ _ _ _ _ hr u b e⟩
/-- In it, or at its end already. -/
theorem Wat.ntns (U : P.Usr c cl ts code' E a) (A : P.Wat c cl ts code' E a Rw) (lo : E.lo ≤ (ts i).sp.toNat) (T : Tns L c0 κ Z (k n) (r n) (r (n + 1)) y z) (by_ : P.Bt n y) (bz : P.Bt n z) (h : P.Nt c cl ts code' E a Rw i y (r n)) :
    P.Nt c cl ts code' E a Rw i z (r n) ∨ ∃ x, P.Bt n x ∧ P.Nh c cl ts code' E a Rw i x (r n) :=
  Bt.ind (Q := fun z => P.Nt c cl ts code' E a Rw i z (r n) ∨ ∃ x, P.Bt n x ∧ P.Nh c cl ts code' E a Rw i x (r n)) (fun y x b b' _ N q => q.elim (fun q => by
    obtain ⟨g', hr⟩ := q.r
    exact (q.turn A.ok A.cn A.c16 lo U.env.hi b.tour b'.tour N fun _ _ _ _ _ _ _ e => A.nsh b hr e).imp id fun h => ⟨x, b', h⟩) .inr) T by_ bz (.inl h)
/-- And after the step. -/
theorem Wat.ngo (U : P.Usr c cl ts code' E a) (A : P.Wat c cl ts code' E a Rw) (lo : E.lo ≤ (ts i).sp.toNat) (kp : ∀ z, (((ts i).sp.toNat ≤ z ∧ z < E.hi) ∨ Vsb E z) → (ts i).Kp z) (h : P.Nt c cl ts code' E a Rw i (P.Y n) (r n)) :
    P.Nt c cl ts code' E a Rw i (P.X (n + 1)) (r (n + 1)) ∨ P.Nh c cl ts code' E a Rw i (P.X (n + 1)) (r (n + 1)) := by
  obtain ⟨g', hr⟩ := h.r
  exact h.go A.ok A.hκ A.cn A.c16 lo U.env.hi (P.tY n) (P.tX _) (P.go n) (P.sp n) (P.o n) (P.aY n) (fun _ _ _ _ _ _ _ e => (A.nsh ⟨P.tn n, .nil⟩ hr e).1) kp
    fun h f z hz => A.nth n _ (.inl ⟨_, _, hr, rfl⟩) h f z (hz.imp id (Or.imp id fun ⟨u, v⟩ => ⟨_, _, hr, u, v⟩))

/-- **After step `i`, with which it went into a trap, it is in that**, or at its end. -/
theorem Wat.into (U : P.Usr c cl ts code' E a) (A : P.Wat c cl ts code' E a Rw) {out : Bool} (h : P.In c cl ts code' E a i) (kc : k i = c) (t : P.Trp c code' a out i)
    (pz : ∃ y, P.Bt i y ∧ Poz L c E Rw (P.nsp c cl ts code' E a i) (P.kn c cl ts code' E a i).1 y (r i)) : P.Nt c cl ts code' E a Rw i (P.X (i + 1)) (r (i + 1)) ∨ P.Nh c cl ts code' E a Rw i (P.X (i + 1)) (r (i + 1)) := by
  obtain ⟨ta, ⟨lo, -⟩, ag, kp⟩ := U.trp i out h kc t
  have ha := A.trp i out kc h t
  have ent : ∀ {y x : Tst} {w' w1 : Ws}, Poz L c E Rw (P.nsp c cl ts code' E a i) (P.kn c cl ts code' E a i).1 y (r i) → Tour L c0 κ y (r i) → Tour L c0 κ x w' → Asks L c0 Z y (r i) c w1 → Nx Z c y (r i) x w' → w' = r i ∧ P.Nt c cl ts code' E a Rw i x (r i) := fun {y x w' w1} pz Ty Tx aq N => by
    obtain ⟨⟨g, hr⟩, q⟩ := pz
    exact Ntr.enter A.ok A.cn A.c16 lo U.env.hi hr ha aq Ty Tx N (fun e => (q.resolve_left fun q => by rw [q] at e; cases e).2.2) (fun e => (A.sm i kc h (e ▸ t)).1) fun e z h1 h2 => ag z (.inl ⟨e, h1, h2⟩)
  obtain ⟨y, b, pz⟩ := pz
  have q := Bt.ind (Q := fun z => Poz L c E Rw (P.nsp c cl ts code' E a i) (P.kn c cl ts code' E a i).1 z (r i) ∨ P.Nt c cl ts code' E a Rw i z (r i)) (fun y x b b' aq N q => by
    rcases q with q | q
    · rw [kc] at N aq
      exact .inr (ent q b.tour b'.tour aq N).2
    · obtain ⟨g', hr⟩ := q.r
      exact .inr ((q.turn A.ok A.cn A.c16 lo U.env.hi b.tour b'.tour N fun _ _ _ _ _ _ _ e => A.nsh b hr e).resolve_right fun q => ta.nend q.te)) b.2 b ⟨P.tn i, .nil⟩ (.inl pz)
  rcases q with q | q
  · have N := P.go i
    have aq := P.aY i
    rw [kc] at N aq
    obtain ⟨e, q⟩ := ent q (P.tY i) (P.tX _) aq N
    rw [e]; exact .inl q
  · exact A.ngo U lo kp q
/-- **And so for as long as it is not back.** -/
theorem Wat.walk (U : P.Usr c cl ts code' E a) (A : P.Wat c cl ts code' E a Rw) {out : Bool} (h : P.In c cl ts code' E a i) (kc : k i = c) (t : P.Trp c code' a out i)
    (pz : ∃ y, P.Bt i y ∧ Poz L c E Rw (P.nsp c cl ts code' E a i) (P.kn c cl ts code' E a i).1 y (r i)) : ∀ d, (∀ j, i < j → j < i + 1 + d → ¬ P.Hmt c ts E i j) →
      P.Nt c cl ts code' E a Rw i (P.X (i + 1 + d)) (r (i + 1 + d)) ∨ P.Nh c cl ts code' E a Rw i (P.X (i + 1 + d)) (r (i + 1 + d))
  | 0, _ => A.into U h kc t pz
  | d + 1, q => by
    obtain ⟨-, ⟨lo, -⟩, -, kp⟩ := U.trp i out h kc t
    have nh := q (i + 1 + d) (by omega) (by omega)
    have bX : P.Bt (i + 1 + d) (P.X (i + 1 + d)) := ⟨.nil, P.tn _⟩
    have w := (A.walk U h kc t pz d fun j h1 h2 => q j h1 (by omega)).resolve_right fun e => nh (e.hmt A.cn bX)
    exact A.ngo U lo kp ((A.ntns U lo (P.tn _) bX ⟨P.tn _, .nil⟩ w).resolve_right fun ⟨x, b, e⟩ => nh (e.hmt A.cn b))
/-- **When it is back from the trap it is at its end**, and what has become of its words is known. -/
theorem Wat.ret (U : P.Usr c cl ts code' E a) (A : P.Wat c cl ts code' E a Rw) {out : Bool} (h : P.In c cl ts code' E a i) (kc : k i = c) (t : P.Trp c code' a out i)
    (pz : ∃ y, P.Bt i y ∧ Poz L c E Rw (P.nsp c cl ts code' E a i) (P.kn c cl ts code' E a i).1 y (r i)) {b : Nat} (f : Fst (P.Hm c cl ts code' E a) i b) : ∃ x, P.Bt b x ∧ P.Nh c cl ts code' E a Rw i x (r b) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = i + 1 + d := ⟨b - (i + 1), by have := f.1; omega⟩
  obtain ⟨-, ⟨lo, -⟩, -⟩ := U.trp i out h kc t
  have bX : P.Bt (i + 1 + d) (P.X (i + 1 + d)) := ⟨.nil, P.tn _⟩
  rcases A.walk U h kc t pz d fun j h1 h2 q => f.2.2 j h1 h2 (.inr (.inr ⟨⟨out, t⟩, q⟩)) with w | w
  · obtain ⟨⟨y, b, ⟨g, hr⟩, -⟩, -⟩ := Hmt.of t f.2.1
    refine (A.ntns U lo b.1 bX b w).resolve_left fun q => ?_
    obtain ⟨g', hr'⟩ := q.r; rw [hr] at hr'; cases hr'
  · exact ⟨_, bX, w⟩

/-! ### In its program -/
/-- From its program, at a step that is none into a trap, it stays in that, running or asleep as it was. -/
theorem Wat.next (U : P.Usr c cl ts code' E a) (A : P.Wat c cl ts code' E a Rw) (h : P.In c cl ts code' E a n) (q : ¬ P.Evt c code' a n ∨ P.Plk c code' a n) (b : P.Bt n y) (hy : Poz L c E Rw (P.nsp c cl ts code' E a n) (P.kn c cl ts code' E a n).1 y (r n)) :
    Poz L c E Rw (P.nsp c cl ts code' E a (n + 1)) (P.kn c cl ts code' E a (n + 1)).1 (P.X (n + 1)) (r (n + 1)) := by
  have nb : k n = c → ¬ P.Blk c code' n ∨ P.Plk c code' a n := fun e => q.imp (fun q b => q ⟨e, .inr b⟩) id
  have on := fun e => A.on n e h (.inr (nb e))
  have hY := Bt.ind (Q := fun z => Poz L c E Rw (P.nsp c cl ts code' E a n) (P.kn c cl ts code' E a n).1 z (r n)) (fun y x b b' _ N ⟨hr, q⟩ => by
    obtain ⟨hr', e⟩ := N.prg A.cn on hr
    refine ⟨hr', q.imp e.trans fun ⟨sl, lo, ρ, nm⟩ => ⟨e.trans sl, lo, ?_⟩⟩
    exact nm.turn A.ok A.cn A.c16 lo U.env.hi (.inr ⟨hr, sl⟩) b.tour b'.tour N fun _ _ _ _ _ _ _ e => A.nsn _ _ _ _ _ _ _ _ _ _ (.inr ⟨hr, sl, rfl⟩) b e) b.2 b ⟨P.tn n, .nil⟩ hy
  obtain ⟨hr, hp⟩ := hY
  obtain ⟨hr', e⟩ := (P.go n).prg A.cn on hr
  obtain ⟨ns, vt⟩ := kn_nx h q
  refine ⟨hr', hp.imp e.trans fun ⟨sl, lo, ρ, nm⟩ => ⟨e.trans sl, by rw [ns]; exact lo, ?_⟩⟩
  rw [ns]
  have nsf : ∀ {C g}, (P.Y n).R c ≠ .sf C g := fun e => by obtain ⟨g, q⟩ := hr; rw [q] at e; cases e
  exact nm.go A.ok A.hκ A.cn A.c16 lo U.env.hi (.inr ⟨hr, sl⟩) (P.tY n) (P.tX _) (P.go n) (P.sp n) (P.o n) (P.aY n) (fun _ _ _ _ _ _ _ e => A.nsn _ _ _ _ _ _ _ _ _ _ (.inr ⟨hr, sl, rfl⟩) ⟨P.tn n, .nil⟩ e)
    (fun _ _ e => absurd e nsf) (fun q => vt (q.resolve_right fun ⟨_, _, e⟩ => nsf e)) (fun kc _ => A.own n kc h (nb kc) sl)
    fun kc f z hz => A.nth n _ (.inr ⟨hr, sl, rfl⟩) kc f z (hz.imp id .inl)
/-- **In its program it runs, or it sleeps and it is known what has become of its words.** -/
theorem Wat.pos (U : P.Usr c cl ts code' E a) (A : P.Wat c cl ts code' E a Rw) (h : P.In c cl ts code' E a n) : ∃ y, P.Bt n y ∧ Poz L c E Rw (P.nsp c cl ts code' E a n) (P.kn c cl ts code' E a n).1 y (r n) := by
  induction h with
  | zero => exact ⟨_, ⟨.nil, P.tn 0⟩, A.start.1, .inl A.start.2⟩
  | @stay m h ne ih =>
    obtain ⟨y, b, hy⟩ := ih
    exact ⟨_, ⟨.nil, P.tn _⟩, A.next U h (.inl ne) b hy⟩
  | @back l m h e f ih =>
    rcases id f.2.1 with ⟨-, ρ, ⟨ρ0, wt, S, d⟩, -⟩ | ⟨q, rfl⟩ | ⟨⟨out, t⟩, -⟩
    · exact ⟨_, ⟨P.tn _, .nil⟩, (S.prg d).1, .inl (S.prg d).2⟩
    · obtain ⟨y, b, hy⟩ := ih
      exact ⟨_, ⟨.nil, P.tn _⟩, A.next U h (.inr q) b hy⟩
    · obtain ⟨x, b, w⟩ := A.ret U h e.1 t ih f
      refine ⟨x, b, w.r, ?_⟩
      obtain ⟨ta, ⟨lo, -⟩, -⟩ := U.trp l out h e.1 t
      have nb : ∀ i, l < i → i < m → ¬ P.In c cl ts code' E a i := fun i h1 h2 q => by
        obtain ⟨b', h3, f'⟩ := q.again h1 h e
        have := f.eq f'; omega
      have pc := w.pc
      rw [ta.u] at pc
      cases out with
      | true => exact .inl pc
      | false =>
        refine .inr ⟨pc, ?_⟩
        rw [nsp_bk h e t.nplk f.1 nb, kn_bk h e t.nplk f.1 nb]
        obtain ⟨ρ, nm⟩ := w.nm
        exact ⟨lo, ρ, nm.wd.congrV (fun z h1 h2 => lay_in (D := fun y => P.Trp c code' a false l ∧ (((ts l).sp.toNat ≤ y ∧ y < E.hi) ∨ Vsb E y)) ⟨t, .inl ⟨h1, h2⟩⟩) U.env.hi, nm.pb, nm.co, nm.fx⟩
/-- **Out of a blocking call, what has become of the words of its stack is known**, whatever the first thread has collected meanwhile, and the program is told. -/
theorem Wat.woke (U : P.Usr c cl ts code' E a) (A : P.Wat c cl ts code' E a Rw) (h : P.In c cl ts code' E a i) (kc : k i = c) (t : P.Trp c code' a true i) (p : P.In c cl ts code' E a (bkOf (P.Hm c cl ts code' E a) i)) : (P.gO c cl ts code' E a i).tm := by
  have f := h.fst (t.evt kc) p
  obtain ⟨x, b, w⟩ := A.ret U h kc t (A.pos U h) f
  obtain ⟨ta, ⟨lo, -⟩, -⟩ := U.trp i true h kc t
  have u : (ts i).u = 1 := ta.u
  have fr := run_fr b.tour A.cn (w.pc.trans (ite_eq_right (by omega)))
  obtain ⟨ρ, nm⟩ := w.nm
  have wd := nm.wd
  rw [bm_fr fr] at wd
  have sm := (A.sm i kc h t).2
  have fx : ∀ i', i' = 26 ∨ i' = 29 → ρ (((r i).m c).reg i') = ((r i).m c).reg i' := fun i' hi => (sm i' hi).elim (nm.fx.2 _) fun q => nm.fx.1 _ (.inl q)
  have W : P.Wk c cl ts code' E a i (bkOf (P.Hm c cl ts code' E a) i) ρ := ⟨wd, ⟨fx 26 (.inl rfl), fx 29 (.inr rfl)⟩, nm.fx.1⟩
  exact gO_tm t ⟨ρ, W⟩

/-! ### In a call -/
/-- **While it is in a call it is in one of the places that are known**, whatever the others do: on its way to the flag, looking at it or parked, on its way back, or in a collection of its own heap.  And its words have become what `ρ` says. -/
theorem away (U : P.Usr c cl ts code' E a) (A : P.Wat c cl ts code' E a Rw) : ∀ {n : Nat}, P.Wtg c cl ts code' E a i n → ∃ ρ wt, Wt.Is L c0 κ (cl i) c E ((r (i + 1)).m c) ρ (P.Y n) (r n) wt ∧ Fxs E L.base ρ := by
  have toY : ∀ {n ρ wt}, P.Wtg c cl ts code' E a i n → Wt.Is L c0 κ (cl i) c E ((r (i + 1)).m c) ρ (P.X n) (r n) wt → Fxs E L.base ρ → ∃ ρ wt, Wt.Is L c0 κ (cl i) c E ((r (i + 1)).m c) ρ (P.Y n) (r n) wt ∧ Fxs E L.base ρ := fun {n ρ wt} h I fx => by
    obtain ⟨oO, oV, h0, -⟩ := U.cll i h.1.1 h.1.2.1 h.1.2.2
    exact Wt.tns oO oV (P.tn n) I fx (P.tX n) (fun y ρ wt T1 T2 e I => A.aks i n y ρ wt h e ⟨T1, T2⟩ I) (fun y X0 m0 r' g m1 n' l T1 T2 e => A.sees i n y X0 m0 r' g m1 n' l h ⟨T1, T2⟩ e) h0
  intro n h
  obtain ⟨d, rfl⟩ : ∃ d, n = i + 1 + d := ⟨n - (i + 1), by have := h.2.1; omega⟩
  induction d with
  | zero =>
    obtain ⟨oO, oV, h0, -⟩ := U.cll i h.1.1 h.1.2.1 h.1.2.2
    obtain ⟨y, b, hr, hp⟩ := A.pos U h.1.1
    have hp := hp.resolve_right fun q => A.cal i y h.1.2.1 h.1.1 h.1.2.2 b q.1
    have on := fun e => A.on i e h.1.1 (.inl h.1.2.2)
    obtain ⟨⟨g, hr⟩, hp⟩ := (P.go i).keep A.cn on (b.2.keep A.cn on ⟨hr, hp⟩)
    exact toY h (Wt.start oO oV (P.tX (i + 1)) hr hp h0) .id
  | succ d ih =>
    have h' : P.Wtg c cl ts code' E a i (i + 1 + d) := ⟨h.1, Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_add_right _ _), fun j h1 h2 => h.2.2 j h1 (Nat.lt_succ_of_lt h2)⟩
    obtain ⟨ρ, wt, I, fx⟩ := ih h'
    obtain ⟨oO, oV, h0, -⟩ := U.cll i h.1.1 h.1.2.1 h.1.2.2
    obtain ⟨ρ', wt', I', fx'⟩ := Wt.go A.ok A.hκ oO oV I fx (P.tY _) (P.tX _) (P.go _) (P.sp _) (P.o _) (fun e => A.aks i _ _ ρ wt h' e ⟨P.tn _, .nil⟩ I) (P.aY _)
      (fun X0 m0 r' g m1 n' l e => A.sees i _ _ X0 m0 r' g m1 n' l h' ⟨P.tn _, .nil⟩ e) (A.oth i _ h')
      (fun dn => by
        obtain ⟨ρ1, hm, f1⟩ := Wt.home oO oV h0 I dn fx
        exact h.2.2 (i + 1 + d) h'.2.1 (Nat.lt_succ_self _) (.inl ⟨h.1.2.2, ρ1, ⟨ρ, wt, I, dn⟩, hm, f1⟩)) h0
    exact toY h I' fx'

variable {B : Prog} {ent obj : Nat → Nat} {adr : Nat → Nat → Nat} {cch : Nat → Nat → Cache} {f z hd : Nat} {F : Fn} {s t : Mvmproof.S} {up : List (Option UInt64)} {ce : Option UInt64} {Lh : List Hfr} {ws ws' : List Mvmproof.Ev}
  {K Kr : Nat → Bool} {gs : List Nat} {l0 : List KEv}

/-- **Where a thread is that does not come to the end of its program's run**: it makes no more steps at all; or it is for ever in the call that it made with step `i`; or for ever in the trap that it went into with step `i`, asleep or waiting for the flag, and it is known what has become of its words; or it has come to a blank word of `code'` that is neither the collector's first nor a poll's nor a trap's. -/
def Stays (P : Pth L c0 κ Z r k) (c : Nat) (cl : Nat → Cll) (ts : Nat → Sf) (code' : List UInt32) (E : Env) (a : UInt64) (Rw : UInt64 → Prop) : Prop :=
  (∃ n, ∀ i, n ≤ i → k i ≠ c) ∨ (∃ i, ((r i).m c).pc = a ∧ ∀ n, i < n → ∃ ρ wt, Wt.Is L c0 κ (cl i) c E ((r (i + 1)).m c) ρ (P.Y n) (r n) wt ∧ Fxs E L.base ρ) ∨
    (∃ i out, (k i = c ∧ P.In c cl ts code' E a i ∧ P.Trp c code' a out i) ∧ ∀ n, i < n → P.Nt c cl ts code' E a Rw i (P.X n) (r n)) ∨
    ∃ i, k i = c ∧ P.In c cl ts code' E a i ∧ ((r i).m c).pc ≠ a ∧ P.Blk c code' i ∧ ¬ P.Plk c code' a i ∧ ∀ out, ¬ P.Trp c code' a out i

theorem stays (U : P.Usr c cl ts code' E a) (A : P.Wat c cl ts code' E a Rw) (h : ∀ i, n ≤ i → k i = c → ¬ P.In c cl ts code' E a i) : P.Stays c cl ts code' E a Rw := by
  rcases Inn.last (St := fun i => k i = c) (fun _ e => e.1) h with q | ⟨i, h1, e, nb⟩
  · exact .inl q
  have nh : ∀ j, i < j → ¬ P.Hm c cl ts code' E a i j := fun j h1 q => by
    obtain ⟨b, hb, mn⟩ := least (p := fun j => i < j ∧ P.Hm c cl ts code' E a i j) ⟨h1, q⟩
    exact nb b ⟨hb.1, hb.2, fun j h1 h2 q => mn j h2 ⟨h1, q⟩⟩
  by_cases pc : ((r i).m c).pc = a
  · exact .inr (.inl ⟨i, pc, fun n lt => away U A ⟨⟨h1, e.1, pc⟩, lt, fun j h1 _ => nh j h1⟩⟩)
  by_cases t : ∃ out, P.Trp c code' a out i
  · obtain ⟨out, t⟩ := t
    have nt : ∀ j, i < j → ¬ P.Hmt c ts E i j := fun j h1 q => nh j h1 (.inr (.inr ⟨⟨out, t⟩, q⟩))
    refine .inr (.inr (.inl ⟨i, out, ⟨e.1, h1, t⟩, fun n lt => ?_⟩))
    obtain ⟨d, rfl⟩ : ∃ d, n = i + 1 + d := ⟨n - (i + 1), by omega⟩
    exact (A.walk U h1 e.1 t (A.pos U h1) d fun j h1 _ => nt j h1).resolve_right fun q => nt _ lt (q.hmt A.cn ⟨.nil, P.tn _⟩)
  · exact .inr (.inr (.inr ⟨i, e.1, h1, pc, e.2.resolve_left pc, fun q => nb _ q.fst, fun out q => t ⟨out, q⟩⟩))

/-- **A compiled function's run in a thread that others stop**, and that may sleep while they collect: what its bytecode's run returns it returns, however often it finds the flag up, calls the collector and waits, or collects its own heap, or makes a blocking call, while the first thread moves its words; or it is in one of the places of `Stays`. -/
theorem returnsO (U : P.Usr c cl ts code' E a) (A : P.Wat c cl ts code' E a Rw) (hP : Placed B code' L.base ent obj adr cch) (hf : B.fn f = some F)
    (h : Runs ((P.seat c cl ts code' E a).env r k κ E l0.length) B f 0 z (start s up ce hd hd ws) K (.ret t Kr ws' gs))
    (hp : B.pad f = none ∧ ((r 0).m c).pc.toNat = L.base + 4 * ent f ∨ ((r 0).m c).pc.toNat = L.base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce ((r 0).m c)) (hz : ((r 0).m c).sp.toNat = E.lo + z) (htp : ((r 0).m c).tp = tpOf ((P.seat c cl ts code' E a).env r k κ E l0.length) ws) (hW : Win E.fs Lh ((r 0).m c).mem) (hL : Lh.length = hd + 1)
    (hlog : LogOkA E.O ws l0) (h28 : ((r 0).m c).reg 28 = a) :
    (∃ n m l, Back ((P.seat c cl ts code' E a).env r k κ E l0.length) gs Lh t Kr ws' ((r 0).m c) m l ∧ (P.seat c cl ts code' E a).Run r m n) ∨ P.Stays c cl ts code' E a Rw :=
  (Seat.returns U.ok A.hκ (fun n _ => seat_fix n) .zero hP hf h hp hE hz htp hW hL hlog h28).imp id fun ⟨_, q⟩ => stays U A q
end Pth
end
end A64proof.Gcr
