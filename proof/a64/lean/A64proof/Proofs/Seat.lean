import A64proof.Proofs.AmongX
import A64proof.Proofs.SeatStep

/-!
# The run of any thread among the others

`Pth.among` is about the first thread: it speaks of that thread's calls, in which it collects.  Here the thread is any one, and what it does besides its program is a list of events: with some step it goes into something that is one step for the program, and at some later moment it is back, or never.  A call of the collector is such a thing, a trap into a safe region or
out of one, and the load of the flag in a poll.  Others write into memory meanwhile; what the program would have there, had nobody done so, is `V`.  `Seat`: when it is in its program, which steps are events, when it is back and what had then been done.  `Seat.Ok`: **all that is asked**.  `Seat.among`: it makes the run that it would make alone, and `Seat.returns`: what its bytecode's run returns it returns.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- Thread `c` of a run.  `P n`: before step `n` it is in its program.  `S n`: step `n` is an event of its; `bk n`: when it is back from that; `g n`: what it finds then; `e n`: the event makes one more entry than that in the program's log.  `V n`: memory as the program knows it before step `n`. -/
structure Seat where
  c : Nat
  P : Nat → Prop
  S : Nat → Prop
  bk : Nat → Nat
  g : Nat → Gc
  e : Nat → Nat
  V : Nat → Nat → UInt8

section
variable {L : Wl} {κ : Nat → Ans} {r : Nat → Ws} {k : Nat → Nat} {m m' : A64proof.A} {l l' : List KEv} {E : Env} {a : UInt64} {code' : List UInt32} {c0 n n' : Nat}

namespace Seat
variable (T : Seat) (r k)
/-- It asks the kernel something with step `n`, or the clock. -/
def Sys (n : Nat) : Prop := (k n = T.c ∧ T.P n ∧ ¬ T.S n) ∧ ((r (n + 1)).lg T.c).length ≠ ((r n).lg T.c).length
open Classical in
/-- How many entries step `n` makes in the program's log: a call of the collector two, another event one, and a question one. -/
noncomputable def en (n : Nat) : Nat := if T.S n then T.e n + 1 else if T.Sys r k n then 1 else 0
/-- And all before step `n`. -/
noncomputable def cn : Nat → Nat
  | 0 => 0
  | n + 1 => cn n + T.en r k n
open Classical in
/-- **What an event did** that had `l` in the log when it began, `c0` having been in it at first. -/
noncomputable def gc (c0 l : Nat) : Gc := if h : ∃ n, T.S n ∧ l = c0 + T.cn r k n then T.g (Classical.choose h) else {}
open Classical in
/-- **What was answered.** -/
noncomputable def ans (κ : Nat → Ans) (c0 l : Nat) : Ans := if h : ∃ n, T.Sys r k n ∧ l = c0 + T.cn r k n then κ ((r (Classical.choose h)).lg T.c).length else κ 0
/-- **The machine as the program knows it** before step `n`. -/
def vw (n : Nat) : A64proof.A := { (r n).m T.c with mem := T.V n }
end Seat

/-- **What is asked of the thread and of the others.**  `code'` is the code that the program is said to run: it has no step at the collector's first word, and the other events' first words are blank. -/
structure Seat.Ok (T : Seat) (L : Wl) (κ : Nat → Ans) (r : Nat → Ws) (k : Nat → Nat) (code' : List UInt32) (E : Env) (a : UInt64) : Prop where
  o : ∀ n, (r n).Own κ L (k n) (r (n + 1))
  sub : ∀ {κ : Nat → Ans} {x y : A64proof.A × List KEv}, A64proof.stepK κ code' L.base x = some y → A64proof.stepK κ L.code L.base x = some y
  no : ∀ {κ : Nat → Ans} {x : A64proof.A × List KEv}, x.1.pc = a → A64proof.stepK κ code' L.base x = none
  /-- it stays in its program, whoever makes a step, but for the events -/
  stay : ∀ n, T.P n → ¬ T.S n → T.P (n + 1)
  /-- an event is a step of its program, at the collector's first word or at a blank one; and there is no other step there -/
  ev : ∀ n, T.S n → k n = T.c ∧ T.P n
  at_ : ∀ n, k n = T.c → T.P n → (T.S n ↔ (((r n).m T.c).pc = a ∨ ∃ i, ((r n).m T.c).pc.toNat = L.base + 4 * i ∧ code'[i]? = some 0))
  /-- what it knows of memory: at first all; its steps change it as they would alone, and the others' do not -/
  v0 : T.V 0 = (r 0).mem
  own : ∀ n, k n = T.c → T.P n → ¬ T.S n → ∀ y, A64proof.stepK κ L.code L.base (T.vw r n, (r n).lg T.c) = some y → T.V (n + 1) = y.1.mem
  oth : ∀ n, k n ≠ T.c → T.P n → T.V (n + 1) = T.V n
  /-- its steps load no byte that is not as it knows it -/
  off : ∀ n, k n = T.c → T.P n → ¬ T.S n → Off (fun y => (r n).mem y ≠ T.V n y) (lch L.code L.base ((r n).m T.c))
  /-- it has no LDAXR, STLXR or CLREX but in the events, and makes no thread -/
  ex : ∀ n, k n = T.c → T.P n → ¬ T.S n → ∀ i, insAt L.code L.base ((r n).m T.c) = some i → isEx i = false
  clr : ∀ n, k n = T.c → T.P n → ¬ T.S n → fetch L.code L.base ((r n).m T.c).pc.toNat ≠ some wClrex
  svc : ∀ n, k n = T.c → T.P n → ¬ T.S n → fetch L.code L.base ((r n).m T.c).pc.toNat = some wSvc → nrOkA (((r n).m T.c).reg 8) = true
  /-- it is back at `bk n` and not before, or never -/
  back : ∀ n, T.S n → (n < T.bk n ∧ T.P (T.bk n) ∧ ∀ i, n < i → i < T.bk n → ¬ T.P i) ∨ ∀ i, n < i → ¬ T.P i
  /-- what it finds when it is back from a call -/
  call : ∀ n, T.S n → T.P (T.bk n) → ∀ M va tp, AtGw E L.base a M va tp (T.vw r n) → T.e n = 1 ∧ ∀ l, (T.g n).Did E (T.vw r n) l (T.vw r (T.bk n)) (l2 (T.vw r (T.bk n)) l)
  /-- from a trap -/
  trap : ∀ n, T.S n → T.P (T.bk n) → ∀ out, AtTr E code' L.base out (T.vw r n) → (T.g n).tr → T.e n = 0 ∧ ∀ l, (T.g n).DidT E out (T.vw r n) l (T.vw r (T.bk n)) (⟨clkCall false, T.V (T.bk n)⟩ :: l)
  wake : ∀ n, T.S n → T.P (T.bk n) → AtTr E code' L.base true (T.vw r n) → (T.g n).tm → T.e n = 0 ∧ ∀ l, (T.g n).DidM E (T.vw r n) l (T.vw r (T.bk n)) (⟨clkCall false, T.V (T.bk n)⟩ :: l)
  /-- and from a poll's load: the next step -/
  look : ∀ n, T.S n → T.P (T.bk n) → AtLk code' L.base (T.vw r n) → ∀ v, (T.g n).lk = some v → T.e n = 0 ∧ T.vw r (T.bk n) = (T.vw r n).looked v

namespace Seat
variable {T : Seat}

open Classical in
theorem en_S (h : T.S n) : 0 < T.en r k n := by unfold en; rw [ite_eq_left h]; exact Nat.succ_pos _
open Classical in
theorem en_s (h : T.S n) : T.en r k n = T.e n + 1 := by unfold en; rw [ite_eq_left h]
open Classical in
theorem en_y (h : T.Sys r k n) : T.en r k n = 1 := by unfold en; rw [ite_eq_right h.1.2.2, ite_eq_left h]
open Classical in
theorem en_n (h : ¬ T.S n) (h' : ¬ T.Sys r k n) : T.en r k n = 0 := by unfold en; rw [ite_eq_right h, ite_eq_right h']
theorem cn_le (h : n ≤ n') : T.cn r k n ≤ T.cn r k n' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
theorem cn_lt (p : 0 < T.en r k n) (h : n < n') : T.cn r k n < T.cn r k n' :=
  Nat.lt_of_lt_of_le (show T.cn r k n < T.cn r k n + T.en r k n by omega) (cn_le (n := n + 1) h)
theorem cn_inj (p : 0 < T.en r k n) (p' : 0 < T.en r k n') (e : c0 + T.cn r k n = c0 + T.cn r k n') : n = n' := by
  rcases Nat.lt_trichotomy n n' with h | h | h
  · have := cn_lt p h; omega
  · exact h
  · have := cn_lt p' h; omega
theorem gc_at (h : T.S n) : T.gc r k c0 (c0 + T.cn r k n) = T.g n := by
  have q : ∃ n', T.S n' ∧ c0 + T.cn r k n = c0 + T.cn r k n' := ⟨n, h, rfl⟩
  unfold gc; rw [dite_eq_left q]
  obtain ⟨h', e⟩ := Classical.choose_spec q
  rw [← cn_inj (en_S h) (en_S h') e]
theorem ans_at (h : T.Sys r k n) : T.ans r k κ c0 (c0 + T.cn r k n) = κ ((r n).lg T.c).length := by
  have q : ∃ n', T.Sys r k n' ∧ c0 + T.cn r k n = c0 + T.cn r k n' := ⟨n, h, rfl⟩
  unfold ans; rw [dite_eq_left q]
  obtain ⟨h', e⟩ := Classical.choose_spec q
  have p : ∀ {n}, T.Sys r k n → 0 < T.en r k n := fun h => by rw [en_y h]; decide
  rw [← cn_inj (p h) (p h') e]
/-- What `gc` says is what some event did, or that the words stay. -/
theorem gc_cases (l : Nat) : (∃ n, T.S n ∧ T.gc r k c0 l = T.g n) ∨ T.gc r k c0 l = {} := by
  by_cases h : ∃ n, T.S n ∧ l = c0 + T.cn r k n
  · obtain ⟨n, h, rfl⟩ := h; exact .inl ⟨n, h, gc_at h⟩
  · right; unfold gc; rw [dite_eq_right h]

/-- **Its machine is `m`**, as the program knows it. -/
def Run (T : Seat) (r : Nat → Ws) (m : A64proof.A) (n : Nat) : Prop := T.P n ∧ m = T.vw r n

variable (A : T.Ok L κ r k code' E a)
include A

/-- **While the others make steps** it stays as it was. -/
theorem Ok.wait (R : T.Run r m n) : ∀ d, (∀ i, i < d → k (n + i) ≠ T.c) → T.Run r m (n + d) ∧ T.cn r k (n + d) = T.cn r k n
  | 0, _ => ⟨R, rfl⟩
  | d + 1, hk => by
    obtain ⟨⟨p, hg⟩, e⟩ := Ok.wait R d fun i hi => hk i (by omega)
    have k0 := hk d (Nat.lt_succ_self d)
    have ns : ¬ T.S (n + d) := fun s => k0 (A.ev _ s).1
    refine ⟨⟨A.stay _ p ns, hg.trans ?_⟩, ?_⟩
    · show T.vw r (n + d) = ({ (r (n + d + 1)).m T.c with mem := T.V (n + d + 1) } : A64proof.A)
      rw [((A.o (n + d)).ne (Ne.symm k0)).1, A.oth _ k0 p]; rfl
    · show T.cn r k (n + d) + T.en r k (n + d) = _
      rw [en_n ns fun s => k0 s.1.1]; exact e
/-- Its next step, if it makes one. -/
theorem Ok.next (R : T.Run r m n) : (∃ n', k n' = T.c ∧ T.Run r m n' ∧ T.cn r k n' = T.cn r k n) ∨ ∀ i, n ≤ i → k i ≠ T.c := by
  by_cases c : ∃ d, k (n + d) = T.c
  · obtain ⟨d, q, mn⟩ := c.elim fun d h => least (p := fun d => k (n + d) = T.c) h
    obtain ⟨h1, h2⟩ := A.wait R d mn
    exact .inl ⟨_, q, h1, h2⟩
  · exact .inr fun i hi e => c ⟨i - n, by rw [Nat.add_sub_cancel' hi]; exact e⟩

/-- **It makes the step of the run alone.** -/
theorem Ok.step (hκ : ∀ j M, (κ j).put M = M) (e : stepK (T.ans r k κ c0) code' L.base (m, l) = some (m', l')) (k0 : k n = T.c) (R : T.Run r m n) (hl : l.length = c0 + T.cn r k n) :
    T.Run r m' (n + 1) ∧ l'.length = c0 + T.cn r k (n + 1) := by
  obtain ⟨p, rfl⟩ := R
  have ns : ¬ T.S n := fun s => by
    rcases (A.at_ n k0 p).mp s with q | ⟨i, q, w⟩
    · rw [A.no (by show ((r n).m T.c).pc = a; exact q)] at e; cases e
    · obtain ⟨hi, w'⟩ := List.getElem?_eq_some_iff.mp w
      have q' := step_blank0 (κ := T.ans r k κ c0) (code := code') (base := L.base) (m := T.vw r n) (l := l) hi q
      have b : blank code' i = code' := by unfold blank; rw [← w']; exact List.set_getElem_self hi
      rw [b, e] at q'; cases q'
  obtain ⟨s, so, sw⟩ := A.o n
  rw [k0] at so sw
  have st := OwnX.stepK so (A.ex n k0 p ns) (A.clr n k0 p ns)
  have sm : (r (n + 1)).m T.c = s.1.1 := by rw [sw]; exact Ws.put_eq.1
  have sl : (r (n + 1)).lg T.c = s.1.2 := by rw [sw]; exact Ws.put_eq.2.1
  have st : stepK κ L.code L.base ({ T.vw r n with mem := (r n).mem }, (r n).lg T.c) = some s.1 := st
  have sy : s.1.2 ≠ (r n).lg T.c → T.Sys r k n := fun ne => ⟨⟨k0, p, ns⟩, by
    rw [sl]
    rcases stepK_tp st with q | q
    · exact absurd q.2 ne
    · rw [q.1]; exact Nat.succ_ne_self _⟩
  obtain ⟨M1, L1, e1, -, q⟩ := stepK_same (D := fun y => (r n).mem y ≠ T.V n y) (lg := (r n).lg T.c) hκ (A.sub e) (fun y h => Classical.not_not.mp h) (A.off n k0 p ns) (A.svc n k0 p ns)
    fun z hz ne => by
      rw [st] at hz; cases hz
      rw [hl]; exact ans_at (sy ne)
  -- and the program's own memory makes it, too
  obtain ⟨M2, L2, e2, a2, -⟩ := stepK_same (D := fun _ => False) (κ := κ) (N := T.V n) (lg := (r n).lg T.c) hκ (A.sub e) (fun _ _ => rfl) (fun _ _ _ _ => id) (A.svc n k0 p ns)
    fun z hz ne => by
      rw [hl]; refine ans_at (sy ?_)
      intro z1
      have hz : stepK κ L.code L.base (T.vw r n, (r n).lg T.c) = some z := hz
      obtain ⟨M3, L3, e3, -, q3⟩ := stepK_same (D := fun y => (r n).mem y ≠ T.V n y) (κ := κ) (κ' := κ) (N := (r n).mem) (lg := (r n).lg T.c) hκ (m1 := z.1) (l1 := z.2) hz (fun y h => Classical.not_not.mp h) (A.off n k0 p ns) (A.svc n k0 p ns) fun _ _ _ => rfl
      rw [st] at e3
      have := congrArg (fun x : Option (A64proof.A × List KEv) => x.map (·.2)) e3
      simp only [Option.map_some, Option.some.injEq] at this
      rcases q3 with q3 | ⟨a, b, q3, q4⟩
      · exact ne q3.1
      · rw [q4, z1] at this; exact absurd (congrArg List.length this) (by simp)
  obtain ⟨⟨s1, sL⟩, s2⟩ := s
  rw [st] at e1; cases Option.some.inj e1
  refine ⟨⟨A.stay n p ns, ?_⟩, ?_⟩
  · show m' = { (r (n + 1)).m T.c with mem := T.V (n + 1) }
    rw [A.own n k0 p ns _ e2, sm]
    show m' = { m' with mem := M2 }
    rw [funext fun y => a2 y id]
  show _ = c0 + (T.cn r k n + T.en r k n)
  rcases q with ⟨q1, q2⟩ | ⟨u, v, q1, q2⟩
  · rw [q1, en_n ns fun h => h.2 (by rw [sl]; exact congrArg _ q2)]; exact hl
  · rw [q1, en_y (sy fun q => by rw [q2] at q; exact absurd (congrArg List.length q) (by simp)), List.length_cons]; omega

/-- While it is away nothing is counted. -/
theorem Ok.gone {b : Nat} (h : ∀ i, n < i → i < b → ¬ T.P i) (lt : n < b) : T.cn r k b = T.cn r k n + T.en r k n := by
  obtain ⟨d, rfl⟩ : ∃ d, b = n + 1 + d := ⟨b - (n + 1), by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    have np := h (n + 1 + d) (by omega) (by omega)
    show T.cn r k (n + 1 + d) + T.en r k (n + 1 + d) = _
    rw [ih (fun i h1 h2 => h i h1 (by omega)) (by omega), en_n (fun s => np (A.ev _ s).2) fun s => np s.1.2.1]; rfl
/-- **An event**: it is back from it, or never. -/
theorem Ok.evt (s : T.S n) :
    (T.P (T.bk n) ∧ T.Run r (T.vw r (T.bk n)) (T.bk n) ∧ T.cn r k (T.bk n) = T.cn r k n + T.en r k n) ∨ ∀ i, n < i → ¬ T.P i := by
  rcases A.back n s with ⟨lt, p, nb⟩ | q
  · exact .inl ⟨p, ⟨p, rfl⟩, A.gone nb lt⟩
  · exact .inr q

/-- **The thread makes the run that it would make alone**, whatever the others do: from any moment at which it is in its program, as that run is, it comes to where that run comes; or from some moment on it makes no more steps in its program. -/
theorem Ok.among (hκ : ∀ j M, (κ j).put M = M) {Q : A64proof.A → List KEv → Prop} (G : GoesG (T.gc r k c0) E (T.ans r k κ c0) code' L.base a Q m l) :
    ∀ {n : Nat}, T.Run r m n → l.length = c0 + T.cn r k n →
      (∃ n' m' l', Q m' l' ∧ T.Run r m' n' ∧ l'.length = c0 + T.cn r k n') ∨ ∃ n', ∀ i, n' ≤ i → k i = T.c → ¬ T.P i := by
  have quit : ∀ {n}, (∀ i, n ≤ i → k i ≠ T.c) → ∃ n', ∀ i, n' ≤ i → k i = T.c → ¬ T.P i := fun {n} h => ⟨n, fun i hi e => absurd e (h i hi)⟩
  have gone : ∀ {n}, (∀ i, n < i → ¬ T.P i) → ∃ n', ∀ i, n' ≤ i → k i = T.c → ¬ T.P i := fun {n} h => ⟨n + 1, fun i hi _ => h i hi⟩
  -- a call, whichever
  have coll : ∀ {m l M va tp}, AtGw E L.base a M va tp m → (∀ m1 l1, (T.gc r k c0 l.length).Did E m l m1 l1 → ∀ {n}, T.Run r m1 n → l1.length = c0 + T.cn r k n →
      (∃ n' m' l', Q m' l' ∧ T.Run r m' n' ∧ l'.length = c0 + T.cn r k n') ∨ ∃ n', ∀ i, n' ≤ i → k i = T.c → ¬ T.P i) → ∀ {n}, T.Run r m n → l.length = c0 + T.cn r k n →
      (∃ n' m' l', Q m' l' ∧ T.Run r m' n' ∧ l'.length = c0 + T.cn r k n') ∨ ∃ n', ∀ i, n' ≤ i → k i = T.c → ¬ T.P i := fun {m l M va tp} at_ ih {n} R hl => by
    rcases A.next R with ⟨n1, k1, R1, e1⟩ | q
    case inr => exact .inr (quit q)
    obtain rfl := R1.2
    have pc : ((r n1).m T.c).pc = a := at_.pc
    have s := (A.at_ n1 k1 R1.1).mpr (.inl pc)
    rcases A.evt s with ⟨p, R2, e2⟩ | q
    case inr => exact .inr (gone q)
    obtain ⟨ee, D⟩ := A.call n1 s p M va tp at_
    refine ih (T.vw r (T.bk n1)) (l2 (T.vw r (T.bk n1)) l) ?_ R2 ?_
    · rw [hl, ← e1, gc_at s]; exact D l
    · rw [e2, en_s s, ee]; show l.length + 2 = _; omega
  -- a blank word
  have blk : ∀ {m} {n : Nat} {i : Nat}, T.Run r m n → m.pc.toNat = L.base + 4 * i → code'[i]? = some 0 →
      (∃ n1, T.Run r m n1 ∧ T.S n1 ∧ T.cn r k n1 = T.cn r k n ∧ T.P (T.bk n1) ∧ T.Run r (T.vw r (T.bk n1)) (T.bk n1) ∧ T.cn r k (T.bk n1) = T.cn r k n + (T.e n1 + 1)) ∨ ∃ n', ∀ i, n' ≤ i → k i = T.c → ¬ T.P i :=
    fun {m n i} R hp w => by
      rcases A.next R with ⟨n1, k1, R1, e1⟩ | q
      case inr => exact .inr (quit q)
      have pc : ((r n1).m T.c).pc = m.pc := by rw [R1.2]; rfl
      have s := (A.at_ n1 k1 R1.1).mpr (.inr ⟨i, by rw [pc]; exact hp, w⟩)
      rcases A.evt s with ⟨p, R2, e2⟩ | q
      · exact .inl ⟨n1, R1, s, e1, p, R2, by rw [e2, en_s s, e1]⟩
      · exact .inr (gone q)
  have first : ∀ {u : UInt32} {t : List UInt32} {i : Nat}, (u :: t) <+: code'.drop i → code'[i]? = some u := fun {u t i} ⟨_, h⟩ => by
    have := congrArg (·[0]?) h
    simp only [List.cons_append, List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at this
    exact this.symm
  induction G with
  | here q => exact fun R hl => .inl ⟨_, _, _, q, R, hl⟩
  | step e _ ih =>
    intro n R hl
    rcases A.next R with ⟨n1, k1, R1, e1⟩ | q
    · obtain ⟨R2, l2⟩ := A.step hκ e k1 R1 (by rw [hl, e1])
      exact ih R2 l2
    · exact .inr (quit q)
  | @coll m l _ _ _ at_ _ _ ih => exact coll ⟨at_.pc, at_.r28, at_.r18, at_.low, at_.top, at_.r24, at_.heap, at_.cfg, at_.al, at_.tp, at_.r30, by show upd m.reg 25 1 25 ≠ 0; unfold upd; rw [ite_eq_left rfl]; decide⟩ fun m1 l1 d => ih m1 l1 d
  | wait at_ _ _ ih => exact coll at_ fun m1 l1 d => ih m1 l1 d
  | @trap m l out at_ tr _ ih =>
    intro n R hl
    obtain ⟨i, ep, t, lt⟩ := at_.at_
    rcases blk R ep (first t) with ⟨n1, ⟨-, rfl⟩, s, e1, p, R2, e2⟩ | q
    case inr => exact .inr q
    have eg : T.gc r k c0 l.length = T.g n1 := by rw [hl, ← e1, gc_at s]
    rw [eg] at tr
    obtain ⟨ee, D⟩ := A.trap n1 s p out at_ tr
    exact ih _ _ (by rw [eg]; exact D l) R2 (by rw [e2, List.length_cons]; omega)
  | @wake m l at_ tr _ ih =>
    intro n R hl
    obtain ⟨i, ep, t, lt⟩ := at_.at_
    rcases blk R ep (first t) with ⟨n1, ⟨-, rfl⟩, s, e1, p, R2, e2⟩ | q
    case inr => exact .inr q
    have eg : T.gc r k c0 l.length = T.g n1 := by rw [hl, ← e1, gc_at s]
    rw [eg] at tr
    obtain ⟨ee, D⟩ := A.wake n1 s p at_ tr
    exact ih _ _ (by rw [eg]; exact D l) R2 (by rw [e2, List.length_cons]; omega)
  | @look m l v at_ lk _ ih =>
    intro n R hl
    obtain ⟨i, ep, t, lt⟩ := at_.at_
    rcases blk R ep (first t) with ⟨n1, ⟨-, rfl⟩, s, e1, p, R2, e2⟩ | q
    case inr => exact .inr q
    have eg : T.gc r k c0 l.length = T.g n1 := by rw [hl, ← e1, gc_at s]
    rw [eg] at lk
    obtain ⟨ee, D⟩ := A.look n1 s p at_ v lk
    exact ih (T.g n1).n1 (fun x _ => by rw [eg]) ⟨p, D.symm⟩ (by rw [e2, List.length_cons]; omega)

/-- `E` with what the events of this run did, and what the kernel answered. -/
noncomputable def env (T : Seat) (r : Nat → Ws) (k : Nat → Nat) (κ : Nat → Ans) (E : Env) (c0 : Nat) : Env := { E with gc := T.gc r k c0, kern := T.ans r k κ c0 }
end Seat
end

section
variable {L : Wl} {κ : Nat → Ans} {r : Nat → Ws} {k : Nat → Nat} {E : Env} {a : UInt64} {code' : List UInt32} {T : Seat}
variable {B : Prog} {ent obj : Nat → Nat} {adr : Nat → Nat → Nat} {cch : Nat → Nat → Cache} {f z hd : Nat} {F : Fn} {s t : Mvmproof.S} {up : List (Option UInt64)} {ce : Option UInt64} {Lh : List Hfr} {ws ws' : List Mvmproof.Ev}
  {K Kr : Nat → Bool} {R : End} {gs : List Nat} {l0 : List KEv}

/-- The events leave addresses alone, if each does. -/
theorem Seat.env_ok {c0 : Nat} (h : ∀ n, T.S n → ∀ w : UInt64, ((E.lo ≤ w.toNat ∧ w.toNat ≤ E.hi) ∨ ∃ b, w.toNat = L.base + 4 * b) → (T.g n).ρ w = w) : (T.env r k κ E c0).GcOk L.base := by
  have key : ∀ l (w : UInt64), ((E.lo ≤ w.toNat ∧ w.toNat ≤ E.hi) ∨ ∃ b, w.toNat = L.base + 4 * b) → (T.gc r k c0 l).ρ w = w := fun l w hw => by
    rcases Seat.gc_cases (T := T) (r := r) (k := k) (c0 := c0) l with ⟨n, s, e⟩ | e
    · rw [e]; exact h n s w hw
    · rw [e]; rfl
  exact ⟨fun n w h1 h2 => key n w (.inl ⟨h1, h2⟩), fun n w b h => key n w (.inr ⟨b, h⟩)⟩

/-- **A compiled function's run in thread `c`, among the others**: what its bytecode's run comes to, the thread comes to, whatever the others do; or it makes from some moment on no more steps in its program. -/
theorem Seat.goesX (A : T.Ok L κ r k code' E a) (hκ : ∀ j M, (κ j).put M = M) (hg : ∀ n, T.S n → ∀ w : UInt64, ((E.lo ≤ w.toNat ∧ w.toNat ≤ E.hi) ∨ ∃ b, w.toNat = L.base + 4 * b) → (T.g n).ρ w = w)
    (h0 : T.P 0) (hP : Placed B code' L.base ent obj adr cch) (hf : B.fn f = some F) (h : Runs (T.env r k κ E l0.length) B f 0 z (start s up ce hd hd ws) K R)
    (hp : B.pad f = none ∧ ((r 0).m T.c).pc.toNat = L.base + 4 * ent f ∨ ((r 0).m T.c).pc.toNat = L.base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce ((r 0).m T.c)) (hz : ((r 0).m T.c).sp.toNat = E.lo + z) (htp : ((r 0).m T.c).tp = tpOf (T.env r k κ E l0.length) ws) (hW : Win E.fs Lh ((r 0).m T.c).mem) (hL : Lh.length = hd + 1)
    (hlog : LogOkA E.O ws l0) (h28 : ((r 0).m T.c).reg 28 = a) :
    (∃ n m l, (@Fin (Loc.of F.n (hP.size f F hf)) (T.env r k κ E l0.length) ((r 0).m T.c) Lh hd R m ∧ Asked code' L.base E.O R m l) ∧ T.Run r m n) ∨ ∃ n, ∀ i, n ≤ i → k i = T.c → ¬ T.P i := by
  have G := enter_ok hP hf (runs_ok (T.env_ok hg) hP h) (E := T.env r k κ E l0.length) (entry_env hE) hz htp hW hL (Nat.le_refl _) .none hp hlog
  rw [h28] at G
  rcases A.among hκ (Pth.goes_env G) ⟨h0, by show _ = ({ (r 0).m T.c with mem := T.V 0 } : A64proof.A); rw [A.v0]; rfl⟩ rfl with ⟨n, m, l, q, h2, -⟩ | h
  · exact .inl ⟨n, m, l, q, h2⟩
  · exact .inr h

/-- **It returns** as it would alone. -/
theorem Seat.returns (A : T.Ok L κ r k code' E a) (hκ : ∀ j M, (κ j).put M = M) (hg : ∀ n, T.S n → ∀ w : UInt64, ((E.lo ≤ w.toNat ∧ w.toNat ≤ E.hi) ∨ ∃ b, w.toNat = L.base + 4 * b) → (T.g n).ρ w = w)
    (h0 : T.P 0) (hP : Placed B code' L.base ent obj adr cch) (hf : B.fn f = some F) (h : Runs (T.env r k κ E l0.length) B f 0 z (start s up ce hd hd ws) K (.ret t Kr ws' gs))
    (hp : B.pad f = none ∧ ((r 0).m T.c).pc.toNat = L.base + 4 * ent f ∨ ((r 0).m T.c).pc.toNat = L.base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce ((r 0).m T.c)) (hz : ((r 0).m T.c).sp.toNat = E.lo + z) (htp : ((r 0).m T.c).tp = tpOf (T.env r k κ E l0.length) ws) (hW : Win E.fs Lh ((r 0).m T.c).mem) (hL : Lh.length = hd + 1)
    (hlog : LogOkA E.O ws l0) (h28 : ((r 0).m T.c).reg 28 = a) :
    (∃ n m l, Back (T.env r k κ E l0.length) gs Lh t Kr ws' ((r 0).m T.c) m l ∧ T.Run r m n) ∨ ∃ n, ∀ i, n ≤ i → k i = T.c → ¬ T.P i :=
  (Seat.goesX A hκ hg h0 hP hf h hp hE hz htp hW hL hlog h28).imp (fun ⟨n, m, l, ⟨F, o⟩, q⟩ => ⟨n, m, l, F.back hL o.1, q⟩) id
end
end A64proof.Gcr
