import Mvmproof.Proofs.AmidColl
import Mvmproof.Proofs.AmidRest

/-!
# The first thread goes its way, the others go on

`Together.lean` has what holds after each step of any thread.  Here is what the first thread comes to, over a stretch of its code, while the others do what they like.

* `Alt`: a step of another thread: in a piece of the handshake, in its program, or from the one into the other.  What its program may write: while it runs, its stack and the bytes `W`, but none of the handshake's words; in a safe region, its stack below the SP that it has published.
* `Wk`: **until `Q` holds the first thread always has a step to take**, whatever the others have done, and what any of them does next leads to such a state again.  Nothing is said about how long that is: a wait for the others may be without an end.
* `rch_until`: so it is over a stretch of code whose steps are all `Tame` (`Rch`); `piece_until`: over a piece of the handshake.
* `Alt.sit`, `Alt.co`: what the others do while the first thread runs, and while it collects.
-/
namespace Mvmproof.Thr
open Mvmproof
variable [Gca] [Hosted]

/-- The memory and the machines, and what each thread but the first is at. -/
structure Cf where
  w : Ws
  R : Nat → Ro
/-- The same, the first thread being at `r`. -/
def Cf.as (x : Cf) (r : Ro) : Nat → Ro := upt x.R 0 r

/-- `I` holds from here on until `Q` does; as long, there is something to be done. -/
def Until (St : Cf → Cf → Prop) (Go Q : Cf → Prop) (x : Cf) : Prop := ∃ I : Cf → Prop, I x ∧ ∀ y, I y → Q y ∨ Go y ∧ ∀ z, St y z → I z

section
variable {St : Cf → Cf → Prop} {Go Q Q' : Cf → Prop} {x : Cf}
theorem Until.now (h : Q x) : Until St Go Q x := ⟨(· = x), rfl, fun _ e => .inl (e ▸ h)⟩
theorem Until.next (h : Until St Go Q x) : Q x ∨ Go x ∧ ∀ y, St x y → Until St Go Q y :=
  let ⟨I, h0, h⟩ := h
  (h x h0).imp_right fun ⟨g, k⟩ => ⟨g, fun y hy => ⟨I, k y hy, h⟩⟩
theorem Until.trans (h : Until St Go Q x) (hq : ∀ y, Q y → Until St Go Q' y) : Until St Go Q' x := by
  obtain ⟨I, h0, h⟩ := h
  refine ⟨fun y => I y ∨ Until St Go Q' y, .inl h0, fun y hy => ?_⟩
  have k : Until St Go Q' y → Q' y ∨ Go y ∧ ∀ z, St y z → I z ∨ Until St Go Q' z := fun u => u.next.imp_right fun ⟨g, k⟩ => ⟨g, fun z hz => .inr (k z hz)⟩
  rcases hy with hy | hy
  · rcases h y hy with q | ⟨g, a⟩
    · exact k (hq y q)
    · exact .inr ⟨g, fun z hz => .inl (a z hz)⟩
  · exact k hy
/-- Less said of the states on the way. -/
theorem Until.less {Go' : Cf → Prop} (h : Until St Go Q x) (g : ∀ y, Go y → Go' y) : Until St Go' Q x :=
  let ⟨I, h0, h⟩ := h
  ⟨I, h0, fun y hy => (h y hy).imp_right (.imp_left (g y))⟩
theorem Until.mono (h : Until St Go Q x) (hq : ∀ y, Q y → Q' y) : Until St Go Q' x := h.trans fun y q => .now (hq y q)
end

/-! ## A step of another thread -/

/-- What another thread does next.  `W`: what programs that run may write besides their stacks. -/
inductive Alt (κ : Nat → Ans) (L : Wl) (W : Nat → Prop) (x : Cf) : Cf → Prop
  /-- a step in a piece -/
  | piece {j : Nat} {w' : Ws} : j < L.n → j ≠ 0 → ¬ (x.R j).Fin (x.w.m j) → x.w.Own κ L j w' → Alt κ L W x ⟨w', x.R⟩
  /-- the program, RUNNING -/
  | prog {j : Nat} {y : X} {l : List KEv} : j < L.n → j ≠ 0 → x.R j = .prog → read64 x.w.mem (L.ad (.st j)) = 3 → L.Prg j x.w.mem y.mem →
      (∀ z, ¬ (W z ∨ L.has (.sk j) z) → y.mem z = x.w.mem z) → Alt κ L W x ⟨x.w.put j y l, x.R⟩
  /-- the program in a safe region -/
  | safe {j : Nat} {y : X} {l : List KEv} : j < L.n → j ≠ 0 → x.R j = .prog → read64 x.w.mem (L.ad (.st j)) = 2 → L.Prg j x.w.mem y.mem →
      (∀ z, ¬ (L.has (.sk j) z ∧ z < (read64 x.w.mem (L.ad (.mi j 1))).toNat) → y.mem z = x.w.mem z) → Alt κ L W x ⟨x.w.put j y l, x.R⟩
  /-- into a safe region, and it is in; out of it, and it is out -/
  | enter {j : Nat} {C : Sf} : j < L.n → j ≠ 0 → x.R j = .prog → read64 x.w.mem (L.ad (.st j)) = 3 → C.Ok → C.Of L j → C.lv = false → C.Start (x.w.m j) → Alt κ L W x ⟨x.w, upt x.R j (.sf C)⟩
  | slept {j : Nat} {C : Sf} : j < L.n → j ≠ 0 → x.R j = .sf C → C.lv = false → (x.w.m j).rip = C.fin → Alt κ L W x ⟨x.w, upt x.R j .prog⟩
  | leave {j : Nat} {C : Sf} : j < L.n → j ≠ 0 → x.R j = .prog → read64 x.w.mem (L.ad (.st j)) = 2 → C.Ok → C.Of L j → C.lv = true → C.Start (x.w.m j) →
      (C.R0 4).toNat ≤ (read64 x.w.mem (L.ad (.mi j 1))).toNat → Alt κ L W x ⟨x.w, upt x.R j (.sf C)⟩
  | woke {j : Nat} {C : Sf} : j < L.n → j ≠ 0 → x.R j = .sf C → C.lv = true → (x.w.m j).rip = C.fin → Alt κ L W x ⟨x.w, upt x.R j .prog⟩
  /-- to the collector's entry, and on from there -/
  | come {j : Nat} {N : En} : j < L.n → j ≠ 0 → x.R j = .prog → read64 x.w.mem (L.ad (.st j)) = 3 → N.Ok → N.Of L j → N.Start (x.w.m j) → Alt κ L W x ⟨x.w, upt x.R j (.en N)⟩
  | came {j : Nat} {N : En} : j < L.n → j ≠ 0 → x.R j = .en N → (x.R j).Fin (x.w.m j) → Alt κ L W x ⟨x.w, upt x.R j .prog⟩

/-- What the others may write while the first thread runs. -/
def Wl.wrA (L : Wl) (W : Nat → Prop) (y : Nat) : Prop := W y ∨ (∃ k ∈ [1, 2, 5, 6], L.has (.sh k) y) ∨ ∃ j, j < L.n ∧ j ≠ 0 ∧ (L.has (.st j) y ∨ (∃ k, k < 2 ∧ L.has (.mi j k) y) ∨ L.has (.fr j) y ∨ L.has (.sk j) y)
/-- What the others have done: the first thread is where it was, in the model too; no byte is changed but those that are `D`'s. -/
structure Eff (D : Nat → Prop) (s s' : Stw.S) (w w' : Ws) : Prop where
  th : w'.th 0 = w.th 0
  lg : w'.lg 0 = w.lg 0
  me : (s'.th 0).pc = (s.th 0).pc
  cnt : s'.count = s.count
  mem : ∀ z, ¬ D z → w'.mem z = w.mem z

section
variable {κ : Nat → Ans} {L : Wl} {W F : Nat → Prop} {c0 j : Nat} {s s' : Stw.S} {x y : Cf} {r q : Ro} {p : Stw.Pc} {m : X} {P : Pubd} {C : Sf} {N : En}

theorem Cf.as_ne (n : j ≠ 0) : x.as r j = x.R j := upt_ne _ _ n
theorem Cf.as_upt {w : Ws} (n : j ≠ 0) : Cf.as ⟨w, upt x.R j q⟩ r = upt (x.as r) j q := by
  funext k; unfold Cf.as upt; dsimp only
  by_cases a : k = 0
  · subst a; rw [ite_eq_left rfl, ite_eq_right (Ne.symm n), ite_eq_left rfl]
  · rw [ite_eq_right a, ite_eq_right a]
theorem Cf.upt_as : upt (x.as r) 0 q = x.as q := by
  funext k; unfold Cf.as upt; split <;> rfl

theorem Eff.refl {D : Nat → Prop} {w : Ws} : Eff D s s w w := ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

def Kd.oth : Kd → Bool | .st | .fr | .sk | .mi 0 | .mi 1 | .sh 1 | .sh 2 | .sh 5 | .sh 6 => true | _ => false
theorem Kd.oth_ok (hj : j < L.n) (n : j ≠ 0) {z : Nat} : ∀ {k : Kd}, k.oth = true → L.has (k.at j) z → L.wrA W z
  | .st, _, h => .inr (.inr ⟨j, hj, n, .inl h⟩)
  | .mi 0, _, h => .inr (.inr ⟨j, hj, n, .inr (.inl ⟨0, by decide, h⟩)⟩)
  | .mi 1, _, h => .inr (.inr ⟨j, hj, n, .inr (.inl ⟨1, by decide, h⟩)⟩)
  | .fr, _, h => .inr (.inr ⟨j, hj, n, .inr (.inr (.inl h))⟩)
  | .sk, _, h => .inr (.inr ⟨j, hj, n, .inr (.inr (.inr h))⟩)
  | .sh 1, _, h => .inr (.inl ⟨1, by decide, h⟩)
  | .sh 2, _, h => .inr (.inl ⟨2, by decide, h⟩)
  | .sh 5, _, h => .inr (.inl ⟨5, by decide, h⟩)
  | .sh 6, _, h => .inr (.inl ⟨6, by decide, h⟩)
theorem Sf.may_oth : ∀ p, ((Sf.may p).all fun k => (Sf.kd k).oth && decide (k < 27)) = true := fun p => by cases p <;> rfl
theorem En.may_oth : ∀ t, ((entMay t).all fun k => (En.kd k).oth && decide (k < 34)) = true
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => by decide
  | _ + 11 => rfl

/-- **What another thread writes in a piece.** -/
theorem Ro.Is.wrote (hκ : ∀ j M, (κ j).put M = M) (hj : j < L.n) (n : j ≠ 0) {w w' : Ws} (h : r.Is L j p (w.m j)) (nf : ¬ r.Fin (w.m j)) (o : w.Own κ L j w') : ∀ z, ¬ L.wrA W z → w'.mem z = w.mem z := by
  obtain ⟨y, l, o, rfl⟩ := o
  intro z hz
  cases r with
  | prog => exact absurd trivial nf
  | co => exact absurd trivial nf
  | sf C =>
    obtain ⟨k, f, h, -⟩ := h
    rw [← f.code, ← f.base] at o
    refine (Sf.did k hκ h nf o).kept z fun k hk hb => hz ?_
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Sf.may_oth p) k hk)
    exact Kd.oth_ok hj n a (f.has (Sf.n27 C (of_decide_eq_true b)) hb)
  | en C =>
    obtain ⟨k, f, h⟩ := h
    rw [← f.code, ← f.base] at o
    obtain ⟨t, e, kp⟩ := (En.did k hκ h ⟨fun e => nf (.inl e), fun e => nf (.inr e)⟩ o).kept
    refine kp z fun k hk hb => hz ?_
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (En.may_oth t) k hk)
    exact Kd.oth_ok hj n a (f.has (En.n34 C (of_decide_eq_true b)) hb)
  | tk C => exact absurd h.1 n
  | wt C => exact absurd h.1 n
  | rl C => exact absurd h.1 n

omit [Hosted] [Gca] in
theorem Sf.pl_scan : ∀ t k, Sf.pl t ≠ .scan k | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | _ + 10, _ => nofun
omit [Hosted] [Gca] in
theorem En.pl_scan : ∀ t k, En.pl t ≠ .scan k | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | _ + 11, _ => nofun
theorem Ro.Is.no_scan (n : j ≠ 0) (h : r.Is L j p m) : ∀ k, p ≠ .scan k := by
  intro k
  cases r with
  | prog => rintro rfl; rcases h.1 with e | e | e <;> cases e
  | sf C => obtain ⟨-, -, ⟨k', -, rfl, -⟩, -⟩ := h; exact Sf.pl_scan _ _
  | en C => obtain ⟨-, -, t, rfl, -⟩ := h; exact En.pl_scan _ _
  | tk C => exact absurd h.1 n
  | wt C => exact absurd h.1 n
  | rl C => exact absurd h.1 n
  | co => exact absurd h.1 n

/-- In the program, by its record: it runs, or is in a safe region. -/
theorem Ro.Is.runs (h : Ro.prog.Is L j p m) (e : read64 m.mem (L.ad (.st j)) = 3) : p = .run := by
  rcases h.1 with q | q | q
  · exact q
  · have := h.2; rw [e, q] at this; exact absurd this (by decide)
  · have := h.2; rw [e, q] at this; exact absurd this (by decide)
theorem Ro.Is.sleeps (h : Ro.prog.Is L j p m) (e : read64 m.mem (L.ad (.st j)) = 2) : p = .asleep := by
  rcases h.1 with q | q | q
  · have := h.2; rw [e, q] at this; exact absurd this (by decide)
  · exact q
  · have := h.2; rw [e, q] at this; exact absurd this (by decide)

/-- **While the first thread runs, whatever another does**: all are where the handshake's model has them. -/
theorem Alt.sit (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (A : Sit L c0 s x.w (x.as r)) (h : Alt κ L W x y) : ∃ s', Sit L c0 s' y.w (y.as r) ∧ Eff (L.wrA W) s s' x.w y.w := by
  have is : ∀ {j}, j < L.n → j ≠ 0 → (x.R j).Is L j (s.th j).pc (x.w.m j) := fun {j} hj n => by have := A.all.is j hj; rwa [Cf.as_ne n] at this
  have nx : ∀ {j a s'}, j < L.n → j ≠ 0 → Stw.next Stw.now L.n s j a = some s' → s'.th 0 = s.th 0 ∧ s'.count = s.count := fun {j a s'} hj n e =>
    let q := next_own e (Ro.Is.no_scan n (is hj n)); ⟨q.1 0 (Ne.symm n), q.2.1⟩
  cases h with
  | @piece j w' hj n nf o =>
    obtain ⟨s', e, B⟩ := A.all.piece ok hκ A.reach hj (by rw [Cf.as_ne n]; exact nf) o
    have m := (is hj n).wrote (W := W) hκ hj n nf o
    obtain ⟨y, l, -, rfl⟩ := o
    have t : (x.w.put j y l).th 0 = x.w.th 0 ∧ (x.w.put j y l).lg 0 = x.w.lg 0 := ⟨upt_ne _ _ (Ne.symm n), upt_ne _ _ (Ne.symm n)⟩
    rcases e with rfl | ⟨a, e⟩
    · exact ⟨s', ⟨A.reach, B⟩, t.1, t.2, rfl, rfl, m⟩
    · exact ⟨s', ⟨A.reach.step j a e, B⟩, t.1, t.2, by rw [(nx hj n e).1], (nx hj n e).2, m⟩
  | @prog j y l hj n hr st h hw =>
    refine ⟨s, A.prog ok hj ((Cf.as_ne n).trans hr) h, upt_ne _ _ (Ne.symm n), upt_ne _ _ (Ne.symm n), rfl, rfl, fun z hz => hw z fun c => hz ?_⟩
    exact c.elim .inl fun c => .inr (.inr ⟨j, hj, n, .inr (.inr (.inr c))⟩)
  | @safe j y l hj n hr st h hw =>
    refine ⟨s, A.prog ok hj ((Cf.as_ne n).trans hr) h, upt_ne _ _ (Ne.symm n), upt_ne _ _ (Ne.symm n), rfl, rfl, fun z hz => hw z fun c => hz ?_⟩
    exact .inr (.inr ⟨j, hj, n, .inr (.inr (.inr c.1))⟩)
  | @enter j C hj n hr st k f hl h =>
    have q := is hj n; rw [hr] at q
    obtain ⟨s', e, B⟩ := A.all.enter hj ((Cf.as_ne n).trans hr) (q.runs st) k f hl h
    exact ⟨s', ⟨A.reach.step j _ e, by rw [Cf.as_upt n]; exact B⟩, rfl, rfl, by rw [(nx hj n e).1], (nx hj n e).2, fun _ _ => rfl⟩
  | @slept j C hj n hr hl h => exact ⟨s, ⟨A.reach, by rw [Cf.as_upt n]; exact (A.all.slept hj ((Cf.as_ne n).trans hr) hl h).2.2⟩, .refl⟩
  | @leave j C hj n hr st k f hl h hs =>
    have q := is hj n; rw [hr] at q
    obtain ⟨s', e, B⟩ := A.all.leave hj ((Cf.as_ne n).trans hr) (q.sleeps st) k f hl h hs
    exact ⟨s', ⟨A.reach.step j _ e, by rw [Cf.as_upt n]; exact B⟩, rfl, rfl, by rw [(nx hj n e).1], (nx hj n e).2, fun _ _ => rfl⟩
  | @woke j C hj n hr hl h => exact ⟨s, ⟨A.reach, by rw [Cf.as_upt n]; exact (A.all.woke hj ((Cf.as_ne n).trans hr) hl h).2.2⟩, .refl⟩
  | @come j N hj n hr st k f h =>
    have q := is hj n; rw [hr] at q
    exact ⟨s, ⟨A.reach, by rw [Cf.as_upt n]; exact A.all.come ((Cf.as_ne n).trans hr) (q.runs st) k f h⟩, .refl⟩
  | @came j N hj n hr h => exact ⟨s, ⟨A.reach, by rw [Cf.as_upt n]; exact (A.all.came hj ((Cf.as_ne n).trans hr) (by rw [Cf.as_ne n]; exact h)).2.2⟩, .refl⟩

/-! ## The others -/

/-- **What the others are like**: which steps they take, of all those that `Alt` allows, and what is written in them.  A step of theirs is one of `Alt`'s, so that all of them together may do no harm; what is asked of the heap has to be so only for what they do. -/
structure Om (κ : Nat → Ans) (L : Wl) where
  St : Cf → Cf → Prop
  /-- what their programs may write besides their stacks -/
  W : Nat → Prop
  /-- what they write in all -/
  U : Nat → Prop
  alt : ∀ {x y}, St x y → Alt κ L W x y
  sub : ∀ {z}, U z → L.wrA W z
  inc : ∀ {z}, W z → U z
  eff : ∀ {c0 s x y r}, Sit L c0 s x.w (x.as r) → St x y → ∀ z, ¬ U z → y.w.mem z = x.w.mem z
/-- They do whatever may be done. -/
def Om.all (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (W : Nat → Prop) : Om κ L := ⟨Alt κ L W, W, L.wrA W, id, id, .inl, fun A h => let ⟨_, _, e⟩ := h.sit ok hκ A; e.mem⟩

/-- A step of any thread. -/
inductive Stp (κ : Nat → Ans) (L : Wl) (G : Om κ L) (x : Cf) : Cf → Prop
  | me {w' : Ws} : x.w.Own κ L 0 w' → Stp κ L G x ⟨w', x.R⟩
  | alt {y : Cf} : G.St x y → Stp κ L G x y
/-- **Until `Q` holds**, the first thread has a step to take. -/
abbrev Wk (κ : Nat → Ans) (L : Wl) (G : Om κ L) (Q : Cf → Prop) (x : Cf) : Prop := Until (Stp κ L G) (fun y => ∃ w', y.w.Own κ L 0 w') Q x
/-- The same, and on the way there is `K`. -/
abbrev Wg (κ : Nat → Ans) (L : Wl) (G : Om κ L) (K Q : Cf → Prop) (x : Cf) : Prop := Until (Stp κ L G) (fun y => (∃ w', y.w.Own κ L 0 w') ∧ K y) Q x
theorem Until.wk {G : Om κ L} {K Q : Cf → Prop} (h : Wg κ L G K Q x) : Wk κ L G Q x := h.less fun _ => And.left
/-- What is another thread's alone. -/
def Lc.his : Lc → Bool | .st j | .mi j _ | .fr j | .sk j => j != 0 | _ => false
/-- **On the way**, but for the collection itself: each thread is where the model has it, `k` collections are counted, and what the first thread does next, whatever it is, leaves the others' own words, their stacks, and what their programs write (`W`) alone. -/
def Mid (κ : Nat → Ans) (L : Wl) (W : Nat → Prop) (c0 k : Nat) (y : Cf) : Prop :=
  (∃ s r, Sit L c0 s y.w (y.as r) ∧ r ≠ .co ∧ s.count = k) ∧ ∀ w', y.w.Own κ L 0 w' → (∀ a : Lc, a.ok L.n → a.his = true → ∀ z, L.has a z → w'.mem z = y.w.mem z) ∧ ∀ z, W z → w'.mem z = y.w.mem z
/-- The others, running: what they read are the handshake's words. -/
@[reducible] def Wl.run (L : Wl) (G : Om κ L) : Oth := ⟨G.U, fun y => ∃ a, a.ok L.n ∧ a ≠ .sk 0 ∧ L.has a y, fun _ => False, fun _ h => h.elim⟩

variable {G : Om κ L}
/-- **While the first thread runs, whatever another does.** -/
theorem Om.sit (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (A : Sit L c0 s x.w (x.as r)) (h : G.St x y) : ∃ s', Sit L c0 s' y.w (y.as r) ∧ Eff G.U s s' x.w y.w :=
  let ⟨s', B, e⟩ := (G.alt h).sit ok hκ A
  ⟨s', B, e.th, e.lg, e.me, e.cnt, G.eff A h⟩

/-! ## Over a piece of the handshake -/

/-- **The first thread in a piece**: it always has a step to take until the piece is over.  `J`: what else holds meanwhile. -/
theorem piece_mid (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (h0 : 0 < L.n) {J : Stw.S → Ws → Prop} (jalt : ∀ {s s' w w'}, J s w → Eff G.U s s' w w' → J s' w')
    (jown : ∀ {s s' : Stw.S} {w w' : Ws} {R : Nat → Ro}, J s w → Sit L c0 s w R → R 0 = r → ¬ r.Fin (w.m 0) → (s' = s ∨ ∃ a, Stw.next Stw.now L.n s 0 a = some s') → Sit L c0 s' w' R → w.Own κ L 0 w' → J s' w')
    {K : Cf → Prop} (jk : ∀ {s y}, Sit L c0 s y.w (y.as r) → ¬ r.Fin (y.w.m 0) → J s y.w → K y)
    (A : Sit L c0 s x.w (x.as r)) (j0 : J s x.w) : Wg κ L G K (fun y => ∃ s', Sit L c0 s' y.w (y.as r) ∧ r.Fin (y.w.m 0) ∧ J s' y.w) x := by
  have a0 : ∀ {y : Cf}, y.as r 0 = r := upt_at _ _ _
  refine ⟨fun y => ∃ s', Sit L c0 s' y.w (y.as r) ∧ J s' y.w, ⟨s, A, j0⟩, fun y ⟨s', B, k⟩ => ?_⟩
  by_cases f : r.Fin (y.w.m 0)
  · exact .inl ⟨s', B, f, k⟩
  refine .inr ⟨⟨B.goes h0 (by rw [a0]; exact f), jk B f k⟩, fun z h => ?_⟩
  cases h with
  | @me w' o =>
    obtain ⟨s2, e, B2⟩ := B.all.piece ok hκ B.reach h0 (by rw [a0]; exact f) o
    have B2 : Sit L c0 s2 w' (y.as r) := ⟨by
      rcases e with rfl | ⟨a, e⟩
      · exact B.reach
      · exact B.reach.step 0 a e, B2⟩
    exact ⟨s2, B2, jown k B a0 f e B2 o⟩
  | alt o =>
    obtain ⟨s2, B2, e⟩ := G.sit ok hκ B o
    exact ⟨s2, B2, jalt k e⟩
theorem piece_until (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (h0 : 0 < L.n) {J : Stw.S → Ws → Prop} (jalt : ∀ {s s' w w'}, J s w → Eff G.U s s' w w' → J s' w')
    (jown : ∀ {s s' : Stw.S} {w w' : Ws} {R : Nat → Ro}, J s w → Sit L c0 s w R → R 0 = r → ¬ r.Fin (w.m 0) → (s' = s ∨ ∃ a, Stw.next Stw.now L.n s 0 a = some s') → Sit L c0 s' w' R → w.Own κ L 0 w' → J s' w')
    (A : Sit L c0 s x.w (x.as r)) (j0 : J s x.w) : Wk κ L G (fun y => ∃ s', Sit L c0 s' y.w (y.as r) ∧ r.Fin (y.w.m 0) ∧ J s' y.w) x :=
  (piece_mid ok hκ h0 jalt jown (K := fun _ => True) (fun _ _ _ => trivial) A j0).wk

/-! ## Over a stretch of other code -/

/-- **The first thread gets to the end of the stretch**, or the others go on for ever before.  `J`: what holds of all threads meanwhile. -/
theorem rch_mid [Oth] {J : Stw.S → Cf → Prop} {P : X → Prop} {m1 : X} (alt : ∀ {s x y}, J s x → G.St x y → ∃ s', J s' y ∧ Eff Oth.D s s' x.w y.w)
    (own : ∀ {s x y l}, J s x → (∀ z, Oth.D z ∨ Oth.R z → y.mem z = x.w.mem z) → J s ⟨x.w.put 0 y l, x.R⟩) (zok : ∀ {s x}, J s x → Oth.Ok x.w.mem)
    {K : Cf → Prop} (jk : ∀ {s y}, J s y → (∀ w', y.w.Own κ L 0 w' → ∀ z, Oth.D z ∨ Oth.R z → w'.mem z = y.w.mem z) → K y) (h : Rch L.code L.base P m1) :
    ∀ {s x}, J s x → x.w.m 0 = m1.lay x.w.mem → Wg κ L G K (fun y => ∃ s' m', J s' y ∧ (s'.th 0).pc = (s.th 0).pc ∧ s'.count = s.count ∧ y.w.lg 0 = x.w.lg 0 ∧ P m' ∧ y.w.m 0 = m'.lay y.w.mem) x := by
  induction h with
  | done hp => exact fun A e => .now ⟨_, _, A, rfl, rfl, rfl, hp, e⟩
  | @step m1 he t _ ih =>
    intro s x A e
    let Q : Cf → Prop := fun y => ∃ s' m', J s' y ∧ (s'.th 0).pc = (s.th 0).pc ∧ s'.count = s.count ∧ y.w.lg 0 = x.w.lg 0 ∧ P m' ∧ y.w.m 0 = m'.lay y.w.mem
    refine ⟨fun y => (∃ s', J s' y ∧ (s'.th 0).pc = (s.th 0).pc ∧ s'.count = s.count ∧ y.w.lg 0 = x.w.lg 0 ∧ y.w.m 0 = m1.lay y.w.mem) ∨ Wg κ L G K Q y, .inl ⟨s, A, rfl, rfl, rfl, e⟩, fun y hy => ?_⟩
    rcases hy with ⟨s', A', p1, p2, p3, e'⟩ | hy
    rotate_left
    · exact hy.next.imp_right fun ⟨g, k⟩ => ⟨g, fun z hz => .inr (k z hz)⟩
    have em : y.w.mem = Mvmproof.lay y.w.mem m1.mem := congrArg X.mem e'
    obtain ⟨m', hs⟩ := he
    have hs' := step_lay t (zok A') hs
    rw [← e'] at hs'
    have keep : ∀ w', y.w.Own κ L 0 w' → ∀ z, Oth.D z ∨ Oth.R z → w'.mem z = y.w.mem z := by
      rintro _ ⟨y1, l, h2, rfl⟩ z hz
      obtain ⟨h4, rfl⟩ := hs'.stepK h2
      rw [e'] at h4
      obtain ⟨m2, k, rfl⟩ := lay_step t (zok A') hs h4
      have kp : ∀ z, Oth.D z ∨ Oth.R z → m2.mem z = m1.mem z := let ⟨_, _, _, hd, hx⟩ := k; (t _ _ hd _ _ hx).2.2
      show Mvmproof.lay y.w.mem m2.mem z = _
      by_cases c : Oth.D z
      · exact lay_in c
      · rw [lay_out c, kp z hz, em, lay_out c]
    refine .inr ⟨⟨⟨_, _, _, .step hs', rfl⟩, jk A' keep⟩, fun z hz => ?_⟩
    cases hz with
    | alt o =>
      obtain ⟨s2, A2, k⟩ := alt A' o
      refine .inl ⟨s2, A2, k.me.trans p1, k.cnt.trans p2, k.lg.trans p3, ?_⟩
      have a : z.w.m 0 = { y.w.m 0 with mem := z.w.mem } := by show ({ z.w.th 0 with mem := z.w.mem } : X) = _; rw [k.th]; rfl
      rw [a, e']; unfold X.lay; dsimp only
      have b : Mvmproof.lay z.w.mem m1.mem = z.w.mem := funext fun q => by
        by_cases c : Oth.D q
        · exact lay_in c
        · rw [lay_out c, k.mem q c, em, lay_out c]
      rw [b]
    | me o =>
      obtain ⟨y1, l, h2, h3⟩ := o
      obtain ⟨h4, rfl⟩ := hs'.stepK h2
      rw [e'] at h4
      obtain ⟨m2, k, rfl⟩ := lay_step t (zok A') hs h4
      have kk := keep _ ⟨_, _, h2, h3⟩
      rw [h3] at kk
      have B := own (y := m2.lay y.w.mem) (l := y.w.lg 0) A' kk
      subst h3
      refine .inr ((ih m2 k B (by show (y.w.put 0 _ _).m 0 = _; rw [put_m]; show m2.lay y.w.mem = m2.lay (m2.lay y.w.mem).mem; unfold X.lay; dsimp only; rw [lay_twice])).mono
        fun z3 ⟨s3, m3, a, b, c, d, e⟩ => ⟨s3, m3, a, b.trans p1, c.trans p2, d.trans ((show upt y.w.lg 0 (y.w.lg 0) 0 = y.w.lg 0 from upt_at _ _ _).trans p3), e⟩)
theorem rch_until [Oth] {J : Stw.S → Cf → Prop} {P : X → Prop} {m1 : X} (alt : ∀ {s x y}, J s x → G.St x y → ∃ s', J s' y ∧ Eff Oth.D s s' x.w y.w)
    (own : ∀ {s x y l}, J s x → (∀ z, Oth.D z ∨ Oth.R z → y.mem z = x.w.mem z) → J s ⟨x.w.put 0 y l, x.R⟩) (zok : ∀ {s x}, J s x → Oth.Ok x.w.mem) (h : Rch L.code L.base P m1)
    {s x} (A : J s x) (e : x.w.m 0 = m1.lay x.w.mem) : Wk κ L G (fun y => ∃ s' m', J s' y ∧ (s'.th 0).pc = (s.th 0).pc ∧ s'.count = s.count ∧ y.w.lg 0 = x.w.lg 0 ∧ P m' ∧ y.w.m 0 = m'.lay y.w.mem) x :=
  (rch_mid alt own zok (K := fun _ => True) (fun _ _ => trivial) h A e).wk
end

/-! ## While the first thread collects -/

/-- What others have to do with memory is `L`'s and `P`'s, or more. -/
structure For [Oth] (L : Wl) (P : Pubd) : Prop where
  d : ∀ y, L.wrD P y → Oth.D y
  r : ∀ y, L.ndR P y → Oth.R y
  z : ∀ a, Oth.Z a → ∃ j, j < L.n ∧ j ≠ 0 ∧ P.b j = true ∧ a = L.ad (.st j)

/-- The first thread collects, the others are at their places.  `P` has it right: which of them have begun, and the SPs that they have published. -/
structure Coll (L : Wl) (ok : L.Ok) (P : Pubd) (c0 : Nat) (s : Stw.S) (x : Cf) : Prop where
  am : @Amid _ (L.oth P ok) L c0 s x.w (x.as .co)
  beg : ∀ j, j < L.n → j ≠ 0 → P.b j = false → read64 x.w.mem (L.ad (.st j)) = 0
  pub : ∀ j, j < L.n → j ≠ 0 → min (read64 x.w.mem (L.ad (.mi j 1))).toNat (L.hi j) = P.sp j

section
variable {κ : Nat → Ans} {L : Wl} {W : Nat → Prop} {G : Om κ L} {c0 j : Nat} {s s' : Stw.S} {x y : Cf} {ok : L.Ok} {P : Pubd} {M' : Nat → UInt8} {Wa : Wt}

/-- What they write then is some words' and their stacks'. -/
theorem Wl.wrD.kd (hs : ∀ j, j < L.n → j ≠ 0 → P.sp j ≤ L.hi j) {z : Nat} (h : L.wrD P z) : ∃ a, a.ok L.n ∧ L.has a z ∧ ((∃ k, a = .sh k) ∨ (∃ j, a = .st j ∧ P.b j = true) ∨ ∃ j, a = .sk j) := by
  rcases h with ⟨k, hk, h⟩ | ⟨j, hj, n, ⟨b, h⟩ | h⟩
  · exact ⟨.sh k, (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; show k < 7; omega), h, .inl ⟨k, rfl⟩⟩
  · exact ⟨.st j, hj, h, .inr (.inl ⟨j, rfl, b⟩)⟩
  · exact ⟨.sk j, hj, ⟨h.1, Nat.lt_of_lt_of_le h.2 (hs j hj n)⟩, .inr (.inr ⟨j, rfl⟩)⟩

theorem Coll.le (A : Coll L ok P c0 s x) : ∀ j, j < L.n → j ≠ 0 → P.sp j ≤ L.hi j := fun j hj n => by rw [← A.pub j hj n]; exact Nat.min_le_right _ _
/-- What `P` says stays, whatever is written of what is theirs to write. -/
theorem Coll.same (A : Coll L ok P c0 s x) (h : ∀ z, ¬ L.wrD P z → M' z = x.w.mem z) (hj : j < L.n) (n : j ≠ 0) :
    (P.b j = false → read64 M' (L.ad (.st j)) = 0) ∧ min (read64 M' (L.ad (.mi j 1))).toNat (L.hi j) = P.sp j := by
  refine ⟨fun b => (rd_bytes (ok.ln (.st j) hj) fun z hz => h z fun c => ?_).trans (A.beg j hj n b), ?_⟩
  · obtain ⟨a, h1, h2, h3⟩ := c.kd A.le
    have := ok.sep (.st j) a hj h1 z hz h2
    subst this
    rcases h3 with ⟨k, e⟩ | ⟨k, e, b'⟩ | ⟨k, e⟩ <;> cases e
    rw [b] at b'; cases b'
  · rw [rd_bytes (M := x.w.mem) (ok.ln (.mi j 1) ⟨hj, by decide⟩) fun z hz => h z fun c => ?_]; exact A.pub j hj n
    obtain ⟨a, h1, h2, h3⟩ := c.kd A.le
    have := ok.sep (.mi j 1) a ⟨hj, by decide⟩ h1 z hz h2
    subst this
    rcases h3 with ⟨k, e⟩ | ⟨k, e, b'⟩ | ⟨k, e⟩ <;> cases e

/-- **While the first thread collects, whatever another does**: it stays at its places, and writes no more than what is said. -/
theorem Alt.co (hκ : ∀ j M, (κ j).put M = M) (A : Coll L ok P c0 s x) (h : Alt κ L W x y) : ∃ s', Coll L ok P c0 s' y ∧ Eff (L.wrD P) s s' x.w y.w := by
  letI := L.oth P ok
  have is : ∀ {j}, j < L.n → j ≠ 0 → (x.R j).Is L j (s.th j).pc (x.w.m j) := fun {j} hj n => by have := A.am.all.is j hj; rwa [Cf.as_ne n] at this
  have qt : ∀ {j}, j < L.n → j ≠ 0 → (x.R j).qt (s.th j).pc := fun {j} hj n => by have := A.am.qt hj n; rwa [Cf.as_ne n] at this
  have fin : ∀ {y s'}, Oths L c0 s x.w s' y.w (y.as .co) → ∃ s', Coll L ok P c0 s' y ∧ Eff (L.wrD P) s s' x.w y.w := fun {y s'} o =>
    ⟨s', ⟨o.amid, fun j hj n => (A.same o.mem hj n).1, fun j hj n => (A.same o.mem hj n).2⟩, o.th, o.lg, o.pc, o.cnt, o.mem⟩
  have no : ∀ {j}, j < L.n → j ≠ 0 → x.R j = .prog → read64 x.w.mem (L.ad (.st j)) = 3 → False := fun {j} hj n hr st => by
    have a := is hj n; have q := qt hj n
    rw [hr] at a q; rw [a.runs st] at q
    rcases q with q | q <;> cases q
  cases h with
  | @piece j w' hj n nf o =>
    obtain ⟨s', o⟩ := A.am.piece ok hκ hj n (by rw [Cf.as_ne n]; exact nf) o
    exact fin (y := ⟨w', x.R⟩) o
  | prog hj n hr st => exact (no hj n hr st).elim
  | enter hj n hr st => exact (no hj n hr st).elim
  | come hj n hr st => exact (no hj n hr st).elim
  | @safe j y l hj n hr st h hw =>
    refine fin (y := ⟨x.w.put j y l, x.R⟩) (A.am.prog ok hj n ((Cf.as_ne n).trans hr) h fun z hz => hw z fun c => hz (.inr ⟨j, hj, n, .inr ⟨c.1.1, ?_⟩⟩))
    rw [← A.pub j hj n]; exact Nat.lt_min.mpr ⟨c.2, c.1.2⟩
  | @slept j C hj n hr hl h =>
    refine fin (y := ⟨x.w, upt x.R j .prog⟩) (s' := s) ?_
    rw [Cf.as_upt n]; exact A.am.slept hj n ((Cf.as_ne n).trans hr) hl h (rest_prog hj n ok)
  | @leave j C hj n hr st k f hl h hs =>
    have a := is hj n; rw [hr] at a
    have b : P.b j = true := by
      cases b : P.b j
      · exact absurd (st.symm.trans (A.beg j hj n b)) (by decide)
      · rfl
    have h4 : (C.R0 4).toNat ≤ L.hi j := by have := f.bp; have := f.hi; omega
    obtain ⟨s', o⟩ := A.am.leave hj n ((Cf.as_ne n).trans hr) (a.sleeps st) k f hl h hs (rest_sf hj n ok f b (by rw [← A.pub j hj n]; exact Nat.le_min.mpr ⟨hs, h4⟩))
    refine fin (y := ⟨x.w, upt x.R j (.sf C)⟩) (s' := s') ?_
    rw [Cf.as_upt n]; exact o
  | @woke j C hj n hr hl h =>
    have q := qt hj n; rw [hr, (A.am.all.woke hj ((Cf.as_ne n).trans hr) hl h).1] at q
    rcases q with q | q | q | q | q <;> cases q
  | @came j N hj n hr h =>
    have q := qt hj n; rw [hr, (A.am.all.came hj ((Cf.as_ne n).trans hr) (by rw [Cf.as_ne n]; exact h)).1] at q
    rcases q with q | q | q | q <;> cases q

/-- **A step of the collector's.** -/
theorem Coll.own [Oth] (o : For L P) (A : Coll L ok P c0 s x) {y : X} {l : List KEv} (h : ∀ z, Oth.D z ∨ Oth.R z → y.mem z = x.w.mem z) : Coll L ok P c0 s ⟨x.w.put 0 y l, x.R⟩ := by
  have h : ∀ z, L.wrD P z ∨ L.ndR P z → y.mem z = x.w.mem z := fun z hz => h z (hz.imp (o.d z) (o.r z))
  refine ⟨@Amid.own _ (L.oth P ok) _ _ _ _ _ _ _ ok (fits_oth ok) A.am h, fun j hj n b => ?_, fun j hj n => ?_⟩
  · exact (rd_bytes (M := x.w.mem) (ok.ln (.st j) hj) fun z hz => h z (nd_st hj n hz)).trans (A.beg j hj n b)
  · show min (read64 y.mem _).toNat _ = _
    rw [rd_bytes (M := x.w.mem) (ok.ln (.mi j 1) ⟨hj, by decide⟩) fun z hz => h z (nd_mi hj n (k := 1) (by decide) hz)]; exact A.pub j hj n
/-- It is so for all that `Oth` says. -/
theorem Coll.amid [Oth] (o : For L P) (A : Coll L ok P c0 s x) : Amid L c0 s x.w (x.as .co) where
  toSit := @Amid.toSit _ (L.oth P ok) _ _ _ _ _ A.am
  co := upt_at _ _ _
  rest j hj n := .of (@Amid.rest _ (L.oth P ok) _ _ _ _ _ A.am j hj n) o.d o.r
  z a ha := @Amid.z _ (L.oth P ok) _ _ _ _ _ A.am a (o.z a ha)
theorem Coll.zok [Oth] (o : For L P) (A : Coll L ok P c0 s x) : Oth.Ok x.w.mem := fun a ha =>
  @Amid.zok _ (L.oth P ok) _ _ _ _ _ A.am a (o.z a ha)

/-- What the others have published, and which have begun, as it is now. -/
def Cf.pubd (L : Wl) (x : Cf) : Pubd := ⟨fun j => min (read64 x.w.mem (L.ad (.mi j 1))).toNat (L.hi j), fun j => read64 x.w.mem (L.ad (.st j)) != 0, fun j => match x.R j with | .en _ => true | _ => false⟩

/-- **The first thread has waited for the others**: they are at their places. -/
theorem Coll.begins (ok : L.Ok) (A : Sit L c0 s x.w (x.as (.wt Wa))) (h : (x.w.m 0).rip = Wa.A + 0x5ff) : (s.th 0).pc = .scan 0 ∧ Wa.Done (x.w.m 0) ∧ Coll L ok (x.pubd L) c0 s x := by
  obtain ⟨e, d, -, -, B⟩ := A.all.begins A.reach.inv A.reach.pos (upt_at _ _ _) h
  rw [Cf.upt_as] at B
  have S : Sit L c0 s x.w (x.as .co) := ⟨A.reach, B⟩
  have st : ∀ {j}, j < L.n → j ≠ 0 → read64 x.w.mem (L.ad (.st j)) = UInt64.ofNat (s.th j).pc.st := fun {j} hj n => (B.is j hj).st
  have s4 : ∀ p : Stw.Pc, p.st < 4 := fun p => by unfold Stw.Pc.st; split <;> decide
  have o0 : ∀ n, n < 4 → (UInt64.ofNat n = 0 ↔ n = 0) := by decide
  have b : ∀ {j}, j < L.n → j ≠ 0 → ((x.pubd L).b j = true ↔ (s.th j).pc.st ≠ 0) := fun {j} hj n => by
    show (read64 _ _ != 0) = true ↔ _
    rw [st hj n, bne_iff_ne, Ne, o0 _ (s4 _)]
  refine ⟨e, d, @Amid.mk _ (L.oth (x.pubd L) ok) _ _ _ _ _ S (upt_at _ _ _) (fun j hj n => ?_) ?_, fun j hj n h => ?_, fun j hj n => rfl⟩
  · have q := S.qt (upt_at _ _ _) hj n
    have a := B.is j hj
    rw [Cf.as_ne n] at q a ⊢
    cases hr : x.R j <;> rw [hr] at q a
    case prog => exact rest_prog hj n ok
    case sf C =>
      obtain ⟨-, f, a, u⟩ := a
      refine rest_sf hj n ok f ((b hj n).mpr (Ro.qt_st q nofun)) (Nat.le_min.mpr ⟨?_, by have := f.bp; have := f.hi; omega⟩)
      cases lv : C.lv
      · have p : (s.th j).pc = .asleep := by
          have t := a.way_in lv
          rcases q with q | q | q | q | q <;> first | exact q | (rw [q] at t; rcases t with t | t | t | t <;> cases t)
        have w := a.sp (.inr (.inr p))
        rw [f.w_sp] at w; rw [show read64 x.w.mem _ = _ from w]
        have := f.bp
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; show 8 ≤ _; omega)]; show _ ≤ _ - 8; omega
      · exact u lv
    case en N =>
      obtain ⟨-, f, a⟩ := a
      have w := a.sp q
      rw [f.w_sp] at w
      refine rest_en hj n ok f ((b hj n).mpr (Ro.qt_st q nofun)) (by show (match x.R j with | .en _ => true | _ => false) = true; rw [hr]) ?_
      show min (read64 x.w.mem _).toNat _ = _
      have l1 := f.lo; have l2 := f.hi
      rw [show read64 x.w.mem _ = _ from w, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; show 136 ≤ _; omega)]
      exact Nat.min_eq_left (by show _ - 136 ≤ _; omega)
    all_goals exact q.elim
  · rintro a ⟨j, hj, n, h, rfl⟩
    exact ⟨j, hj, n, rfl, (b hj n).mp h⟩
  · have := (not_congr (b hj n)).mp (by rw [h]; decide)
    rw [st hj n, Decidable.not_not.mp this]; rfl
end
end Mvmproof.Thr
