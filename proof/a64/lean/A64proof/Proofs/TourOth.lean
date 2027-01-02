import A64proof.Proofs.Tour

/-!
# A whole run: what is asked of it, and the steps of the others

* `Su`: at each moment, what a thread of the program is about to do (`What`), and what a collection that begins there is about.  A run is given with it; nothing is assumed of it but `Asks`.
* `Asks`: **all that is asked of a step.**
* `Nx`: what stays when thread `k` has done something.
* `Tour.oth`, `Tour.othC`: another thread makes a step, or goes from one thing to the next, while the first one is anywhere; or while it collects.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- What a thread that is in the program does next: a step of its own; trap 0x542, or 0x543; the look at the flag at the collector's entry, before a collection of its own heap or none; or, the first thread, the call of the collector. -/
inductive What
  | on | enter (C : Sf) | leave (C : Sf) | look (C : Sf) | call (X : Cll)
structure Su where
  act : Ws → Nat → What
  gb : Ws → Gb

/-- Thread `k` is not the first one on its way to a collection, in it or on the way back: what it does there is the collector's, not the program's. -/
def Tst.Its (x : Tst) (k : Nat) : Prop := k = 0 → x.p = .prog
/-- **What is asked of a step of thread `k`'s, from `w` to `w'`**, `x` being how things stand.  Of the first thread's program it is asked only where that is what it is at (`Its`). -/
structure Asks (L : Wl) (c0 : Nat) (Z : Su) (x : Tst) (w : Ws) (k : Nat) (w' : Ws) : Prop where
  /-- it does not wake while another has the flag, which a3a12c59 does not see to itself -/
  calm : ∀ a, Stw.Calm x.s k a
  /-- the program writes none of the handshake's words, to no other's stack, and nothing that the first thread is at; it changes the count by as much as its mark, and has none where it does not run; the first thread's program does not change it -/
  on : x.Its k → ∀ h, x.R k = .prog h → Z.act w k = .on → L.Prg k w.mem w'.mem ∧ (∃ u, Cnt (x.μ k) w.mem u w'.mem ∧ (k = 0 ∨ (x.s.th k).pc ≠ .run → u = 0)) ∧ (k ≠ 0 → ∀ z, ¬ x.p.D z → w'.mem z = w.mem z)
  /-- into a safe region from where it runs, not in the middle of a collection -/
  enter : x.Its k → ∀ h C, x.R k = .prog h → Z.act w k = .enter C → (x.s.th k).pc = .run ∧ x.μ k = 0 ∧ C.Ok ∧ C.Of L k ∧ C.u = 0 ∧ C.Fix w.mem ∧ ∃ a b, ∀ n, C.Start ⟨n, a, b⟩ 0 3 (w.m k)
  /-- and out of it from there, with SP where it was or below, no other having the flag -/
  leave : x.Its k → ∀ h C, x.R k = .prog h → Z.act w k = .leave C → (x.s.th k).pc = .asleep ∧ (x.s.flag = none ∨ x.s.flag = some k) ∧ C.Ok ∧ C.Of L k ∧ C.u = 1 ∧ C.Fix w.mem ∧ (∃ a b, C.Start ⟨h.n, a, b⟩ 100 2 (w.m k)) ∧
    C.sp.toNat ≤ (read64 w.mem (L.ad (.mi k 1))).toNat
  /-- another one at the look at the flag, word 1306 -/
  look : x.Its k → ∀ h C, x.R k = .prog h → Z.act w k = .look C → k ≠ 0 ∧ (x.s.th k).pc = .run ∧ x.μ k = 0 ∧ C.Cok ∧ C.Of L k ∧ C.Fix w.mem ∧ (w.m k).pc = UInt64.ofNat (C.P + 4 * 648) ∧ ((w.m k).tp, (w.m k).q) = C.z ∧ (w.m k).sp = C.sp ∧
    (∀ i ∈ Sf.krs 3, (w.m k).reg i = C.K0 i) ∧ (w.m k).reg 9 = C.tb ∧ (w.m k).reg 24 = C.K0 13
  /-- the first one at the call -/
  call : x.Its k → ∀ h X, x.R k = .prog h → Z.act w k = .call X → k = 0 ∧ (x.s.th k).pc = .run ∧ X.Ok L ∧ X.Here (w.m 0)
  /-- the first one when it has waited for all -/
  gb : ∀ X m0 r, k = 0 → x.p = .flag X m0 r → (x.s.th 0).pc = .scan 0 → (Z.gb w).Rd L X r (w.m 0) ∧ (∀ j, j < 16 → j ≠ 0 → AtRest L (Z.gb w).D (Z.gb w).U j (x.R j) (x.s.th j).pc) ∧ 2 * (c0 + (x.s.count + 1)) < 2 ^ 64

/-- **On its way to a collection and back nothing is asked of the first thread's steps** but `calm`, and what `gb` says of the moment when it has waited for all. -/
theorem Asks.way {L : Wl} {c0 : Nat} {Z : Su} {x : Tst} {w w' : Ws} (h : x.p ≠ .prog) (calm : ∀ a, Stw.Calm x.s 0 a)
    (gb : ∀ X m0 r, x.p = .flag X m0 r → (x.s.th 0).pc = .scan 0 → (Z.gb w).Rd L X r (w.m 0) ∧ (∀ j, j < 16 → j ≠ 0 → AtRest L (Z.gb w).D (Z.gb w).U j (x.R j) (x.s.th j).pc) ∧ 2 * (c0 + (x.s.count + 1)) < 2 ^ 64) : Asks L c0 Z x w 0 w' :=
  have n : ¬ x.Its 0 := fun q => h (q rfl)
  ⟨calm, fun q => absurd q n, fun q => absurd q n, fun q => absurd q n, fun q => absurd q n, fun q => absurd q n, fun X m0 r _ => gb X m0 r⟩

/-- What follows on what for the first thread's place, and what is then in the list of calls that have returned; memory and machines stay.  A collection begins where the thread has waited for all. -/
inductive Pl.Tu (Z : Su) (w : Ws) : Pl → List Ev → Pl → List Ev → Prop
  | call {X H} : Z.act w 0 = .call X → Tu Z w .prog H (.p1 X (w.m 0) (w.lg 0)) H
  | look {X m0 l H} : Tu Z w (.p1 X m0 l) H (.look X m0) H
  | back {X m0 M r H} : Tu Z w (.look X m0) H (.p4 X m0 M r (w.lg 0)) H
  | wants {X m0 M r H} : Tu Z w (.look X m0) H (.p2 X m0 M r (w.lg 0)) H
  | flag {X m0 M r l H} : Tu Z w (.p2 X m0 M r l) H (.flag X m0 r) H
  | coll {X m0 r n H} : (X.t r).At (.scan 0) (w.v 0) (w.m 0) → Tu Z w (.flag X m0 r) H (.coll X m0 r (Z.gb w) (w.m 0) n (w.lg 0)) H
  | give {X m0 r g m1 n l m m5 H} : (∀ y, ¬ g.D y → w.mem y = m.mem y) → Tu Z w (.coll X m0 r g m1 n l) H (.give X m0 r g m1 m m5) H
  | out {X m0 r g m1 m m5 H} : Tu Z w (.give X m0 r g m1 m m5) H (.p3 X m0 r g m1 m m5 w.mem (w.lg 0)) H
  | home {X m0 r g m1 m m5 M l H} : Tu Z w (.p3 X m0 r g m1 m m5 M l) H .prog (H ++ [.gc X r g m0 m1 m m5 (w.m 0)])
  | none {X m0 M r l H} : Tu Z w (.p4 X m0 M r l) H .prog (H ++ [.none X m0 (w.m 0)])
/-- And for what a thread is at, `a` being what it is about to do if that is the program. -/
inductive Rl.Nt (a : What) : Rl → Rl → Prop
  | to {r r'} : r.To r' → Nt a r r'
  | fin {r g} : ¬ r.Pr → Nt a r (.prog g)
  | enter {g C g'} : a = .enter C → Nt a (.prog g) (.sf C g')
  | leave {g C g'} : a = .leave C → Nt a (.prog g) (.sf C g')
  | look {g C g'} : a = .look C → Nt a (.prog g) (.cm C g')

/-- A byte that a trap leaves alone: it is in none of the words that a thread writes there. -/
def Sf.Kp (C : Sf) (z : Nat) : Prop := ∀ i, i < 26 → Cll.Wk i → i ≠ 16 → ¬ Bw (C.w i) z
/-- **The first thread in its program**, at `r`, about to do `a`; then it is at `r'`.  Where it is about to go into a trap it makes no step before.  In one it writes the trap's words and no others; it is out of it at its end only, and without a step. -/
def TrapStep (a : What) (w w' : Ws) (r r' : Rl) (pc : Stw.Pc) (p' : Pl) : Prop :=
  (r.Pr → p' = .prog → (r'.Pr → ∀ C, a ≠ .enter C ∧ a ≠ .leave C) ∧ (¬ r'.Pr → w' = w)) ∧
  ∀ C g, r = .sf C g → p' = .prog ∧ (∀ z, C.Kp z → w'.mem z = w.mem z) ∧ (r'.Pr → w' = w ∧ C.Out pc g (w.m 0))
/-- **Another thread**, that is at `r`, in the model at `pc`, and then at `r'`.  Into a piece and out of it it goes without a step, out of it at its end only; and where it stays in its program that is what it was about to do. -/
def OthStep (a : What) (w w' : Ws) (r r' : Rl) (pc pc' : Stw.Pc) (m : A64proof.A) : Prop :=
  (r.Pr → (r'.Pr → a = .on ∧ pc' = pc) ∧ (¬ r'.Pr → w' = w)) ∧ (¬ r.Pr → (r'.Pr → w' = w ∧ r.Fin pc m ∧ pc' = pc) ∧ (¬ r'.Pr → ¬ r.Fin pc m))
/-- **Thread `k` has done something**, a step or none: what the others are at, their marks and their places stay; its mark changes with the count, but that nothing is said of the count while the first thread collects. -/
structure Nx (Z : Su) (k : Nat) (x : Tst) (w : Ws) (x' : Tst) (w' : Ws) : Prop where
  p : (x'.p = x.p ∧ x'.H = x.H) ∨ (k = 0 ∧ x.p.Tu Z w x.H x'.p x'.H)
  R : ∃ r, x'.R = upt x.R k r
  nt : k ≠ 0 ∨ (x.p = .prog ∧ x'.p = .prog) → (x.R k).Nt (Z.act w k) (x'.R k)
  μ : ∃ u, x'.μ = upm x.μ k u ∧ (x.p.Fr ∨ k ≠ 0 → Cnt (x.μ k) w.mem u w'.mem)
  pc : ∀ j, j ≠ k → (x'.s.th j).pc = (x.s.th j).pc
  mem : ∀ z, x.p.Kp z → w'.mem z = w.mem z
  own : k = 0 → ∀ z, x.p.Ko z → w'.mem z = w.mem z
  /-- the first thread does not stay in its program where that calls -/
  act : k = 0 → x.p = .prog → x'.p = .prog → (∃ h, x.R 0 = .prog h) → ∀ X, Z.act w 0 ≠ .call X
  /-- back from a call it is in the program itself -/
  pr : k = 0 → x.p ≠ .prog → x'.p = .prog → ∃ h, x'.R 0 = .prog h
  tr : k = 0 → x.p = .prog → TrapStep (Z.act w 0) w w' (x.R 0) (x'.R 0) (x.s.th 0).pc x'.p
  ot : k ≠ 0 → OthStep (Z.act w k) w w' (x.R k) (x'.R k) (x.s.th k).pc (x'.s.th k).pc (w.m k)

section
variable {L : Wl} {c0 k j : Nat} {κ : Nat → Ans} {x x' : Tst} {w w' : Ws} {s s' : Stw.S} {R R' : Nat → Rl} {p : Pl} {e u : UInt64} {μ : Nat → UInt64} {r : Rl} {Z : Su} {C : Sf} {g : Gh} {X : Cll} {m : A64proof.A}

theorem upt_eq {α : Type} {f : Nat → α} {i : Nat} {a : α} : upt f i a i = a := ite_eq_left rfl
theorem upt_ne {α : Type} {f : Nat → α} {i j : Nat} {a : α} (h : j ≠ i) : upt f i a j = f j := ite_eq_right h
theorem upt_self {α : Type} (f : Nat → α) (i : Nat) : upt f i (f i) = f := funext fun j => by unfold upt; split <;> simp_all
theorem upt_upt {α : Type} {f : Nat → α} {i : Nat} {a b : α} : upt (upt f i a) i b = upt f i b := funext fun j => by unfold upt; split <;> rfl
theorem upm_eq : upm μ k u k = u := ite_eq_left rfl
theorem upm_ne (h : j ≠ k) : upm μ k u j = μ j := ite_eq_right h
theorem upm_self : upm μ k (μ k) = μ := funext fun j => by unfold upm; split <;> simp_all

theorem Ws.Own.ne (o : w.Own κ L k w') (h : j ≠ k) : w'.m j = { w.m j with mem := w'.mem } ∧ w'.lg j = w.lg j ∧ w'.v j = w.v j := by obtain ⟨y, -, rfl⟩ := o; exact Ws.put_ne h

/-- **A thread in a piece makes a step**, and it is `Calm`. -/
theorem All.go (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (h : Stw.Reach Stw.old 16 true s) (A : All L c0 s w R) (hj : j < 16) (nf : ¬ (R j).Fin (s.th j).pc (w.m j)) (o : w.Own κ L j w') (calm : ∀ a, Stw.Calm s j a) :
    ∃ r s', r ≠ .co ∧ (R j).To r ∧ Stw.Reach Stw.old 16 true s' ∧ All L c0 s' w' (upt R j r) ∧ ∀ i, i ≠ j → (s'.th i).pc = (s.th i).pc := by
  obtain ⟨r, a, b, c | ⟨a', c⟩⟩ := A.piece ok hκ (h.inv (.inl rfl)) hj nf o
  · exact ⟨r, s, a, b, h, c, fun _ _ => rfl⟩
  · obtain ⟨s', n, B⟩ := c (calm a')
    exact ⟨r, s', a, b, h.step j a' (fun _ => calm a') n, B, fun i hi => next_ne n hi⟩

/-- An other thread never gives the flag back. -/
theorem Rl.Is.ncl {p : Stw.Pc} {v : UInt64} (h : r.Is L j p m v) (o : r.Ot) (n : j ≠ 0) : p ≠ .clear := by
  cases r with
  | prog g => rintro rfl; rcases h.1 with h | h | h <;> cases h
  | sf C g =>
    obtain ⟨-, -, -, h, -⟩ := h
    have q := (h.fp (i := j)).1
    rw [ite_eq_right (show ¬ C.u = 2 by have : C.u < 2 := o; omega)] at q
    exact fun e => n (q (.inr e))
  | cm C g =>
    obtain ⟨k, -, h⟩ := h
    have q := (h.fp (i := j) k).1
    rw [ite_eq_right (show ¬ C.u = 2 by rw [k.u]; decide)] at q
    exact fun e => n (q (.inr e))
  | tk C => exact o.elim
  | co => exact o.elim
theorem Rl.Ot.to (o : r.Ot) {r' : Rl} (t : r.To r') : r'.Ot := by
  cases r with
  | prog g => obtain rfl : r' = _ := t; trivial
  | sf C g => obtain ⟨g', rfl, -⟩ := t; exact o
  | cm C g => obtain ⟨g', rfl⟩ := t; trivial
  | tk C => exact o.elim
  | co => exact o.elim
theorem Rl.Pr.to (n : ¬ r.Pr) {r' : Rl} (t : r.To r') : ¬ r'.Pr := by
  cases r with
  | prog g => exact absurd trivial n
  | sf C g => obtain ⟨g', rfl, -⟩ := t; exact id
  | cm C g => obtain ⟨g', rfl⟩ := t; exact id
  | tk C => obtain rfl : r' = _ := t; exact id
  | co => obtain rfl : r' = _ := t; exact id
theorem Rl.Fin.npr {p : Stw.Pc} (h : ¬ r.Fin p m) : ¬ r.Pr := by cases r <;> first | exact id | exact absurd trivial h

/-- What thread `k` does leaves the others as they were. -/
theorem Rest.upd (h : Rest s R μ) (pc : ∀ j, j ≠ k → (s'.th j).pc = (s.th j).pc) (o : k ≠ 0 → r.Ot ∧ (¬ r.Pr ∨ (s'.th k).pc ≠ .run → u = 0)) : Rest s' (upt R k r) (upm μ k u) where
  ot j hj n := by
    by_cases e : j = k
    · subst e; rw [upt_eq]; exact (o n).1
    · rw [upt_ne e]; exact h.ot j hj n
  z j hj n q := by
    by_cases e : j = k
    · subst e; rw [upt_eq] at q; rw [upm_eq]; exact (o n).2 q
    · rw [upt_ne e, pc j e] at q; rw [upm_ne e]; exact h.z j hj n q

/-! ## The first thread's place, when others have done something -/

theorem Aps.o1 (o : X.Ok L) {Q : A64proof.A → List KEv → Prop} {μ : UInt64} : Own1 X.D X.E κ L.code L.base (Und1 X.D X.E κ L.code L.base Q μ) (Done X.D Q) μ := o.aps.own1 o.ex
theorem Aps.oF (o : X.Ok L) {ι : Type} {P : ι → UInt64 → A64proof.A → List KEv → Prop} {Q : A64proof.A → List KEv → Prop} {mk : Option ι → UInt64} (W : Flow X.D X.E κ L.code L.base P Q mk) :
    Own1 X.D X.E κ L.code L.base (UndF X.D X.E κ L.code L.base P Q mk) (Done X.D Q) (mk none) := o.aps.ownF o.ex W

/-- **It is where it was.** -/
theorem Pl.Is.oth (h : p.Is L c0 κ e s w R) (hf : p.Fr) (B : All L c0 s' w' R') (hr : R' 0 = R 0) (hp : (s'.th 0).pc = (s.th 0).pc) (hm : w'.m 0 = { w.m 0 with mem := w'.mem } ∧ w'.lg 0 = w.lg 0 ∧ w'.v 0 = w.v 0) (hD : ∀ z, ¬ p.D z → w'.mem z = w.mem z) :
    p.Is L c0 κ e s' w' R' := by
  cases p with
  | prog => exact ⟨h.1, by rw [hr]; exact h.2⟩
  | p1 X m0 l => obtain ⟨⟨a, o, b⟩, S, f⟩ := h; exact ⟨⟨a, o, b⟩, S.hand (Aps.o1 o) B hr hp hm hD, o.fixD f hD⟩
  | look X m0 => obtain ⟨⟨a, o, b⟩, S, f, n⟩ := h; exact ⟨⟨a, o, b⟩, by rw [hr]; exact S, fun n hn => (o.eM hD (by omega) (by omega)).trans (f n hn), (o.snD hD).trans n⟩
  | p2 X m0 M r l => obtain ⟨⟨o, b⟩, ⟨S, W⟩, f, q⟩ := h; exact ⟨⟨o, b⟩, ⟨S.hand (Aps.oF o W) B hr hp hm hD, W⟩, o.fixD f hD, q⟩
  | flag X m0 r => obtain ⟨⟨a, o, b⟩, S, f, n, q⟩ := h; exact ⟨⟨a, o, b⟩, by rw [hr]; exact S, o.frD f hD, (o.eM hD (by decide) (by decide)).trans n, q⟩
  | coll => exact hf.elim
  | give X m0 r g m1 m m5 =>
    obtain ⟨⟨a, o⟩, d, S, f⟩ := h
    exact ⟨⟨a, o⟩, ⟨d.same, d.back, fun y n1 n2 n3 => (hD y n1).trans (d.mem y n1 n2 n3)⟩, by rw [hr]; exact S, fun n hn => (o.eM hD (by omega) (by omega)).trans (f n hn)⟩
  | p3 X m0 r g m1 m m5 M l => obtain ⟨o, d, ⟨S, W⟩, q⟩ := h; exact ⟨o, d, ⟨S.hand (Aps.oF o W) B hr hp hm hD, W⟩, q⟩
  | p4 X m0 M r l => obtain ⟨⟨a, o, b⟩, S, f⟩ := h; exact ⟨⟨a, o, b⟩, S.hand (Aps.o1 o) B hr hp hm hD, f⟩

section
variable {a : What} {pc pc' : Stw.Pc} {r' : Rl}
theorem OthStep.of (np : ¬ r.Pr) (nf : ¬ r.Fin pc m) (np' : ¬ r'.Pr) : OthStep a w w' r r' pc pc' m := ⟨fun q => absurd q np, fun _ => ⟨fun q => absurd q np', fun _ => nf⟩⟩
theorem OthStep.fin (np : ¬ r.Pr) (f : r.Fin pc m) {g : Gh} : OthStep a w w r (.prog g) pc pc m := ⟨fun q => absurd q np, fun _ => ⟨fun _ => ⟨rfl, f, rfl⟩, fun q => absurd trivial q⟩⟩
theorem OthStep.on (ha : a = .on) (pr : r.Pr) (pr' : r'.Pr) : OthStep a w w' r r' pc pc m := ⟨fun _ => ⟨fun _ => ⟨ha, rfl⟩, fun q => absurd pr' q⟩, fun q => absurd pr q⟩
theorem OthStep.into (pr : r.Pr) (np : ¬ r'.Pr) : OthStep a w w r r' pc pc' m := ⟨fun _ => ⟨fun q => absurd q np, fun _ => rfl⟩, fun q => absurd pr q⟩
end
/-- **Another thread has done something**, a step or none, and the first one is where it was. -/
theorem Tour.put (A : Tour L c0 κ x w) (k0 : k ≠ 0) (hk : k < 16) (h : Stw.Reach Stw.old 16 true s') (B : All L c0 s' w' (upt x.R k r)) (pc : ∀ j, j ≠ k → (s'.th j).pc = (x.s.th j).pc)
    (at' : x.p.Is L c0 κ (x.μ 0) s' w' (upt x.R k r)) (o : r.Ot) (c : Cnt (x.μ k) w.mem u w'.mem) (z : ¬ r.Pr ∨ (s'.th k).pc ≠ .run → u = 0) (t : (x.R k).Nt (Z.act w k) r)
    (kp : ∀ z, x.p.Kp z → w'.mem z = w.mem z) (ot : OthStep (Z.act w k) w w' (x.R k) r (x.s.th k).pc (s'.th k).pc (w.m k)) :
    Tour L c0 κ ⟨x.p, s', upt x.R k r, upm x.μ k u, x.H⟩ w' ∧ Nx Z k x w ⟨x.p, s', upt x.R k r, upm x.μ k u, x.H⟩ w' :=
  ⟨⟨h, B, by show Pl.Is _ _ _ (upm x.μ k u 0) _ _ _ _; rw [upm_ne (Ne.symm k0)]; exact at', A.rest.upd pc fun _ => ⟨o, z⟩, fun q => (A.tal q).step hk c, A.hist⟩, ⟨.inl ⟨rfl, rfl⟩, ⟨_, rfl⟩, fun _ => by show Rl.Nt _ _ (upt x.R k r k); rw [upt_eq]; exact t, ⟨u, rfl, fun _ => c⟩, pc, kp, fun e => absurd e k0, fun e => absurd e k0, fun e => absurd e k0, fun e => absurd e k0, fun _ => by show OthStep _ _ _ _ (upt x.R k r k) _ _ _; rw [upt_eq]; exact ot⟩⟩

/-- The same, the first one being anywhere but in a collection. -/
theorem Tour.puts (A : Tour L c0 κ x w) (k0 : k ≠ 0) (hk : k < 16) (hf : x.p.Fr) (h : Stw.Reach Stw.old 16 true s') (B : All L c0 s' w' (upt x.R k r)) (pc : ∀ j, j ≠ k → (s'.th j).pc = (x.s.th j).pc)
    (hm : w'.m 0 = { w.m 0 with mem := w'.mem } ∧ w'.lg 0 = w.lg 0 ∧ w'.v 0 = w.v 0) (hD : ∀ z, ¬ x.p.D z → w'.mem z = w.mem z) (o : r.Ot) (c : Cnt (x.μ k) w.mem u w'.mem) (z : ¬ r.Pr ∨ (s'.th k).pc ≠ .run → u = 0) (t : (x.R k).Nt (Z.act w k) r)
    (ot : OthStep (Z.act w k) w w' (x.R k) r (x.s.th k).pc (s'.th k).pc (w.m k)) :
    Tour L c0 κ ⟨x.p, s', upt x.R k r, upm x.μ k u, x.H⟩ w' ∧ Nx Z k x w ⟨x.p, s', upt x.R k r, upm x.μ k u, x.H⟩ w' :=
  A.put k0 hk h B pc (A.at_.oth hf B (upt_ne (Ne.symm k0)) (pc 0 (Ne.symm k0)) hm hD) o c z t (fun z q => hD z q.nd) ot

theorem Pl.aps (h : p.Is L c0 κ e s w R) (hf : p.Fr) : (∀ y, p.D y) ∨ ∃ X : Cll, X.Ok L ∧ p.D = X.D := by
  cases p with
  | prog => exact .inl fun _ => trivial
  | coll => exact hf.elim
  | p1 X | look X | flag X | p4 X => exact .inr ⟨X, h.1.2.1, rfl⟩
  | p2 X => exact .inr ⟨X, h.1.1, rfl⟩
  | give X => exact .inr ⟨X, h.1.2, rfl⟩
  | p3 X => exact .inr ⟨X, h.1, rfl⟩

/-- **Another thread makes a step in a piece of the handshake.** -/
theorem Tour.othP (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (ns : ∀ a, a.ok → ∀ y, L.has a y → ¬ Shd y) (A : Tour L c0 κ x w) (k0 : k ≠ 0) (hk : k < 16) (hf : x.p.Fr) (nf : ¬ (x.R k).Fin (x.s.th k).pc (w.m k)) (o : w.Own κ L k w') (calm : ∀ a, Stw.Calm x.s k a) :
    ∃ x', (Tour L c0 κ x' w' ∧ Nx Z k x w x' w') ∧ x'.p = x.p ∧ x'.H = x.H := by
  obtain ⟨r, s', -, t, h, B, pc⟩ := A.all.go ok hκ A.reach hk nf o calm
  have np := Rl.Fin.npr nf
  refine ⟨_, A.puts k0 hk hf h B pc (o.ne (Ne.symm k0)) (fun z hz => ?_) ((A.rest.ot k hk k0).to t) (A.all.steady ok hκ hk nf o ns) (fun _ => A.rest.z k hk k0 (.inl np)) (.to t) (.of np nf (Rl.Pr.to np t)), rfl, rfl⟩
  rcases Pl.aps A.at_ hf with q | ⟨X, oX, e⟩
  · exact absurd (q z) hz
  · rw [e] at hz
    exact A.all.only ok hκ hk nf o fun a ha hw b => hz (oX.aps.d k hk k0 _ a ((A.all.is k hk).ncl (A.rest.ot k hk k0) k0) ha hw z b)

/-- **At the end of its piece it goes back to the program.** -/
theorem All.fin (A : All L c0 s w R) (hk : k < 16) (o : (R k).Ot) (np : ¬ (R k).Pr) (f : (R k).Fin (s.th k).pc (w.m k)) : ∃ g, All L c0 s w (upt R k (.prog g)) ∧ ((s.th k).pc = .run ∨ (s.th k).pc = .asleep) := by
  cases hr : R k with
  | prog g => rw [hr] at np; exact absurd trivial np
  | sf C g =>
    rw [hr] at o f
    have o : C.u < 2 := o
    by_cases u : C.u = 0
    · obtain ⟨a, -, B⟩ := A.slept hk hr u f; exact ⟨g, B, .inr a⟩
    · obtain ⟨a, B⟩ := A.back hk hr (.inl (by omega)) f; exact ⟨g, B, .inl a⟩
  | cm C g => rw [hr] at f; obtain ⟨a, B⟩ := A.came hk hr f; exact ⟨g, B, .inl a⟩
  | tk C => rw [hr] at o; exact o.elim
  | co => rw [hr] at o; exact o.elim
theorem Tour.othF (A : Tour L c0 κ x w) (k0 : k ≠ 0) (hk : k < 16) (hf : x.p.Fr) (np : ¬ (x.R k).Pr) (f : (x.R k).Fin (x.s.th k).pc (w.m k)) :
    ∃ x' g, (Tour L c0 κ x' w ∧ Nx Z k x w x' w) ∧ x'.p = x.p ∧ x'.H = x.H ∧ x'.R k = .prog g := by
  obtain ⟨g, B, -⟩ := A.all.fin hk (A.rest.ot k hk k0) np f
  exact ⟨_, g, A.puts k0 hk hf A.reach B (fun _ _ => rfl) ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) trivial (.same fun _ _ => rfl) (fun _ => A.rest.z k hk k0 (.inl np)) (.fin np) (.fin np f), rfl, rfl, upt_eq⟩

/-- **A step of its program.** -/
theorem Tour.othO (ok : L.Ok) (A : Tour L c0 κ x w) (k0 : k ≠ 0) (hk : k < 16) (hf : x.p.Fr) (hr : x.R k = .prog g) (o : w.Own κ L k w') (P : L.Prg k w.mem w'.mem) (c : Cnt (x.μ k) w.mem u w'.mem) (z : (x.s.th k).pc ≠ .run → u = 0) (hD : ∀ z, ¬ x.p.D z → w'.mem z = w.mem z) (ha : Z.act w k = .on) :
    ∃ x', (Tour L c0 κ x' w' ∧ Nx Z k x w x' w') ∧ x'.p = x.p ∧ x'.H = x.H := by
  have B : All L c0 x.s w' x.R := by obtain ⟨y, -, rfl⟩ := o; exact A.all.prog ok A.inv hk hr P
  rw [← upt_self x.R k, hr] at B
  exact ⟨_, A.puts k0 hk hf A.reach B (fun _ _ => rfl) (o.ne (Ne.symm k0)) hD trivial c (fun q => z (q.resolve_left fun q => q trivial)) (by rw [hr]; exact .to rfl) (.on ha (by rw [hr]; trivial) trivial), rfl, rfl⟩

/-- Where a piece starts it is not at its end. -/
theorem pc_ne {A a b : Nat} (h : UInt64.ofNat (A + 4 * a) = UInt64.ofNat (A + 4 * b)) (ha : a < 10000) (hb : b < 10000) : a = b := by
  have := congrArg UInt64.toNat h
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at this; omega
theorem Sf.F.pcs {c : Nat} (h : C.F g c m) : m.pc = UInt64.ofNat (C.P + 4 * c) := by obtain ⟨R, H, -⟩ := h; exact H.pc

/-- **Into a piece.**  What is at the start of one can make a step in it. -/
theorem Asks.into (A : All L c0 x.s w x.R) (h : Stw.Reach Stw.old 16 true x.s) (hk : k < 16) (hr : x.R k = .prog g) (it : x.Its k) (f : Asks L c0 Z x w k w') :
    (Z.act w k = .on) ∨ (∃ X, Z.act w k = .call X) ∨
      ∃ r s', Stw.Reach Stw.old 16 true s' ∧ All L c0 s' w (upt x.R k r) ∧ (∀ j, j ≠ k → (s'.th j).pc = (x.s.th j).pc) ∧ ¬ r.Pr ∧ (x.R k).Nt (Z.act w k) r ∧ (r.Ot ∧ (k = 0 → ∃ C g, r = .sf C g ∧ C.u < 2)) ∧ ¬ r.Fin (s'.th k).pc (w.m k) ∧
        (((x.s.th k).pc = .run ∧ x.μ k = 0) ∨ ((x.s.th k).pc = .asleep ∧ (x.s.flag = none ∨ x.s.flag = some k))) := by
  cases ha : Z.act w k with
  | on => exact .inl rfl
  | call X => exact .inr (.inl ⟨X, rfl⟩)
  | enter C =>
    obtain ⟨hp, hm, k1, f1, hu, x1, a, b, st⟩ := f.enter it g C hr ha
    obtain ⟨s', g', e, B⟩ := A.enter hk hr hp k1 f1 hu x1 st
    refine .inr (.inr ⟨_, s', h.step k .sleep (fun _ => f.calm _) e, B, fun j hj => next_ne e hj, id, by rw [hr]; exact .enter rfl, ⟨by show C.u < 2; omega, fun _ => ⟨C, g', rfl, by omega⟩⟩, fun q => ?_, .inl ⟨hp, hm⟩⟩)
    have q : C.Out (s'.th k).pc g' (w.m k) := q
    have := q.at_ (by omega)
    rw [ite_eq_left hu] at this
    simp only [Stw.next, hp] at e; rw [ite_eq_right (by omega)] at e; cases e
    simp [Stw.S.put, Stw.upd] at this
  | leave C =>
    obtain ⟨hp, hfl, k1, f1, hu, x1, ⟨a, b, st⟩, hs⟩ := f.leave it g C hr ha
    obtain ⟨s', e, B⟩ := A.leave hk hr hp k1 f1 hu x1 st hs
    refine .inr (.inr ⟨_, s', h.step k .go (fun _ => f.calm _) e, B, fun j hj => next_ne e hj, id, by rw [hr]; exact .leave rfl, ⟨by show C.u < 2; omega, fun _ => ⟨C, _, rfl, by omega⟩⟩, fun q => ?_, .inr ⟨hp, hfl⟩⟩)
    have q : C.Out (s'.th k).pc _ (w.m k) := q
    have := q.at_ (by omega)
    rw [ite_eq_right (by omega)] at this
    simp only [Stw.next, hp] at e; rw [ite_eq_right (by omega)] at e; cases e
    simp [Stw.S.put, Stw.upd] at this
  | look C =>
    obtain ⟨n0, hp, hm, k1, f1, x1, q1, q2, q3, q4, q5, q6⟩ := f.look it g C hr ha
    have q := A.is k hk; rw [hr] at q
    have st : read64 (w.m k).mem (C.w 25) = 3 := by rw [f1.w_st]; exact q.2.1.trans (by rw [hp]; rfl)
    obtain ⟨g', B⟩ := A.come hk hr hp k1 f1 (a := (w.m k).reg 24) (b := (w.m k).reg 25) fun n => Sf.come k1.ok k1.u x1 q1 q2 q3 q4 ⟨rfl, rfl⟩ q5 q6 st
    refine .inr (.inr ⟨_, x.s, h, B, fun _ _ => rfl, id, by rw [hr]; exact .look rfl, ⟨trivial, fun e => absurd e n0⟩, fun q => ?_, .inl ⟨hp, hm⟩⟩)
    rcases (show C.End _ g' (w.m k) from q).2 with q | q
    · exact absurd (pc_ne (q1.symm.trans q.pcs) (by decide) (by decide)) (by decide)
    · exact absurd (pc_ne (q1.symm.trans q.pcs) (by decide) (by decide)) (by decide)
theorem Tour.othI (A : Tour L c0 κ x w) (k0 : k ≠ 0) (hk : k < 16) (hf : x.p.Fr) (h : Stw.Reach Stw.old 16 true s') (B : All L c0 s' w (upt x.R k r)) (pc : ∀ j, j ≠ k → (s'.th j).pc = (x.s.th j).pc) (o : r.Ot) (t : (x.R k).Nt (Z.act w k) r) (hr : (x.R k).Pr) (np : ¬ r.Pr)
    (z : ((x.s.th k).pc = .run ∧ x.μ k = 0) ∨ ((x.s.th k).pc = .asleep ∧ (x.s.flag = none ∨ x.s.flag = some k))) :
    ∃ x', (Tour L c0 κ x' w ∧ Nx Z k x w x' w) ∧ x'.p = x.p ∧ x'.H = x.H ∧ x'.R k = r ∧ x'.s = s' :=
  ⟨_, A.puts k0 hk hf h B pc ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) o (.same fun _ _ => rfl) (fun _ => z.elim (·.2) fun q => A.rest.z k hk k0 (.inr (by rw [q.1]; exact nofun))) t (.into hr np), rfl, rfl, upt_eq, rfl⟩

/-! ## While the first one collects -/

/-- The others do not run then. -/
theorem quiet (I : Stw.Inv 16 true s) (h : (s.th 0).pc = .front) (k0 : k ≠ 0) : (s.th k).pc ≠ .run := fun e => by
  have fl : s.flag = some 0 := (I.hold 0).1 (by rw [h]; rfl)
  have := (I.own k).past (by unfold Stw.S.q Stw.S.ph; rw [fl]; simp [h, Stw.Pc.passed, Ne.symm k0])
  rw [e] at this; cases this

/-- **Another thread, while the first one collects**: a step, or back to the program, or nothing that can be. -/
theorem Tour.othC (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (ns : ∀ a, a.ok → ∀ y, L.has a y → ¬ Shd y) (A : Tour L c0 κ x w) (k0 : k ≠ 0) (hk : k < 16) (hf : ¬ x.p.Fr) (o : w.Own κ L k w') (f : Asks L c0 Z x w k w') :
    (∃ x', (Tour L c0 κ x' w' ∧ Nx Z k x w x' w') ∧ x'.p = x.p ∧ x'.H = x.H) ∨ ¬ (x.R k).Pr ∧ ∃ x' g, (Tour L c0 κ x' w ∧ Nx Z k x w x' w) ∧ x'.p = x.p ∧ x'.H = x.H ∧ x'.R k = .prog g := by
  obtain ⟨p, s, R, μ, H⟩ := x
  cases p with
  | coll X m0 r g m1 n l =>
    obtain ⟨h1, h2, h3, h4, b, M⟩ := A.at_
    have fl : s.flag = some 0 := (A.inv.hold 0).1 (by rw [h4.1]; rfl)
    have nr := quiet A.inv h4.1 k0
    by_cases np : (R k).Pr
    · obtain ⟨h, hr⟩ : ∃ h, R k = .prog h := by cases hr : R k <;> first | exact ⟨_, rfl⟩ | (rw [hr] at np; exact np.elim)
      rcases f.into A.all A.reach hk hr (fun e => absurd e k0) with ha | ⟨X', ha⟩ | ⟨-, -, -, -, -, -, -, -, -, ⟨e, -⟩ | ⟨-, e⟩⟩
      · obtain ⟨P, ⟨u, c, z⟩, hD⟩ := f.on (fun e => absurd e k0) h hr ha
        have hD := hD k0
        have M' : Amid L c0 κ g.D g.U (@Rcx.AtEnd ⟨g.D, g.U, True⟩ ((g.C X r m1).am g.D) (Gb.ac X m1) l) b 0 s w' (upt R k (.prog h)) := by
          rw [← hr, upt_self]
          obtain ⟨y, -, rfl⟩ := o; exact M.prog ok A.inv hk k0 hr P hD
        exact .inl ⟨_, A.put k0 hk A.reach M'.all (fun _ _ => rfl) ⟨h1, h2, h3, h4, b, M'⟩ trivial c (fun q => z (.inr nr)) (by show Rl.Nt _ (R k) _; rw [hr]; exact .to rfl) (fun _ q => q.elim) (.on ha np trivial), rfl, rfl⟩
      · exact absurd (f.call (fun e => absurd e k0) h X' hr ha).2.1 nr
      · exact absurd e nr
      · rw [show (Tst.s ⟨_, s, R, μ, H⟩).flag = some 0 from fl] at e
        rcases e with e | e <;> cases e; exact absurd rfl k0
    · have z0 := A.rest.z k hk k0 (.inl np)
      by_cases fi : (R k).Fin (s.th k).pc (w.m k)
      · obtain ⟨h, B, -⟩ := A.all.fin hk (A.rest.ot k hk k0) np fi
        exact .inr ⟨np, _, h, A.put k0 hk A.reach B (fun _ _ => rfl) ⟨h1, h2, h3, h4, b, M.hand k0 B (fun _ _ => rfl) (h2.1.rp k hk k0 h _)⟩ trivial (.same fun _ _ => rfl) (fun _ => z0) (.fin np) (fun _ q => q.elim) (.fin np fi), rfl, rfl, upt_eq⟩
      · rcases M.piece ok hκ A.inv hk k0 fi o with ⟨r', t, M'⟩ | ⟨a, q⟩
        · exact .inl ⟨_, A.put k0 hk A.reach M'.all (fun _ _ => rfl) ⟨h1, h2, h3, h4, b, M'⟩ ((A.rest.ot k hk k0).to t) (A.all.steady ok hκ hk fi o ns) (fun _ => z0) (.to t) (fun _ q => q.elim) (.of np fi (Rl.Pr.to np t)), rfl, rfl⟩
        · exact absurd (f.calm a) q
  | _ => exact absurd trivial hf
end
end A64proof.Gcr
