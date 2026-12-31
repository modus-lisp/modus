import Mvmproof.Proofs.Together
import Mvmproof.Proofs.Touch

/-!
# A collection among the other threads, step by step

While the first thread collects, the others are at a few places of the handshake (`Ro.qt`): in a safe region, on the way out of one, where they turn back when they find the flag set; in `park`; or not begun.  What they need there (`Ro.nd`) and write there (`Ro.md`) are few words.

* `AtRest`: what a thread needs at these places is in `Oth.D` or in `Oth.R`; what it writes is in `Oth.D`.
* `Amid`: the first thread is somewhere in the collection, and every other one is so.
* `Oths`: what the others do.  `Amid.piece`, `Amid.prog`, `Amid.slept`, `Amid.leave`: **a step of any of them**, in a piece or in the program, or from the one into the other, **is that**.
* `Ends`: whatever they do before each of the collector's steps, that step is there to be taken, and after it so again, until something holds.
* `Amid.ends`: **a stretch of code whose steps are all `Tame` gets to its end among the others**, and all are where the handshake's model has them all the time.
-/
namespace Mvmproof.Thr
open Mvmproof
variable [Gca]

namespace Ro
/-- Where a thread that has been waited for may be, by what it is at. -/
def qt (p : Stw.Pc) : Ro → Prop
  | .prog => p = .asleep ∨ p.st = 0
  | .sf _ => p = .asleep ∨ p = .l3 ∨ p = .lFlag ∨ p = .l2 ∨ p = .lWait
  | .en _ => p = .pWait false ∨ p = .p3 false ∨ p = .pChk false ∨ p = .pBack false
  | _ => False
/-- The bytes that thread `j` needs as they are, where it is. -/
def nd (L : Wl) (j : Nat) (p : Stw.Pc) : Ro → Nat → Prop
  | .prog, y => Bw (L.ad (.st j)) y
  | .sf C, y => ∃ k ∈ Sf.own p, k < C.n ∧ Bw (C.w k) y
  | .en C, y => ∃ t, En.pl t = p ∧ ∃ k ∈ entOwn t, k < C.n ∧ Bw (C.w k) y
  | _, _ => False
/-- The bytes that it may write there. -/
def md (p : Stw.Pc) : Ro → Nat → Prop
  | .sf C, y => ∃ k ∈ Sf.may p, Bw (C.w k) y
  | .en C, y => ∃ t, En.pl t = p ∧ ∃ k ∈ entMay t, Bw (C.w k) y
  | _, _ => False
end Ro

variable [Oth]
/-- What thread `j` needs is `D`'s or `R`'s, what it writes is `D`'s. -/
structure AtRest (L : Wl) (j : Nat) (r : Ro) : Prop where
  nd : ∀ p, r.qt p → ∀ y, r.nd L j p y → Oth.D y ∨ Oth.R y
  md : ∀ p, r.qt p → ∀ y, r.md p y → Oth.D y
/-- The flag and the first thread's own state are not the collection's to write; the words that are never 0 are states. -/
structure Fits (L : Wl) : Prop where
  fl : ∀ y, Bw (L.ad (.sh 0)) y → Oth.D y ∨ Oth.R y
  st : ∀ y, Bw (L.ad (.st 0)) y → Oth.D y ∨ Oth.R y

/-- **The first thread collects, the others are at their places.** -/
structure Amid (L : Wl) (c0 : Nat) (s : Stw.S) (w : Ws) (R : Nat → Ro) : Prop extends Sit L c0 s w R where
  co : R 0 = .co
  rest : ∀ j, j < L.n → j ≠ 0 → AtRest L j (R j)
  z : ∀ a, Oth.Z a → ∃ j, j < L.n ∧ j ≠ 0 ∧ a = L.ad (.st j) ∧ (s.th j).pc.st ≠ 0

/-- What the others do: the first thread's machine stays, and so does all memory but `D`; the model goes on, and all are at their places again. -/
structure Oths (L : Wl) (c0 : Nat) (s : Stw.S) (w : Ws) (s' : Stw.S) (w' : Ws) (R' : Nat → Ro) : Prop where
  amid : Amid L c0 s' w' R'
  pc : (s'.th 0).pc = (s.th 0).pc
  cnt : s'.count = s.count
  th : w'.th 0 = w.th 0
  lg : w'.lg 0 = w.lg 0
  mem : ∀ y, ¬ Oth.D y → w'.mem y = w.mem y

section
variable {L : Wl} {i j c0 : Nat} {p : Stw.Pc} {s s' s2 : Stw.S} {m y m1 : X} {M' : Nat → UInt8} {w w' w2 : Ws} {R R' R2 : Nat → Ro} {r : Ro} {κ : Nat → Ans} {l : List KEv} {C : Sf} {P : X → Prop}

theorem rd_bytes {M : Nat → UInt8} {a : UInt64} (h : a.toNat + 8 ≤ 2 ^ 64) (e : ∀ y, Bw a y → M' y = M y) : read64 M' a = read64 M a := read64_agree fun k hk => by
  have q : (a + k.toUInt64).toNat = a.toNat + k := by
    rw [UInt64.toNat_add, show k.toUInt64.toNat = k from by show k % 2 ^ 64 = k; omega]; omega
  rw [q]; exact e _ ⟨by omega, by omega⟩

theorem Oths.refl (A : Amid L c0 s w R) : Oths L c0 s w s w R := ⟨A, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
theorem Oths.trans (h : Oths L c0 s w s' w' R') (k : Oths L c0 s' w' s2 w2 R2) : Oths L c0 s w s2 w2 R2 :=
  ⟨k.amid, k.pc.trans h.pc, k.cnt.trans h.cnt, k.th.trans h.th, k.lg.trans h.lg, fun y hy => (k.mem y hy).trans (h.mem y hy)⟩

/-- **It is where it was, if what it needs is as it was.** -/
theorem Ro.Is.keep (ok : L.Ok) (hi : i < L.n) (n : i ≠ 0) (h : r.Is L i p m) (K : ∀ y, r.nd L i p y → M' y = m.mem y) : r.Is L i p { m with mem := M' } := by
  cases r with
  | prog => exact ⟨h.1, (rd_bytes (ok.ln (.st i) hi) fun y hy => K y hy).trans h.2⟩
  | sf C =>
    obtain ⟨k, o, h, b⟩ := h
    have sp : read64 M' (L.ad (.mi i 1)) = read64 m.mem (L.ad (.mi i 1)) := by
      rw [← o.w_sp]; exact rd_bytes (k.ln 3 (Sf.n27 C (by decide))) fun y hy => K y ⟨3, List.mem_append_left _ (by decide), Sf.n27 C (by decide), hy⟩
    exact ⟨k, o, h.oth k fun k hk kn y hy => K y ⟨k, hk, kn, hy⟩, fun e => by show _ ≤ (read64 M' _).toNat; rw [sp]; exact b e⟩
  | en C => obtain ⟨k, o, h⟩ := h; exact ⟨k, o, h.oth k fun t e k hk kn y hy => K y ⟨t, e, k, hk, kn, hy⟩⟩
  | tk C => exact absurd h.1 n
  | wt C => exact absurd h.1 n
  | rl C => exact absurd h.1 n
  | co => exact absurd h.1 n

theorem Ro.qt_st (h : r.qt p) (n : r ≠ .prog) : p.st ≠ 0 := by
  cases r with
  | prog => exact absurd rfl n
  | sf C => rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  | en C => rcases h with rfl | rfl | rfl | rfl <;> decide
  | _ => exact h.elim

omit [Oth] in
theorem Sit.at0 (A : Sit L c0 s w R) (co : R 0 = .co) : ((∃ j, (s.th 0).pc = .scan j) ∨ (s.th 0).pc = .front) ∧ s.flag = some 0 := by
  have q := A.all.is 0 A.reach.pos; rw [co] at q
  exact ⟨q.2.1, (A.reach.inv.hold 0).1 (by rcases q.2.1 with ⟨j, e⟩ | e <;> rw [e] <;> rfl)⟩
omit [Oth] in
/-- **Every other thread is at one of these places.** -/
theorem Sit.qt (A : Sit L c0 s w R) (co : R 0 = .co) (hj : j < L.n) (n : j ≠ 0) : (R j).qt (s.th j).pc := by
  obtain ⟨p0, fl⟩ := A.at0 co
  have o := A.reach.inv.own j
  have q := o.past (by unfold Stw.S.q Stw.S.ph; rw [fl]; rcases p0 with ⟨k, e⟩ | e <;> simp [e, Stw.Pc.passed, Ne.symm n])
  have lk := o.look
  have h := A.all.is j hj
  revert h q lk; generalize (s.th j).pc = p
  intro q lk h
  cases hr : R j <;> rw [hr] at h
  case prog => rcases h.1 with rfl | e | e; (· cases q); (· exact .inl e); exact .inr e
  case sf C =>
    obtain ⟨-, -, ⟨k, -, rfl, -⟩, -⟩ := h
    revert q lk; generalize k.tag = t
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10 => simp [Sf.pl, Stw.Pc.quiet, Ro.qt]
  case en C =>
    obtain ⟨-, -, t, rfl, -⟩ := h
    revert q lk
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => simp [En.pl, Stw.Pc.quiet, Ro.qt]
  all_goals exact absurd h.1 n

theorem Amid.pos (A : Amid L c0 s w R) : 0 < L.n := A.reach.pos
theorem Amid.qt (A : Amid L c0 s w R) (hj : j < L.n) (n : j ≠ 0) : (R j).qt (s.th j).pc := A.toSit.qt A.co hj n

/-- The words of `Z` are never 0, and small. -/
theorem Amid.zok (A : Amid L c0 s w R) : Oth.Ok w.mem := fun a ha => by
  obtain ⟨j, hj, -, rfl, e⟩ := A.z a ha
  rw [show read64 w.mem (L.ad (.st j)) = _ from (A.all.is j hj).st]
  have b : (s.th j).pc.st < 4 := by unfold Stw.Pc.st; split <;> decide
  revert e b; generalize (s.th j).pc.st = n
  match n with
  | 0 => exact fun e => absurd rfl e
  | 1 | 2 | 3 => exact fun _ _ => by decide
  | n + 4 => exact fun _ b => absurd b (by omega)

/-! ## What the others do -/

/-- **Another thread in a piece makes a step**, whichever: the model has it, or the thread stays. -/
theorem Amid.piece (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (A : Amid L c0 s w R) (hj : j < L.n) (n : j ≠ 0) (nf : ¬ (R j).Fin (w.m j)) (o : w.Own κ L j w') : ∃ s', Oths L c0 s w s' w' R := by
  have q := A.qt hj n
  have rr := A.rest j hj n
  obtain ⟨s', e, B⟩ := A.all.piece ok hκ A.reach hj nf o
  -- what it writes is in `D`
  have mem : ∀ y, ¬ Oth.D y → w'.mem y = w.mem y := by
    obtain ⟨y, l, o, rfl⟩ := o
    intro z hz
    have hz : ¬ (R j).md (s.th j).pc z := fun c => hz (rr.md _ q z c)
    have h := A.all.is j hj
    cases hr : R j <;> rw [hr] at h nf hz
    case prog => exact absurd trivial nf
    case co => exact absurd trivial nf
    case sf C =>
      obtain ⟨k, f, h, -⟩ := h
      rw [← f.code, ← f.base] at o
      exact (Sf.did k hκ h nf o).kept z fun k hk hb => hz ⟨k, hk, hb⟩
    case en C =>
      obtain ⟨k, f, h⟩ := h
      rw [← f.code, ← f.base] at o
      obtain ⟨t, e, kp⟩ := (En.did k hκ h ⟨fun e => nf (.inl e), fun e => nf (.inr e)⟩ o).kept
      exact kp z fun k hk hb => hz ⟨t, e, k, hk, hb⟩
    all_goals exact absurd h.1 n
  have np : R j ≠ .prog := fun e => by rw [e] at nf; exact nf trivial
  have reach : Stw.Reach Stw.now L.n s' := by
    rcases e with rfl | ⟨a, e⟩
    · exact A.reach
    · exact A.reach.step j a e
  have ot : (∀ k, k ≠ j → s'.th k = s.th k) ∧ s'.count = s.count := by
    rcases e with rfl | ⟨a, e⟩
    · exact ⟨fun _ _ => rfl, rfl⟩
    · have := next_own e fun k e => by
        rw [e] at q; cases hr : R j <;> rw [hr] at q <;> simp [Ro.qt, Stw.Pc.st] at q
      exact ⟨this.1, this.2.1⟩
  have thr : w'.th 0 = w.th 0 ∧ w'.lg 0 = w.lg 0 := by obtain ⟨y, l, -, rfl⟩ := o; exact ⟨upt_ne _ _ (Ne.symm n), upt_ne _ _ (Ne.symm n)⟩
  have z0 : ∀ a, Oth.Z a → ∃ j, j < L.n ∧ j ≠ 0 ∧ a = L.ad (.st j) := fun a ha => let ⟨j, h1, h2, h3, _⟩ := A.z a ha; ⟨j, h1, h2, h3⟩
  have sit : Sit L c0 s' w' R := ⟨reach, B⟩
  have pc0 := congrArg Stw.Th.pc (ot.1 0 (Ne.symm n))
  refine ⟨s', ⟨⟨sit, A.co, A.rest, fun a ha => ?_⟩, pc0, ot.2, thr.1, thr.2, mem⟩⟩
  obtain ⟨k, h1, h2, h3, h4⟩ := A.z a ha
  refine ⟨k, h1, h2, h3, ?_⟩
  by_cases c : k = j
  · subst c
    -- where it is now is such a place again
    exact Ro.qt_st (sit.qt A.co hj n) np
  · rw [ot.1 k c]; exact h4

/-- **Another thread's program makes one**, in a safe region or before it begins: whatever it writes, if that is in `D` and none of the handshake's. -/
theorem Amid.prog (ok : L.Ok) (A : Amid L c0 s w R) (hj : j < L.n) (n : j ≠ 0) (hr : R j = .prog) (h : L.Prg j w.mem y.mem) (hD : ∀ z, ¬ Oth.D z → y.mem z = w.mem z) : Oths L c0 s w s (w.put j y l) R :=
  ⟨⟨A.toSit.prog ok hj hr h, A.co, A.rest, A.z⟩, rfl, rfl, upt_ne _ _ (Ne.symm n), upt_ne _ _ (Ne.symm n), hD⟩

/-- **One is in the safe region now**, and its program goes on. -/
theorem Amid.slept (A : Amid L c0 s w R) (hj : j < L.n) (n : j ≠ 0) (hr : R j = .sf C) (hl : C.lv = false) (h : (w.m j).rip = C.fin) (f : AtRest L j .prog) : Oths L c0 s w s w (upt R j .prog) :=
  ⟨⟨⟨A.reach, (A.all.slept hj hr hl h).2.2⟩, (upt_ne _ _ (Ne.symm n)).trans A.co, fun k hk nk => by
    by_cases c : k = j
    · subst c; rw [upt_at]; exact f
    · rw [upt_ne _ _ c]; exact A.rest k hk nk, A.z⟩, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
/-- **One is to come out of it.**  It will not get further than the wait. -/
theorem Amid.leave (A : Amid L c0 s w R) (hj : j < L.n) (n : j ≠ 0) (hr : R j = .prog) (hp : (s.th j).pc = .asleep) (k : C.Ok) (o : C.Of L j) (hl : C.lv = true) (h : C.Start (w.m j)) (hs : (C.R0 4).toNat ≤ (read64 w.mem (L.ad (.mi j 1))).toNat)
    (f : AtRest L j (.sf C)) : ∃ s', Oths L c0 s w s' w (upt R j (.sf C)) := by
  obtain ⟨s', e, B⟩ := A.all.leave hj hr hp k o hl h hs
  obtain ⟨e1, e2, -⟩ := next_own e fun k e => by rw [hp] at e; cases e
  have ej : (s'.th j).pc = .l3 := by have q := e; simp only [Stw.next, hp] at q; split at q <;> cases q; simp [Stw.S.put, Stw.upd]
  refine ⟨s', ⟨⟨A.reach.step j _ e, B⟩, (upt_ne _ _ (Ne.symm n)).trans A.co, fun k hk nk => ?_, fun a ha => ?_⟩, congrArg Stw.Th.pc (e1 0 (Ne.symm n)), e2, rfl, rfl, fun _ _ => rfl⟩
  · by_cases c : k = j
    · subst c; rw [upt_at]; exact f
    · rw [upt_ne _ _ c]; exact A.rest k hk nk
  · obtain ⟨k, h1, h2, h3, h4⟩ := A.z a ha
    refine ⟨k, h1, h2, h3, ?_⟩
    by_cases c : k = j
    · subst c; rw [ej]; decide
    · rw [e1 k c]; exact h4

/-! ## And the collector -/

theorem lay_twice {g M : Nat → UInt8} : lay (lay g M) M = lay g M := funext fun x => by
  by_cases h : Oth.D x
  · rw [lay_in h]
  · rw [lay_out h, lay_out h]

/-- Memory after a step of the collector: what the others write or need is as it was. -/
theorem Amid.own (ok : L.Ok) (F : Fits L) (A : Amid L c0 s w R) (h : ∀ z, Oth.D z ∨ Oth.R z → y.mem z = w.mem z) : Amid L c0 s (w.put 0 y l) R := by
  have q := A.all.is 0 A.pos; rw [A.co] at q
  refine ⟨⟨A.reach, ⟨?_, fun h => absurd A.co h, A.all.cntB, fun j hj => ?_, fun h => ?_⟩⟩, A.co, A.rest, A.z⟩
  · rw [show read64 (w.put 0 y l).mem (L.ad (.sh 0)) = read64 w.mem (L.ad (.sh 0)) from rd_bytes (ok.ln (.sh 0) (show 0 < 7 by decide)) fun z hz => h z (F.fl z hz)]; exact A.all.flag
  · by_cases e : j = 0
    · subst e; rw [put_m, A.co]
      exact ⟨rfl, q.2.1, (rd_bytes (ok.ln (.st 0) hj) fun z hz => h z (F.st z hz)).trans q.2.2⟩
    · rw [put_mo w y l e]; exact (A.all.is j hj).keep ok hj e fun z hz => h z ((A.rest j hj e).nd _ (A.qt hj e) z hz)
  · rw [A.co] at h; exact h.elim

/-- Whatever the others do before each step of the first thread's, that step is there to be taken, and after it so again; until `Q` holds. -/
inductive Ends (κ : Nat → Ans) (L : Wl) (c0 : Nat) (Q : Stw.S → Ws → (Nat → Ro) → Prop) : Stw.S → Ws → (Nat → Ro) → Prop
  | done {s : Stw.S} {w : Ws} {R : Nat → Ro} : Q s w R → Ends κ L c0 Q s w R
  | step {s : Stw.S} {w : Ws} {R : Nat → Ro} : (∀ s' w' R', Oths L c0 s w s' w' R' → ∃ w2, w'.Own κ L 0 w2) → (∀ s' w' R' w2, Oths L c0 s w s' w' R' → w'.Own κ L 0 w2 → Ends κ L c0 Q s' w2 R') → Ends κ L c0 Q s w R
theorem Ends.mono {Q Q' : Stw.S → Ws → (Nat → Ro) → Prop} (h : Ends κ L c0 Q s w R) (hq : ∀ s w R, Q s w R → Q' s w R) : Ends κ L c0 Q' s w R := by
  induction h with
  | done h => exact .done (hq _ _ _ h)
  | step a _ ih => exact .step a ih

/-- **Such a stretch of the collector's code gets to its end.**  `m1`: the first thread's machine as it would be with nobody else about; memory is the same but for what the others write. -/
theorem Amid.ends (ok : L.Ok) (F : Fits L) (h : Rch L.code L.base P m1) : ∀ {s w R}, Amid L c0 s w R → w.m 0 = m1.lay w.mem →
    Ends κ L c0 (fun s' w' R' => Amid L c0 s' w' R' ∧ (s'.th 0).pc = (s.th 0).pc ∧ s'.count = s.count ∧ w'.lg 0 = w.lg 0 ∧ ∃ m', P m' ∧ w'.m 0 = m'.lay w'.mem) s w R := by
  induction h with
  | done hp => exact fun A e => .done ⟨A, rfl, rfl, rfl, _, hp, e⟩
  | @step m1 he t _ ih =>
    intro s w R A e
    -- whatever the others did, this thread's machine is `m1` with their memory, and so has the step
    have K : ∀ s' w' R', Oths L c0 s w s' w' R' → w'.m 0 = m1.lay w'.mem := fun s' w' R' o => by
      have a : w'.m 0 = { w.m 0 with mem := w'.mem } := by show ({ w'.th 0 with mem := w'.mem } : X) = _; rw [o.th]; rfl
      rw [a, e]; unfold X.lay; dsimp only
      have b : Mvmproof.lay w'.mem m1.mem = w'.mem := funext fun y => by
        by_cases c : Oth.D y
        · exact lay_in c
        · rw [lay_out c, o.mem y c, show w.mem = Mvmproof.lay w.mem m1.mem from congrArg X.mem e, lay_out c]
      rw [b]
    obtain ⟨m', hs⟩ := he
    refine .step (fun s' w' R' o => ?_) fun s' w' R' w2 o ⟨y, l, h2, h3⟩ => ?_
    · have hs' := step_lay t o.amid.zok hs
      rw [← K _ _ _ o] at hs'
      exact ⟨_, _, _, .step hs', rfl⟩
    have A' := o.amid
    have e' := K _ _ _ o
    have em : w'.mem = Mvmproof.lay w'.mem m1.mem := congrArg X.mem e'
    have hs' := step_lay t A'.zok hs
    rw [← e'] at hs'
    obtain ⟨h4, rfl⟩ := hs'.stepK h2
    rw [e'] at h4
    obtain ⟨m2, k, rfl⟩ := lay_step t A'.zok hs h4
    have kp : ∀ z, Oth.D z ∨ Oth.R z → m2.mem z = m1.mem z := let ⟨_, _, _, hd, hx⟩ := k; (t _ _ hd _ _ hx).2.2
    have B := A'.own (y := m2.lay w'.mem) (l := w'.lg 0) ok F fun z hz => by
      show Mvmproof.lay w'.mem m2.mem z = _
      by_cases c : Oth.D z
      · exact lay_in c
      · rw [lay_out c, kp z hz, em, lay_out c]
    subst h3
    refine (ih m2 k B (by rw [put_m]; show m2.lay w'.mem = m2.lay (m2.lay w'.mem).mem; unfold X.lay; dsimp only; rw [lay_twice])).mono fun s3 w3 R3 ⟨a, b, c, d, e⟩ => ⟨a, b.trans o.pc, c.trans o.cnt, d.trans ((show upt w'.lg 0 (w'.lg 0) 0 = w'.lg 0 from upt_at _ _ _).trans o.lg), e⟩
end

/-- More may be what others write, or need. -/
theorem AtRest.of [Gca] {o o' : Oth} {L : Wl} {j : Nat} {r : Ro} (h : @AtRest o L j r) (d : ∀ y, o.D y → o'.D y) (e : ∀ y, o.R y → o'.R y) : @AtRest o' L j r :=
  @AtRest.mk o' L j r (fun p hp y hy => ((@AtRest.nd o L j r h) p hp y hy).imp (d y) (e y)) fun p hp y hy => d y ((@AtRest.md o L j r h) p hp y hy)

theorem Fits.of {o o' : Oth} {L : Wl} (h : @Fits o L) (d : ∀ y, o.D y → o'.D y) (e : ∀ y, o.R y → o'.R y) : @Fits o' L :=
  @Fits.mk o' L (fun y hy => ((@Fits.fl o L h) y hy).imp (d y) (e y)) fun y hy => ((@Fits.st o L h) y hy).imp (d y) (e y)
end Mvmproof.Thr
