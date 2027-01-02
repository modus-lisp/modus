import Mvmproof.Proofs.Weave
import Mvmproof.Proofs.CollCall

/-!
# The machine with the collector's code in it

`Weave` takes a collection as one step.  A real machine calls the collector, and goes through its instructions.  `Rl` is a step of that machine, `ExeR` a run of it.
`contract`: leave out of such a run what is between each call of the collector and its return, and it is a run as `Weave` has them, wherever the collector does what it should (`Coln`).
`weave_real`: so the coroutine theorem is about the real machine, if at each call that a stack makes the collector does.
-/
namespace Mvmproof
variable [Gca] [Hosted]

/-- One step of the real machine: as `Mv`, but a call of the collector is a call. -/
inductive Rl (O : UInt64 → Prop) (code : List UInt8) (base : Nat) (m : X) : X → Prop
  | mv {m' : X} : Mv O (fun _ _ => False) code base m m' → Rl O code base m m'
  | call : CallAt code base m → Rl O code base m (Gcp.called m)

/-- A run of it: whenever it has a step, it takes one. -/
def ExeR (O : UInt64 → Prop) (code : List UInt8) (base : Nat) (real : Nat → X) : Prop :=
  ∀ n, (∃ m', Rl O code base (real n) m') → Rl O code base (real n) (real (n + 1))

open Classical in
/-- There is one, whatever the start. -/
theorem ExeR.any (O : UInt64 → Prop) (code : List UInt8) (base : Nat) (m : X) : ∃ real, real 0 = m ∧ ExeR O code base real := by
  let next := fun m => if h : ∃ m', Rl O code base m m' then h.choose else m
  have ok : ∀ m, (∃ m', Rl O code base m m') → Rl O code base m (next m) := fun m h => by
    show Rl O code base m (dite _ _ _); rw [dif_pos h]; exact h.choose_spec
  exact ⟨fun n => n.rec m fun _ => next, rfl, fun n h => ok _ h⟩

section
variable {ι : Type} {Y : Lay ι} {O : UInt64 → Prop} {C C' : X → Ans → Prop} {code : List UInt8} {base : Nat} {real : Nat → X}

/-- Where an instruction can be taken, that is what the machine does. -/
theorem Rl.step_eq {m m1 m' : X} (hs : Step code base m m1) (h : Rl O code base m m') : Step code base m m' := by
  have s := StepK.step (κ := fun _ => { ret := 0 }) (l := []) hs
  obtain ⟨i, len, _, hf, hx⟩ := hs
  cases h with
  | call h => exact absurd s h.no_step
  | mv h =>
    cases h with
    | step h => exact h
    | jmp h => exact absurd s h.no_step
    | sys h => have := hf.symm.trans h.2; cases this; cases hx
    | sse h => have := hf.symm.trans h.2; cases this; cases hx
    | @cpu _ _ q h => have := hf.symm.trans h.2.1; cases q <;> cases this <;> cases hx
    | gc _ h => exact h.elim

/-- What `Reaches` says of the machine it comes to. -/
theorem ExeR.reach (hx : ExeR O code base real) {P : X → Prop} {m : X} (h : Reaches code base P m) : ∀ n, real n = m → ∃ k, P (real (n + k)) := by
  induction h with
  | done hp => intro n e; exact ⟨0, by rw [Nat.add_zero, e]; exact hp⟩
  | step he _ ih =>
    intro n e
    obtain ⟨m1, h1⟩ := he
    have := (hx n ⟨m1, .mv (.step (e ▸ h1))⟩).step_eq (e ▸ h1 : Step code base (real n) m1)
    obtain ⟨k, hk⟩ := ih (real (n + 1)) (e ▸ this) (n + 1) rfl
    exact ⟨1 + k, by rw [← Nat.add_assoc]; exact hk⟩

theorem Rl.call_eq {m m' : X} (hj : CallAt code base m) (h : Rl O code base m m') : m' = Gcp.called m := by
  cases h with
  | call => rfl
  | mv h => obtain ⟨_, h, _⟩ := h.gc_eq hj; exact h.elim

theorem Mv.rl {m m' : X} (hj : ¬ CallAt code base m) (h : Mv O C code base m m') : Rl O code base m m' := by
  cases h with
  | step h => exact .mv (.step h)
  | jmp h => exact .mv (.jmp h)
  | sys h1 h2 h3 => exact .mv (.sys h1 h2 h3)
  | cpu h => exact .mv (.cpu h)
  | sse h => exact .mv (.sse h)
  | gc h => exact absurd h hj

theorem Rl.mv' {m m' : X} (hj : ¬ CallAt code base m) (h : Rl O code base m m') : Mv O C code base m m' := by
  cases h with
  | call h => exact absurd h hj
  | mv h =>
    cases h with
    | step h => exact .step h
    | jmp h => exact .jmp h
    | sys h1 h2 h3 => exact .sys h1 h2 h3
    | cpu h => exact .cpu h
    | sse h => exact .sse h
    | gc _ h => exact h.elim

variable (Y real) in
/-- Called at `m` by the stack RSP is in, the collector's code comes back with an answer that is as asked, and `a` is such a one. -/
def Coln (m : X) (a : Ans) : Prop := ∃ i, Y.stk i (m.reg 4) ∧ Y.Coll i m a ∧ ∀ n, real n = m → ∃ k a, Y.Coll i m a ∧ real (n + 1 + k) = m.swept a (real (n + 1 + k))

theorem Coln.coll (hY : Y.Ok) {i : ι} {m : X} {a : Ans} (hs : Y.stk i (m.reg 4)) (h : Coln Y real m a) : Y.Coll i m a := by
  obtain ⟨j, h1, h2, _⟩ := h
  by_cases e : i = j
  · exact e ▸ h2
  · exact absurd h1 (hY.stk e hs)

/-- After a call of the collector that does what it should, the machine is at its return. -/
theorem Coln.back {n : Nat} {a : Ans} (h : Coln Y real (real n) a) :
    ∃ k, ∃ a, Coln Y real (real n) a ∧ real (n + 1 + k) = (real n).swept a (real (n + 1 + k)) := by
  obtain ⟨i, h1, _, h3⟩ := h
  obtain ⟨k, a, h4, h5⟩ := h3 n rfl
  exact ⟨k, a, ⟨i, h1, h4, h3⟩, h5⟩

variable (Y code base real) in
open Classical in
/-- The step of the real run after its `n`-th, what is between a call of the collector and its return left out. -/
noncomputable def skip (n : Nat) : Nat :=
  if h : CallAt code base (real n) ∧ ∃ k, ∃ a, Coln Y real (real n) a ∧ real (n + 1 + k) = (real n).swept a (real (n + 1 + k)) then n + 1 + h.2.choose else n + 1

variable (Y code base real) in
/-- Those steps, one after the other. -/
noncomputable def kept : Nat → Nat
  | 0 => 0
  | n + 1 => skip Y code base real (kept n)

theorem kept_lt (n : Nat) : kept Y code base real n < kept Y code base real (n + 1) := by
  show _ < skip Y code base real _
  unfold skip; split <;> omega

theorem kept_next {n : Nat} (h : ¬ CallAt code base (real (kept Y code base real n))) : kept Y code base real (n + 1) = kept Y code base real n + 1 := by
  show skip Y code base real _ = _
  unfold skip; rw [dif_neg fun q => h q.1]

/-- **The collections of a real run are single steps, seen so.** -/
theorem contract (hx : ExeR Y.O code base real) : Exe Y.O (Coln Y real) code base fun n => real (kept Y code base real n) := by
  intro n ⟨m', h⟩
  dsimp only at h ⊢
  by_cases hj : CallAt code base (real (kept Y code base real n))
  · obtain ⟨a, ha, _⟩ := h.gc_eq hj
    have q := ha.back
    obtain ⟨a', h1, h2⟩ := q.choose_spec
    have e : kept Y code base real (n + 1) = kept Y code base real n + 1 + q.choose := by
      show skip Y code base real _ = _
      unfold skip; rw [dif_pos ⟨hj, q⟩]
    rw [e, h2]; exact .gc hj h1
  · rw [kept_next hj]; exact (hx _ ⟨m', h.rl hj⟩).mv' hj

/-- Nor does it matter to the kernel's answers. -/
theorem Grants.contract (h : Grants code base real) : Grants code base fun n => real (kept Y code base real n) := by
  intro n len hs
  have hj : ¬ CallAt code base (real (kept Y code base real n)) := fun ⟨_, t, hf, _⟩ => by have := hf.symm.trans hs.2; cases this
  dsimp only at hs ⊢
  rw [kept_next hj]; exact h _ len hs
end

section
variable {ι : Type} [DecidableEq ι] {Y : Lay ι} {P : Prog} {gc : Bool} {ent obj : Nat → Nat} {adr : Nat → Nat → Nat} {D : ι → Strand} {R : ι → (Nat → Ans) → Stt → Ends} {i0 : ι} {m0 : X}
  {code : List UInt8} {base : Nat} {real : Nat → X}

/-- **The coroutine theorem for the real machine**, `hgc`: at a call of the collector where a stack's spec has one, its code comes back, with an answer that is as asked, or comes to where `E` is so.
Then the stacks' runs come to the end the spec has, or at one of the calls the collector comes to `E`. -/
theorem weave_real {E : X → X → Prop} (H : Weave Y P gc ent obj D R i0 m0) (hP : Placed P gc code base ent obj adr) (hra : ∀ f pc, Y.ra (.ofNat (adr f pc)))
    (hx : ExeR Y.O code base real) (hk : Grants code base real ∨ ∀ j κ s c M w, R j κ s ≠ .off (.call c M :: w)) (h0 : real 0 = m0) {js : List ι} (hjs : ∀ j, j ∈ js)
    (hgc : ∀ {κ : ι → Nat → Ans} {st : ι → X} {n : Nat} {i : ι} {hh : ι → Option (List Ev)} {li l : List Ev} {r : Roots} {M : Nat → UInt8} {b : Bases},
      (∀ j k, Y.Good j (κ j k)) → st i0 = m0 → Chain Y ent obj D (fun j => R j (κ j) (st j).stt) κ (fun j => (st j).stt) i0 hh i → hh i = some li →
      Next (R i (κ i) (st i).stt).log li (.gc r M b) l → EvOk Y.O (Y.stk i) (Y.fs i) (Y.V i) (.gc r M b) (.gc (real n)) → Y.Low i (real n).mem → CallAt code base (real n) →
      Reaches code base (fun m' => (∃ a, Y.Coll i (real n) a ∧ m' = (real n).swept a m') ∨ E (real n) m') (Gcp.called (real n))) :
    Woven code base Y ent obj D R i0 m0 (fun n => real (kept Y code base real n)) ∨ ∃ n k, CallAt code base (real n) ∧ E (real n) (real (n + 1 + k)) := by
  by_cases he : ∃ n k, CallAt code base (real n) ∧ E (real n) (real (n + 1 + k))
  · exact .inr he
  refine .inl ?_
  rcases weave H hP hra (fun _ _ hs h => h.coll H.ok hs) (contract hx) (hk.imp_left Grants.contract) h0 hjs with h | ⟨κ, st, n, i, hh, li, l, r, M, b, h1, h2, h3, h4, h5, h6, hl, h7, h8⟩
  · exact h
  · have q := hgc h1 h2 h3 h4 h5 h6 hl h7
    have b : ∀ n', real n' = real (kept Y code base real n) → ∃ k a, Y.Coll i (real (kept Y code base real n)) a ∧ real (n' + 1 + k) = (real (kept Y code base real n)).swept a (real (n' + 1 + k)) := fun n' e => by
      have c : CallAt code base (real n') := by rw [e]; exact h7
      obtain ⟨k, o⟩ := hx.reach q (n' + 1) (((hx n' ⟨_, .call c⟩).call_eq c).trans (congrArg _ e))
      rcases o with ⟨a, o⟩ | o
      · exact ⟨k, a, o⟩
      · exact absurd ⟨n', k, c, by rw [e]; exact o⟩ he
    obtain ⟨_, a, h9, _⟩ := b _ rfl
    exact absurd ⟨i, h6.2.2.2.1, h9, b⟩ (h8 a)
end
end Mvmproof
