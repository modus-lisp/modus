import Stage0.Proofs.Safe

/-!
# The host's answers, one at a time

The model of the compiled code has the host's answers in its state from the start, by number; and it numbers them otherwise than the CPU's
state does, where a push is a store too.  So the simulation (`Simulate.lean`) keeps a model state from which every run ends as it should *whatever the
answers not yet asked for are* (`All`): when the CPU gets an answer, that one is put in.
-/

namespace Stage0.Proofs
open Snpfw Snpfw.Fwl

set_option autoImplicit false
set_option linter.unusedVariables false

/-- Return addresses are the ROM's. -/
instance rets : AddrMap := byteMap code Rom.base

theorem rets_ok : AddrMap.Ok code.length := byteMap_ok code Rom.base (by rw [code_size]; decide)

/-- The state with other answers. -/
def reS (s : St) (h : Nat → UInt64) (m : Nat → UInt64 → UInt8) : St := { s with host := h, hostMem := m }
def re (x : X) (h : Nat → UInt64) (m : Nat → UInt64 → UInt8) : X := { x with st := reS x.st h m }

/-- The answers given so far are the same. -/
def Below (s : St) (h : Nat → UInt64) (m : Nat → UInt64 → UInt8) : Prop := (∀ i < s.nexit, h i = s.host i) ∧ ∀ i < s.nload, m i = s.hostMem i

/-- Every run from `x`, whatever the host answers from now on, gets to `P`. -/
def All (P : X → Prop) (x : X) : Prop := ∀ h m, Below x.st h m → ReachesH code.toArray P (re x h m)

variable {P : X → Prop}

theorem All.re {x : X} (a : All P x) {h : Nat → UInt64} {m : Nat → UInt64 → UInt8} (b : Below x.st h m) : All P (re x h m) :=
  fun h' m' b' => a h' m' ⟨fun i hi => (b'.1 i hi).trans (b.1 i hi), fun i hi => (b'.2 i hi).trans (b.2 i hi)⟩

/-- A primitive depends on no answer but the one it takes. -/
theorem prim_re {p : PrimOp} {a : List UInt64} {s s' : St} {v : UInt64} (e : p.run a s = .ok v s') :
    s'.host = s.host ∧ s'.hostMem = s.hostMem ∧ s.nexit ≤ s'.nexit ∧ s.nload ≤ s'.nload ∧
      ∀ h m, Below s' h m → p.run a (reS s h m) = .ok v (reS s' h m) := by
  cases p <;> simp only [PrimOp.run] at e ⊢
  case vmgexitMsr =>
    simp only [Prim.vmgexitMsr] at e ⊢; cases e
    refine ⟨rfl, rfl, Nat.le_succ _, Nat.le_refl _, fun h m b => ?_⟩
    have := b.1 s.nexit (Nat.lt_succ_self _)
    simp only [reS] at this ⊢; rw [this]
  case pvalidate =>
    have n : s'.nexit = s.nexit + 1 ∧ s'.host = s.host ∧ s'.hostMem = s.hostMem ∧ s'.nload = s.nload := by
      simp only [Prim.pvalidate] at e
      (repeat' split at e) <;> (cases e; exact ⟨rfl, rfl, rfl, rfl⟩)
    refine ⟨n.2.1, n.2.2.1, by omega, by omega, fun h m b => ?_⟩
    have := b.1 s.nexit (by omega)
    rw [n.2.1] at this
    simp only [Prim.pvalidate, reS] at e ⊢
    simp only [this]
    (repeat' split at e) <;> (cases e; simp only [*, ite_true, ite_false, Bool.false_eq_true])
  case load8 =>
    simp only [Prim.load8] at e ⊢; cases e
    refine ⟨rfl, rfl, Nat.le_refl _, Nat.le_succ _, fun h m b => ?_⟩
    have := b.2 s.nload (Nat.lt_succ_self _)
    simp only [reS, Prim.byteSeen] at this ⊢; rw [this]; rfl
  case load64 =>
    simp only [Prim.load64] at e ⊢; cases e
    refine ⟨rfl, rfl, Nat.le_refl _, Nat.le_succ _, fun h m b => ?_⟩
    have := b.2 s.nload (Nat.lt_succ_self _)
    simp only [reS, Prim.byteSeen] at this ⊢; rw [this]; rfl
  case ioIn =>
    simp only [bind, EStateM.bind, Prim.ioIn] at e ⊢; cases e
    refine ⟨rfl, rfl, Nat.le_succ _, Nat.le_refl _, fun h m b => ?_⟩
    have := b.1 s.nexit (Nat.lt_succ_self _)
    simp only [reS] at this ⊢; rw [this]
  all_goals
    simp only [bind, EStateM.bind, Prim.store8, Prim.store64, Prim.ioOut, Prim.handover, pure, EStateM.pure] at e ⊢; cases e
    exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun h m b => rfl⟩

theorem istep_re {i : Instr} {x y : X} (e : IStep i x y) :
    y.st.host = x.st.host ∧ y.st.hostMem = x.st.hostMem ∧ x.st.nexit ≤ y.st.nexit ∧ x.st.nload ≤ y.st.nload ∧
      ∀ h m, Below y.st h m → IStep i (re x h m) (re y h m) := by
  cases e with
  | callPrim h8 hrun a b c =>
    obtain ⟨e1, e2, e3, e4, e5⟩ := prim_re hrun
    exact ⟨e1, e2, e3, e4, fun h m b' => .callPrim h8 (e5 h m b') a b c⟩
  | movImm => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .movImm⟩
  | mov => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .mov⟩
  | load h => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .load h⟩
  | store h => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .store h⟩
  | push a h => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .push a h⟩
  | pop a h => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .pop a h⟩
  | alu => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .alu⟩
  | subRsp => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .subRsp⟩
  | addRsp => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .addRsp⟩
  | cmp => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .cmp⟩
  | setcc => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .setcc⟩
  | xor1 => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .xor1⟩
  | test => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .test⟩
  | jz => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .jz⟩
  | jnz => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .jnz⟩
  | jmp => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .jmp⟩
  | jae => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .jae⟩
  | cmpMem h => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .cmpMem h⟩
  | incMem h => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .incMem h⟩
  | callProc h => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .callProc h⟩
  | ret h => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .ret h⟩
  | cmpImm => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .cmpImm⟩
  | loadTab h => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => .loadTab h⟩

/-- From a state that is not at the end, every step keeps `All`. -/
theorem All.next (hP : ∀ x h m, P (Stage0.Proofs.re x h m) → P x) {x y : X} (a : All P x) (hn : ¬ P x) {i : Instr} (hc : code.toArray[x.pc]? = some i) (e : IStep i x y) : All P y := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := istep_re e
  intro h m b
  have r := a h m ⟨fun i hi => (b.1 i (by omega)).trans (congrFun e1 i), fun i hi => (b.2 i (by omega)).trans (congrFun e2 i)⟩
  cases r with
  | done hp => exact absurd (hP _ _ _ hp) hn
  | step _ _ f => exact f _ ⟨i, hc, e5 h m b⟩

/-- Not at the end, there is an instruction, and it is not the hand-over. -/
theorem All.exists {x : X} (a : All P x) (hn : ¬ P x) : ¬ AtHand code.toArray x ∧ ∃ i y, code.toArray[x.pc]? = some i ∧ IStep i x y := by
  have r : ReachesH code.toArray P x := a x.st.host x.st.hostMem ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  cases r with
  | done hp => exact absurd hp hn
  | step h e _ => obtain ⟨y, i, hc, hy⟩ := e; exact ⟨h, i, y, hc, hy⟩

/-- What holds at the end of what has been touched and validated holds now. -/
theorem All.sound (hP : ∀ x, P x → Sound x.st) {x : X} (a : All P x) : Sound x.st := by
  have r : ReachesH code.toArray P x := a x.st.host x.st.hostMem ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  clear a
  induction r with
  | done hp => exact hP _ hp
  | step _ e _ ih => obtain ⟨y, i, hc, hy⟩ := e; exact (ih y ⟨i, hc, hy⟩).before (step_ext hy)

/-- The state with the host's next answer to a request, or to a load, put in. -/
def ask (x : X) (v : UInt64) : X := re x (fun i => if i = x.st.nexit then v else x.st.host i) x.st.hostMem
def see (x : X) (f : UInt64 → UInt8) : X := re x x.st.host (fun i => if i = x.st.nload then f else x.st.hostMem i)

theorem All.ask {x : X} (a : All P x) (v : UInt64) : All P (ask x v) := a.re ⟨fun i hi => ite_eq_right (by omega), fun _ _ => rfl⟩
theorem All.see {x : X} (a : All P x) (f : UInt64 → UInt8) : All P (see x f) := a.re ⟨fun _ _ => rfl, fun i hi => ite_eq_right (by omega)⟩

end Stage0.Proofs
