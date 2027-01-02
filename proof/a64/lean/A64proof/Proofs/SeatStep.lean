import A64proof.Proofs.AmongLay

/-!
# A step that sees none of what others have written

`stepK_lay` is about a step that touches none of it.  Here the step may store there: what was there does not matter then, and what is there after it is its own.

* `lch`: what a step loads; or what it stores, for the few instructions of which no more is needed.
* `stepK_same`: two machines that differ only in bytes that are not among those make the same step, and differ afterwards in no other byte.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc
section
variable {D : Nat → Prop} {κ κ' : Nat → Ans} {code : List UInt32} {base : Nat} {m m1 : A64proof.A} {l l1 lg : List KEv} {N : Nat → UInt8}

/-- It stores, and loads nothing. -/
def I.sto : I → Bool
  | .strPre .. | .stur .. | .str .. | .strb .. | .stp .. | .stpPre .. | .stpPost .. | .strw .. | .stx .. => true
  | _ => false
/-- What the next step loads (of the floating-point ones, and of STLXR, what it touches). -/
def lch (code : List UInt32) (base : Nat) (m : A64proof.A) : List (UInt64 × Nat) :=
  match insAt code base m with | some i => if I.sto i then [] else tch code base m | none => tch code base m

/-- Of two memories that agree on a byte the same store makes two that do. -/
theorem writeN_at {M N : Nat → UInt8} {a v : UInt64} {n y : Nat} (h : N y = M y) : writeN N a v n y = writeN M a v n y := by
  unfold writeN; split
  · rfl
  · exact h

/-- **A store does the same**, whatever is where it does not store. -/
theorem exec_sto {i : I} (h : I.sto i = true) (N : Nat → UInt8) : ∃ M', exec i { m with mem := N } = { exec i m with mem := M' } ∧ ∀ y, N y = m.mem y → M' y = (exec i m).mem y := by
  have ws : ∀ (x : A64proof.A) (M : Nat → UInt8) (n : Nat) (w : UInt64), ({ x with mem := M } : A64proof.A).ws n w = { x.ws n w with mem := M } := fun x M n w => by unfold A.ws; split <;> rfl
  have wm : ∀ (x : A64proof.A) (n : Nat) (w : UInt64), (x.ws n w).mem = x.mem := fun x n w => by unfold A.ws; split <;> rfl
  cases i <;> first | (cases h; done) | skip
  case strPre t off => exact ⟨write64 N _ _, rfl, fun y e => writeN_at (n := 8) e⟩
  case str t n off => exact ⟨write64 N _ _, rfl, fun y e => writeN_at (n := 8) e⟩
  case stur sz t n off => exact ⟨writeN N _ _ _, rfl, fun y e => writeN_at e⟩
  case strb t n off => exact ⟨writeN N _ _ _, rfl, fun y e => writeN_at e⟩
  case strw t n off => exact ⟨writeN N _ _ _, rfl, fun y e => writeN_at e⟩
  case stp t t2 n off => exact ⟨write64 (write64 N _ _) _ _, rfl, fun y e => writeN_at (n := 8) (writeN_at (n := 8) e)⟩
  case stpPre t t2 n off =>
    refine ⟨write64 (write64 N (m.rs n + UInt64.ofInt off) (m.rz t)) (m.rs n + UInt64.ofInt off + 8) (m.rz t2), (ws { m with pc := m.pc + 4 } _ _ _).trans ?_, fun y e => ?_⟩
    · unfold exec A.ws; dsimp only; split <;> rfl
    · show _ = (A.ws _ _ _).mem y
      rw [wm]; exact writeN_at (n := 8) (writeN_at (n := 8) e)
  case stpPost t t2 n off =>
    refine ⟨write64 (write64 N (m.rs n) (m.rz t)) (m.rs n + 8) (m.rz t2), (ws { m with pc := m.pc + 4 } _ _ _).trans ?_, fun y e => ?_⟩
    · unfold exec A.ws; dsimp only; split <;> rfl
    · show _ = (A.ws _ _ _).mem y
      rw [wm]; exact writeN_at (n := 8) (writeN_at (n := 8) e)
  case stx sz t n pre off =>
    refine ⟨writeN N (if pre then m.rs n + UInt64.ofInt off else m.rs n) (m.rz t) (2 ^ sz), (ws { m with pc := m.pc + 4 } _ _ _).trans ?_, fun y e => ?_⟩
    · unfold exec A.ws; dsimp only; split <;> rfl
    · show _ = (A.ws _ _ _).mem y
      rw [wm]; exact writeN_at e

/-- **The same step**, if it loads none of the bytes in which the memories differ: the same is asked, and if the answers are the same it comes to machines that are the same but for such bytes. -/
theorem stepK_same (hκ : ∀ j M, (κ j).put M = M) (e : stepK κ' code base (m, l) = some (m1, l1)) (hN : ∀ y, ¬ D y → N y = m.mem y) (h : Off D (lch code base m))
    (hs : fetch code base m.pc.toNat = some wSvc → nrOkA (m.reg 8) = true) (hk : ∀ y, stepK κ code base ({ m with mem := N }, lg) = some y → y.2 ≠ lg → κ' l.length = κ lg.length) :
    ∃ M' L1, stepK κ code base ({ m with mem := N }, lg) = some ({ m1 with mem := M' }, L1) ∧ (∀ y, ¬ D y → M' y = m1.mem y) ∧ ((l1 = l ∧ L1 = lg) ∨ ∃ a b, l1 = a :: l ∧ L1 = b :: lg) := by
  have lay : ({ m with mem := N } : A64proof.A) = m.lay D N := by
    unfold A64proof.A.lay; congr 1; funext y
    by_cases c : D y
    · rw [lay_in c]
    · rw [lay_out c]; exact hN y c
  have non : Off D (tch code base m) → ∃ M' L1, stepK κ code base ({ m with mem := N }, lg) = some ({ m1 with mem := M' }, L1) ∧ (∀ y, ¬ D y → M' y = m1.mem y) ∧ ((l1 = l ∧ L1 = lg) ∨ ∃ a b, l1 = a :: l ∧ L1 = b :: lg) := fun h => by
    rw [lay] at hk ⊢
    obtain ⟨L1, q, q'⟩ := stepK_lay hκ e h hs hk
    exact ⟨_, L1, q, fun y c => lay_out c, q'⟩
  unfold lch at h
  cases hi : insAt code base m with
  | none => rw [hi] at h; exact non h
  | some i =>
    rw [hi] at h
    dsimp only at h
    by_cases s : I.sto i = true
    · obtain ⟨M', q, a⟩ := exec_sto (m := m) s N
      rw [stepK_m (mstep_ins hi)] at e; cases e
      exact ⟨M', lg, by rw [stepK_m (mstep_ins (show insAt code base { m with mem := N } = some i from hi)), q], fun y c => a y (hN y c), .inl ⟨rfl, rfl⟩⟩
    · rw [ite_eq_right s] at h; exact non h
end
end A64proof.Gcr
