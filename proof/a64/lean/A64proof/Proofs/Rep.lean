import A64proof.Proofs.Seg

/-!
# An AArch64 state that represents an MVM state

`vget m v`: what vreg `v` holds in `m`, its register (`phys`) or its spill slot
`[x29 + slotOff v]`.  `VRep k s m`: every slice operand outside the clobber set `k` holds what
`s` says.  V0 and VR are both x0, so no state represents an `s` where they differ: a template
that writes one of them leaves the other in the clobber set (`kill`).  `FlagsOk`: the flags the
spec defines agree (`cc.eq` is Z, `cc.lt` is N ≠ V, `v` is V).  `Frame`: what a template may
not disturb.
-/

namespace A64proof
open Mvmproof

variable [Loc]

def vslot (m : A) (v : Nat) : UInt64 := m.reg 29 + UInt64.ofNat (slotOff v)

def vget (m : A) (v : Nat) : UInt64 :=
  match phys v with
  | some p => m.reg p
  | none => read64 m.mem (vslot m v)

def VRep (k : Nat → Bool) (s : S) (m : A) : Prop := ∀ v, okReg v → k v = false → vget m v = s.reg v

def FlagsOk (s : S) (m : A) : Prop :=
  (∀ c, s.cc = some c → m.z = c.eq ∧ (m.n != m.v) = c.lt) ∧ (∀ b, s.v = some b → m.v = b)

/-- The other name for x0. -/
def other (d : Nat) : Nat := if d = 0 then 16 else if d = 16 then 0 else 99

/-- After writing `d`: `d` is live, the other name of its register is not. -/
def kill (k : Nat → Bool) (d : Nat) : Nat → Bool := fun v =>
  if v = d then false else if v = other d then true else k v

/-- The registers that are neither vregs nor scratch: x9-x15, x18, x27-x30. -/
def keep (r : Nat) : Prop := (9 ≤ r ∧ r ≤ 15) ∨ r = 18 ∨ (27 ≤ r ∧ r ≤ 30)

instance : DecidablePred keep := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Registers outside the vregs and scratch, SP, and memory outside the spill slots, stay. -/
def Frame (m m' : A) : Prop :=
  (∀ r, keep r → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
  ∀ x : UInt64, 8 ≤ (x - vslot m 14).toNat → 8 ≤ (x - vslot m 15).toNat → m'.mem x.toNat = m.mem x.toNat

/-! ## The register map -/

theorem phys_cases {v p : Nat} (h : phys v = some p) :
    (v = 0 ∧ p = 0) ∨ (v = 1 ∧ p = 1) ∨ (v = 2 ∧ p = 2) ∨ (v = 3 ∧ p = 3) ∨ (v = 4 ∧ p = 19) ∨
    (v = 5 ∧ p = 20) ∨ (v = 6 ∧ p = 21) ∨ (v = 7 ∧ p = 22) ∨ (v = 8 ∧ p = 23) ∨ (v = 9 ∧ p = 6) ∨
    (v = 10 ∧ p = 7) ∨ (v = 11 ∧ p = 4) ∨ (v = 12 ∧ p = 5) ∨ (v = 13 ∧ p = 8) ∨ (v = 16 ∧ p = 0) ∨
    (v = 17 ∧ p = 24) ∨ (v = 18 ∧ p = 25) ∨ (v = 19 ∧ p = 26) := by
  unfold phys at h; split at h <;> cases h <;> simp

/-- A vreg's register is not scratch, x29, a kept register, or XZR. -/
theorem phys_ok {v p : Nat} (h : phys v = some p) : p < 27 ∧ p ≠ 16 ∧ p ≠ 17 ∧ ¬ keep p := by
  rcases phys_cases h with ⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|
    ⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩ <;>
    decide

/-- Two vregs share a register only as V0 and VR. -/
theorem phys_inj {v w p : Nat} (hv : phys v = some p) (hw : phys w = some p) : v = w ∨ w = other v := by
  rcases phys_cases hv with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|
    ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|
    ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;>
  rcases phys_cases hw with ⟨rfl, h⟩|⟨rfl, h⟩|⟨rfl, h⟩|⟨rfl, h⟩|⟨rfl, h⟩|⟨rfl, h⟩|⟨rfl, h⟩|⟨rfl, h⟩|
    ⟨rfl, h⟩|⟨rfl, h⟩|⟨rfl, h⟩|⟨rfl, h⟩|⟨rfl, h⟩|⟨rfl, h⟩|⟨rfl, h⟩|⟨rfl, h⟩|⟨rfl, h⟩|⟨rfl, h⟩ <;>
    first | omega | (simp [other])

/-- An operand without a register is V14 or V15. -/
theorem phys_none {v : Nat} (hv : okReg v) (h : phys v = none) : v = 14 ∨ v = 15 := by
  unfold okReg at hv
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨
      v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp_all [phys]

theorem dreg_ok (v : Nat) : dreg v < 27 ∧ dreg v ≠ 17 ∧ ¬ keep (dreg v) := by
  unfold dreg; cases h : phys v with
  | none => decide
  | some p => have := phys_ok h; exact ⟨this.1, this.2.2.1, this.2.2.2⟩

/-- The two spill slots do not overlap. -/
theorem slot_dj (m : A) : Dj (vslot m 14) (vslot m 15) := by
  have h1 := Loc.lo; have h2 := Loc.hi
  unfold Dj vslot slotOff
  have e1 : (UInt64.ofNat (Loc.L - 8 - 8 * (14 - 9))).toNat = Loc.L - 48 := by rw [UInt64.toNat_ofNat']; omega
  have e2 : (UInt64.ofNat (Loc.L - 8 - 8 * (15 - 9))).toNat = Loc.L - 56 := by rw [UInt64.toNat_ofNat']; omega
  simp only [toNat_sub, toNat_add, e1, e2]
  have := (m.reg 29).toNat_lt
  constructor <;> omega

end A64proof
