import Mvmproof.Proofs.Seg

/-!
# An x64 state that represents an MVM state

`vget m v`: what vreg `v` holds in `m` — its register (`phys`), or its spill slot
`[rbp + spillDisp v]`.  `Rep s m`: every slice operand (V0-V15, VR, VA, VL, VN) holds what
`s` says, and the flags the spec defines agree (`cc.eq` is ZF, `cc.lt` is SF ≠ OF, `v` is OF).
`StackOk m`: the two words below RSP (where a template pushes) are not spill slots.
-/

namespace Mvmproof
variable [Gca]

def vslot (m : X) (v : Nat) : UInt64 := m.reg 5 + sx8 (spillDisp v)

def vget (m : X) (v : Nat) : UInt64 :=
  match phys v with
  | some p => m.reg p
  | none => read64 m.mem (vslot m v)

def FlagsOk (s : S) (m : X) : Prop :=
  (∀ c, s.cc = some c → m.zf = c.eq ∧ (m.sf != m.of) = c.lt) ∧ (∀ b, s.v = some b → m.of = b)

/-- The vregs outside the clobber set `k` hold what `s` says. -/
def VRep (k : Nat → Bool) (s : S) (m : X) : Prop := ∀ v, okReg v → k v = false → vget m v = s.reg v

def Rep (s : S) (m : X) : Prop := VRep (fun _ => false) s m ∧ FlagsOk s m

/-- What a template may not disturb: RSP, RBP, R13, and memory outside the spill slots and
the two words below RSP. -/
def Frame (m m' : X) : Prop :=
  m'.reg 4 = m.reg 4 ∧ m'.reg 5 = m.reg 5 ∧ m'.reg 13 = m.reg 13 ∧
  ∀ x : UInt64, (∀ v, spilled v = true → 8 ≤ (x - vslot m v).toNat) →
    16 ≤ (x - (m.reg 4 - 16)).toNat → m'.mem x.toNat = m.mem x.toNat

def StackOk (m : X) : Prop :=
  ∀ v, spilled v = true → Dj (m.reg 4 - 8) (vslot m v) ∧ Dj (m.reg 4 - 16) (vslot m v)

/-! ## The register map -/

theorem phys_lt {v p : Nat} (h : phys v = some p) : p < 16 := by
  unfold phys at h; split at h <;> cases h <;> decide

theorem phys_ne {v p : Nat} (h : phys v = some p) : p ≠ 4 ∧ p ≠ 5 ∧ p ≠ 13 := by
  unfold phys at h; split at h <;> cases h <;> decide

theorem phys_inj {v w p : Nat} (hv : phys v = some p) (hw : phys w = some p) : v = w := by
  unfold phys at hv hw; split at hv <;> cases hv <;> split at hw <;> cases hw <;> rfl

/-- An operand has a register or a spill slot. -/
theorem phys_none {v : Nat} (hv : okReg v) (h : phys v = none) : spilled v = true := by
  unfold okReg at hv; unfold spilled
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine Classical.byContradiction fun hc => ?_
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨
      v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [phys] at h

theorem phys_some_not_spilled {v p : Nat} (h : phys v = some p) : spilled v = false := by
  unfold phys at h; unfold spilled; split at h <;> cases h <;> decide

theorem dest_lt (v : Nat) : dest v < 16 := by
  unfold dest; cases h : phys v with
  | none => decide
  | some p => exact phys_lt h

theorem dest_ne (v : Nat) : dest v ≠ 4 ∧ dest v ≠ 5 ∧ dest v ≠ 13 := by
  unfold dest; cases h : phys v with
  | none => decide
  | some p => exact phys_ne h

/-- Spill slots are 8 bytes apart, between -88 and -40. -/
theorem slot_dj {m : X} {v w : Nat} (hv : spilled v = true) (hw : spilled w = true) (hne : v ≠ w) :
    Dj (vslot m v) (vslot m w) := by
  unfold spilled at hv hw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv hw
  unfold Dj vslot
  obtain ⟨hv1, hv2⟩ := hv; obtain ⟨hw1, hw2⟩ := hw
  have := toNat_lt64 (m.reg 5)
  -- the seven slots, by cases
  rcases (show v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (show w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 ∨ w = 14 ∨ w = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact absurd rfl hne
  | (simp only [spillDisp, sx8, UInt8.reduceOfNat, UInt8.reduceToNat, Nat.reduceLT, ↓reduceIte,
        UInt64.toNat_sub, UInt64.toNat_add, UInt8.toNat_toUInt64, UInt64.reduceToNat, Nat.reduceSub,
        Nat.reduceMul, Nat.reduceAdd]
     omega)

/-! ## How `vget` changes -/

theorem vget_reg {m : X} {p : Nat} (hp : p ≠ 5) (w : UInt64) (v : Nat) :
    vget { m with reg := upd m.reg p w } v = if phys v = some p then w else vget m v := by
  unfold vget vslot
  cases h : phys v with
  | some q => simp only [upd, Option.some.injEq]
  | none => simp only [upd, reduceCtorEq, ↓reduceIte, if_neg (Ne.symm hp)]

theorem vget_store {m : X} {u : Nat} (hu : spilled u = true) (w : UInt64) {v : Nat} (hv : okReg v) :
    vget { m with mem := write64 m.mem (vslot m u) w } v = if v = u then w else vget m v := by
  unfold vget
  cases h : phys v with
  | some q =>
    have := phys_some_not_spilled h
    rw [if_neg (by rintro rfl; rw [hu] at this; cases this)]
  | none =>
    have hs := phys_none hv h
    by_cases hvu : v = u
    · subst hvu; simp only [vslot, ite_true, read64_write64]
    · rw [if_neg hvu]
      exact read64_write64_dj _ _ (slot_dj hu hs (Ne.symm hvu))

/-- A write to one of the two words below RSP changes no vreg. -/
theorem vget_push {m : X} (hst : StackOk m) {k : UInt64} (hk : k = 8 ∨ k = 16) (w : UInt64) {v : Nat} (hv : okReg v) :
    vget { m with mem := write64 m.mem (m.reg 4 - k) w } v = vget m v := by
  unfold vget
  cases h : phys v with
  | some q => rfl
  | none =>
    have hs := phys_none hv h
    have hd := hst v hs
    show read64 (write64 m.mem (m.reg 4 - k) w) (m.reg 5 + sx8 (spillDisp v)) = _
    rcases hk with rfl | rfl
    · exact read64_write64_dj _ _ hd.1
    · exact read64_write64_dj _ _ hd.2

/-! ## The same, stated on fields (so a segment's state equation feeds it directly) -/

theorem vget_of_reg {m m' : X} {p : Nat} (hp : p ≠ 5) {w : UInt64} (hr : m'.reg = upd m.reg p w)
    (hm : m'.mem = m.mem) (v : Nat) : vget m' v = if phys v = some p then w else vget m v := by
  unfold vget vslot
  rw [hr, hm]
  cases h : phys v with
  | some q => simp only [upd, Option.some.injEq]
  | none => simp only [upd, reduceCtorEq, ↓reduceIte, if_neg (Ne.symm hp)]

theorem vget_of_slot {m m' : X} {u : Nat} (hu : spilled u = true) {w : UInt64} (hr : m'.reg = m.reg)
    (hm : m'.mem = write64 m.mem (vslot m u) w) {v : Nat} (hv : okReg v) :
    vget m' v = if v = u then w else vget m v := by
  have : vget m' v = vget { m with mem := write64 m.mem (vslot m u) w } v := by
    unfold vget vslot; rw [hr, hm]; rfl
  rw [this, vget_store hu w hv]

/-! ## `VRep` after a write -/

theorem vrep_mono {k k' : Nat → Bool} {s : S} {m : X} (h : VRep k s m) (hk : ∀ v, k' v = false → k v = false) :
    VRep k' s m := fun v hv hk' => h v hv (hk v hk')

/-- Vreg `d` (in register `p`) gets `w`. -/
theorem vrep_reg {k : Nat → Bool} {s : S} {m m' : X} {d p : Nat} {w : UInt64} (h : VRep k s m)
    (hp : phys d = some p) (hr : m'.reg = upd m.reg p w) (hm : m'.mem = m.mem) :
    VRep k (s.set d w) m' := by
  intro v hv hk
  rw [vget_of_reg (phys_ne hp).2.1 hr hm v]
  simp only [S.set, upd]
  by_cases hvd : v = d
  · subst hvd; simp [hp]
  · have : phys v ≠ some p := fun h' => hvd (phys_inj h' hp)
    simp only [this, hvd, ↓reduceIte]; exact h v hv hk

/-- Spilled vreg `d` gets `w`. -/
theorem vrep_slot {k : Nat → Bool} {s : S} {m m' : X} {d : Nat} {w : UInt64} (h : VRep k s m)
    (hd : spilled d = true) (hr : m'.reg = m.reg) (hm : m'.mem = write64 m.mem (vslot m d) w) :
    VRep k (s.set d w) m' := by
  intro v hv hk
  rw [vget_of_slot hd hr hm hv]
  simp only [S.set, upd]
  by_cases hvd : v = d
  · simp [hvd]
  · simp only [hvd, ↓reduceIte]; exact h v hv hk

/-- Register `p` (vreg `u`'s) gets clobbered: `u` joins the clobber set. -/
theorem vrep_clob {k : Nat → Bool} {s : S} {m m' : X} {u p : Nat} {w : UInt64} (h : VRep k s m)
    (hp : phys u = some p) (hr : m'.reg = upd m.reg p w) (hm : m'.mem = m.mem) :
    VRep (fun v => k v || v == u) s m' := by
  intro v hv hk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk
  rw [vget_of_reg (phys_ne hp).2.1 hr hm v]
  have : phys v ≠ some p := fun h' => hk.2 (phys_inj h' hp)
  simp only [this, ↓reduceIte]; exact h v hv hk.1

/-! ## `Frame` -/

theorem Frame.refl (m : X) : Frame m m := ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem Frame.trans {m1 m2 m3 : X} (h1 : Frame m1 m2) (h2 : Frame m2 m3) : Frame m1 m3 := by
  obtain ⟨a1, b1, c1, d1⟩ := h1; obtain ⟨a2, b2, c2, d2⟩ := h2
  refine ⟨a2.trans a1, b2.trans b1, c2.trans c1, fun x hs hk => ?_⟩
  have hs' : ∀ v, spilled v = true → 8 ≤ (x - vslot m2 v).toNat := by
    intro v hv; unfold vslot; rw [b1]; exact hs v hv
  rw [d2 x hs' (by rw [a1]; exact hk), d1 x hs hk]

theorem Frame.reg {m m' : X} {p : Nat} (hp : p ≠ 4 ∧ p ≠ 5 ∧ p ≠ 13) {w : UInt64}
    (hr : m'.reg = upd m.reg p w) (hm : m'.mem = m.mem) : Frame m m' := by
  refine ⟨?_, ?_, ?_, fun x _ _ => by rw [hm]⟩ <;> rw [hr] <;> simp only [upd] <;>
    first | rw [if_neg (Ne.symm hp.1)] | rw [if_neg (Ne.symm hp.2.1)] | rw [if_neg (Ne.symm hp.2.2)]

theorem Frame.slot {m m' : X} {u : Nat} (hu : spilled u = true) {w : UInt64} (hr : m'.reg = m.reg)
    (hm : m'.mem = write64 m.mem (vslot m u) w) : Frame m m' := by
  refine ⟨by rw [hr], by rw [hr], by rw [hr], fun x hs _ => ?_⟩
  rw [hm]; exact write64_other _ _ _ x (hs u hu)

/-! ## Flags -/

theorem FlagsOk.same {s s' : S} {m m' : X} (h : FlagsOk s m) (hc : s'.cc = s.cc) (hv : s'.v = s.v)
    (hz : m'.zf = m.zf) (hs : m'.sf = m.sf) (ho : m'.of = m.of) : FlagsOk s' m' := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨fun c hc' => by rw [hz, hs, ho]; exact h1 c (hc ▸ hc'),
    fun b hb => by rw [ho]; exact h2 b (hv ▸ hb)⟩

end Mvmproof
