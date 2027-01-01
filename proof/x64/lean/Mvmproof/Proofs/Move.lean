import Mvmproof.Proofs.Rep

/-!
# `mov` and `li`

From a state that represents `s`, the template ends at its last byte in a state that
represents `step s op`, except that VR (RAX, the scratch) may be clobbered when the
destination is spilled.  It leaves the flags, RSP, RBP and R13 alone, and writes memory
only in the spill slots.
-/

namespace Mvmproof
variable [Gca]

/-- The clobber set of a template whose destination is `d`: VR when `d` is spilled. -/
def clob (d : Nat) : Nat → Bool := fun v => spilled d && v == 16

/-- What a correct template for an op that sets `d` to `w` (keeping the flags) guarantees. -/
def SetsTo (d : Nat) (val : S → UInt64) (m m' : X) : Prop :=
  ∀ s, Rep s m → VRep (clob d) (s.set d (val s)) m' ∧ FlagsOk (s.set d (val s)) m' ∧ Frame m m'

theorem S.set_self (s : S) (d : Nat) : s.set d (s.reg d) = s := by
  cases s; simp only [S.set, S.mk.injEq, and_true]
  funext q; simp only [upd]; split <;> simp_all

theorem vget_phys {m : X} {v p : Nat} (h : phys v = some p) : vget m v = m.reg p := by
  unfold vget; rw [h]

theorem vget_spill {m : X} {v : Nat} (h : phys v = none) : vget m v = read64 m.mem (vslot m v) := by
  unfold vget; rw [h]

/-- A vreg in register `p` gets `w`; nothing else changes. -/
theorem sets_reg {d p : Nat} {val : S → UInt64} {m m' : X} (hp : phys d = some p) {w : UInt64}
    (hw : ∀ s, Rep s m → w = val s) (hr : m'.reg = upd m.reg p w) (hm : m'.mem = m.mem)
    (hz : m'.zf = m.zf) (hs : m'.sf = m.sf) (ho : m'.of = m.of) : SetsTo d val m m' := by
  intro s ⟨hv, hf⟩
  rw [← hw s ⟨hv, hf⟩]
  exact ⟨vrep_mono (vrep_reg hv hp hr hm) (fun _ _ => rfl), hf.same rfl rfl hz hs ho,
    Frame.reg (phys_ne hp) hr hm⟩

theorem mov_ok {d r : Nat} (hd : okReg d) (hr : okReg r) :
    Seg (emit (.mov d r)) (SetsTo d (fun s => s.reg r)) := by
  show Seg (movV d r) _
  unfold movV
  cases hpd : phys d with
  | some pd =>
    cases hpr : phys r with
    | some ps =>
      simp only
      split
      · rename_i heq; subst heq
        have := phys_inj hpd hpr; subst this
        refine Seg.nil.mono fun m m' h s hs => ?_
        subst h; rw [S.set_self]
        exact ⟨vrep_mono hs.1 (fun _ _ => rfl), hs.2, Frame.refl _⟩
      · refine (seg_movRR (phys_lt hpd) (phys_lt hpr)).mono fun m m' h => ?_
        exact sets_reg hpd (w := m.reg ps) (fun s hs => by rw [← vget_phys hpr]; exact hs.1 r hr rfl)
          (by rw [h]) (by rw [h]) (by rw [h]) (by rw [h]) (by rw [h])
    | none =>
      simp only [loadV, hpr]
      refine (seg_load (phys_lt hpd) _).mono fun m m' h => ?_
      exact sets_reg hpd (w := read64 m.mem (vslot m r)) (fun s hs => by rw [← hs.1 r hr rfl, vget_spill hpr])
        (by rw [h]; rfl) (by rw [h]) (by rw [h]) (by rw [h]) (by rw [h])
  | none =>
    have hsd := phys_none hd hpd
    cases hpr : phys r with
    | some ps =>
      simp only [storeV, hpd]
      refine (seg_store (phys_lt hpr) _).mono fun m m' h s ⟨hv, hf⟩ => ?_
      have hrr : m'.reg = m.reg := by rw [h]
      have hmm : m'.mem = write64 m.mem (vslot m d) (s.reg r) := by
        rw [h, ← hv r hr rfl, vget_phys hpr]; rfl
      exact ⟨vrep_mono (vrep_slot hv hsd hrr hmm) (fun _ _ => rfl),
        hf.same rfl rfl (by rw [h]) (by rw [h]) (by rw [h]), Frame.slot hsd hrr hmm⟩
    | none =>
      simp only [loadV, storeV, hpd, hpr]
      refine ((seg_load (by decide : R16 0) _).seq (seg_store (by decide : R16 0) _)).mono
        fun m m2 ⟨m1, h1, h2⟩ s ⟨hv, hf⟩ => ?_
      have hr1 : m1.reg = upd m.reg 0 (s.reg r) := by
        rw [h1, ← hv r hr rfl, vget_spill hpr]; rfl
      have hm1 : m1.mem = m.mem := by rw [h1]
      have hv1 := vrep_clob hv (show phys 16 = some 0 from rfl) hr1 hm1
      have hrr : m2.reg = m1.reg := by rw [h2]
      have hmm : m2.mem = write64 m1.mem (vslot m1 d) (s.reg r) := by
        rw [h2]; simp [vslot, hr1, upd]
      refine ⟨vrep_mono (vrep_slot hv1 hsd hrr hmm) (fun v hk => by simpa [clob, hsd] using hk),
        hf.same rfl rfl (by rw [h2, h1]) (by rw [h2, h1]) (by rw [h2, h1]),
        (Frame.reg (by decide) hr1 hm1).trans (Frame.slot hsd hrr hmm)⟩

/-- `C` some code that puts `imm` in a register. -/
theorem li_okG {d : Nat} (hd : okReg d) (imm : UInt64) {C : Nat → List UInt8} (hC : ∀ {r : Nat}, R16 r →
      Seg (C r) (fun m m' => m' = { m with rip := m'.rip, reg := upd m.reg r imm })) :
    Seg (C (dest d) ++ storeScratch d) (SetsTo d (fun _ => imm)) := by
  cases hpd : phys d with
  | some pd =>
    simp only [dest, storeScratch, hpd, phys_some_not_spilled hpd, Option.getD_some,
      Bool.false_eq_true, ↓reduceIte, List.append_nil]
    refine (hC (phys_lt hpd)).mono fun m m' h => ?_
    exact sets_reg hpd (fun _ _ => rfl) (by rw [h]) (by rw [h]) (by rw [h]) (by rw [h]) (by rw [h])
  | none =>
    have hsd := phys_none hd hpd
    simp only [dest, storeScratch, storeV, hpd, hsd, Option.getD_none, ↓reduceIte]
    refine ((hC (by decide : R16 0)).seq (seg_store (by decide : R16 0) _)).mono
      fun m m2 ⟨m1, h1, h2⟩ s ⟨hv, hf⟩ => ?_
    have hr1 : m1.reg = upd m.reg 0 imm := by rw [h1]
    have hm1 : m1.mem = m.mem := by rw [h1]
    have hv1 := vrep_clob hv (show phys 16 = some 0 from rfl) hr1 hm1
    have hrr : m2.reg = m1.reg := by rw [h2]
    have hmm : m2.mem = write64 m1.mem (vslot m1 d) imm := by
      rw [h2]; simp [vslot, hr1, upd]
    refine ⟨vrep_mono (vrep_slot hv1 hsd hrr hmm) (fun v hk => by simpa [clob, hsd] using hk),
      hf.same rfl rfl (by rw [h2, h1]) (by rw [h2, h1]) (by rw [h2, h1]),
      (Frame.reg (by decide) hr1 hm1).trans (Frame.slot hsd hrr hmm)⟩

theorem li_ok {d : Nat} (hd : okReg d) (imm : UInt64) :
    Seg (emit (.li d imm)) (SetsTo d (fun _ => imm)) := li_okG hd imm (C := fun r => eLi r imm) fun h => seg_li h imm

end Mvmproof
