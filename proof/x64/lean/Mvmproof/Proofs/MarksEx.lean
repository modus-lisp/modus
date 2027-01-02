import Mvmproof.Proofs.CollSweptEx

/-!
# Marks, made

`made`: two objects are there; the program makes a cons and finds no room at the next heap check.  In its memory at the call of the collector the marks are those of the three objects.
(What the collector does with them: `swept` in `CollSweptEx.lean`.)
-/
namespace Mvmproof.Gcp.Ex3
open Mvmproof Mvmproof.Gcp
attribute [local instance] Ex.gca Ex.hosted

/-- Memory before: no cons yet, nor its marks. -/
def wsP : List (Nat × Nat) := ws.map fun p => if p.1 = 0x2000001000 ∨ p.1 = 0x2000001008 ∨ p.1 = 0x2072055018 then (p.1, 0) else if p.1 = 0x2071071018 then (p.1, 0xA) else p

theorem obs2 : Obs G.toBm Ob2 (Mw wsP) := by
  refine mw_obs ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel) (fun _ _ => .inl) (fun i hi => ?_) fun i hi => ?_
  · rw [(by decide +kernel : ∀ i, i < 64 → bitAt (Mw wsP) (G.base false) G.pb (0x2000001000 + 16 * i) = (i == 1 || i == 3)) i hi]
    simp only [Bool.or_eq_true, beq_iff_eq, Ob2]
    exact ⟨fun h => ⟨false, by omega, rfl⟩, fun ⟨_, h, _⟩ => by omega⟩
  · rw [(by decide +kernel : ∀ i, i < 64 → bitAt (Mw wsP) (G.base true) G.pb (0x2000001000 + 16 * i) = false) i hi]
    exact ⟨nofun, fun h => nomatch h.2⟩

def consP : Prog where
  fn f := if f = 0 then some ⟨0, [.op (.cons 8 0 1), .op .gcCheck]⟩ else none
  ptr _ := none
/-- V0 and V1 have what goes into the cons, VA is where it goes; VL is 0: no room. -/
def Ac : Act where
  s := ⟨fun v => if v = 0 then 0x2000001019 else if v = 1 then 5 else if v = 17 then 0x2000001000 else 0, none, none, Mw wsP⟩
  stack := []
  slot := fun _ => none
  up := []
  cenv := none
  hd := 0
  hd0 := 0
  w := []
  fp := fun _ => none
  sb := ⟨0, 0⟩

theorem inO {κ : Nat → Ans} {x : UInt64} (h : G.In x.toNat ∨ (0x2000000000 ≤ x.toNat ∧ x.toNat < 0x2074000000)) : (Yg.env1 false κ).O x := by
  have h : 0x2000000000 ≤ x.toNat ∧ x.toNat < 0x2074000000 := by
    refine h.elim (fun h => ?_) id
    have le : G.len = (0x2071000000 - 0x2000000400) / 128 + 8 := rfl
    unfold Bm.In at h; rw [le] at h
    have b1 : G.b = 0x2071071000 := rfl
    have b2 : G.c = 0x2072055000 := rfl
    omega
  have o : Yy.O x := yo (.inr (.inr h))
  refine ⟨.inl (show x.toNat < 0x7FFC736FB000 by omega), ?_⟩
  rintro (t | t)
  · exact o (.inl t)
  · exact o (.inr ⟨_, .inr t⟩)

/-- **The program's cons has its marks when the collector is called.** -/
theorem made (κ : Nat → Ans) : ∃ s K, Runs (Yg.env1 false κ) consP true 0 0 4096 Ac (fun _ => false) (.stop .collect s K []) ∧ Obs G.toBm Ob3 s.mem := by
  have va : (Ac.s.reg 17).toNat = 0x2000001000 := rfl
  have wr : ∀ p ∈ writes Ac.s (.cons 8 0 1), ∀ i : Nat, i < p.2 → (p.1 + i.toUInt64).toNat = 0x2000001000 + i ∧ i < 16 := fun p hp i hi => by
    simp only [writes, List.mem_singleton] at hp; subst hp
    have hi : i < 16 := hi
    exact ⟨an (a := 0x2000001000) (i := i) (by omega), hi⟩
  have ni : ∀ i, i < 16 → ¬ G.In (0x2000001000 + i) := fun i hi h => by
    have b1 : G.b = 0x2071071000 := rfl
    have b2 : G.c = 0x2072055000 := rfl
    unfold Bm.In at h; omega
  have can : CanM (Yg.env1 false κ) (fun _ => false) Ac.s (.cons 8 0 1) :=
    canM_of (B := G.toBm) obs2.at_ ok.sep (by simp [Op.ok, okReg]) (fun _ _ => rfl) (by decide) (by decide) (fun x h => inO (.inl h)) fun p hp i hi => by
      obtain ⟨e, l⟩ := wr p hp i hi
      exact ⟨inO (.inr (by omega)), by rw [e]; exact ni i l, by rw [e]; unfold Low; omega⟩
  obtain ⟨s', st⟩ : ∃ s', step Ac.s (.cons 8 0 1) = .next s' := ⟨_, rfl⟩
  have ob := obs2.op ok.sep can rfl st (by decide) (by decide) (by decide) (fun h => absurd (show 0x2070200000 ≤ 0x2000001000 from h.1) (by decide)) (fun k h => by rw [va] at h; rcases h.1 with h | h <;> exact absurd h (by decide)) fun p hp i hi => by
    obtain ⟨e, l⟩ := wr p hp i hi
    rw [e]; exact ni i l
  have st' : step Ac.s (.cons 8 0 1) = .next s' := st
  cases st
  have ft : Fits 0 0 4096 := by unfold Fits; decide
  exact ⟨_, _, .opM (F := ⟨0, _⟩) rfl ft rfl rfl rfl can st' (.gcEnd (F := ⟨0, _⟩) rfl ft rfl (by trivial) (by decide) rfl), ob⟩
end Mvmproof.Gcp.Ex3
