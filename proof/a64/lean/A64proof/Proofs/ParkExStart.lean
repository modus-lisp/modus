import A64proof.Proofs.ParkExRun

/-!
# A whole run in which another thread's cons moves, 11: it begins in order

`start_`: the first thread has the flag, and is about to look at the first record; the second one is in its program.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoWt
open DemoAm (mc m2)
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] c a d

/-- The model: the first thread has taken the flag. -/
def sl : List (Nat × Stw.Act) := (0, .collect) :: Stw.go 0 1
def ss : Stw.S := (Stw.steps Stw.old 16 (Stw.init 2) sl).getD (Stw.init 2)
theorem reachS : Stw.Reach Stw.old 16 true ss := by
  have h : (Stw.steps Stw.old 16 (Stw.init 2) sl).isSome = true := by decide +kernel
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  have e : ss = x := by unfold ss; rw [hx]; rfl
  rw [e]; exact DemoAm.reach_free (.init 2 (by decide) (by decide)) (by decide +kernel) hx
theorem atS : ((ss.th 0).pc = .wait 0 ∧ (ss.th 1).pc = .run) ∧ ∀ j, j < 16 → j ≠ 0 → j ≠ 1 → (ss.th j).pc = .out := by decide +kernel
def RS : Nat → Rl := fun i => if i = 0 then .tk (X0.t mc.reg) else .prog ⟨0, 0, 0⟩
def xs : Tst := ⟨.flag X0 m2 mc.reg, ss, RS, fun j => if j = 0 then 1 else 0, []⟩
theorem wdS : (∀ i, i < 16 → read64 M0 (L.ad (.st i)) = UInt64.ofNat (ss.th i).pc.st) ∧ read64 M0 (L.ad (.sh 0)) = Tk.fv ss.flag ∧ read64 M0 (L.ad (.r0 0)) = UInt64.ofNat (2 * (0 + ss.count)) := by decide +kernel
/-- The wait's words, reckoned. -/
def TlS : Tk := ⟨code, 0x400000, 0x400404 + 4 * 1158, (0, mc.q), 0x23000000, 0x10000040, 0x21000000, 0x4007FED0, 0, fun i => if i = 17 then 0x10000040 else mc.reg i⟩
theorem etS : X0.t mc.reg = TlS := by
  show Tk.mk Cw.code Cw.base (Cw.A + 4 * 1158) Cw.z Cw.da Cw.rb Cw.cb (UInt64.ofNat Cw.sp) 0 (fun i => if i = 17 then Cw.rb else mc.reg i) = _
  rw [spw, Aw, show Cw.da = 0x23000000 from DemoAm.da_, show Cw.rb = 0x10000040 from DemoAm.rb_, show Cw.cb = 0x21000000 from DemoAm.cb_]; rfl
theorem tofS : TlS.Of L 0 := ⟨rfl, rfl, rfl, rfl, by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem tatS : TlS.At (.wait 0) 0 a0 := by
  have h1 : TlS.Kr fun i => a0.rs i := by unfold Tk.Kr; decide +kernel
  have h2 : 0 ≤ 16 ∧ (read64 M0 (TlS.w 0) = TlS.tb ∧ read64 M0 (TlS.w 1) = TlS.tok) ∧ read64 M0 (TlS.w 2) = 1 ∧ read64 M0 (TlS.w 3) = 0 ∧ a0.rs 31 = TlS.sp := by decide +kernel
  have F0 : TlS.F 364 0 a0 := ⟨fun i => a0.rs i, ⟨by decide +kernel, fun _ _ => rfl, rfl, rfl⟩, h1, h2⟩
  exact .inl ⟨364, 0, rfl, ⟨0, _, .refl _, fun g => F0.lay (etS ▸ okX0.tok mc.reg) g⟩, nofun, ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
theorem frS : ∀ n, n < 28 → n ≠ 16 → read64 M0 (Cw.ea n) = m2.rs (frO.getD n 0) := by decide +kernel
theorem hereS : X0.Here m2 where
  pc := by decide +kernel
  sp := by decide +kernel
  fx := rfl
  fix := by rw [ek]; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  sn := by decide +kernel
  r28 := by decide +kernel
  r18 := rfl
  r30 := ⟨0, by decide +kernel⟩
/-- All of it, for memory that is `M0` and machines that are where they begin. -/
theorem startW {w : Ws} (hm : w.mem = M0) (h0 : w.m 0 = a0) (v0 : w.v 0 = 0) : Tour L 0 κ0 xs w where
  reach := reachS
  all := by
    refine ⟨by rw [hm]; exact wdS.2.1, fun _ => by rw [hm]; exact wdS.2.2, by decide +kernel, by decide +kernel, fun i hi => ?_, fun i hi g h => ?_⟩
    · by_cases e : i = 0
      · subst e
        show Rl.Is L 0 (ss.th 0).pc _ _ (.tk (X0.t mc.reg))
        rw [h0, v0, atS.1.1, etS]
        exact ⟨etS ▸ okX0.tok mc.reg, tofS, tatS⟩
      · show (RS i).Is L i _ _ _
        unfold RS; rw [ite_eq_right e]
        have q : read64 (w.m i).mem (L.ad (.st i)) = UInt64.ofNat (ss.th i).pc.st := by
          show read64 w.mem _ = _
          rw [hm]; exact wdS.1 i hi
        refine ⟨?_, q, fun p => ?_⟩
        · by_cases e1 : i = 1
          · subst e1; exact .inl atS.1.2
          · exact .inr (.inr (by show (ss.th i).pc.st = 0; rw [atS.2 i hi e e1]; rfl))
        · exfalso
          have p : (ss.th i).pc = .asleep := p
          by_cases e1 : i = 1
          · subst e1; rw [atS.1.2] at p; cases p
          · rw [atS.2 i hi e e1] at p; cases p
    · exfalso
      have h : (RS i).gh (ss.th i).pc = some g := h
      unfold RS at h
      by_cases e : i = 0
      · subst e; cases h
      · rw [ite_eq_right e] at h
        have n : (ss.th i).pc ≠ .asleep := fun p => by
          by_cases e1 : i = 1
          · subst e1; rw [atS.1.2] at p; cases p
          · rw [atS.2 i hi e e1] at p; cases p
        unfold Rl.gh at h; dsimp only at h; rw [ite_eq_right n] at h; cases h
  at_ := ⟨⟨rfl, okX0, hereS⟩, rfl, by rw [hm]; exact frS, by rw [hm]; decide +kernel, rfl⟩
  rest := ⟨fun j _ n => by show (RS j).Ot; unfold RS; rw [ite_eq_right n]; trivial, fun j _ n _ => ite_eq_right n⟩
  tal _ := by rw [hm]; exact ⟨by decide +kernel, 0, by decide +kernel⟩
  hist _ h := by cases h
/-- **It begins in order.** -/
theorem start_ : Tour L 0 κ0 xs (rs 0) := by
  have e := rsA (show 0 ≤ 158 by decide)
  refine startW (by rw [e, c_0]; rfl) ?_ (by rw [e, a_0]; rfl)
  rw [e, c_0, a_0]; rfl
end DemoWt
end A64proof
