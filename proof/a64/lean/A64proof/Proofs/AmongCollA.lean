import A64proof.Proofs.AmongCollT

/-!
# A whole run that comes back from a collection, 1: memory when it has waited for all

`mem_W`: after the 402 steps of `AmongCollT.lean` memory is `W` (`AmidEx.lean`), which the collection there begins with, and which `rd'` (`AmongEx.lean`) speaks of.  The words that the thread has looked at or written are compared; the other bytes no step has touched.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoCo
open DemoAm
open DemoSt (env s1 readyS1)
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] b

/-- A step leaves a byte that it does not write. -/
theorem nxt_fr {x : Sx} {y : Nat} (h : ∀ i, insAt code 0x400000 x.1.1 = some i → isSto i = true → Off (· = y) (i.touch x.1.1)) : (nxt x).1.1.mem y = x.1.1.mem y := by
  obtain ⟨⟨m, l⟩, v⟩ := x
  have ex : ∀ i, insAt code 0x400000 m = some i → (exec i m).mem y = m.mem y := fun i hi => by
    by_cases c : isSto i = true
    · have e := exec_lay (g := m.mem) i m (h i hi c)
      rw [A.lay_self] at e
      exact (congrArg (fun m : A => m.mem y) e).trans (lay_in (D := (· = y)) rfl)
    · rw [exec_mem (Bool.eq_false_iff.mpr c)]
  unfold nxt; dsimp only
  cases hi : insAt code 0x400000 m with
  | none => rfl
  | some i => cases i <;> exact ex _ hi
theorem nxt_q (x : Sx) : (nxt x).1.1.q = x.1.1.q := by
  obtain ⟨⟨m, l⟩, v⟩ := x
  unfold nxt; dsimp only
  cases insAt code 0x400000 m with
  | none => rfl
  | some i => cases i <;> exact exec_q _ _
theorem b_q (t : Nat) : (b t).1.1.q = mc.q := by
  induction t with
  | zero => rw [b_0]
  | succ t ih => rw [b_s, nxt_q]; exact ih
theorem an_ix {x : UInt64} (h : (AN.any fun a => a.1 == x.toNat) = true) {y : Nat} (b : Bw x y) : ∃ a ∈ AN, a.1 ≤ y ∧ y < a.1 + 8 := by
  obtain ⟨a, ha, e⟩ := List.any_eq_true.mp h
  have e : a.1 = x.toNat := eq_of_beq e
  exact ⟨a, ha, by unfold Bw at b; omega⟩
/-- **When it has waited for all memory is `W`.** -/
theorem mem_W : (b 402).1.1.mem = W := by
  funext y
  by_cases c : ∃ a ∈ AN, a.1 ≤ y ∧ y < a.1 + 8
  · obtain ⟨a, ha, q⟩ := c
    have l := anL a ha
    have o : (UInt64.ofNat a.1).toNat = a.1 := on (by omega)
    exact word_eq (a := UInt64.ofNat a.1) (by omega) ((eq_of_beq (List.all_eq_true.mp anB a ha)).trans (eq_of_beq (List.all_eq_true.mp anW a ha)).symm) (by unfold Bw; omega)
  have st : ∀ t, t ≤ 402 → (b t).1.1.mem y = s1.mem y := by
    intro t
    induction t with
    | zero => intro _; rw [b_0]; rfl
    | succ t ih =>
      intro h
      rw [b_s]
      refine (nxt_fr fun i hi hs p hp k hk e => c ?_).trans (ih (by omega))
      have w := wokT t (by omega)
      unfold wok at w; rw [hi] at w; dsimp only at w
      rw [hs, Bool.not_true, Bool.false_or] at w
      obtain ⟨a, ha, q⟩ := List.any_eq_true.mp (List.all_eq_true.mp w p hp)
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp q
      have h1 := Nat.le_of_ble_eq_true h1; have h2 := Nat.le_of_ble_eq_true h2
      have l := anL a ha
      have q := an (a := p.1.toNat) (i := k) (by omega)
      have e : (p.1 + k.toUInt64).toNat = y := e
      rw [UInt64.ofNat_toNat, e] at q
      exact ⟨a, ha, by omega⟩
  have ha : acW s1.mem 0 = ac := DemoSt.ac_eq
  have Q := stops_of call readyS1 (code := code) (t := 0)
  rw [ha] at Q
  refine (st 402 (Nat.le_refl _)).trans ?_
  show _ = write64 (C.sK ac N 16) (C.sa ac 5) 0 y
  rw [wr_out (Q.ln 5 (by decide)) fun q => c (an_ix (anE.2 5 (by decide)) q)]
  exact ((Q.kK 16 y fun j hj q => c (an_ix (anE.2 j hj) q)).trans (Q.em.fr y fun i hi q => c (an_ix (anE.1 i hi) q))).symm
/-- It is at word 1585 of the collector. -/
theorem at402 : Pt (C.A + 4 * 1583) C.z 2 W (b 402).1.1.rs (b 402).1.1 :=
  ⟨(stT 402 (by decide)).1.trans (by rw [at_ex.2.2.1]; decide +kernel), fun _ _ => rfl, mem_W, by rw [end_.1.1, b_q]; rfl⟩
/-- Each step is one of the machine's. -/
theorem b_own {t : Nat} (h : t ≤ 403) : OwnX κ0 code 0x400000 (b t) (b (t + 1)) := by rw [b_s]; exact nxt_own (stT t h).2
end DemoCo
end A64proof
