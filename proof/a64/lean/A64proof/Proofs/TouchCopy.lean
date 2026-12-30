import A64proof.Proofs.Touch
import A64proof.Proofs.CollCopy

/-!
# What the copy loop touches

A first try at saying what a collection reads (`docs/plan.md`, section 30, D3).  `cp_loopQ` is `cp_loop` (`CollCopy.lean`) with one thing more: the loop touches the object's bytes and those of its copy, and no others.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

touch_def cpL1T := Cs.goesT scanT [151, 156] 151 Cs.c0 [false]
touch_def cpL0T := Cs.goesT scanT [151, 156] 151 Cs.c0 [true]

section
variable {D : Nat → Prop} {code : List UInt32} {base A : Nat} {z : Fx} {M : Nat → UInt8} {R : Nat → UInt64} {m : A64proof.A} {G : Geo}

theorem seg0Q {stop : List Nat} {pc pc' : Nat} {s' : Cs} {or : List Bool} {cs : List Cn} {l : List (Ex × Nat)} (hg : Cs.goes scanT stop pc Cs.c0 or = (pc', s', cs))
    (hl : Cs.goesT scanT stop pc Cs.c0 or = l) (hT : RtAt code base A scanW scanT) (hr : Rg G R) (H : Pt A z pc M R m) (hcs : ∀ c ∈ cs, c.holds (Vl.at A z M R)) (ho : OffE D (Vl.at A z M R) l) :
    RchQ D code base (Pt A z pc' (s'.m.mm (Vl.at A z M R)) (fun i => (s'.gs i).w (Vl.at A z M R))) m := segQ hg hl hT rfl rfl rfl (c0_ok hr) H hcs ho

/-- One place, by its value: it is in bytes that are not in `D`. -/
theorem off_in {ρ : Vl} {e : Ex} {a n : Nat} {l : List (Ex × Nat)} (he : (e.w ρ).toNat = a) (h : a + n ≤ 2 ^ 64) (hd : ∀ y, a ≤ y → y < a + n → ¬ D y) (h' : OffE D ρ l) : OffE D ρ ((e, n) :: l) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · intro i hi
    dsimp only at hi ⊢
    rw [of_n he, an (by omega)]; exact hd _ (by omega) (by omega)
  · exact h' p hp
theorem off_nil {ρ : Vl} : OffE D ρ [] := fun _ h => by cases h

/-- **The copy loop touches the object and its copy, and nothing else.** -/
theorem cp_loopQ (hT : RtAt code base A scanW scanT) {x p n : Nat} (h1 : p + n < 2 ^ 64) (h2 : x + n < 2 ^ 64) (h3 : p + n ≤ x ∨ x + n ≤ p)
    (dx : ∀ y, x ≤ y → y < x + n → ¬ D y) (dp : ∀ y, p ≤ y → y < p + n → ¬ D y) : ∀ (j i : Nat) (R : Nat → UInt64) (m : A64proof.A), i + 16 * j = n → Rg G R →
    (R 9).toNat = x + n → (R 13).toNat = p + i → (R 16).toNat = x + i → Pt A z 151 (cpB M p x i) R m →
    RchQ D code base (fun m' => ∃ R', Sm R R' [10, 11, 12, 14, 21, 30, 31] ∧ Pt A z 156 (cpB M p x n) R' m') m
  | 0, i, R, m, hi, hr, r9, r13, r16, H => by
    have e : i = n := by omega
    subst e
    exact (seg0Q cpL0 cpL0T hT hr H (al_mem (q_lt r16 r9 (decide_eq_false (by omega))) nofun) off_nil).mono fun m' h' => fin hr h' []
  | j + 1, i, R, m, hi, hr, r9, r13, r16, H => by
    refine (seg0Q cpL1 cpL1T hT hr H (al_mem (q_lt r16 r9 (decide_eq_true (by omega))) nofun) ?_).trans fun m' h' => ?_
    · have r168 : (R 16 + 8).toNat = x + i + 8 := addN (b := 8) r16 rfl (by omega)
      have r138 : (R 13 + 8).toNat = p + i + 8 := addN (b := 8) r13 rfl (by omega)
      exact off_in r16 (by omega) (fun y a b => dx y (by omega) (by omega)) (off_in r168 (by omega) (fun y a b => dx y (by omega) (by omega))
        (off_in r13 (by omega) (fun y a b => dp y (by omega) (by omega)) (off_in r138 (by omega) (fun y a b => dp y (by omega) (by omega)) off_nil)))
    have a13 : (R 13 + 16).toNat = p + (i + 16) := (addN (b := 16) r13 rfl (by omega)).trans (by omega)
    have a16 : (R 16 + 16).toNat = x + (i + 16) := (addN (b := 16) r16 rfl (by omega)).trans (by omega)
    have sm := sm_ok (A := A) (z := z) (M := cpB M p x i) (s' := (goes_lit% Cs.goes scanT [151, 156] 151 Cs.c0 [false]).2.1) hr [9, 10, 11, 12, 14, 21, 30, 31] (by decide)
    have hm : writeN (writeN (cpB M p x i) (R 13) (readZ (cpB M p x i) (R 16) 8) 8) (R 13 + 8) (readZ (cpB M p x i) (R 16 + 8) 8) 8 = cpB M p x (i + 16) := by
      rw [writeN_8, writeN_8, readZ_8, readZ_8, of_n r13, of_n r16, show UInt64.ofNat (p + i) + 8 = UInt64.ofNat (p + i + 8) from (UInt64.ofNat_add _ _).symm, show UInt64.ofNat (x + i) + 8 = UInt64.ofNat (x + i + 8) from (UInt64.ofNat_add _ _).symm]
      exact cpB_step (by omega) (by omega) (by omega)
    refine (cp_loopQ hT h1 h2 h3 dx dp j (i + 16) _ m' (by omega) (hr.kp sm.kp) ((congrArg UInt64.toNat (sm.sm 9 (by decide))).trans r9) a13 a16 ⟨h'.pc, h'.reg, h'.mem.trans hm, h'.fx⟩).mono
      fun m2 ⟨R2, k2, h2⟩ => ⟨R2, ⟨sm.kp.trans k2.kp, fun q hq => (k2.sm q hq).trans (sm.sm q (List.mem_cons_of_mem _ hq))⟩, h2⟩

/-- **So others may write what they like elsewhere while it copies**: `l` says who steps when (`none` the loop, `some g` the others).  Once the loop has made its steps, the copy is there and its registers are as `cp_loop` says. -/
theorem cp_among (hT : RtAt code base A scanW scanT) {x p n : Nat} (h1 : p + n < 2 ^ 64) (h2 : x + n < 2 ^ 64) (h3 : p + n ≤ x ∨ x + n ≤ p)
    (dx : ∀ y, x ≤ y → y < x + n → ¬ D y) (dp : ∀ y, p ≤ y → y < p + n → ¬ D y) (hn : 16 ∣ n) (hr : Rg G R)
    (r9 : (R 9).toNat = x + n) (r13 : (R 13).toNat = p) (r16 : (R 16).toNat = x) (H : Pt A z 151 M R m) :
    ∃ k, ∀ l : List (Option (Nat → UInt8)), l.countP (·.isNone) = k →
      ∃ m' R' g, runO D code base l m = some m' ∧ Sm R R' [10, 11, 12, 14, 21, 30, 31] ∧ Pt A z 156 (lay D g (cpB M p x n)) R' m' := by
  obtain ⟨j, hj⟩ := hn
  have e0 : cpB M p x 0 = M := by funext a; unfold cpB; exact if_neg (by omega)
  obtain ⟨k, m', q, R', s', h'⟩ := cp_loopQ (D := D) hT h1 h2 h3 dx dp j 0 R m (by omega) hr r9 r13 r16 (by rw [e0]; exact H)
  refine ⟨k, fun l hl => ?_⟩
  obtain ⟨g, e⟩ := q.among (l := l) m.mem hl
  rw [A64proof.A.lay_self] at e
  exact ⟨_, R', g, e, s', h'.pc, h'.reg, by show lay D g m'.mem = _; rw [h'.mem], h'.fx⟩
end
end A64proof.Gcr
