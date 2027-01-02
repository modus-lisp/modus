import A64proof.Proofs.ParkExD
import A64proof.Proofs.AmongCollC

/-!
# A whole run in which another thread's cons moves, 10: the run

* `F t`: the first thread after `t` steps: those of `ParkExT.lean`, the collection and the way back; `T0`: how many steps it takes to be back.
* `rs n`: memory and the machines when the two have made `n` steps: first the second thread comes to where it waits, 158 steps; then the first one collects and comes back; then the second one goes on.  The first one makes no steps any more.
* `own_`: each step is one of the machine's.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoWt
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] c a d

/-- From where it is, if that is no exclusive, there is one step only. -/
theorem own_nxt {x y : Sx} (o : OwnX κ0 code 0x400000 x y) {i : I} (hi : insAt code 0x400000 x.1.1 = some i) (n : isEx i = false) : y = nxt x := by
  obtain ⟨⟨m, l⟩, v⟩ := x
  have hi : insAt code 0x400000 m = some i := hi
  rw [o.ins hi n]; unfold nxt; dsimp only; rw [hi]
  cases i <;> first | rfl | cases n
theorem ins0 {m : A} (h : m.pc = 0x400000) : insAt code 0x400000 m = some (.b 1) :=
  (DemoCo.insAt_pc (m' := { DemoAm.mc with pc := 0x400000 }) h).trans (by decide +kernel)
theorem nxt_0 {x : Sx} (h : x.1.1.pc = 0x400000) : (nxt x).1.1.pc = 0x400004 := by
  obtain ⟨⟨m, l⟩, v⟩ := x
  have h : m.pc = 0x400000 := h
  unfold nxt; dsimp only
  rw [ins0 h]
  show m.pc + UInt64.ofInt (4 * 1) = _
  rw [h]; decide
theorem insA : (insAt code 0x400000 { DemoAm.mc with pc := UInt64.ofNat (0x400000 + 4 * 1842) }).any (fun i => !isEx i) = true := by decide +kernel

/-- **The first thread's run.** -/
theorem run_ex : ∃ (F : Nat → Sx) (T0 : Nat), (∀ t, t ≤ 274 → F t = a t) ∧ (∀ t, t < T0 → OwnX κ0 code 0x400000 (F t) (F (t + 1))) ∧ 274 < T0 ∧ Bk (F T0) ∧ ∀ t, t < T0 → (F t).1.1.pc ≠ 0x400000 := by
  obtain ⟨y, s, B⟩ := back1
  obtain ⟨g, n, g0, gn, gs⟩ := Ste.fn s
  have p274 : (a 274).1.1.pc = UInt64.ofNat (0x400000 + 4 * 1843) := by rw [← wEnd.2.2]; exact (aT 274 (by decide)).1
  have n0 : n ≠ 0 := fun q => by subst q; rw [g0] at gn; rw [← gn] at B; exact absurd (aP.symm.trans B.pc) (by decide)
  have g1 : g 1 = a 274 := by
    have o := gs 0 (by omega)
    rw [g0] at o
    obtain ⟨i, hi, hx⟩ := (Option.any_eq_true ..).mp insA
    exact (own_nxt o ((DemoCo.insAt_pc aP).trans hi) (by simpa using hx)).trans (a_s 273).symm
  have n1 : n ≠ 1 := fun q => by subst q; rw [g1] at gn; rw [← gn] at B; exact absurd (p274.symm.trans B.pc) (by decide)
  obtain ⟨h, hh⟩ : ∃ h : Nat → Sx, h = fun t => if t ≤ 273 then a t else g (t - 273) := ⟨_, rfl⟩
  have h1 : ∀ t, t ≤ 273 → h t = a t := fun t q => by rw [hh]; exact ite_eq_left q
  have h2 : ∀ d, h (273 + d) = g d := fun d => by
    rw [hh]; dsimp only
    by_cases c : d = 0
    · subst c; rw [ite_eq_left (by omega), g0]
    · rw [ite_eq_right (by omega)]; exact congrArg g (by omega)
  have hs : ∀ t, t < 273 + n → OwnX κ0 code 0x400000 (h t) (h (t + 1)) := fun t q => by
    by_cases c : t < 273
    · rw [h1 t (by omega), h1 (t + 1) (by omega)]; exact a_own (by omega)
    · obtain ⟨d, rfl⟩ : ∃ d, t = 273 + d := ⟨t - 273, by omega⟩
      rw [h2, Nat.add_assoc, h2]; exact gs d (by omega)
  have he : h (273 + n) = y := (h2 n).trans gn
  refine ⟨h, 273 + n, fun t q => ?_, hs, by omega, by rw [he]; exact B, fun t lt q => ?_⟩
  · by_cases c : t ≤ 273
    · exact h1 t c
    · obtain rfl : t = 273 + 1 := by omega
      rw [h2, g1]
  · have st : ∀ d, t + 1 + d ≤ 273 + n → (h (t + 1 + d)).1.1.pc = 0x400004 := fun d => by
      induction d with
      | zero => intro _; rw [Nat.add_zero, own_nxt (hs t lt) (ins0 q) rfl]; exact nxt_0 q
      | succ d ih =>
        intro l
        have p := ih (by omega)
        have o := hs (t + 1 + d) (by omega)
        rw [show t + 1 + (d + 1) = t + 1 + d + 1 by omega, own_nxt o (ins1 p) rfl, nxt_1 p]; exact p
    have := st (273 + n - (t + 1)) (by omega)
    rw [show t + 1 + (273 + n - (t + 1)) = 273 + n by omega, he, B.pc] at this
    exact absurd this (by decide)

noncomputable def F : Nat → Sx := Classical.choose run_ex
/-- After so many steps it is back. -/
noncomputable def T0 : Nat := Classical.choose (Classical.choose_spec run_ex)
theorem F_all : (∀ t, t ≤ 274 → F t = a t) ∧ (∀ t, t < T0 → OwnX κ0 code 0x400000 (F t) (F (t + 1))) ∧ 274 < T0 ∧ Bk (F T0) ∧ ∀ t, t < T0 → (F t).1.1.pc ≠ 0x400000 := Classical.choose_spec (Classical.choose_spec run_ex)
theorem F_a {t : Nat} (h : t ≤ 274) : F t = a t := F_all.1 t h
theorem F_own {t : Nat} (h : t < T0) : OwnX κ0 code 0x400000 (F t) (F (t + 1)) := F_all.2.1 t h
theorem T0_gt : 274 < T0 := F_all.2.2.1
theorem bkF : Bk (F T0) := F_all.2.2.2.1
theorem F_lt {t : Nat} (h : t < T0) : (F t).1.1.pc ≠ 0x400000 := F_all.2.2.2.2 t h

/-! ## The two -/

/-- Of the other fourteen nothing is said: they do nothing. -/
def z0 : Sx := ((DemoAm.mc, []), 0)
/-- Memory, and the two. -/
def mk2 (M : Nat → UInt8) (x y : Sx) : Ws := ⟨M, fun i => if i = 0 then x.1.1 else if i = 1 then y.1.1 else z0.1.1, fun i => if i = 0 then x.2 else if i = 1 then y.2 else z0.2, fun i => if i = 0 then x.1.2 else if i = 1 then y.1.2 else z0.1.2⟩
/-- It with memory `M`. -/
def wm (x : Sx) (M : Nat → UInt8) : Sx := (({ x.1.1 with mem := M }, x.1.2), x.2)
theorem wm_self (x : Sx) : wm x x.1.1.mem = x := rfl
section
variable {M : Nat → UInt8} {x y x' y' : Sx}
theorem mk_own0 (o : OwnX κ0 code 0x400000 (wm x M) x') : (mk2 M x y).Own κ0 L 0 (mk2 x'.1.1.mem x' y) :=
  ⟨x', o, by
    unfold mk2 Ws.put; dsimp only
    congr 1 <;> funext i <;> (unfold upt; by_cases h : i = 0 <;> simp [h])⟩
theorem mk_own1 (o : OwnX κ0 code 0x400000 (wm y M) y') : (mk2 M x y).Own κ0 L 1 (mk2 y'.1.1.mem x y') :=
  ⟨y', o, by
    unfold mk2 Ws.put; dsimp only
    congr 1 <;> funext i <;> (unfold upt; by_cases h : i = 1 <;> by_cases h0 : i = 0 <;> simp_all)⟩
end

/-- The second thread after `t` steps more, in the memory that there is. -/
noncomputable def e (t : Nat) : Sx := layS NT (F T0).1.1.mem (d t)
theorem e_z : e 0 = wm (c 158) (F T0).1.1.mem := e_0 bkF
/-- **Memory and the machines after `n` steps.** -/
noncomputable def rs (n : Nat) : Ws :=
  if n ≤ 158 then mk2 (c n).1.1.mem (a 0) (c n) else if n ≤ 158 + T0 then mk2 (F (n - 158)).1.1.mem (F (n - 158)) (c 158) else mk2 (e (n - (158 + T0))).1.1.mem (F T0) (e (n - (158 + T0)))
/-- Whose step is the next. -/
noncomputable def ks (n : Nat) : Nat := if 158 ≤ n ∧ n < 158 + T0 then 0 else 1
theorem rsA {n : Nat} (h : n ≤ 158) : rs n = mk2 (c n).1.1.mem (a 0) (c n) := ite_eq_left h
theorem a_m0 : (a 0).1.1.mem = (c 158).1.1.mem := by rw [a_0]
theorem rsB {t : Nat} (h : t ≤ T0) : rs (158 + t) = mk2 (F t).1.1.mem (F t) (c 158) := by
  by_cases c0 : t = 0
  · subst c0; rw [rsA (by omega), F_a (by omega), a_m0]
  · unfold rs; rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
theorem rsC (t : Nat) : rs (158 + T0 + (t + 1)) = mk2 (e (t + 1)).1.1.mem (F T0) (e (t + 1)) := by
  have := T0_gt
  unfold rs; rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
theorem ksA {n : Nat} (h : n < 158) : ks n = 1 := ite_eq_right (by omega)
theorem ksB {t : Nat} (h : t < T0) : ks (158 + t) = 0 := ite_eq_left (by omega)
theorem ksC (t : Nat) : ks (158 + T0 + t) = 1 := ite_eq_right (by omega)
/-- The three parts of the run. -/
theorem parts (n : Nat) : n < 158 ∨ (∃ t, n = 158 + t ∧ t < T0) ∨ ∃ t, n = 158 + T0 + t := by
  by_cases h : n < 158
  · exact .inl h
  by_cases h' : n < 158 + T0
  · exact .inr (.inl ⟨n - 158, by omega, by omega⟩)
  · exact .inr (.inr ⟨n - (158 + T0), by omega⟩)
theorem ks2 (n : Nat) : ks n = 0 ∨ ks n = 1 := by unfold ks; split <;> simp
/-- **Each step is one of the machine's.** -/
theorem own_ (n : Nat) : (rs n).Own κ0 L (ks n) (rs (n + 1)) := by
  rcases parts n with h | ⟨t, rfl, h⟩ | ⟨t, rfl⟩
  · rw [ksA h, rsA (by omega), rsA (by omega)]
    exact mk_own1 (c_own (by omega))
  · rw [ksB h, rsB (by omega), Nat.add_assoc, rsB (by omega)]
    exact mk_own0 (F_own h)
  · rw [ksC]
    show (rs (158 + T0 + t)).Own κ0 L 1 (rs (158 + T0 + (t + 1)))
    rw [rsC]
    cases t with
    | zero =>
      rw [Nat.add_zero, rsB (Nat.le_refl _)]
      exact mk_own1 (e_z ▸ e_own _ 0)
    | succ t => rw [rsC]; exact mk_own1 (e_own _ (t + 1))
end DemoWt
end A64proof
