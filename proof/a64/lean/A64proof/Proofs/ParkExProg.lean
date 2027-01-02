import A64proof.Proofs.ParkExAsks

/-!
# A whole run in which another thread's cons moves, 15: the second thread's program

* `code'`: the code that it is said to run: blank at the poll's load and at the collector's first word.  So two of its steps are events (`evt_iff`): step 12, the load, which has found the flag up, and step 44, the call of the collector.
* `in_`, `in_le`: it is in its program up to step 44; and it is back at step `N1`, if it is ever (`hm_cases`).
* `kn_eq`: there it knows memory as it is.
* `usr`: **what is asked of its program** (`Pth.Usr`) holds.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoWt
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] c a d

def code' : List UInt32 := blanks code [52, 256]
theorem bl_ok : ∀ k ∈ [52, 256], k < code.length ∧ code[k]? ≠ some wLit17 := by decide +kernel
abbrev ad : UInt64 := 0x400400
/-- Each call is that one; it goes into no trap. -/
abbrev cl0 : Nat → Cll := fun _ => X1
abbrev ts0 : Nat → Sf := fun _ => K1 fun _ => 0

/-! ## The words -/

/-- What holds of the words of the first 256 steps holds of all. -/
theorem wuM {p : Nat → Prop} (h : ∀ u, u ≤ 256 → u < 73 ∨ 200 ≤ u → p (wu u)) (u : Nat) (hu : u < 73 ∨ 200 ≤ u) : p (wu u) := by
  by_cases l : u ≤ 256
  · exact h u l hu
  · rw [wu_ge (by omega), ← wu_ge (Nat.le_refl 256)]; exact h 256 (by decide) (by decide)
theorem wB : ∀ u, u ≤ 256 → (code'[wu u]? = some 0 ↔ u = 12 ∨ u = 44) ∧ (wu u = 256 ↔ u = 44) ∧ (wu u = 52 ↔ u = 12) ∧ (wu u = 59 ↔ u = 247) := by decide +kernel
theorem wB' (u : Nat) : (code'[wu u]? = some 0 ↔ u = 12 ∨ u = 44) ∧ (wu u = 256 ↔ u = 44) ∧ (wu u = 52 ↔ u = 12) ∧ (wu u = 59 ↔ u = 247) := by
  by_cases l : u ≤ 256
  · exact wB u l
  · have h := wB 256 (by decide)
    rw [wu_ge (by decide)] at h
    rw [wu_ge (by omega)]
    exact ⟨⟨fun q => by have := h.1.mp q; omega, fun q => by omega⟩, ⟨fun q => by omega, fun q => by omega⟩, ⟨fun q => by omega, fun q => by omega⟩, ⟨fun q => by omega, fun q => by omega⟩⟩
/-- A word that its program may have at a step that is no event. -/
def okW (i : Nat) : Prop := ((insAt code 0x400000 { DemoAm.mc with pc := UInt64.ofNat (0x400000 + 4 * i) }).all fun i => !isEx i) = true ∧ fetch code 0x400000 (0x400000 + 4 * i) ≠ some wClrex ∧ fetch code 0x400000 (0x400000 + 4 * i) ≠ some wSvc
instance (i : Nat) : Decidable (okW i) := inferInstanceAs (Decidable (_ ∧ _))
theorem wI : ∀ u, u ≤ 256 → u < 73 ∨ 200 ≤ u → okW (wu u) := by decide +kernel

/-! ## Steps and moments -/

/-- The second thread is back after so many steps of the two. -/
noncomputable def N1 : Nat := 158 + T0 + 89
theorem u1_lt {n u : Nat} (h : u < 158) : u1 n = u ↔ n = u := by
  have := T0_gt
  unfold u1; repeat' split
  all_goals omega
theorem u1_gt {n : Nat} (h : 158 < u1 n) : u1 n + T0 = n ∧ 158 + T0 < n := by
  have := T0_gt
  revert h; unfold u1; repeat' split
  all_goals omega
theorem u1_N1 {n : Nat} : u1 n = 247 ↔ n = N1 := by
  unfold N1
  constructor
  · intro h; have := u1_gt (n := n) (by omega); omega
  · rintro rfl; rw [u1C]
theorem u1_ge {n : Nat} (h : N1 ≤ n) : 247 ≤ u1 n ∧ ks n = 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 158 + T0 + t := ⟨n - (158 + T0), by unfold N1 at h; omega⟩
  unfold N1 at h
  exact ⟨by rw [u1C]; omega, ksC t⟩
theorem pcn (n : Nat) : ((rs n).m 1).pc.toNat = 0x400000 + 4 * wu (u1 n) := by
  rw [pc1, UInt64.toNat_ofNat']; have := (wuT (u1 n)).1; omega
theorem ins_at {m : A} {i : Nat} (h : m.pc = UInt64.ofNat (0x400000 + 4 * i)) : insAt code 0x400000 m = insAt code 0x400000 { DemoAm.mc with pc := UInt64.ofNat (0x400000 + 4 * i) } := DemoCo.insAt_pc h

section
variable {P : Pth L 0 κ0 Zp rs ks} {n l m : Nat}
theorem blk_iff : P.Blk 1 code' n ↔ u1 n = 12 ∨ u1 n = 44 := by
  refine Iff.trans ⟨?_, fun h => ⟨_, pcn n, h⟩⟩ (wB' (u1 n)).1
  rintro ⟨i, h, w⟩
  have h : ((rs n).m 1).pc.toNat = 0x400000 + 4 * i := h
  rw [pcn] at h
  obtain rfl : i = wu (u1 n) := by omega
  exact w
theorem at_a : ((rs n).m 1).pc = ad ↔ u1 n = 44 := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (wB' (u1 n)).2.1
  · have := congrArg UInt64.toNat h
    rw [pcn, show (ad : UInt64).toNat = 0x400000 + 4 * 256 by decide] at this; omega
  · rw [pc1, h]; decide
theorem plk (h : u1 n = 12) : P.Plk 1 code' ad n :=
  ⟨fun q => by have := at_a.mp q; omega, 52, (pcn n).trans (by rw [h]; decide), by decide +kernel⟩
theorem plk_iff : P.Plk 1 code' ad n ↔ u1 n = 12 :=
  ⟨fun h => (blk_iff.mp h.blk).resolve_right fun q => h.1 (at_a.mpr q), plk⟩
theorem no_trp {out : Bool} : ¬ P.Trp 1 code' ad out n := fun h =>
  (blk_iff.mp h.blk).elim (fun q => h.nplk (plk q)) fun q => h.1 (at_a.mpr q)
theorem evt_iff : P.Evt 1 code' ad n ↔ ks n = 1 ∧ (u1 n = 12 ∨ u1 n = 44) :=
  ⟨fun h => ⟨h.1, h.2.elim (fun q => .inr (at_a.mp q)) blk_iff.mp⟩, fun h => ⟨h.1, .inr (blk_iff.mpr h.2)⟩⟩
set_option maxRecDepth 100000 in
theorem c45 : (((c 45).1.1.reg 30 = 0x4000EC ∧ (c 45).1.1.reg 28 = 0x400400) ∧ (c 45).1.1.reg 18 = 0x10000000) ∧ ((c 45).1.1.sp = 0x24FFFF20 ∧ (c 45).1.1.tp = 0x200000) ∧ (c 45).1.1.pc = 0x4017FC := by decide +kernel
/-- **It is back from the call at step `N1`**, if it is. -/
theorem home_pc {ρ : UInt64 → UInt64} (h : P.Hme 1 cl0 env1 44 n ρ) : n = N1 := by
  have p := h.2.1.pc
  rw [show (rs (44 + 1)).m 1 = _ from m1A (by decide), c45.1.1.1, h.2.2 _ (.inr ⟨59, by decide⟩)] at p
  have := congrArg UInt64.toNat p
  rw [pcn, show (0x4000EC : UInt64).toNat = 0x400000 + 4 * 59 by decide] at this
  exact u1_N1.mp ((wB' (u1 n)).2.2.2.mp (by omega))
theorem hm_cases (e : P.Evt 1 code' ad l) (h : P.Hm 1 cl0 ts0 code' env1 ad l m) : (l = 12 ∧ m = 13) ∨ l = 44 ∧ m = N1 := by
  rcases (evt_iff.mp e).2 with u | u
  · obtain rfl := (u1_lt (by decide)).mp u
    rcases h with ⟨q, -⟩ | ⟨-, rfl⟩ | ⟨⟨_, t⟩, -⟩
    · have := at_a.mp q; omega
    · exact .inl ⟨rfl, rfl⟩
    · exact (no_trp t).elim
  · obtain rfl := (u1_lt (by decide)).mp u
    rcases h with ⟨-, _, q⟩ | ⟨q, -⟩ | ⟨⟨_, t⟩, -⟩
    · exact .inr ⟨rfl, home_pc q⟩
    · have := plk_iff.mp q; omega
    · exact (no_trp t).elim
/-- **Up to the call it is in its program**, and after it is back. -/
theorem in_ (h : P.In 1 cl0 ts0 code' env1 ad n) : n ≤ 44 ∨ N1 ≤ n := by
  have h : Inn (P.Evt 1 code' ad) (P.Hm 1 cl0 ts0 code' env1 ad) n := h
  induction h with
  | zero => exact .inl (Nat.zero_le _)
  | @stay m i ne ih =>
    rcases ih i with ih | ih
    · refine .inl (Nat.lt_of_le_of_ne ih fun q => ne (evt_iff.mpr ?_))
      subst q; exact ⟨ksA (by decide), .inr (u1A (by decide))⟩
    · exact .inr (Nat.le_succ_of_le ih)
  | @back l m _ e f _ =>
    rcases hm_cases e f.2.1 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inl (by decide)
    · exact .inr (Nat.le_refl _)
theorem ev12 : P.Evt 1 code' ad 12 := evt_iff.mpr ⟨ksA (by decide), .inl (u1A (by decide))⟩
theorem ev44 : P.Evt 1 code' ad 44 := evt_iff.mpr ⟨ksA (by decide), .inr (u1A (by decide))⟩
theorem pl12 : P.Plk 1 code' ad 12 := plk (u1A (by decide))
theorem np44 : ¬ P.Plk 1 code' ad 44 := fun h => by have := plk_iff.mp h; rw [u1A (by decide)] at this; omega
theorem pc44 : ((rs 44).m 1).pc = ad := at_a.mpr (u1A (by decide))
theorem in_le (h : n ≤ 44) : P.In 1 cl0 ts0 code' env1 ad n := by
  induction n with
  | zero => exact Inn.zero
  | succ n ih =>
    have i := ih (by omega)
    by_cases c : n = 12
    · subst c; exact Inn.back i ev12 pl12.fst
    · exact Inn.stay i fun e => by have := (evt_iff.mp e).2; rw [u1A (by omega)] at this; omega
/-- Where it makes a step in its program, and goes into nothing. -/
theorem in_u (h : P.In 1 cl0 ts0 code' env1 ad n) : ks n = 1 ∧ (u1 n ≤ 44 ∨ 247 ≤ u1 n) := by
  rcases in_ h with h | h
  · exact ⟨ksA (by omega), .inl (by rw [u1A (by omega)]; exact h)⟩
  · exact ⟨(u1_ge h).2, .inr (u1_ge h).1⟩
theorem in_w (h : P.In 1 cl0 ts0 code' env1 ad n) : okW (wu (u1 n)) := wuM wI _ (by have := (in_u h).2; omega)
theorem in_ex (h : P.In 1 cl0 ts0 code' env1 ad n) : ∀ i, insAt code 0x400000 ((rs n).m 1) = some i → isEx i = false := fun i hi => by
  have q := (in_w h).1
  rw [← ins_at (pc1 n), hi] at q
  exact (Bool.not_eq_true' _).mp q
theorem in_f (h : P.In 1 cl0 ts0 code' env1 ad n) : fetch code 0x400000 ((rs n).m 1).pc.toNat ≠ some wClrex ∧ fetch code 0x400000 ((rs n).m 1).pc.toNat ≠ some wSvc := by rw [pcn]; exact (in_w h).2
set_option maxRecDepth 100000 in
theorem nos12 : nos (c 12) = true ∧ (c 13).1.1.reg 16 = 2 := by decide +kernel
theorem mem12 : (rs 13).mem = (rs 12).mem := by
  show ((rs 13).m 1).mem = ((rs 12).m 1).mem
  rw [m1A (by decide), m1A (by decide), c_s]
  exact funext (nos_fr nos12.1)
/-- **It knows memory as it is.** -/
theorem kn_eq (h : P.In 1 cl0 ts0 code' env1 ad n) : (P.kn 1 cl0 ts0 code' env1 ad n).1 = (rs n).mem := by
  have h' : Inn (P.Evt 1 code' ad) (P.Hm 1 cl0 ts0 code' env1 ad) n := h
  induction h' with
  | zero => rfl
  | @stay m i ne ih =>
    have ih := ih i
    refine (congrArg (·.1) (kno_own (Ev := P.Evt 1 code' ad) (I := P.In 1 cl0 ts0 code' env1 ad) (n := m) i ne)).trans ?_
    show P.stv 1 m (P.kn 1 cl0 ts0 code' env1 ad m).1 = _
    rw [ih]
    have k := (in_u (P := P) i).1
    obtain ⟨y, o, e⟩ := own_ m
    rw [k] at o e
    have st := Gcr.OwnX.stepK o (in_ex (P := P) i) (in_f (P := P) i).1
    unfold Pth.stv
    rw [ite_eq_left k]
    have st : A64proof.stepK κ0 L.code L.base ({ (rs m).m 1 with mem := (rs m).mem }, (rs m).lg 1) = some y.1 := st
    rw [st, e]; rfl
  | @back l m i e f ih =>
    have ih := ih i
    rcases hm_cases e f.2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine (congrArg (·.1) (kno_lk (Ev := P.Evt 1 code' ad) (I := P.In 1 cl0 ts0 code' env1 ad) (Lk := P.Plk 1 code' ad) (n := 12) i e pl12)).trans ?_
      exact ih.trans mem12.symm
    · have b := bkOf_eq f
      have q := Pth.kn_mem (P := P) (c := 1) (cl := cl0) (ts := ts0) (code' := code') (E := env1) (a := ad) (n := 44) i e np44 no_trp (by rw [b]; exact h)
      rw [b] at q; exact q

/-! ## The call -/

set_option maxRecDepth 100000 in
theorem fix45 : (X1.kc 1 fun _ => 0).Fix (c 45).1.1.mem := by
  have h : read64 (c 45).1.1.mem ((X1.kc 1 fun _ => 0).w 8) = (X1.kc 1 fun _ => 0).da ∧ read64 (c 45).1.1.mem ((X1.kc 1 fun _ => 0).w 9) = (X1.kc 1 fun _ => 0).cb ∧ read64 (c 45).1.1.mem ((X1.kc 1 fun _ => 0).w 10) = (X1.kc 1 fun _ => 0).cpu ∧
      read64 (c 45).1.1.mem ((X1.kc 1 fun _ => 0).w 11) = (X1.kc 1 fun _ => 0).rb ∧ readZ (c 45).1.1.mem ((X1.kc 1 fun _ => 0).w 12) 4 ≠ 0 ∧ read64 (c 45).1.1.mem ((X1.kc 1 fun _ => 0).w 13) ≠ 0 := by decide +kernel
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
theorem here45 : X1.HereO 1 ((rs 45).m 1) := by
  rw [m1A (by decide)]
  exact {
    pc := c45.2.2
    sp := c45.2.1.1.trans (by decide)
    fx := by rw [c45.2.1.2, c_q]; rfl
    fix := fix45
    r28 := c45.1.1.2.trans (by decide)
    r18 := c45.1.2
    r30 := ⟨59, by rw [c45.1.1.1]; decide⟩ }

/-- **What is asked of its program holds.** -/
theorem usr : P.Usr 1 cl0 ts0 code' env1 ad where
  env := env_ok
  sub e := (step_blanks bl_ok e).1
  no := fun {κ x} h => by
    cases e : A64proof.stepK κ code' L.base x with
    | none => rfl
    | some y => exact absurd (by rw [h]; decide) ((step_blanks bl_ok e).2 256 (by decide))
  tr := by decide +kernel
  off n _ h _ p _ i _ q := q (congrFun (kn_eq h) _).symm
  ex n _ h _ := in_ex h
  clr n _ h _ := (in_f h).1
  svc n _ h _ q := absurd q (in_f h).2
  ld n h _ p := by
    have u := plk_iff.mp p
    show fetch code 0x400000 _ = _
    rw [pcn, u]; decide +kernel
  cll n h _ pc := by
    obtain rfl := (u1_lt (by decide)).mp (at_a.mp pc)
    exact ⟨okO, okV, here45, fun y _ => (congrFun (kn_eq h) y).symm⟩
  trp _ _ _ _ t := (no_trp t).elim
end
end DemoWt
end A64proof
