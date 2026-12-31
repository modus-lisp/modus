import A64proof.Proofs.CollGeo

/-!
# `copy_object`

x10 is a pointer to the object at `x`, a cons's if `k`.  If its first word says where the copy is (`Fw`), x10 becomes a pointer to that; else the object is copied to
x21, which moves on by its size (`osz`).
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

theorem al_mem {P : Cn → Prop} {c : Cn} {l : List Cn} (h : P c) (h' : ∀ x ∈ l, P x) : ∀ x ∈ c :: l, P x := List.forall_mem_cons.mpr ⟨h, h'⟩

theorem q_eq {ρ : Vl} {a b : Ex} {u v : Nat} {t : Bool} (ha : (a.w ρ).toNat = u) (hb : (b.w ρ).toNat = v) (h : decide (u = v) = t) : (Cn.q (.eq a b) t).holds ρ := by
  show (a.w ρ == b.w ρ) = t
  rw [← h, ← ha, ← hb]
  by_cases e : a.w ρ = b.w ρ
  · rw [e, decide_eq_true rfl]; exact beq_iff_eq.mpr rfl
  · rw [decide_eq_false fun q => e (UInt64.toNat_inj.mp q)]; exact beq_eq_false_iff_ne.mpr e
theorem q_lt {ρ : Vl} {a b : Ex} {u v : Nat} {t : Bool} (ha : (a.w ρ).toNat = u) (hb : (b.w ρ).toNat = v) (h : decide (u < v) = t) : (Cn.q (.lt a b) t).holds ρ := by
  show decide (a.w ρ < b.w ρ) = t
  rw [← h, ← ha, ← hb]; exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt
theorem c_dj {ρ : Vl} {e f : Ex} {a b n k : Nat} (he : (e.w ρ).toNat = a) (hf : (f.w ρ).toNat = b) (h1 : a + n ≤ 2 ^ 64) (h2 : b + k ≤ 2 ^ 64) (h : a + n ≤ b ∨ b + k ≤ a) : (Cn.dj e n f k).holds ρ := fun i hi => by
  have := u64 (f.w ρ)
  rw [of_n he, UInt64.toNat_sub, an (by omega), hf]; omega

/-- The registers a piece leaves alone. -/
def kl : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29]
def Kp (R R' : Nat → UInt64) : Prop := ∀ p ∈ kl, R' p = R p
theorem Kp.trans {R R' R'' : Nat → UInt64} (h : Kp R R') (h' : Kp R' R'') : Kp R R'' := fun p hp => (h' p hp).trans (h p hp)
theorem Kp.refl (R : Nat → UInt64) : Kp R R := fun _ _ => rfl

/-- The registers all the time.  There is no old space: x2, x3, x8 are 0. -/
structure Rg (G : Geo) (R : Nat → UInt64) : Prop where
  r2 : R 2 = 0
  r3 : R 3 = 0
  r5 : R 5 = 7
  r6 : R 6 = 1
  r8 : R 8 = 0
  c : (R 7).toNat = G.c
  lo : (R 19).toNat = G.lo
  hi : (R 20).toNat = G.hi
  ts : (R 22).toNat = G.ts
  te : (R 22 + R 25).toNat = G.te
  pb : (R 27).toNat = G.pb
  b : (R 28).toNat = G.b
theorem Rg.kp {G : Geo} {R R' : Nat → UInt64} (h : Rg G R) (k : Kp R R') : Rg G R' := by
  have g : ∀ p, p ∈ kl → R' p = R p := k
  exact ⟨by rw [g 2 (by decide)]; exact h.r2, by rw [g 3 (by decide)]; exact h.r3, by rw [g 5 (by decide)]; exact h.r5, by rw [g 6 (by decide)]; exact h.r6, by rw [g 8 (by decide)]; exact h.r8,
    by rw [g 7 (by decide)]; exact h.c, by rw [g 19 (by decide)]; exact h.lo, by rw [g 20 (by decide)]; exact h.hi, by rw [g 22 (by decide)]; exact h.ts,
    by rw [g 22 (by decide), g 25 (by decide)]; exact h.te, by rw [g 27 (by decide)]; exact h.pb, by rw [g 28 (by decide)]; exact h.b⟩

/-- `h`, the first word of an object, says where the copy is. -/
def Fw (G : Geo) (p h : Nat) : Prop := h % 16 = 15 ∧ ((G.ts ≤ h / 16 * 16 ∧ h / 16 * 16 < p) ∨ (G.lo ≤ h / 16 * 16 ∧ h / 16 * 16 < G.hi))
instance (G : Geo) (p h : Nat) : Decidable (Fw G p h) := by unfold Fw; infer_instance

/-- A pointer's tag. -/
def tg (k : Bool) : Nat := if k then 1 else 9

/-- The size of an object with first word `h`. -/
def osz (k : Bool) (h : Nat) : Nat :=
  if k then 16 else if h % 256 = 17 ∨ h % 256 = 19 then (h / 256 + 31) / 16 * 16
  else if h % 256 = 18 ∨ h % 256 = 21 ∨ h % 256 = 23 then (4 * (h / 256) + 31) / 16 * 16 else (8 * (h / 256) + 31) / 16 * 16

section
variable {code : List UInt32} {base A : Nat} {z : Fx} {M : Nat → UInt8} {R : Nat → UInt64} {m : A64proof.A} {G : Geo}

/-- What a piece has: the registers it does not write, and these. -/
structure Sm (R R' : Nat → UInt64) (l : List Nat) : Prop where
  kp : Kp R R'
  sm : ∀ p ∈ l, R' p = R p

theorem c0_ok (h : Rg G R) : ∀ i, i < 32 → (Cs.c0.gs i).w (Vl.at A z M R) = R i := by
  have k : ∀ i : Fin 32, i.val ≠ 2 → i.val ≠ 3 → i.val ≠ 5 → i.val ≠ 6 → i.val ≠ 8 → Cs.c0.gs i.val = .x i.val := by decide
  intro i hi
  by_cases h2 : i = 2
  · subst h2; exact h.r2.symm
  by_cases h3 : i = 3
  · subst h3; exact h.r3.symm
  by_cases h5 : i = 5
  · subst h5; exact h.r5.symm
  by_cases h6 : i = 6
  · subst h6; exact h.r6.symm
  by_cases h8 : i = 8
  · subst h8; exact h.r8.symm
  rw [k ⟨i, hi⟩ h2 h3 h5 h6 h8]; exact ite_eq_left hi

variable [Oth]

theorem seg0 {stop : List Nat} {pc pc' : Nat} {s' : Cs} {or : List Bool} {cs : List Cn} {l : List (Ex × Nat)} (hg : Cs.goes scanT stop pc Cs.c0 or = (pc', s', cs)) (hl : Cs.goesT scanT stop pc Cs.c0 or = l) (hT : RtAt code base A scanW scanT)
    (hr : Rg G R) (H : Pt A z pc M R m) (hcs : ∀ c ∈ cs, c.holds (Vl.at A z M R)) (ho : OffE Oth.D (Vl.at A z M R) l)
    (hw : OffE Oth.R (Vl.at A z M R) s'.m.adr := by exact off_nil) :
    Rch code base (Pt A z pc' (s'.m.mm (Vl.at A z M R)) (fun i => (s'.gs i).w (Vl.at A z M R))) m := segQ hg hl hT rfl rfl rfl (c0_ok hr) H hcs ho hw
/-- The same of a piece that stores: nothing it touches is the others'. -/
theorem seg0w {stop : List Nat} {pc pc' : Nat} {s' : Cs} {or : List Bool} {cs : List Cn} {l : List (Ex × Nat)} (hg : Cs.goes scanT stop pc Cs.c0 or = (pc', s', cs)) (hl : Cs.goesT scanT stop pc Cs.c0 or = l) (hT : RtAt code base A scanW scanT)
    (hr : Rg G R) (H : Pt A z pc M R m) (hcs : ∀ c ∈ cs, c.holds (Vl.at A z M R)) (ho : OffE Oth.W (Vl.at A z M R) l) (hs : (s'.m.adr.all fun p => l.contains p) = true := by decide) :
    Rch code base (Pt A z pc' (s'.m.mm (Vl.at A z M R)) (fun i => (s'.gs i).w (Vl.at A z M R))) m := seg0 hg hl hT hr H hcs ho.d (ho.r hs)

omit [Oth] in
/-- Registers with the same symbol are the same. -/
theorem sm_ok (hr : Rg G R) {s' : Cs} (l : List Nat) (h : ∀ p ∈ kl ++ l, s'.gs p = Cs.c0.gs p ∧ p < 32) : Sm R (fun i => (s'.gs i).w (Vl.at A z M R)) l :=
  ⟨fun p hp => by have := h p (List.mem_append_left _ hp); show (s'.gs p).w _ = _; rw [this.1]; exact c0_ok hr p this.2,
   fun p hp => by have := h p (List.mem_append_right _ hp); show (s'.gs p).w _ = _; rw [this.1]; exact c0_ok hr p this.2⟩

/-- The end of a piece: the registers that stay, the other facts, the machine. -/
macro "fin " hr:term:max ppSpace h:term:max " [" es:term,* "]" : term => do
  let qs ← es.getElems.mapM fun _ => `(?_)
  let mut t ← if qs.size = 0 then `(tactic| (refine ⟨_, sm_ok $hr _ ?_, $h⟩; decide)) else `(tactic| (refine ⟨_, sm_ok $hr _ ?_, $qs,*, $h⟩; decide))
  for e in es.getElems do t ← `(tactic| ($t; exact $e))
  `(by $t:tactic)

omit [Oth] in
theorem tg_lt (k : Bool) : tg k < 16 := by cases k <;> decide

/-! ## The first word -/

theorem cp_first (hT : RtAt code base A scanW scanT) (hr : Rg G R) (H : Pt A z 58 M R m) {x : Nat} {k : Bool} (hx : x % 16 = 0) (h10 : (R 10).toNat = x + tg k)
    (tx : x + 8 ≤ 2 ^ 64) (dx : ∀ y, x ≤ y → y < x + 8 → ¬ Oth.D y) :
    Rch code base (fun m' => ∃ R', Sm R R' [9, 10, 21, 30, 31] ∧ (R' 11).toNat = x ∧ (R' 12).toNat = tg k ∧ R' 13 = read64 M (UInt64.ofNat x) ∧
      Pt A z (if Fw G (R 21).toNat (read64 M (UInt64.ofNat x)).toNat then 184 else 87) M R' m') m := by
  have tk := tg_lt k
  have e11 : ((R 10 >>> (4 : UInt64)) <<< (4 : UInt64)).toNat = x := by rw [hi4, h10]; omega
  have e12 : (R 10 - (R 10 >>> (4 : UInt64)) <<< (4 : UInt64)).toNat = tg k := by rw [lo4, h10]; omega
  have ld : readZ M ((R 10 >>> (4 : UInt64)) <<< (4 : UInt64)) 8 = read64 M (UInt64.ofNat x) := by rw [readZ_8, of_n e11]
  have o : OffE Oth.D (Vl.at A z M R) [(.shl (.shr (.x 10) 4) 4, 8)] := off_in e11 tx dx off_nil
  generalize hh : read64 M (UInt64.ofNat x) = h at ld
  let a : Ex := .ld (.mem 0) (.shl (.shr (.x 10) 4) 4) 8
  have l15 : ((Ex.sub a (.shl (.shr a 4) 4)).w (Vl.at A z M R)).toNat = h.toNat % 16 := by
    show (readZ M ((R 10 >>> (4 : UInt64)) <<< (4 : UInt64)) 8 - (readZ M ((R 10 >>> (4 : UInt64)) <<< (4 : UInt64)) 8 >>> (4 : UInt64)) <<< (4 : UInt64)).toNat = _
    rw [ld, lo4]
  have l60 : ((Ex.shl (.shr a 4) 4).w (Vl.at A z M R)).toNat = h.toNat / 16 * 16 := by
    show ((readZ M ((R 10 >>> (4 : UInt64)) <<< (4 : UInt64)) 8 >>> (4 : UInt64)) <<< (4 : UInt64)).toNat = _
    rw [ld, hi4]
  have r19 : ((Ex.x 19).w (Vl.at A z M R)).toNat = G.lo := hr.lo
  have r20 : ((Ex.x 20).w (Vl.at A z M R)).toNat = G.hi := hr.hi
  have r22 : ((Ex.x 22).w (Vl.at A z M R)).toNat = G.ts := hr.ts
  have r21 : ((Ex.x 21).w (Vl.at A z M R)).toNat = (R 21).toNat := rfl
  generalize (R 21).toNat = p at r21
  by_cases c0 : h.toNat % 16 = 15
  · have q0 := q_eq l15 (rfl : ((Ex.k 15).w (Vl.at A z M R)).toNat = 15) (decide_eq_true c0)
    by_cases c1 : h.toNat / 16 * 16 < G.ts
    · have q1 := q_lt l60 r22 (decide_eq_true c1)
      by_cases c2 : h.toNat / 16 * 16 < G.lo
      · rw [ite_eq_right (by unfold Fw; omega)]
        exact (seg0 cpA2 cpA2T hT hr H (al_mem q0 (al_mem q1 (al_mem (q_lt l60 r19 (decide_eq_true c2)) nofun))) o).mono fun m' h' => fin hr h' [e11, e12, ld]
      · have q2 := q_lt l60 r19 (decide_eq_false c2)
        by_cases c3 : h.toNat / 16 * 16 < G.hi
        · rw [ite_eq_left (by unfold Fw; omega)]
          exact (seg0 cpA3 cpA3T hT hr H (al_mem q0 (al_mem q1 (al_mem q2 (al_mem (q_lt l60 r20 (decide_eq_true c3)) nofun)))) o).mono fun m' h' => fin hr h' [e11, e12, ld]
        · rw [ite_eq_right (by unfold Fw; omega)]
          exact (seg0 cpA4 cpA4T hT hr H (al_mem q0 (al_mem q1 (al_mem q2 (al_mem (q_lt l60 r20 (decide_eq_false c3)) nofun)))) o).mono fun m' h' => fin hr h' [e11, e12, ld]
    · have q1 := q_lt l60 r22 (decide_eq_false c1)
      by_cases c4 : h.toNat / 16 * 16 < p
      · rw [ite_eq_left (by unfold Fw; omega)]
        exact (seg0 cpA1 cpA1T hT hr H (al_mem q0 (al_mem q1 (al_mem (q_lt l60 r21 (decide_eq_true c4)) nofun))) o).mono fun m' h' => fin hr h' [e11, e12, ld]
      · have q4 := q_lt l60 r21 (decide_eq_false c4)
        by_cases c2 : h.toNat / 16 * 16 < G.lo
        · rw [ite_eq_right (by unfold Fw; omega)]
          exact (seg0 cpA5 cpA5T hT hr H (al_mem q0 (al_mem q1 (al_mem q4 (al_mem (q_lt l60 r19 (decide_eq_true c2)) nofun)))) o).mono fun m' h' => fin hr h' [e11, e12, ld]
        · have q2 := q_lt l60 r19 (decide_eq_false c2)
          by_cases c3 : h.toNat / 16 * 16 < G.hi
          · rw [ite_eq_left (by unfold Fw; omega)]
            exact (seg0 cpA6 cpA6T hT hr H (al_mem q0 (al_mem q1 (al_mem q4 (al_mem q2 (al_mem (q_lt l60 r20 (decide_eq_true c3)) nofun))))) o).mono fun m' h' => fin hr h' [e11, e12, ld]
          · rw [ite_eq_right (by unfold Fw; omega)]
            exact (seg0 cpA7 cpA7T hT hr H (al_mem q0 (al_mem q1 (al_mem q4 (al_mem q2 (al_mem (q_lt l60 r20 (decide_eq_false c3)) nofun))))) o).mono fun m' h' => fin hr h' [e11, e12, ld]
  · rw [ite_eq_right (by unfold Fw; omega)]
    exact (seg0 cpA0 cpA0T hT hr H (al_mem (q_eq l15 (rfl : ((Ex.k 15).w (Vl.at A z M R)).toNat = 15) (decide_eq_false c0)) nofun) o).mono fun m' h' => fin hr h' [e11, e12, ld]

/-- It says that the copy is at `y`. -/
theorem cp_found (hT : RtAt code base A scanW scanT) (hr : Rg G R) (H : Pt A z 184 M R m) {y t : Nat} (h13 : (R 13).toNat = y + 15) (hy : y % 16 = 0) (h12 : (R 12).toNat = t) (ht : t < 16)
    (hn : y < G.lo ∨ G.hi ≤ y) : Rch code base (fun m' => ∃ R', Sm R R' [9, 11, 21, 30, 31] ∧ (R' 10).toNat = y + t ∧ Pt A z 192 M R' m') m := by
  have l : ((Ex.shl (.shr (.x 13) 4) 4).w (Vl.at A z M R)).toNat = y := by
    show ((R 13 >>> (4 : UInt64)) <<< (4 : UInt64)).toNat = _; rw [hi4, h13]; omega
  have := u64 (R 13)
  have e : ((R 13 >>> (4 : UInt64)) <<< (4 : UInt64) + R 12).toNat = y + t := addN l h12 (by omega)
  by_cases c : y < G.lo
  · exact (seg0 cpF0 cpF0T hT hr H (al_mem (q_lt l hr.lo (decide_eq_true c)) nofun) off_nil).mono fun m' h' => fin hr h' [e]
  · exact (seg0 cpF1 cpF1T hT hr H (al_mem (q_lt l hr.lo (decide_eq_false c)) (al_mem (q_lt l hr.hi (decide_eq_false (by omega))) nofun)) off_nil).mono fun m' h' => fin hr h' [e]

/-! ## The size -/

omit [Oth] in
theorem rnd (w : UInt64) {n : Nat} (hw : w.toNat = n) (h : n < 2 ^ 62) : (((w + 31) >>> (4 : UInt64)) <<< (4 : UInt64)).toNat = (n + 31) / 16 * 16 := by
  rw [hi4, addN (b := 31) hw rfl (by omega)]

theorem cp_size (hT : RtAt code base A scanW scanT) (hr : Rg G R) (H : Pt A z 87 M R m) {k : Bool} (h12 : (R 12).toNat = tg k) :
    Rch code base (fun m' => ∃ R', Sm R R' [10, 11, 12, 13, 21, 30, 31] ∧ R' 14 = R 12 ∧ (R' 15).toNat = osz k (R 13).toNat ∧ Pt A z 113 M R' m') m := by
  have l1 : ((Ex.k 1).w (Vl.at A z M R)).toNat = 1 := rfl
  have h12 : ((Ex.x 12).w (Vl.at A z M R)).toNat = tg k := h12
  cases k with
  | true => exact (seg0 cpS0 cpS0T hT hr H (al_mem (q_eq h12 l1 rfl) nofun) off_nil).mono fun m' h' => fin hr h' [rfl, rfl]
  | false =>
    have q0 := q_eq (t := false) h12 l1 rfl
    have hl := u64 (R 13)
    have t9 : ((Ex.shr (.shl (.x 13) 56) 56).w (Vl.at A z M R)).toNat = (R 13).toNat % 256 := by
      show ((R 13 <<< (56 : UInt64)) >>> (56 : UInt64)).toNat = _
      rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, show (56 : UInt64).toNat % 64 = 56 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
    have e8 : (R 13 >>> (8 : UInt64)).toNat = (R 13).toNat / 256 := by rw [UInt64.toNat_shiftRight, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftRight_eq_div_pow]
    have s2 : ((R 13 >>> (8 : UInt64)) <<< (2 : UInt64)).toNat = 4 * ((R 13).toNat / 256) := by
      rw [UInt64.toNat_shiftLeft, e8, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq]; omega
    have s3 : ((R 13 >>> (8 : UInt64)) <<< (3 : UInt64)).toNat = 8 * ((R 13).toNat / 256) := by
      rw [UInt64.toNat_shiftLeft, e8, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq]; omega
    have r1 := rnd _ e8 (by omega)
    have r2 := rnd _ s2 (by omega)
    have r3 := rnd _ s3 (by omega)
    have q : ∀ c : UInt64, ∀ t, decide ((R 13).toNat % 256 = c.toNat) = t → (Cn.q (.eq (.shr (.shl (.x 13) 56) 56) (.k c)) t).holds (Vl.at A z M R) := fun c t h => q_eq t9 rfl h
    have t1 : ∀ {c : UInt64}, (R 13).toNat % 256 = c.toNat → (Cn.q (.eq (.shr (.shl (.x 13) 56) 56) (.k c)) true).holds (Vl.at A z M R) := fun h => q _ _ (decide_eq_true h)
    have f1 : ∀ {c : UInt64}, ¬ (R 13).toNat % 256 = c.toNat → (Cn.q (.eq (.shr (.shl (.x 13) 56) 56) (.k c)) false).holds (Vl.at A z M R) := fun h => q _ _ (decide_eq_false h)
    unfold osz; rw [ite_eq_right (by decide)]
    by_cases c1 : (R 13).toNat % 256 = 17
    · rw [ite_eq_left (.inl c1)]
      exact (seg0 cpS1 cpS1T hT hr H (al_mem q0 (al_mem (t1 c1) nofun)) off_nil).mono fun m' h' => fin hr h' [rfl, r1]
    by_cases c2 : (R 13).toNat % 256 = 19
    · rw [ite_eq_left (.inr c2)]
      exact (seg0 cpS2 cpS2T hT hr H (al_mem q0 (al_mem (f1 c1) (al_mem (t1 c2) nofun))) off_nil).mono fun m' h' => fin hr h' [rfl, r1]
    rw [ite_eq_right (by omega)]
    by_cases c3 : (R 13).toNat % 256 = 18
    · rw [ite_eq_left (.inl c3)]
      exact (seg0 cpS3 cpS3T hT hr H (al_mem q0 (al_mem (f1 c1) (al_mem (f1 c2) (al_mem (t1 c3) nofun)))) off_nil).mono fun m' h' => fin hr h' [rfl, r2]
    by_cases c4 : (R 13).toNat % 256 = 21
    · rw [ite_eq_left (.inr (.inl c4))]
      exact (seg0 cpS4 cpS4T hT hr H (al_mem q0 (al_mem (f1 c1) (al_mem (f1 c2) (al_mem (f1 c3) (al_mem (t1 c4) nofun))))) off_nil).mono fun m' h' => fin hr h' [rfl, r2]
    by_cases c5 : (R 13).toNat % 256 = 23
    · rw [ite_eq_left (.inr (.inr c5))]
      exact (seg0 cpS5 cpS5T hT hr H (al_mem q0 (al_mem (f1 c1) (al_mem (f1 c2) (al_mem (f1 c3) (al_mem (f1 c4) (al_mem (t1 c5) nofun)))))) off_nil).mono fun m' h' => fin hr h' [rfl, r2]
    rw [ite_eq_right (by omega)]
    exact (seg0 cpS6 cpS6T hT hr H (al_mem q0 (al_mem (f1 c1) (al_mem (f1 c2) (al_mem (f1 c3) (al_mem (f1 c4) (al_mem (f1 c5) nofun)))))) off_nil).mono fun m' h' => fin hr h' [rfl, r3]

/-! ## The place -/

theorem cp_place (hT : RtAt code base A scanW scanT) (hr : Rg G R) (H : Pt A z 113 M R m) {x p n : Nat} (h11 : (R 11).toNat = x) (h15 : (R 15).toNat = n) (h21 : (R 21).toNat = p)
    (h1 : p + n ≤ G.te) (h2 : x + n < 2 ^ 64) :
    Rch code base (fun m' => ∃ R', Sm R R' [10, 11, 14, 30, 31] ∧ (R' 9).toNat = x + n ∧ (R' 12).toNat = p ∧ (R' 13).toNat = p ∧ (R' 16).toNat = x ∧ (R' 21).toNat = p + n ∧ Pt A z 151 M R' m') m := by
  have := u64 (R 22 + R 25); rw [hr.te] at this
  have e : (R 21 + R 15).toNat = p + n := addN h21 h15 (by omega)
  exact (seg0 cpP cpPT hT hr H (al_mem (q_lt hr.te e (decide_eq_false (by omega))) nofun) off_nil).mono fun m' h' => fin hr h' [addN h11 h15 h2, h21, h21, h11, e]

/-! ## The words -/

/-- The first `i` bytes at `x` are at `p` too. -/
def cpB (M : Nat → UInt8) (p x i : Nat) : Nat → UInt8 := fun a => if p ≤ a ∧ a < p + i then M (x + (a - p)) else M a

omit [Oth] in
theorem wr_rd {M M' : Nat → UInt8} {a b y : Nat} (ha : a + 8 ≤ 2 ^ 64) (hb : b + 8 ≤ 2 ^ 64) : write64 M' (UInt64.ofNat a) (read64 M (UInt64.ofNat b)) y = if a ≤ y ∧ y < a + 8 then M (b + (y - a)) else M' y := by
  split
  · rename_i h
    have e : (UInt64.ofNat y - UInt64.ofNat a) = UInt64.ofNat (y - a) := of_n (by rw [dist (by omega) (by omega), ite_eq_left h.1])
    unfold write64
    rw [e, ite_eq_left ⟨by rw [on (by omega)]; omega, by omega⟩, read64_byte _ _ _ (by rw [on (by omega)]; omega)]
    congr 1; exact an (i := y - a) (by omega)
  · exact wr_other ha (by omega)

omit [Oth] in
theorem cpB_step {p x i : Nat} (h1 : p + i + 16 ≤ 2 ^ 64) (h2 : x + i + 16 ≤ 2 ^ 64) (h3 : p + i + 16 ≤ x ∨ x + i + 16 ≤ p) :
    write64 (write64 (cpB M p x i) (UInt64.ofNat (p + i)) (read64 (cpB M p x i) (UInt64.ofNat (x + i)))) (UInt64.ofNat (p + i + 8)) (read64 (cpB M p x i) (UInt64.ofNat (x + i + 8))) = cpB M p x (i + 16) := by
  funext y
  rw [wr_rd (by omega) (by omega)]
  split
  · unfold cpB; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
  · rw [wr_rd (by omega) (by omega)]
    split
    · unfold cpB; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
    · unfold cpB
      by_cases c : p ≤ y ∧ y < p + i
      · rw [ite_eq_left c, ite_eq_left (by omega)]
      · rw [ite_eq_right c, ite_eq_right (by omega)]

/-- **The copy loop**, 16 bytes a round.  It touches the object's bytes and those of its copy. -/
theorem cp_loop (hT : RtAt code base A scanW scanT) {x p n : Nat} (h1 : p + n < 2 ^ 64) (h2 : x + n < 2 ^ 64) (h3 : p + n ≤ x ∨ x + n ≤ p)
    (dx : ∀ y, x ≤ y → y < x + n → ¬ Oth.W y) (dp : ∀ y, p ≤ y → y < p + n → ¬ Oth.W y) : ∀ (j i : Nat) (R : Nat → UInt64) (m : A64proof.A), i + 16 * j = n → Rg G R →
    (R 9).toNat = x + n → (R 13).toNat = p + i → (R 16).toNat = x + i → Pt A z 151 (cpB M p x i) R m →
    Rch code base (fun m' => ∃ R', Sm R R' [10, 11, 12, 14, 21, 30, 31] ∧ Pt A z 156 (cpB M p x n) R' m') m
  | 0, i, R, m, hi, hr, r9, r13, r16, H => by
    have e : i = n := by omega
    subst e
    exact (seg0 cpL0 cpL0T hT hr H (al_mem (q_lt r16 r9 (decide_eq_false (by omega))) nofun) off_nil).mono fun m' h' => fin hr h' []
  | j + 1, i, R, m, hi, hr, r9, r13, r16, H => by
    have o : OffE Oth.W (Vl.at A z (cpB M p x i) R) [(.x 16, 8), (.add (.x 16) (.k 8), 8), (.x 13, 8), (.add (.x 13) (.k 8), 8)] := by
      have r168 : (R 16 + 8).toNat = x + i + 8 := addN (b := 8) r16 rfl (by omega)
      have r138 : (R 13 + 8).toNat = p + i + 8 := addN (b := 8) r13 rfl (by omega)
      exact off_in r16 (by omega) (fun y a b => dx y (by omega) (by omega)) (off_in r168 (by omega) (fun y a b => dx y (by omega) (by omega))
        (off_in r13 (by omega) (fun y a b => dp y (by omega) (by omega)) (off_in r138 (by omega) (fun y a b => dp y (by omega) (by omega)) off_nil)))
    refine (seg0w cpL1 cpL1T hT hr H (al_mem (q_lt r16 r9 (decide_eq_true (by omega))) nofun) o).trans fun m' h' => ?_
    have a13 : (R 13 + 16).toNat = p + (i + 16) := (addN (b := 16) r13 rfl (by omega)).trans (by omega)
    have a16 : (R 16 + 16).toNat = x + (i + 16) := (addN (b := 16) r16 rfl (by omega)).trans (by omega)
    have sm := sm_ok (A := A) (z := z) (M := cpB M p x i) (s' := (goes_lit% Cs.goes scanT [151, 156] 151 Cs.c0 [false]).2.1) hr [9, 10, 11, 12, 14, 21, 30, 31] (by decide)
    have hm : writeN (writeN (cpB M p x i) (R 13) (readZ (cpB M p x i) (R 16) 8) 8) (R 13 + 8) (readZ (cpB M p x i) (R 16 + 8) 8) 8 = cpB M p x (i + 16) := by
      rw [writeN_8, writeN_8, readZ_8, readZ_8, of_n r13, of_n r16, show UInt64.ofNat (p + i) + 8 = UInt64.ofNat (p + i + 8) from (UInt64.ofNat_add _ _).symm, show UInt64.ofNat (x + i) + 8 = UInt64.ofNat (x + i + 8) from (UInt64.ofNat_add _ _).symm]
      exact cpB_step (by omega) (by omega) (by omega)
    refine (cp_loop hT h1 h2 h3 dx dp j (i + 16) _ m' (by omega) (hr.kp sm.kp) ((congrArg UInt64.toNat (sm.sm 9 (by decide))).trans r9) a13 a16 ⟨h'.pc, h'.reg, h'.mem.trans hm, h'.fx⟩).mono
      fun m2 ⟨R2, k2, h2⟩ => ⟨R2, ⟨sm.kp.trans k2.kp, fun q hq => (k2.sm q hq).trans (sm.sm q (List.mem_cons_of_mem _ hq))⟩, h2⟩
end
end A64proof.Gcr
