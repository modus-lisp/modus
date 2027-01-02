import Mvmproof.Proofs.CollGeo

/-!
# `copy_object`
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Oth]

theorem al_mem {P : Cn → Prop} {c : Cn} {l : List Cn} (h : P c) (h' : ∀ x ∈ l, P x) : ∀ x ∈ c :: l, P x := List.forall_mem_cons.mpr ⟨h, h'⟩

omit [Gca] [Oth] in
theorem an {a i : Nat} (h : a + i < 2 ^ 64) : (UInt64.ofNat a + i.toUInt64).toNat = a + i := by
  show (UInt64.ofNat a + UInt64.ofNat i).toNat = _
  rw [← UInt64.ofNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- The registers a piece leaves alone. -/
def Kp (R R' : Nat → UInt64) : Prop := ∀ p ∈ [1, 3, 5, 7, 10, 11, 12, 14, 15], R' p = R p
theorem Kp.trans {R R' R'' : Nat → UInt64} (h : Kp R R') (h' : Kp R' R'') : Kp R R'' := fun p hp => (h' p hp).trans (h p hp)

/-- `h`, the first word of an object, says where the copy is. -/
def Fw (G : Geo) (p : UInt64) (h : UInt64) : Prop := h &&& 15 = 15 ∧
  ((UInt64.ofNat G.ts ≤ h &&& 0xFFFFFFFFFFFFFFF0 ∧ h &&& 0xFFFFFFFFFFFFFFF0 < p) ∨ (UInt64.ofNat G.lo ≤ h &&& 0xFFFFFFFFFFFFFFF0 ∧ h &&& 0xFFFFFFFFFFFFFFF0 < UInt64.ofNat G.hi))
instance (G : Geo) (p h : UInt64) : Decidable (Fw G p h) := by unfold Fw; infer_instance

theorem Kp.of {R R' : Nat → UInt64} (h12 : R 12 = 0) (h14 : R 14 = 0) (h1 : R' 1 = R 1) (h3 : R' 3 = R 3) (h5 : R' 5 = R 5) (h7 : R' 7 = R 7) (h10 : R' 10 = R 10) (h11 : R' 11 = R 11)
    (h15 : R' 15 = R 15) (h12' : R' 12 = 0) (h14' : R' 14 = 0) : Kp R R' := fun p hp => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h3
  · exact h5
  · exact h7
  · exact h10
  · exact h11
  · exact h12'.trans h12.symm
  · exact h14'.trans h14.symm
  · exact h15

section
variable {code : List UInt8} {base A : Nat} {sp : UInt64} {M : Nat → UInt8} {R : Nat → UInt64} {r0 r1 r2 r3 : UInt64} {m : X} {z : Sgt} {G : Geo}

/-- What holds at all pieces. -/
structure Cpx (code : List UInt8) (base A : Nat) (G : Geo) (sp : UInt64) (cap : Nat) (M : Nat → UInt8) (R : Nat → UInt64) : Prop where
  tab : CAt code base A (some oScan) scanT
  ok : G.Ok
  mem : G.At M
  stk : G.Stk M sp cap
  r12 : R 12 = 0
  r14 : R 14 = 0
  lo : R 3 = UInt64.ofNat G.lo
  hi : R 1 = UInt64.ofNat G.hi

theorem Cpx.kp {cap : Nat} {R' : Nat → UInt64} (h : Cpx code base A G sp cap M R) (k : Kp R R') : Cpx code base A G sp cap M R' :=
  ⟨h.tab, h.ok, h.mem, h.stk, (k 12 (by decide)).trans h.r12, (k 14 (by decide)).trans h.r14, (k 3 (by decide)).trans h.lo, (k 1 (by decide)).trans h.hi⟩

theorem Cpx.offLow {cap : Nat} (h : Cpx code base A G sp cap M R) {a : UInt64} {n : Nat} (h1 : 0x10000000 ≤ a.toNat) (h2 : a.toNat + n ≤ 0x10001000) :
    ∀ i : Nat, i < n → Ofr sp cap (a + i.toUInt64).toNat := fun i hi => by
  have e := an (a := a.toNat) (i := i) (by omega)
  rw [UInt64.ofNat_toNat] at e
  rw [e]
  exact h.stk.lowR ⟨by omega, by omega⟩
theorem Cpx.offH {cap : Nat} (h : Cpx code base A G sp cap M R) {a n : Nat} (hh : ∀ i, i < n → G.H (a + i)) :
    ∀ i : Nat, i < n → Ofw sp cap (UInt64.ofNat a + i.toUInt64).toNat := fun i hi => by
  have := h.ok.cov _ (hh i hi); have hp := h.ok.bm.pe
  rw [an (by omega)]; exact h.stk.heapW (hh i hi)

theorem q_eq {ρ : Vl} {sp : UInt64} {cap : Nat} {a b : Ex} {u v : UInt64} (ha : a.w ρ = u) (hb : b.w ρ = v) (t : Bool) (h : (t = true) = (u = v)) : (Cn.q (.eq a b) t).holds ρ sp cap := by
  show (a.w ρ == b.w ρ) = t
  rw [ha, hb]; cases t
  · exact beq_eq_false_iff_ne.mpr fun e => by rw [e] at h; simp at h
  · exact beq_iff_eq.mpr (h ▸ rfl)
theorem q_lt {ρ : Vl} {sp : UInt64} {cap : Nat} {a b : Ex} {u v : UInt64} (ha : a.w ρ = u) (hb : b.w ρ = v) (t : Bool) (h : (t = true) = (u < v)) : (Cn.q (.lt a b) t).holds ρ sp cap := by
  show decide (a.w ρ < b.w ρ) = t
  rw [ha, hb]; cases t
  · exact decide_eq_false fun e => by rw [eq_true e] at h; simp at h
  · exact decide_eq_true (h ▸ rfl)

/-- Where the region's block says to-space begins: is the copy there? -/
theorem cp_there {h : UInt64} {R0 : Nat → UInt64} (hx : Cpx code base A G sp 8 M R0) (h9 : R0 9 = rgn M) (H : Pt A sp 8 z 514 M R0 [r0, r1, r2, r3] m) (h8 : R0 8 = h &&& 0xFFFFFFFFFFFFFFF0)
    (h15 : h &&& 15 = 15) : Rch code base (fun m' => ∃ R', Kp R0 R' ∧ R' 13 = R0 13 ∧ R' 2 = R0 2 ∧ R' 6 = R0 6 ∧ R' 0 = R0 0 ∧
      Pt A sp 8 z (if Fw G (R0 13) h then 1576 else 592) M R' [r0, r1, r2, r3] m') m := by
  have o1 : ∀ i : Nat, i < 8 → Ofr sp 8 ((R0 9 + 8) + i.toUInt64).toNat := by rw [h9]; exact hx.stk.rgnR
  have hw : readZ M (R0 9 + 8) 8 = UInt64.ofNat G.ts := by rw [h9, readZ_8]; exact hx.mem.ts
  have l8 : (Ex.x 8).w (Vl.at A sp M R0 [r0, r1, r2, r3] m) = h &&& 0xFFFFFFFFFFFFFFF0 := h8
  have l3 : (Ex.x 3).w (Vl.at A sp M R0 [r0, r1, r2, r3] m) = UInt64.ofNat G.lo := hx.lo
  have l1 : (Ex.x 1).w (Vl.at A sp M R0 [r0, r1, r2, r3] m) = UInt64.ofNat G.hi := hx.hi
  have l13 : (Ex.x 13).w (Vl.at A sp M R0 [r0, r1, r2, r3] m) = R0 13 := rfl
  have lt : (Ex.ld (.mem 0) (.add (.x 9) (.k 8)) 8).w (Vl.at A sp M R0 [r0, r1, r2, r3] m) = UInt64.ofNat G.ts := hw
  have t1 : ∀ {p : Prop}, p → (true = true) = p := fun h => by simp [h]
  have f1 : ∀ {p : Prop}, ¬ p → (false = true) = p := fun h => by simp [h]
  have ge : ∀ {a b : UInt64}, ¬ a < b → b ≤ a := fun h => UInt64.not_lt.mp h
  have ge' : ∀ {a b : UInt64}, a < b → ¬ b ≤ a := fun h => UInt64.not_le.mpr h
  have fin : ∀ {pc : Nat} {s' : Cs} {m' : X}, Pt A sp 8 z pc (s'.m.mm (Vl.at A sp M R0 [r0, r1, r2, r3] m)) (fun p => (s'.g p).w (Vl.at A sp M R0 [r0, r1, r2, r3] m)) (s'.st.map (·.w (Vl.at A sp M R0 [r0, r1, r2, r3] m))) m' →
      s'.m = .mem 0 → s'.st = [.x 60, .x 61, .x 62, .x 63] → s'.g 1 = .x 1 → s'.g 3 = .x 3 → s'.g 5 = .x 5 → s'.g 7 = .x 7 → s'.g 10 = .x 10 → s'.g 11 = .x 11 → s'.g 15 = .x 15 → s'.g 12 = .k 0 → s'.g 14 = .k 0 →
      s'.g 13 = .x 13 → s'.g 2 = .x 2 → s'.g 6 = .x 6 → s'.g 0 = .x 0 →
      ∃ R', Kp R0 R' ∧ R' 13 = R0 13 ∧ R' 2 = R0 2 ∧ R' 6 = R0 6 ∧ R' 0 = R0 0 ∧ Pt A sp 8 z pc M R' [r0, r1, r2, r3] m' := by
    intro pc s' m' h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    rw [a0, a1] at h
    refine ⟨_, .of hx.r12 hx.r14 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, h⟩
    · show (s'.g _).w _ = _; rw [a2]; rfl
    · show (s'.g _).w _ = _; rw [a3]; rfl
    · show (s'.g _).w _ = _; rw [a4]; rfl
    · show (s'.g _).w _ = _; rw [a5]; rfl
    · show (s'.g _).w _ = _; rw [a6]; rfl
    · show (s'.g _).w _ = _; rw [a7]; rfl
    · show (s'.g _).w _ = _; rw [a8]; rfl
    · show (s'.g _).w _ = _; rw [a9]; rfl
    · show (s'.g _).w _ = _; rw [a10]; rfl
    · show (s'.g _).w _ = _; rw [a11]; rfl
    · show (s'.g _).w _ = _; rw [a12]; rfl
    · show (s'.g _).w _ = _; rw [a13]; rfl
    · show (s'.g _).w _ = _; rw [a14]; rfl
  by_cases c1 : (h &&& 0xFFFFFFFFFFFFFFF0) < UInt64.ofNat G.ts
  · by_cases c2 : (h &&& 0xFFFFFFFFFFFFFFF0) < UInt64.ofNat G.lo
    · rw [ite_eq_right fun q => q.2.elim (fun q => ge' c1 q.1) fun q => ge' c2 q.1]
      exact (seg0 cpB0 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_lt l8 lt _ (t1 c1)) (al_mem (q_lt l8 l3 _ (t1 c2)) nofun)))).mono
        fun m' h => fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · by_cases c3 : (h &&& 0xFFFFFFFFFFFFFFF0) < UInt64.ofNat G.hi
      · rw [ite_eq_left ⟨h15, .inr ⟨ge c2, c3⟩⟩]
        exact (seg0 cpB4 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_lt l8 lt _ (t1 c1)) (al_mem (q_lt l8 l3 _ (f1 c2)) (al_mem (q_lt l8 l1 _ (t1 c3)) nofun))))).mono
          fun m' h => fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · rw [ite_eq_right fun q => q.2.elim (fun q => ge' c1 q.1) fun q => c3 q.2]
        exact (seg0 cpB1 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_lt l8 lt _ (t1 c1)) (al_mem (q_lt l8 l3 _ (f1 c2)) (al_mem (q_lt l8 l1 _ (f1 c3)) nofun))))).mono
          fun m' h => fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · by_cases c4 : (h &&& 0xFFFFFFFFFFFFFFF0) < R0 13
    · rw [ite_eq_left ⟨h15, .inl ⟨ge c1, c4⟩⟩]
      exact (seg0 cpBF hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_lt l8 lt _ (f1 c1)) (al_mem (q_lt l8 l13 _ (t1 c4)) nofun)))).mono
        fun m' h => fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · by_cases c2 : (h &&& 0xFFFFFFFFFFFFFFF0) < UInt64.ofNat G.lo
      · rw [ite_eq_right fun q => q.2.elim (fun q => c4 q.2) fun q => ge' c2 q.1]
        exact (seg0 cpB2 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_lt l8 lt _ (f1 c1)) (al_mem (q_lt l8 l13 _ (f1 c4)) (al_mem (q_lt l8 l3 _ (t1 c2)) nofun))))).mono
          fun m' h => fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · by_cases c3 : (h &&& 0xFFFFFFFFFFFFFFF0) < UInt64.ofNat G.hi
        · rw [ite_eq_left ⟨h15, .inr ⟨ge c2, c3⟩⟩]
          exact (seg0 cpB5 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_lt l8 lt _ (f1 c1)) (al_mem (q_lt l8 l13 _ (f1 c4)) (al_mem (q_lt l8 l3 _ (f1 c2)) (al_mem (q_lt l8 l1 _ (t1 c3)) nofun)))))).mono
            fun m' h => fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rw [ite_eq_right fun q => q.2.elim (fun q => c4 q.2) fun q => c3 q.2]
          exact (seg0 cpB3 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_lt l8 lt _ (f1 c1)) (al_mem (q_lt l8 l13 _ (f1 c4)) (al_mem (q_lt l8 l3 _ (f1 c2)) (al_mem (q_lt l8 l1 _ (f1 c3)) nofun)))))).mono
            fun m' h => fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem t1 {p : Prop} (h : p) : (true = true) = p := by simp [h]
theorem f1 {p : Prop} (h : ¬ p) : (false = true) = p := by simp [h]

/-- Where the word with the region's block is when the gate is not 0: four times the thread's number above that of the first thread. -/
abbrev pcE : Ex := .add (.shl (.ld (.mem 0) (.add .gs (.k 16)) 8) 2) (.k 0x10000F08)
theorem pcE_w {ρ : Vl} (h : (Ex.ld (.mem 0) (.add .gs (.k 16)) 8).w ρ = 0) : pcE.w ρ = 0x10000F08 := by
  rw [Ex.w_add, Ex.w_shl, h]; show (0 : UInt64) <<< (UInt64.ofNat 2 &&& 63) + 0x10000F08 = _; decide

/-- What the test of the gate finds. -/
def Gat (ρ : Vl) (sp : UInt64) (cap : Nat) : Prop := (Cn.off (.k 0x10000FF8) 4).holds ρ sp cap ∧
  ((Ex.ld (.mem 0) (.k 0x10000FF8) 4).w ρ = 0 ∨ (Ex.ld (.mem 0) (.k 0x10000FF8) 4).w ρ ≠ 0 ∧ (Cn.off (.add .gs (.k 16)) 8).holds ρ sp cap ∧ pcE.w ρ = 0x10000F08)

theorem Gat.of {ρ : Vl} {cap : Nat} (h : (Cn.off (.k 0x10000FF8) 4).holds ρ sp cap) (hm : ρ.m 0 = M) (hg : ρ.z.1 = G.gs) (hA : readZ M 0x10000FF8 4 = 0 ∨ read64 M (G.gs + 16) = 0)
    (ho : ∀ i : Nat, i < 8 → Ofr sp cap (G.gs + 16 + i.toUInt64).toNat) : Gat ρ sp cap := by
  refine ⟨h, ?_⟩
  have e : (Ex.add .gs (.k 16)).w ρ = G.gs + 16 := congrArg (· + (16 : UInt64)) hg
  by_cases c : (Ex.ld (.mem 0) (.k 0x10000FF8) 4).w ρ = 0
  · exact .inl c
  · refine .inr ⟨c, fun i hi => by rw [e]; exact ho i hi, pcE_w ?_⟩
    rw [Ex.w_ld, e]; show readZ (ρ.m 0) _ 8 = 0
    rw [hm, readZ_8]
    refine hA.resolve_left fun q => c ?_
    show readZ (ρ.m 0) _ 4 = 0
    rw [hm]; exact q
theorem Cpx.gat {cap : Nat} (hx : Cpx code base A G sp cap M R) {ρ : Vl} (hm : ρ.m 0 = M) (hg : ρ.z.1 = G.gs) : Gat ρ sp cap :=
  .of (hx.offLow (a := 0x10000FF8) (by decide) (by decide)) hm hg hx.mem.gate hx.stk.gswR
theorem Pt.gs {st : List UInt64} {cap pc : Nat} (H : Pt A sp cap z pc M R st m) (hz : z.2.1 = G.gs) : (Vl.at A sp M R st m).z.1 = G.gs := (congrArg (·.2.1) H.sg).trans hz

/-- The object's first word: the copy's place, or not. -/
theorem cp_first {x : Nat} (hx : Cpx code base A G sp 8 M R) (hz : z.2.1 = G.gs) (hH : ∀ i, i < 8 → G.H (x + i)) (e0 : R 0 &&& 0xFFFFFFFFFFFFFFF0 = UInt64.ofNat x)
    (H : Pt A sp 8 z 410 M R [r0, r1, r2, r3] m) : Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 2 = R 0 ∧ R' 6 = UInt64.ofNat x ∧ R' 0 = read64 M (UInt64.ofNat x) ∧
      Pt A sp 8 z (if Fw G (R 13) (read64 M (UInt64.ofNat x)) then 1576 else 592) M R' [r0, r1, r2, r3] m') m := by
  have o1 : ∀ i : Nat, i < 8 → Ofr sp 8 ((R 0 &&& 0xFFFFFFFFFFFFFFF0) + i.toUInt64).toNat := by rw [e0]; exact fun i hi => (hx.offH hH i hi).r
  have hw : readZ M (R 0 &&& 0xFFFFFFFFFFFFFFF0) 8 = read64 M (UInt64.ofNat x) := by rw [e0, readZ_8]
  by_cases h15 : read64 M (UInt64.ofNat x) &&& 15 = 15
  case neg =>
    rw [ite_eq_right fun h => h15 h.1]
    refine (seg0 cpA0 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem ?_ nofun))).mono fun m' h => ⟨_, ?_, ?_, ?_, ?_, ?_, h⟩
    · show (readZ M (R 0 &&& 0xFFFFFFFFFFFFFFF0) 8 &&& 15 == 15) = false
      rw [hw]; exact beq_eq_false_iff_ne.mpr h15
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
    · rfl
    · exact e0
    · exact hw
  case pos =>
    have o3 : ∀ i : Nat, i < 8 → Ofr sp 8 ((268439304 : UInt64) + i.toUInt64).toNat := hx.offLow (by decide) (by decide)
    have hw15 : (readZ M (R 0 &&& 0xFFFFFFFFFFFFFFF0) 8 &&& 15 == 15) = true := by rw [hw]; exact beq_iff_eq.mpr h15
    have go : ∀ (R' : Nat → UInt64) (m' : X), Kp R R' → R' 13 = R 13 → R' 2 = R 0 → R' 6 = UInt64.ofNat x → R' 0 = read64 M (UInt64.ofNat x) → R' 9 = rgn M →
        R' 8 = read64 M (UInt64.ofNat x) &&& 0xFFFFFFFFFFFFFFF0 → Pt A sp 8 z 514 M R' [r0, r1, r2, r3] m' → Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 2 = R 0 ∧ R' 6 = UInt64.ofNat x ∧ R' 0 = read64 M (UInt64.ofNat x) ∧
      Pt A sp 8 z (if Fw G (R 13) (read64 M (UInt64.ofNat x)) then 1576 else 592) M R' [r0, r1, r2, r3] m') m' := by
      intro R' m' k a1 a2 a3 a4 a5 a6 h
      refine (cp_there (hx.kp k) a5 h a6 h15).mono fun m'' ⟨R'', k', b1, b2, b3, b4, h'⟩ => ⟨R'', k.trans k', b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, ?_⟩
      rw [a1] at h'; exact h'
    have fin : ∀ {s' : Cs} {m' : X}, Pt A sp 8 z 514 (s'.m.mm (Vl.at A sp M R [r0, r1, r2, r3] m)) (fun p => (s'.g p).w (Vl.at A sp M R [r0, r1, r2, r3] m)) (s'.st.map (·.w (Vl.at A sp M R [r0, r1, r2, r3] m))) m' →
        s'.m = .mem 0 → s'.st = [.x 60, .x 61, .x 62, .x 63] → s'.g 1 = .x 1 → s'.g 3 = .x 3 → s'.g 5 = .x 5 → s'.g 7 = .x 7 → s'.g 10 = .x 10 → s'.g 11 = .x 11 → s'.g 15 = .x 15 → s'.g 12 = .k 0 → s'.g 14 = .k 0 →
        s'.g 13 = .x 13 → s'.g 2 = .x 0 → s'.g 6 = .and (.x 0) (.k 0xFFFFFFFFFFFFFFF0) → s'.g 0 = .ld (.mem 0) (.and (.x 0) (.k 0xFFFFFFFFFFFFFFF0)) 8 → s'.g 8 = .and (.ld (.mem 0) (.and (.x 0) (.k 0xFFFFFFFFFFFFFFF0)) 8) (.k 0xFFFFFFFFFFFFFFF0) →
        (s'.g 9).w (Vl.at A sp M R [r0, r1, r2, r3] m) = rgn M → Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 2 = R 0 ∧ R' 6 = UInt64.ofNat x ∧ R' 0 = read64 M (UInt64.ofNat x) ∧
          Pt A sp 8 z (if Fw G (R 13) (read64 M (UInt64.ofNat x)) then 1576 else 592) M R' [r0, r1, r2, r3] m') m' := by
      intro s' m' h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
      rw [a0, a1] at h
      refine go _ m' (.of hx.r12 hx.r14 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ a16 ?_ h
      · show (s'.g _).w _ = _; rw [a2]; rfl
      · show (s'.g _).w _ = _; rw [a3]; rfl
      · show (s'.g _).w _ = _; rw [a4]; rfl
      · show (s'.g _).w _ = _; rw [a5]; rfl
      · show (s'.g _).w _ = _; rw [a6]; rfl
      · show (s'.g _).w _ = _; rw [a7]; rfl
      · show (s'.g _).w _ = _; rw [a8]; rfl
      · show (s'.g _).w _ = _; rw [a9]; rfl
      · show (s'.g _).w _ = _; rw [a10]; rfl
      · show (s'.g _).w _ = _; rw [a11]; rfl
      · show (s'.g _).w _ = _; rw [a12]; rfl
      · show (s'.g _).w _ = _; rw [a13]; exact e0
      · show (s'.g _).w _ = _; rw [a14]; exact hw
      · show (s'.g _).w _ = _; rw [a15]; exact congrArg (· &&& (0xFFFFFFFFFFFFFFF0 : UInt64)) hw
    obtain ⟨o2, g⟩ := hx.gat (ρ := Vl.at A sp M R [r0, r1, r2, r3] m) rfl (H.gs hz)
    have g2 : (Ex.ld (.mem 0) (.k 0x10000F08) 8).w (Vl.at A sp M R [r0, r1, r2, r3] m) = read64 M 268439304 := by rw [Ex.w_ld]; exact readZ_8 _ _
    have g3 : pcE.w (Vl.at A sp M R [r0, r1, r2, r3] m) = 0x10000F08 → (Ex.ld (.mem 0) pcE 8).w (Vl.at A sp M R [r0, r1, r2, r3] m) = read64 M 268439304 := fun e => by rw [Ex.w_ld, e]; exact readZ_8 _ _
    by_cases hr : read64 M 268439304 = 0
    · have rr : rgn M = 0x10000040 := ite_eq_left hr
      rcases g with g | ⟨g, o4, g'⟩
      · exact (seg0 cpA2 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem hw15 (al_mem o2 (al_mem (q_eq g rfl true (t1 rfl)) (al_mem o3 (al_mem (q_eq (g2.trans hr) rfl true (t1 rfl)) nofun))))))).trans fun m' h =>
          fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rr.symm
      · exact (seg0 cpA4 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem hw15 (al_mem o2 (al_mem (q_eq rfl rfl false (f1 g)) (al_mem o4 (al_mem (fun i hi => by rw [g']; exact o3 i hi) (al_mem (q_eq ((g3 g').trans hr) rfl true (t1 rfl)) nofun)))))))).trans fun m' h =>
          fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rr.symm
    · have rr : rgn M = read64 M 268439304 := ite_eq_right hr
      rcases g with g | ⟨g, o4, g'⟩
      · exact (seg0 cpA1 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem hw15 (al_mem o2 (al_mem (q_eq g rfl true (t1 rfl)) (al_mem o3 (al_mem (q_eq g2 rfl false (f1 hr)) nofun))))))).trans fun m' h =>
          fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (g2.trans rr.symm)
      · exact (seg0 cpA3 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem hw15 (al_mem o2 (al_mem (q_eq rfl rfl false (f1 g)) (al_mem o4 (al_mem (fun i hi => by rw [g']; exact o3 i hi) (al_mem (q_eq (g3 g') rfl false (f1 hr)) nofun)))))))).trans fun m' h =>
          fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ((g3 g').trans rr.symm)
/-- The last byte of the first word of an object of plain bytes. -/
def leafs : List UInt64 := [16, 17, 18, 19, 20, 21, 22, 23, 24, 49, 96, 100, 101, 102]
/-- The size of an object, from its first word. -/
def osz (cons : Bool) (h : UInt64) : UInt64 :=
  if cons then 16
  else if h &&& 255 = 17 ∨ h &&& 255 = 19 then ((h >>> 8) + 31) &&& 0xFFFFFFFFFFFFFFF0
  else if h &&& 255 = 18 ∨ h &&& 255 = 21 ∨ h &&& 255 = 23 then (((h >>> 8) <<< 2) + 31) &&& 0xFFFFFFFFFFFFFFF0
  else ((((h >>> 8) + 2) <<< 3) + 15) &&& 0xFFFFFFFFFFFFFFF0
/-- How many bytes the object at `x` has. -/
def szs (M : Nat → UInt8) (x : Nat) (k : Bool) : Nat := (osz k (read64 M (UInt64.ofNat x))).toNat
/-- A multiple of 16. -/
theorem szs16 (M : Nat → UInt8) (x : Nat) (k : Bool) : szs M x k % 16 = 0 := by
  have a : ∀ v : UInt64, (v &&& 0xFFFFFFFFFFFFFFF0).toNat % 16 = 0 := fun v => by
    have e : (v &&& 0xFFFFFFFFFFFFFFF0) &&& 15 = 0 := by rw [UInt64.and_assoc]; exact UInt64.and_zero
    have := congrArg UInt64.toNat e
    rwa [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
  unfold szs osz
  split
  · rfl
  split
  · exact a _
  split <;> exact a _

/-- Its place: the end of the copies. -/
theorem cp_place (hx : Cpx code base A G sp 8 M R) (H : Pt A sp 8 z 753 M R [r0, r1, r2, r3] m) : Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 + R 8 ∧ R' 9 = R 13 ∧ R' 2 = R 2 ∧ R' 6 = R 6 ∧ R' 8 = R 8 ∧
    Pt A sp 8 z 887 M R' [r0, r1, r2, r3] m') m :=
  (seg0 cpP hx.tab hx.stk.F rfl hx.r12 hx.r14 H nofun).mono fun _ h => by refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, h⟩ <;> first | rfl | exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem cp_guard (hx : Cpx code base A G sp 8 M R) (H : Pt A sp 8 z 720 M R [r0, r1, r2, r3] m) (hg : ¬ R 6 < UInt64.ofNat G.lo → R 6 < UInt64.ofNat G.hi → R 6 + R 8 ≤ UInt64.ofNat G.hi)
    (hb : bareM = true → ¬ R 6 < UInt64.ofNat G.lo ∧ R 6 < UInt64.ofNat G.hi) :
    Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 2 = R 2 ∧ R' 6 = R 6 ∧ R' 8 = R 8 ∧ Pt A sp 8 z 753 M R' [r0, r1, r2, r3] m') m := by
  have l3 : (Ex.x 3).w (Vl.at A sp M R [r0, r1, r2, r3] m) = UInt64.ofNat G.lo := hx.lo
  have l1 : (Ex.x 1).w (Vl.at A sp M R [r0, r1, r2, r3] m) = UInt64.ofNat G.hi := hx.hi
  have l6 : (Ex.x 6).w (Vl.at A sp M R [r0, r1, r2, r3] m) = R 6 := rfl
  by_cases c1 : R 6 < UInt64.ofNat G.lo
  · exact (seg0 cpG0 (hx.tab.no (Bool.eq_false_iff.mpr fun q => (hb q).1 c1)) hx.stk.F rfl hx.r12 hx.r14 H (al_mem (q_lt l6 l3 _ (t1 c1)) nofun)).mono fun _ h => by refine ⟨_, ?_, ?_, ?_, ?_, ?_, h⟩ <;> first | rfl | exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · by_cases c2 : R 6 < UInt64.ofNat G.hi
    · refine (seg0 cpG2 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem (q_lt l6 l3 _ (f1 c1)) (al_mem (q_lt l6 l1 _ (t1 c2)) (al_mem ?_ nofun)))).mono fun _ h => by refine ⟨_, ?_, ?_, ?_, ?_, ?_, h⟩ <;> first | rfl | exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      show decide (R 6 + R 8 ≤ R 1) = true
      rw [hx.hi]; exact decide_eq_true (hg c1 c2)
    · exact (seg0 cpG1 (hx.tab.no (Bool.eq_false_iff.mpr fun q => c2 (hb q).2)) hx.stk.F rfl hx.r12 hx.r14 H (al_mem (q_lt l6 l3 _ (f1 c1)) (al_mem (q_lt l6 l1 _ (f1 c2)) nofun))).mono fun _ h => by refine ⟨_, ?_, ?_, ?_, ?_, ?_, h⟩ <;> first | rfl | exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- **The size, and the place.** -/
theorem cp_size (hx : Cpx code base A G sp 8 M R) (H : Pt A sp 8 z 592 M R [r0, r1, r2, r3] m) {cons : Bool} (ht : cons = true ↔ R 2 &&& 15 = 1)
    (hg : cons = false → ¬ R 6 < UInt64.ofNat G.lo → R 6 < UInt64.ofNat G.hi → R 6 + osz cons (R 0) ≤ UInt64.ofNat G.hi)
    (hb : cons = false → bareM = true → ¬ R 6 < UInt64.ofNat G.lo ∧ R 6 < UInt64.ofNat G.hi) :
    Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 + osz cons (R 0) ∧ R' 9 = R 13 ∧ R' 2 = R 2 ∧ R' 6 = R 6 ∧ R' 8 = osz cons (R 0) ∧ Pt A sp 8 z 887 M R' [r0, r1, r2, r3] m') m := by
  have l2 : (Ex.and (.x 2) (.k 15)).w (Vl.at A sp M R [r0, r1, r2, r3] m) = R 2 &&& 15 := rfl
  have l0 : (Ex.and (.x 0) (.k 255)).w (Vl.at A sp M R [r0, r1, r2, r3] m) = R 0 &&& 255 := rfl
  have pl : ∀ (R' : Nat → UInt64) (m' : X), Kp R R' → R' 13 = R 13 → R' 2 = R 2 → R' 6 = R 6 → R' 8 = osz cons (R 0) → Pt A sp 8 z 753 M R' [r0, r1, r2, r3] m' →
      Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 + osz cons (R 0) ∧ R' 9 = R 13 ∧ R' 2 = R 2 ∧ R' 6 = R 6 ∧ R' 8 = osz cons (R 0) ∧ Pt A sp 8 z 887 M R' [r0, r1, r2, r3] m') m' :=
    fun R' m' k a1 a2 a3 a4 h => (cp_place (hx.kp k) h).mono fun _ ⟨R'', k', b1, b2, b3, b4, b5, h'⟩ =>
      ⟨R'', k.trans k', by rw [b1, a1, a4], b2.trans a1, b3.trans a2, b4.trans a3, b5.trans a4, h'⟩
  cases cons with
  | true =>
    have ht : R 2 &&& 15 = 1 := ht.mp rfl
    exact (seg0 cpS0 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem (q_eq l2 rfl _ (t1 ht)) nofun)).trans fun m' h =>
      by refine pl _ m' ?_ ?_ ?_ ?_ ?_ h <;> first | rfl | exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | false =>
    have ht : ¬ R 2 &&& 15 = 1 := fun q => Bool.noConfusion (ht.mpr q)
    have go : ∀ (R' : Nat → UInt64) (m' : X), Kp R R' → R' 13 = R 13 → R' 2 = R 2 → R' 6 = R 6 → R' 8 = osz false (R 0) → Pt A sp 8 z 720 M R' [r0, r1, r2, r3] m' →
        Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 + osz false (R 0) ∧ R' 9 = R 13 ∧ R' 2 = R 2 ∧ R' 6 = R 6 ∧ R' 8 = osz false (R 0) ∧ Pt A sp 8 z 887 M R' [r0, r1, r2, r3] m') m' :=
      fun R' m' k a1 a2 a3 a4 h => (cp_guard (hx.kp k) h (by rw [a3, a4]; exact hg rfl) (by rw [a3]; exact hb rfl)).trans fun m'' ⟨R'', k', b1, b2, b3, b4, h'⟩ =>
        pl R'' m'' (k.trans k') (b1.trans a1) (b2.trans a2) (b3.trans a3) (b4.trans a4) h'
    by_cases h17 : R 0 &&& 255 = 17
    · refine (seg0 cpS1 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem (q_eq l2 rfl _ (f1 ht)) (al_mem (q_eq l0 rfl _ (t1 h17)) nofun))).trans fun m' h => go _ m' ?_ ?_ ?_ ?_ ?_ h <;> first | rfl | exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl | skip
      show _ = osz false (R 0); unfold osz; rw [ite_eq_right (by decide)]; simp only [h17]; rfl
    by_cases h19 : R 0 &&& 255 = 19
    · refine (seg0 cpS2 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem (q_eq l2 rfl _ (f1 ht)) (al_mem (q_eq l0 rfl _ (f1 h17)) (al_mem (q_eq l0 rfl _ (t1 h19)) nofun)))).trans fun m' h => go _ m' ?_ ?_ ?_ ?_ ?_ h <;> first | rfl | exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl | skip
      show _ = osz false (R 0); unfold osz; rw [ite_eq_right (by decide)]; simp only [h19]; rfl
    by_cases h18 : R 0 &&& 255 = 18
    · refine (seg0 cpS3 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem (q_eq l2 rfl _ (f1 ht)) (al_mem (q_eq l0 rfl _ (f1 h17)) (al_mem (q_eq l0 rfl _ (f1 h19)) (al_mem (q_eq l0 rfl _ (t1 h18)) nofun))))).trans fun m' h => go _ m' ?_ ?_ ?_ ?_ ?_ h <;> first | rfl | exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl | skip
      show _ = osz false (R 0); unfold osz; rw [ite_eq_right (by decide)]; simp only [h18]; rfl
    by_cases h21 : R 0 &&& 255 = 21
    · refine (seg0 cpS4 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem (q_eq l2 rfl _ (f1 ht)) (al_mem (q_eq l0 rfl _ (f1 h17)) (al_mem (q_eq l0 rfl _ (f1 h19)) (al_mem (q_eq l0 rfl _ (f1 h18)) (al_mem (q_eq l0 rfl _ (t1 h21)) nofun)))))).trans fun m' h => go _ m' ?_ ?_ ?_ ?_ ?_ h <;> first | rfl | exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl | skip
      show _ = osz false (R 0); unfold osz; rw [ite_eq_right (by decide)]; simp only [h21]; rfl
    by_cases h23 : R 0 &&& 255 = 23
    · refine (seg0 cpS5 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem (q_eq l2 rfl _ (f1 ht)) (al_mem (q_eq l0 rfl _ (f1 h17)) (al_mem (q_eq l0 rfl _ (f1 h19)) (al_mem (q_eq l0 rfl _ (f1 h18)) (al_mem (q_eq l0 rfl _ (f1 h21)) (al_mem (q_eq l0 rfl _ (t1 h23)) nofun))))))).trans fun m' h => go _ m' ?_ ?_ ?_ ?_ ?_ h <;> first | rfl | exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl | skip
      show _ = osz false (R 0); unfold osz; rw [ite_eq_right (by decide)]; simp only [h23]; rfl
    refine (seg0 cpS6 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem (q_eq l2 rfl _ (f1 ht)) (al_mem (q_eq l0 rfl _ (f1 h17)) (al_mem (q_eq l0 rfl _ (f1 h19)) (al_mem (q_eq l0 rfl _ (f1 h18)) (al_mem (q_eq l0 rfl _ (f1 h21)) (al_mem (q_eq l0 rfl _ (f1 h23)) nofun))))))).trans fun m' h => go _ m' ?_ ?_ ?_ ?_ ?_ h <;> first | rfl | exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl | skip
    show _ = osz false (R 0); unfold osz; rw [ite_eq_right (by decide), ite_eq_right (fun q => q.elim h17 h19), ite_eq_right (fun q => q.elim h18 fun q => q.elim h21 h23)]; rfl
end
end Mvmproof.Gcp
