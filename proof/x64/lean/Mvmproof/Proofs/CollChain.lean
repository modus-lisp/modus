import Mvmproof.Proofs.CollObj
import Mvmproof.Proofs.Vec
import Mvmproof.Proofs.MulDiv

/-!
# Along a list

A word is taken for a pointer (`Isp`) if its tag is a cons's or an object's, its address is in the space being left or in the lock arena, an object starts there,
and the object is a cons exactly if the tag says so.

When `copy_object` has copied a cons it goes on with the one its CDR points to, and so on (`emit-x64-copy-cdrs`), as long as that is a cons in the space being left
that has not been copied: each goes right behind the one before, whose CDR is set.  `Chn`: what that does to memory.  Stopping is always allowed, for the CDR is
then left to the scan.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Oth]

omit [Oth] in
/-- An arithmetic shift of a word that is not negative. -/
theorem nt_sar {a : UInt64} {n : Nat} (hn : n < 64) (h : a.toNat < 2 ^ 63) : (sarW a n).toNat = a.toNat / 2 ^ n := by
  have h1 : ival (sarW a n) = ival a / ((2 ^ n : Nat) : Int) := by
    unfold ival sarW
    rw [show min n 63 = n by omega, show ∀ y : Int64, y.toUInt64.toInt64 = y from fun y => rfl]
    simp only [Int64.toInt, Int64.toBitVec_shiftRight]
    have h3 : (Int64.toBitVec n.toUInt64.toInt64).smod 64 = BitVec.ofNat 64 n := by
      have : ∀ m : _root_.Fin 64, (Int64.toBitVec m.val.toUInt64.toInt64).smod 64 = BitVec.ofNat 64 m.val := by decide +kernel
      exact this ⟨n, hn⟩
    rw [h3, BitVec.sshiftRight', BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [ival_eq, ival_eq, if_pos h] at h1
  have := toNat_lt64 (sarW a n)
  have e : ((a.toNat : Int) / ((2 ^ n : Nat) : Int)) = ((a.toNat / 2 ^ n : Nat) : Int) := rfl
  rw [e] at h1
  generalize a.toNat / 2 ^ n = q at h1 ⊢
  split at h1 <;> omega

/-- Where objects are taken from. -/
def Geo.F (G : Geo) (x : Nat) : Prop := (G.lo ≤ x ∧ x < G.hi) ∨ (G.la ≤ x ∧ x < G.lb)
def tg (k : Bool) : Nat := if k then 1 else 9
/-- `w` is a pointer to the object at `x`, a cons if `k`. -/
structure Isp (G : Geo) (M : Nat → UInt8) (w : UInt64) (x : Nat) (k : Bool) : Prop where
  tag : w &&& 15 = UInt64.ofNat (tg k)
  adr : w &&& 0xFFFFFFFFFFFFFFF0 = UInt64.ofNat x
  lt : x < 2 ^ 64
  src : G.F x
  start : bitAt M G.b G.pb x = true
  kind : bitAt M G.c G.pb x = k

/-- The collector shifts the granule's number as a signed one. -/
theorem sar6 {g : UInt64} (h : g.toNat < 2 ^ 63) : Sh.val .sar g 6 = g >>> 6 := by
  apply UInt64.toNat_inj.mp
  have := nt_sar (a := g) (n := 6) (by decide) h
  rw [UInt64.toNat_shiftRight, show (6 : UInt64).toNat % 64 = 6 from rfl, Nat.shiftRight_eq_div_pow, ← this]; rfl

section
variable {code : List UInt8} {base A : Nat} {sp : UInt64} {M : Nat → UInt8} {R : Nat → UInt64} {v r0 r1 r2 r3 : UInt64} {m : X} {z : Sgt} {G : Geo}

omit [Gca] [Oth] in
theorem low4 (w : UInt64) : (w &&& 15).toNat = w.toNat % 16 := by
  rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
theorem hi60 (w : UInt64) : (w &&& 0xFFFFFFFFFFFFFFF0).toNat = w.toNat / 16 * 16 := by
  rw [and_m16]; omega

/-- Off the heap and the bitmaps nothing has changed. -/
def Ag (G : Geo) (M M' : Nat → UInt8) : Prop := ∀ a, a < 2 ^ 64 → ¬ G.H a → ¬ G.In a → M' a = M a

theorem Ag.low (ho : G.Ok) {M' : Nat → UInt8} (h : Ag G M M') {a : UInt64} {n : Nat} (hn : n ≤ 8) (h1 : 0x10000000 ≤ a.toNat) (h2 : a.toNat + n ≤ 0x10001000) : readZ M' a n = readZ M a n :=
  readZ_agree fun i hi => by
    have e := an (a := a.toNat) (i := i) (by omega)
    rw [UInt64.ofNat_toNat] at e
    rw [e]
    have l : Low (a.toNat + i) := ⟨by omega, by omega⟩
    exact h _ (by omega) (fun q => (ho.heap _ q).1 l) (fun q => ho.low _ q l)
theorem Ag.low8 (ho : G.Ok) {M' : Nat → UInt8} (h : Ag G M M') {a : UInt64} (h1 : 0x10000000 ≤ a.toNat) (h2 : a.toNat + 8 ≤ 0x10001000) : read64 M' a = read64 M a := by
  rw [← readZ_8, ← readZ_8]; exact h.low ho (Nat.le_refl _) h1 h2

theorem Ag.at_ (ho : G.Ok) {M' : Nat → UInt8} (h : Ag G M M') (hA : G.At M) : rgn M' = rgn M ∧ arW M' = arW M ∧ G.At M' := by
  have er : rgn M' = rgn M := by unfold rgn; rw [h.low8 ho (by decide) (by decide)]
  have ea : arW M' = arW M := by unfold arW; rw [h.low8 ho (by decide) (by decide)]
  refine ⟨er, ea, ⟨⟨?_, ?_, ?_⟩, ?_, hA.gsw, ?_, ?_, ?_, ?_⟩⟩
  · exact (h.low8 ho (by decide) (by decide)).trans hA.bm.pb
  · exact (h.low8 ho (by decide) (by decide)).trans hA.bm.b
  · rw [h.low8 ho (by decide) (by decide), h.low8 ho (by decide) (by decide)]; exact hA.bm.c
  · exact hA.gate.imp (h.low ho (by decide) (by decide) (by decide)).trans (read64_agree fun i hi => h _ (toNat_lt64 _) (hA.gsw i hi).1 (hA.gsw i hi).2).trans
  · rw [er, ← hA.ts]
    exact read64_agree fun i hi => h _ (toNat_lt64 _) (hA.rgn i hi).1 (hA.rgn i hi).2
  · rw [er]; exact hA.rgn
  · rw [h.low8 ho (by decide) (by decide), ea]
    have := hA.ar
    split
    · rename_i q; rwa [ite_eq_left q] at this
    · rename_i q; rw [ite_eq_right q] at this
      have e1 : read64 M' (arW M) = read64 M (arW M) := read64_agree fun i hi => h _ (toNat_lt64 _) (hA.arw i (by omega)).1 (hA.arw i (by omega)).2
      suffices e2 : read64 M' (arW M + 8) = read64 M (arW M + 8) by rw [e1, e2]; exact this
      · refine read64_agree fun i hi => ?_
        have := hA.arw (8 + i) (by omega)
        rw [show (8 + i).toUInt64 = UInt64.ofNat 8 + i.toUInt64 from UInt64.ofNat_add _ _, ← UInt64.add_assoc] at this
        exact h _ (toNat_lt64 _) this.1 this.2
  · rw [ea]; exact hA.arw

theorem Cpd.ag {M' : Nat → UInt8} {x p n : Nat} {k : Bool} (hP : Plc G x p n) (h : Cpd G M M' x p n k) : Ag G M M' := fun a h1 h2 h3 => by
  have := hP.n0; have := hP.n16
  refine h.oth a h1 (fun q => h2 ?_) (fun q => h2 ?_) h3
  · have := hP.xH (a - x) (by omega); rwa [show x + (a - x) = a by omega] at this
  · have := hP.pH (a - p) (by omega); rwa [show p + (a - p) = a by omega] at this

theorem Cpx.mv {cap : Nat} {M' : Nat → UInt8} (hx : Cpx code base A G sp cap M R) (h : Ag G M M') : Cpx code base A G sp cap M' R := by
  obtain ⟨e1, e2, e3⟩ := h.at_ hx.ok hx.mem
  exact ⟨hx.tab, hx.ok, e3, ⟨hx.stk.fit, hx.stk.heap, hx.stk.bm, hx.stk.low, by rw [e1]; exact hx.stk.rgn, by rw [e2]; exact hx.stk.arw, hx.stk.gsw, hx.stk.own, hx.stk.hbO, hx.stk.lowO, by rw [e1]; exact hx.stk.rgnO, by rw [e2]; exact hx.stk.arwO, hx.stk.gswO⟩, hx.r12, hx.r14, hx.lo, hx.hi⟩

/-- `cp_there`, along a list. -/
theorem ch_there {h : UInt64} {R0 : Nat → UInt64} (hx : Cpx code base A G sp 8 M R0) (h9 : R0 9 = rgn M) (H : Pt A sp 8 z 1292 M R0 [v, r0, r1, r2, r3] m) (h8 : R0 8 = h &&& 0xFFFFFFFFFFFFFFF0)
    (h15 : h &&& 15 = 15) : Rch code base (fun m' => ∃ R', Kp R0 R' ∧ R' 13 = R0 13 ∧ R' 2 = R0 2 ∧ R' 6 = R0 6 ∧ R' 0 = R0 0 ∧
      Pt A sp 8 z (if Fw G (R0 13) h then 1524 else 1370) M R' [v, r0, r1, r2, r3] m') m := by
  have o1 : ∀ i : Nat, i < 8 → Ofr sp 8 ((R0 9 + 8) + i.toUInt64).toNat := by rw [h9]; exact hx.stk.rgnR
  have hw : readZ M (R0 9 + 8) 8 = UInt64.ofNat G.ts := by rw [h9, readZ_8]; exact hx.mem.ts
  have l8 : (Ex.x 8).w (Vl.at A sp M R0 [v, r0, r1, r2, r3] m) = h &&& 0xFFFFFFFFFFFFFFF0 := h8
  have l3 : (Ex.x 3).w (Vl.at A sp M R0 [v, r0, r1, r2, r3] m) = UInt64.ofNat G.lo := hx.lo
  have l1 : (Ex.x 1).w (Vl.at A sp M R0 [v, r0, r1, r2, r3] m) = UInt64.ofNat G.hi := hx.hi
  have l13 : (Ex.x 13).w (Vl.at A sp M R0 [v, r0, r1, r2, r3] m) = R0 13 := rfl
  have lt : (Ex.ld (.mem 0) (.add (.x 9) (.k 8)) 8).w (Vl.at A sp M R0 [v, r0, r1, r2, r3] m) = UInt64.ofNat G.ts := hw
  have t1 : ∀ {p : Prop}, p → (true = true) = p := fun h => by simp [h]
  have f1 : ∀ {p : Prop}, ¬ p → (false = true) = p := fun h => by simp [h]
  have ge : ∀ {a b : UInt64}, ¬ a < b → b ≤ a := fun h => UInt64.not_lt.mp h
  have ge' : ∀ {a b : UInt64}, a < b → ¬ b ≤ a := fun h => UInt64.not_le.mpr h
  have fin : ∀ {pc : Nat} {s' : Cs} {m' : X}, Pt A sp 8 z pc (s'.m.mm (Vl.at A sp M R0 [v, r0, r1, r2, r3] m)) (fun p => (s'.g p).w (Vl.at A sp M R0 [v, r0, r1, r2, r3] m)) (s'.st.map (·.w (Vl.at A sp M R0 [v, r0, r1, r2, r3] m))) m' →
      s'.m = .mem 0 → s'.st = [.x 60, .x 61, .x 62, .x 63, .x 64] → s'.g 1 = .x 1 → s'.g 3 = .x 3 → s'.g 5 = .x 5 → s'.g 7 = .x 7 → s'.g 10 = .x 10 → s'.g 11 = .x 11 → s'.g 15 = .x 15 → s'.g 12 = .k 0 → s'.g 14 = .k 0 →
      s'.g 13 = .x 13 → s'.g 2 = .x 2 → s'.g 6 = .x 6 → s'.g 0 = .x 0 →
      ∃ R', Kp R0 R' ∧ R' 13 = R0 13 ∧ R' 2 = R0 2 ∧ R' 6 = R0 6 ∧ R' 0 = R0 0 ∧ Pt A sp 8 z pc M R' [v, r0, r1, r2, r3] m' := by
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
      exact (seg0 chB0 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_lt l8 lt _ (t1 c1)) (al_mem (q_lt l8 l3 _ (t1 c2)) nofun)))).mono
        fun m' h => fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · by_cases c3 : (h &&& 0xFFFFFFFFFFFFFFF0) < UInt64.ofNat G.hi
      · rw [ite_eq_left ⟨h15, .inr ⟨ge c2, c3⟩⟩]
        exact (seg0 chB4 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_lt l8 lt _ (t1 c1)) (al_mem (q_lt l8 l3 _ (f1 c2)) (al_mem (q_lt l8 l1 _ (t1 c3)) nofun))))).mono
          fun m' h => fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · rw [ite_eq_right fun q => q.2.elim (fun q => ge' c1 q.1) fun q => c3 q.2]
        exact (seg0 chB1 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_lt l8 lt _ (t1 c1)) (al_mem (q_lt l8 l3 _ (f1 c2)) (al_mem (q_lt l8 l1 _ (f1 c3)) nofun))))).mono
          fun m' h => fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · by_cases c4 : (h &&& 0xFFFFFFFFFFFFFFF0) < R0 13
    · rw [ite_eq_left ⟨h15, .inl ⟨ge c1, c4⟩⟩]
      exact (seg0 chBF hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_lt l8 lt _ (f1 c1)) (al_mem (q_lt l8 l13 _ (t1 c4)) nofun)))).mono
        fun m' h => fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · by_cases c2 : (h &&& 0xFFFFFFFFFFFFFFF0) < UInt64.ofNat G.lo
      · rw [ite_eq_right fun q => q.2.elim (fun q => c4 q.2) fun q => ge' c2 q.1]
        exact (seg0 chB2 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_lt l8 lt _ (f1 c1)) (al_mem (q_lt l8 l13 _ (f1 c4)) (al_mem (q_lt l8 l3 _ (t1 c2)) nofun))))).mono
          fun m' h => fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · by_cases c3 : (h &&& 0xFFFFFFFFFFFFFFF0) < UInt64.ofNat G.hi
        · rw [ite_eq_left ⟨h15, .inr ⟨ge c2, c3⟩⟩]
          exact (seg0 chB5 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_lt l8 lt _ (f1 c1)) (al_mem (q_lt l8 l13 _ (f1 c4)) (al_mem (q_lt l8 l3 _ (f1 c2)) (al_mem (q_lt l8 l1 _ (t1 c3)) nofun)))))).mono
            fun m' h => fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rw [ite_eq_right fun q => q.2.elim (fun q => c4 q.2) fun q => c3 q.2]
          exact (seg0 chB3 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_lt l8 lt _ (f1 c1)) (al_mem (q_lt l8 l13 _ (f1 c4)) (al_mem (q_lt l8 l3 _ (f1 c2)) (al_mem (q_lt l8 l1 _ (f1 c3)) nofun)))))).mono
            fun m' h => fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
/-- `cp_first`, along a list. -/
theorem ch_first {x : Nat} (hx : Cpx code base A G sp 8 M R) (hz : z.2.1 = G.gs) (hH : ∀ i, i < 8 → G.H (x + i)) (e0 : R 6 = UInt64.ofNat x)
    (H : Pt A sp 8 z 1198 M R [v, r0, r1, r2, r3] m) : Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 2 = R 2 ∧ R' 6 = UInt64.ofNat x ∧ R' 0 = read64 M (UInt64.ofNat x) ∧
      Pt A sp 8 z (if Fw G (R 13) (read64 M (UInt64.ofNat x)) then 1524 else 1370) M R' [v, r0, r1, r2, r3] m') m := by
  have o1 : ∀ i : Nat, i < 8 → Ofr sp 8 (R 6 + i.toUInt64).toNat := by rw [e0]; exact fun i hi => (hx.offH hH i hi).r
  have hw : readZ M (R 6) 8 = read64 M (UInt64.ofNat x) := by rw [e0, readZ_8]
  by_cases h15 : read64 M (UInt64.ofNat x) &&& 15 = 15
  case neg =>
    rw [ite_eq_right fun h => h15 h.1]
    refine (seg0 chA0 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem ?_ nofun))).mono fun m' h => ⟨_, ?_, ?_, ?_, ?_, ?_, h⟩
    · show (readZ M (R 6) 8 &&& 15 == 15) = false
      rw [hw]; exact beq_eq_false_iff_ne.mpr h15
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
    · rfl
    · exact e0
    · exact hw
  case pos =>
    have o3 : ∀ i : Nat, i < 8 → Ofr sp 8 ((268439304 : UInt64) + i.toUInt64).toNat := hx.offLow (by decide) (by decide)
    have hw15 : (readZ M (R 6) 8 &&& 15 == 15) = true := by rw [hw]; exact beq_iff_eq.mpr h15
    have go : ∀ (R' : Nat → UInt64) (m' : X), Kp R R' → R' 13 = R 13 → R' 2 = R 2 → R' 6 = UInt64.ofNat x → R' 0 = read64 M (UInt64.ofNat x) → R' 9 = rgn M →
        R' 8 = read64 M (UInt64.ofNat x) &&& 0xFFFFFFFFFFFFFFF0 → Pt A sp 8 z 1292 M R' [v, r0, r1, r2, r3] m' → Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 2 = R 2 ∧ R' 6 = UInt64.ofNat x ∧ R' 0 = read64 M (UInt64.ofNat x) ∧
      Pt A sp 8 z (if Fw G (R 13) (read64 M (UInt64.ofNat x)) then 1524 else 1370) M R' [v, r0, r1, r2, r3] m') m' := by
      intro R' m' k a1 a2 a3 a4 a5 a6 h
      refine (ch_there (hx.kp k) a5 h a6 h15).mono fun m'' ⟨R'', k', b1, b2, b3, b4, h'⟩ => ⟨R'', k.trans k', b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, ?_⟩
      rw [a1] at h'; exact h'
    have fin : ∀ {s' : Cs} {m' : X}, Pt A sp 8 z 1292 (s'.m.mm (Vl.at A sp M R [v, r0, r1, r2, r3] m)) (fun p => (s'.g p).w (Vl.at A sp M R [v, r0, r1, r2, r3] m)) (s'.st.map (·.w (Vl.at A sp M R [v, r0, r1, r2, r3] m))) m' →
        s'.m = .mem 0 → s'.st = [.x 60, .x 61, .x 62, .x 63, .x 64] → s'.g 1 = .x 1 → s'.g 3 = .x 3 → s'.g 5 = .x 5 → s'.g 7 = .x 7 → s'.g 10 = .x 10 → s'.g 11 = .x 11 → s'.g 15 = .x 15 → s'.g 12 = .k 0 → s'.g 14 = .k 0 →
        s'.g 13 = .x 13 → s'.g 2 = .x 2 → s'.g 6 = .x 6 → s'.g 0 = .ld (.mem 0) (.x 6) 8 → s'.g 8 = .and (.ld (.mem 0) (.x 6) 8) (.k 0xFFFFFFFFFFFFFFF0) →
        (s'.g 9).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = rgn M → Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 2 = R 2 ∧ R' 6 = UInt64.ofNat x ∧ R' 0 = read64 M (UInt64.ofNat x) ∧
          Pt A sp 8 z (if Fw G (R 13) (read64 M (UInt64.ofNat x)) then 1524 else 1370) M R' [v, r0, r1, r2, r3] m') m' := by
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
    obtain ⟨o2, g⟩ := hx.gat (ρ := Vl.at A sp M R [v, r0, r1, r2, r3] m) rfl (H.gs hz)
    have g2 : (Ex.ld (.mem 0) (.k 0x10000F08) 8).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = read64 M 268439304 := by rw [Ex.w_ld]; exact readZ_8 _ _
    have g3 : pcE.w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = 0x10000F08 → (Ex.ld (.mem 0) pcE 8).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = read64 M 268439304 := fun e => by rw [Ex.w_ld, e]; exact readZ_8 _ _
    by_cases hr : read64 M 268439304 = 0
    · have rr : rgn M = 0x10000040 := ite_eq_left hr
      rcases g with g | ⟨g, o4, g'⟩
      · exact (seg0 chA2 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem hw15 (al_mem o2 (al_mem (q_eq g rfl true (t1 rfl)) (al_mem o3 (al_mem (q_eq (g2.trans hr) rfl true (t1 rfl)) nofun))))))).trans fun m' h =>
          fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rr.symm
      · exact (seg0 chA4 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem hw15 (al_mem o2 (al_mem (q_eq rfl rfl false (f1 g)) (al_mem o4 (al_mem (fun i hi => by rw [g']; exact o3 i hi) (al_mem (q_eq ((g3 g').trans hr) rfl true (t1 rfl)) nofun)))))))).trans fun m' h =>
          fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rr.symm
    · have rr : rgn M = read64 M 268439304 := ite_eq_right hr
      rcases g with g | ⟨g, o4, g'⟩
      · exact (seg0 chA1 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem hw15 (al_mem o2 (al_mem (q_eq g rfl true (t1 rfl)) (al_mem o3 (al_mem (q_eq g2 rfl false (f1 hr)) nofun))))))).trans fun m' h =>
          fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (g2.trans rr.symm)
      · exact (seg0 chA3 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem hw15 (al_mem o2 (al_mem (q_eq rfl rfl false (f1 g)) (al_mem o4 (al_mem (fun i hi => by rw [g']; exact o3 i hi) (al_mem (q_eq (g3 g') rfl false (f1 hr)) nofun)))))))).trans fun m' h =>
          fin h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ((g3 g').trans rr.symm)


/-- **The copies along a list**: memory `M`, whose last copy, a cons, ends at `p`, becomes `M'`, with copies up to `p'`. -/
inductive Chn (G : Geo) : (Nat → UInt8) → Nat → (Nat → UInt8) → Nat → Prop
  | stop {M p} : Chn G M p M p
  | next {M p M' p' x} : Isp G M (read64 M (UInt64.ofNat (p - 8))) x true → ¬ Fw G (UInt64.ofNat p) (read64 M (UInt64.ofNat x)) → Plc G x p 16 →
      Chn G (write64 (cpM true M x p 16) (UInt64.ofNat (p - 8)) (UInt64.ofNat (p + 1))) (p + 16) M' p' → Chn G M p M' p'

/-- What must be so all along, `K` of memory and the end of the copies: a cons's copy is the last, and there is room for the next. -/
structure Chk (G : Geo) (K : (Nat → UInt8) → Nat → Prop) : Prop where
  at_ : ∀ {M p}, K M p → G.ts + 16 ≤ p ∧ p ≤ G.te
  nx : ∀ {M p x}, K M p → G.toBm.At M → Isp G M (read64 M (UInt64.ofNat (p - 8))) x true → ¬ Fw G (UInt64.ofNat p) (read64 M (UInt64.ofNat x)) →
    Plc G x p 16 ∧ K (write64 (cpM true M x p 16) (UInt64.ofNat (p - 8)) (UInt64.ofNat (p + 1))) (p + 16)

omit [Gca] [Oth] in
theorem wr_comm {M : Nat → UInt8} {a b : Nat} {v w : UInt64} (ha : a + 8 ≤ 2 ^ 64) (hb : b + 8 ≤ 2 ^ 64) (h : a + 8 ≤ b ∨ b + 8 ≤ a) :
    write64 (write64 M (UInt64.ofNat a) v) (UInt64.ofNat b) w = write64 (write64 M (UInt64.ofNat b) w) (UInt64.ofNat a) v := by
  funext x
  simp only [write64]
  by_cases h1 : (UInt64.ofNat x - UInt64.ofNat b).toNat < 8 ∧ x < 2 ^ 64
  · by_cases h2 : (UInt64.ofNat x - UInt64.ofNat a).toNat < 8 ∧ x < 2 ^ 64
    · exfalso
      have d1 := h1.1; have d2 := h2.1
      rw [dist h1.2 (by omega)] at d1 d2
      split at d1 <;> split at d2 <;> omega
    · rw [if_pos h1, if_neg h2, if_pos h1]
  · rw [if_neg h1, if_neg h1]

/-- The word before the end of the copies. -/
theorem last_ {p : Nat} (h : 8 ≤ p) : UInt64.ofNat p + 18446744073709551608 = UInt64.ofNat (p - 8) := by
  rw [show UInt64.ofNat p + 18446744073709551608 = UInt64.ofNat p - UInt64.ofNat 8 from by rw [UInt64.sub_eq_add_neg]; rfl]
  exact (UInt64.ofNat_sub h).symm

/-- The CDR of the last copy, if it is a cons's pointer into the space that is left. -/
theorem ch_ptr (hx : Cpx code base A G sp 8 M R) (H : Pt A sp 8 z 1057 M R [v, r0, r1, r2, r3] m) {p : Nat} (hp : R 13 = UInt64.ofNat p) (h1 : G.ts + 16 ≤ p) (h2 : p ≤ G.te) :
    Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ ((∃ x, read64 M (UInt64.ofNat (p - 8)) &&& 15 = UInt64.ofNat (tg true) ∧ read64 M (UInt64.ofNat (p - 8)) &&& 0xFFFFFFFFFFFFFFF0 = UInt64.ofNat x ∧ x < 2 ^ 64 ∧
      G.lo ≤ x ∧ x < G.hi ∧ R' 6 = UInt64.ofNat x ∧ Pt A sp 8 z 1109 M R' [v, r0, r1, r2, r3] m') ∨ Pt A sp 8 z 1524 M R' [v, r0, r1, r2, r3] m')) m := by
  have hH : ∀ i, i < 8 → G.H (p - 8 + i) := fun i hi => .inr (.inl ⟨by omega, by omega⟩)
  have eA : (Ex.add (.x 13) (.k 18446744073709551608)).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = UInt64.ofNat (p - 8) := by
    show R 13 + 18446744073709551608 = _
    rw [hp]; exact last_ (by omega)
  have o1 : (Cn.off (.add (.x 13) (.k 18446744073709551608)) 8).holds (Vl.at A sp M R [v, r0, r1, r2, r3] m) sp 8 := fun i hi => by rw [eA]; exact (hx.offH hH i hi).r
  generalize hw : read64 M (UInt64.ofNat (p - 8)) = w
  have lw : (Ex.ld (.mem 0) (.add (.x 13) (.k 18446744073709551608)) 8).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = w := by
    rw [Ex.w_ld, eA]; exact (readZ_8 _ _).trans hw
  have l15 : (Ex.and (.ld (.mem 0) (.add (.x 13) (.k 18446744073709551608)) 8) (.k 15)).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = w &&& 15 := congrArg (· &&& (15 : UInt64)) lw
  have l16 : (Ex.and (.ld (.mem 0) (.add (.x 13) (.k 18446744073709551608)) 8) (.k 18446744073709551600)).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = w &&& 0xFFFFFFFFFFFFFFF0 :=
    congrArg (· &&& (0xFFFFFFFFFFFFFFF0 : UInt64)) lw
  have l3 : (Ex.x 3).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = UInt64.ofNat G.lo := hx.lo
  have l1 : (Ex.x 1).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = UInt64.ofNat G.hi := hx.hi
  obtain ⟨blo, bhi, -, -⟩ := hx.ok.lim
  by_cases c0 : w &&& 15 = 1
  · by_cases c1 : w &&& 0xFFFFFFFFFFFFFFF0 < UInt64.ofNat G.lo
    · refine (seg0 chP1 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_eq l15 rfl _ (t1 c0)) (al_mem (q_lt l16 l3 _ (t1 c1)) nofun)))).mono fun _ h => ⟨_, ?_, ?_, .inr h⟩
      · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · rfl
    · by_cases c2 : w &&& 0xFFFFFFFFFFFFFFF0 < UInt64.ofNat G.hi
      · refine (seg0 chPG hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_eq l15 rfl _ (t1 c0)) (al_mem (q_lt l16 l3 _ (f1 c1)) (al_mem (q_lt l16 l1 _ (t1 c2)) nofun))))).mono fun _ h =>
          ⟨_, ?_, ?_, .inl ⟨(w &&& 0xFFFFFFFFFFFFFFF0).toNat, c0, UInt64.ofNat_toNat.symm, toNat_lt64 _, ?_, ?_, ?_, h⟩⟩
        · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rfl
        · rw [UInt64.lt_iff_toNat_lt, on blo] at c1; omega
        · rw [UInt64.lt_iff_toNat_lt, on bhi] at c2; exact c2
        · exact l16.trans UInt64.ofNat_toNat.symm
      · refine (seg0 chP2 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_eq l15 rfl _ (t1 c0)) (al_mem (q_lt l16 l3 _ (f1 c1)) (al_mem (q_lt l16 l1 _ (f1 c2)) nofun))))).mono fun _ h => ⟨_, ?_, ?_, .inr h⟩
        · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rfl
  · refine (seg0 chP0 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem (q_eq l15 rfl _ (f1 c0)) nofun))).mono fun _ h => ⟨_, ?_, ?_, .inr h⟩
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl

/-- The marks: a cons starts there. -/
theorem ch_bits (hx : Cpx code base A G sp 8 M R) (H : Pt A sp 8 z 1109 M R [v, r0, r1, r2, r3] m) {x : Nat} (h0 : R 6 = UInt64.ofNat x) (hF : G.F x) :
    Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ ((bitAt M G.b G.pb x = true ∧ bitAt M G.c G.pb x = true ∧ R' 6 = R 6 ∧ Pt A sp 8 z 1198 M R' [v, r0, r1, r2, r3] m') ∨
      Pt A sp 8 z 1524 M R' [v, r0, r1, r2, r3] m')) m := by
  have ho := hx.ok
  have cx := ho.cov x (hF.elim .inl fun q => .inr (.inr q))
  have hA := hx.mem.bm
  obtain ⟨wa, ea, wa1, wa2, -, -⟩ := bw_ok hA ho false cx.1 cx.2
  obtain ⟨wb, eb, wb1, wb2, -, -⟩ := bw_ok hA ho true cx.1 cx.2
  have hg : (granule M (UInt64.ofNat x)).toNat < 2 ^ 63 := by rw [granule_eq hA ho.bm cx.1 cx.2]; have := ho.bm.pe; unfold gr; omega
  have eg : (Ex.shr (.sub (.x 6) (.ld (.mem 0) (.k 268439040) 8)) 4).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = granule M (UInt64.ofNat x) := by
    show (R 6 - readZ M _ 8) >>> 4 = _; rw [readZ_8, h0]; rfl
  have Ea : (Ex.add (.ld (.mem 0) (.k 268439064) 8) (.shl (.sar (Ex.shr (.sub (.x 6) (.ld (.mem 0) (.k 268439040) 8)) 4) 6) 3)).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = UInt64.ofNat wa := by
    rw [← ea, Ex.w_add, Ex.w_shl, Ex.w_sar, eg]
    show readZ M _ 8 + (Sh.val .sar _ 6) <<< 3 = _
    rw [readZ_8, sar6 hg]; unfold bitWord; rw [ite_eq_right (by decide), UInt64.add_zero]; rfl
  have Eb : (Ex.add (.add (.ld (.mem 0) (.k 268439064) 8) (.ld (.mem 0) (.k 268439448) 8)) (.shl (.sar (Ex.shr (.sub (.x 6) (.ld (.mem 0) (.k 268439040) 8)) 4) 6) 3)).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = UInt64.ofNat wb := by
    rw [← eb, Ex.w_add, Ex.w_shl, Ex.w_sar, eg]
    show readZ M _ 8 + readZ M _ 8 + (Sh.val .sar _ 6) <<< 3 = _
    rw [readZ_8, readZ_8, sar6 hg]; unfold bitWord; rw [ite_eq_left rfl]; rfl
  have Qa : ∀ b, bitAt M G.b G.pb x = b → (Cn.q (.bit (.ld (.mem 0) (Ex.add (.ld (.mem 0) (.k 268439064) 8) (.shl (.sar (Ex.shr (.sub (.x 6) (.ld (.mem 0) (.k 268439040) 8)) 4) 6) 3)) 8) (Ex.shr (.sub (.x 6) (.ld (.mem 0) (.k 268439040) 8)) 4)) b).holds (Vl.at A sp M R [v, r0, r1, r2, r3] m) sp 8 := fun b h => by
    show ((readZ M ((Ex.add (.ld (.mem 0) (.k 268439064) 8) (.shl (.sar (Ex.shr (.sub (.x 6) (.ld (.mem 0) (.k 268439040) 8)) 4) 6) 3)).w (Vl.at A sp M R [v, r0, r1, r2, r3] m)) 8 >>> ((Ex.shr (.sub (.x 6) (.ld (.mem 0) (.k 268439040) 8)) 4).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) &&& 63)) &&& 1 == 1) = b
    rw [Ea, eg, readZ_8, ← ea, bit_read hA ho.bm false cx.1 cx.2]; exact h
  have Qb : ∀ b, bitAt M G.c G.pb x = b → (Cn.q (.bit (.ld (.mem 0) (Ex.add (.add (.ld (.mem 0) (.k 268439064) 8) (.ld (.mem 0) (.k 268439448) 8)) (.shl (.sar (Ex.shr (.sub (.x 6) (.ld (.mem 0) (.k 268439040) 8)) 4) 6) 3)) 8) (Ex.shr (.sub (.x 6) (.ld (.mem 0) (.k 268439040) 8)) 4)) b).holds (Vl.at A sp M R [v, r0, r1, r2, r3] m) sp 8 := fun b h => by
    show ((readZ M ((Ex.add (.add (.ld (.mem 0) (.k 268439064) 8) (.ld (.mem 0) (.k 268439448) 8)) (.shl (.sar (Ex.shr (.sub (.x 6) (.ld (.mem 0) (.k 268439040) 8)) 4) 6) 3)).w (Vl.at A sp M R [v, r0, r1, r2, r3] m)) 8 >>> ((Ex.shr (.sub (.x 6) (.ld (.mem 0) (.k 268439040) 8)) 4).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) &&& 63)) &&& 1 == 1) = b
    rw [Eb, eg, readZ_8, ← eb, bit_read hA ho.bm true cx.1 cx.2]; exact h
  have o1 : (Cn.off (.k 268439040) 8).holds (Vl.at A sp M R [v, r0, r1, r2, r3] m) sp 8 := hx.offLow (a := 268439040) (by decide) (by decide)
  have o2 : (Cn.off (.k 268439064) 8).holds (Vl.at A sp M R [v, r0, r1, r2, r3] m) sp 8 := hx.offLow (a := 268439064) (by decide) (by decide)
  have o3 : (Cn.off (.k 268439448) 8).holds (Vl.at A sp M R [v, r0, r1, r2, r3] m) sp 8 := hx.offLow (a := 268439448) (by decide) (by decide)
  have oa := c_off (sp := sp) (cap := 8) (n := 8) Ea (by omega) fun i hi => (hx.stk.bmW (wa2 i hi)).r
  have ob := c_off (sp := sp) (cap := 8) (n := 8) Eb (by omega) fun i hi => (hx.stk.bmW (wb2 i hi)).r
  cases s1 : bitAt M G.b G.pb x with
  | false =>
    refine (seg0 chS hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem o2 (al_mem oa (al_mem (Qa _ s1) nofun))))).mono fun _ h => ⟨_, ?_, ?_, .inr h⟩
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | true =>
    cases s2 : bitAt M G.c G.pb x with
    | false =>
      refine (seg0 chK hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem o2 (al_mem oa (al_mem (Qa _ s1) (al_mem o1 (al_mem o2 (al_mem o3 (al_mem ob (al_mem (Qb _ s2) nofun)))))))))).mono fun _ h => ⟨_, ?_, ?_, .inr h⟩
      · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · rfl
    | true =>
      refine (seg0 chG hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem o2 (al_mem oa (al_mem (Qa _ s1) (al_mem o1 (al_mem o2 (al_mem o3 (al_mem ob (al_mem (Qb _ s2) nofun)))))))))).mono fun _ h => ⟨_, ?_, ?_, .inl ⟨rfl, rfl, ?_, h⟩⟩
      · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · rfl
      · rfl

/-- The next copy, behind the last, whose CDR is set. -/
theorem ch_copy (hx : Cpx code base A G sp 8 M R) (H : Pt A sp 8 z 1370 M R [v, r0, r1, r2, r3] m) {x p : Nat} (h : Plc G x p 16) (hp : R 13 = UInt64.ofNat p) (h1 : G.ts + 16 ≤ p) (h6 : R 6 = UInt64.ofNat x)
    (h0 : R 0 = read64 M (UInt64.ofNat x)) :
    Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = UInt64.ofNat (p + 16) ∧
      Pt A sp 8 z 1057 (write64 (cpM true M x p 16) (UInt64.ofNat (p - 8)) (UInt64.ofNat (p + 1))) R' [v, r0, r1, r2, r3] m') m := by
  have ho := hx.ok
  have ⟨tx, tp⟩ := h.top ho
  have ap := h.apart ho
  have cp := ho.cov _ (h.pH 0 (by decide)); rw [Nat.add_zero] at cp
  obtain ⟨wa, ea, wa1, wa2, wa3, wa4⟩ := bw_ok hx.mem.bm ho false cp.1 cp.2
  obtain ⟨wb, eb, wb1, wb2, wb3, wb4⟩ := bw_ok hx.mem.bm ho true cp.1 cp.2
  have dj := ho.bm.dj
  have wab : wa + 8 ≤ wb ∨ wb + 8 ≤ wa := by simp only [Bm.base] at wa3 wa4 wb3 wb4; simp at wa3 wa4 wb3 wb4; omega
  have hq : ∀ i, i < 8 → G.H (p - 8 + i) := fun i hi => .inr (.inl ⟨by omega, by have := h.dst; omega⟩)
  have lx : ∀ i, i < 16 → Ofw sp 8 (x + i) := fun i hi => hx.stk.heapW (h.xH i hi)
  have lp : ∀ i, i < 16 → Ofw sp 8 (p + i) := fun i hi => hx.stk.heapW (h.pH i hi)
  have la : ∀ i, i < 8 → Ofw sp 8 (wa + i) := fun i hi => hx.stk.bmW (wa2 i hi)
  have lb : ∀ i, i < 8 → Ofw sp 8 (wb + i) := fun i hi => hx.stk.bmW (wb2 i hi)
  have ll : ∀ a, 0x10000000 ≤ a → a + 8 ≤ 0x10001000 → ∀ i, i < 8 → Ofr sp 8 (a + i) := fun a h1 h2 i hi => hx.stk.lowR ⟨by omega, by omega⟩
  -- a word of low memory and a word of a bitmap, or of the heap
  have lw : ∀ a w, 0x10000000 ≤ a → a + 8 ≤ 0x10001000 → (∀ i, i < 8 → G.In (w + i)) → a + 8 ≤ w ∨ w + 8 ≤ a := fun a w h1 h2 h3 => by
    have q0 := ho.low _ (h3 0 (by decide)); have q7 := ho.low _ (h3 7 (by decide)); unfold Low at q0 q7; omega
  have lh : ∀ a w, 0x10000000 ≤ a → a + 8 ≤ 0x10001000 → (∀ i, i < 8 → G.H (w + i)) → a + 8 ≤ w ∨ w + 8 ≤ a := fun a w h1 h2 h3 => by
    have q0 := (ho.heap _ (h3 0 (by decide))).1; have q7 := (ho.heap _ (h3 7 (by decide))).1; unfold Low at q0 q7; omega
  have xw : ∀ a w, (∀ i, i < 8 → G.H (a + i)) → (∀ i, i < 8 → G.In (w + i)) → a + 8 ≤ w ∨ w + 8 ≤ a := fun a w h1 h2 => by
    apply Classical.byContradiction; intro q
    by_cases c : a ≤ w
    · have := (ho.heap _ (h1 (w - a) (by omega))).2; rw [show a + (w - a) = w + 0 by omega] at this; exact this (h2 0 (by decide))
    · have := (ho.heap _ (h1 0 (by decide))).2; rw [show a + 0 = w + (a - w) by omega] at this; exact this (h2 _ (by omega))
  have pH0 : ∀ i, i < 8 → G.H (p + i) := fun i hi => h.pH i (by omega)
  have pH8 : ∀ i, i < 8 → G.H (p + 8 + i) := fun i hi => by rw [Nat.add_assoc]; exact h.pH _ (by omega)
  have Ea : (Ex.add (.ld (.mem 0) (.k 268439064) 8) (.shl (.shr (.shr (.sub (.x 13) (.ld (.mem 0) (.k 268439040) 8)) 4) 6) 3)).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = UInt64.ofNat wa := by
    rw [← ea]; show readZ M _ 8 + ((R 13 - readZ M _ 8) >>> 4 >>> 6) <<< 3 = _
    rw [readZ_8, readZ_8, hp]; unfold bitWord granule; rw [ite_eq_right (by decide), UInt64.add_zero]; rfl
  have Eb : (Ex.add (.add (.ld (.mem 0) (.k 268439064) 8) (.ld (.mem 0) (.k 268439448) 8)) (.shl (.shr (.shr (.sub (.x 13) (.ld (.mem 0) (.k 268439040) 8)) 4) 6) 3)).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = UInt64.ofNat wb := by
    rw [← eb]; show readZ M _ 8 + readZ M _ 8 + ((R 13 - readZ M _ 8) >>> 4 >>> 6) <<< 3 = _
    rw [readZ_8, readZ_8, readZ_8, hp]; unfold bitWord granule; rw [ite_eq_left rfl]; rfl
  have E6 : (Ex.x 6).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = UInt64.ofNat x := h6
  have E9 : (Ex.x 13).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = UInt64.ofNat p := hp
  have E68 : (Ex.add (.x 6) (.k 8)).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = UInt64.ofNat (x + 8) := by rw [UInt64.ofNat_add, ← h6]; rfl
  have E98 : (Ex.add (.x 13) (.k 8)).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = UInt64.ofNat (p + 8) := by rw [UInt64.ofNat_add, ← hp]; rfl
  have EP : (Ex.add (.x 13) (.k 18446744073709551608)).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = UInt64.ofNat (p - 8) := by
    show R 13 + 18446744073709551608 = _
    rw [hp]; exact last_ (by omega)
  have ek : ∀ a : Nat, (Ex.k (UInt64.ofNat a)).w (Vl.at A sp M R [v, r0, r1, r2, r3] m) = UInt64.ofNat a := fun _ => rfl
  have ol := fun (a : Nat) (h1 : 0x10000000 ≤ a) (h2 : a + 8 ≤ 0x10001000) => c_off (sp := sp) (cap := 8) (n := 8) (ek a) (by omega) (ll a h1 h2)
  have qa := c_offw (sp := sp) (cap := 8) (n := 8) Ea (by omega) la
  have qb := c_offw (sp := sp) (cap := 8) (n := 8) Eb (by omega) lb
  have qx := c_offw (sp := sp) (cap := 8) (n := 8) E6 (by omega) fun i hi => lx i (by omega)
  have qx8 := c_offw (sp := sp) (cap := 8) (n := 8) E68 (by omega) fun i hi => by rw [Nat.add_assoc]; exact lx _ (by omega)
  have qp := c_offw (sp := sp) (cap := 8) (n := 8) E9 (by omega) fun i hi => lp i (by omega)
  have qp8 := c_offw (sp := sp) (cap := 8) (n := 8) E98 (by omega) fun i hi => by rw [Nat.add_assoc]; exact lp _ (by omega)
  have ql := c_offw (sp := sp) (cap := 8) (n := 8) EP (by omega) fun i hi => hx.stk.heapW (hq i hi)
  have da := fun (a : Nat) (h1 : 0x10000000 ≤ a) (h2 : a + 8 ≤ 0x10001000) => c_dj (sp := sp) (cap := 8) (n := 8) (k := 8) (ek a) Ea (by omega) (by omega) (lw _ _ h1 h2 wa2)
  have dp := fun (a : Nat) (h1 : 0x10000000 ≤ a) (h2 : a + 8 ≤ 0x10001000) => c_dj (sp := sp) (cap := 8) (n := 8) (k := 8) (ek a) E9 (by omega) (by omega) (lh _ _ h1 h2 pH0)
  have dp8 := fun (a : Nat) (h1 : 0x10000000 ≤ a) (h2 : a + 8 ≤ 0x10001000) => c_dj (sp := sp) (cap := 8) (n := 8) (k := 8) (ek a) E98 (by omega) (by omega) (lh _ _ h1 h2 pH8)
  have ap0 := xw p wa pH0 wa2; have ap8 := xw (p + 8) wa pH8 wa2
  have bp0 := xw p wb pH0 wb2; have bp8 := xw (p + 8) wb pH8 wb2
  have d1 := c_dj (sp := sp) (cap := 8) (n := 8) (k := 8) E68 E9 (by omega) (by omega) (by omega)
  have d2 := c_dj (sp := sp) (cap := 8) (n := 8) (k := 8) Ea E98 (by omega) (by omega) (by omega)
  have d3 := c_dj (sp := sp) (cap := 8) (n := 8) (k := 8) Ea E9 (by omega) (by omega) (by omega)
  have d4 := c_dj (sp := sp) (cap := 8) (n := 8) (k := 8) Eb Ea (by omega) (by omega) (by omega)
  have d5 := c_dj (sp := sp) (cap := 8) (n := 8) (k := 8) Eb E98 (by omega) (by omega) (by omega)
  have d6 := c_dj (sp := sp) (cap := 8) (n := 8) (k := 8) Eb E9 (by omega) (by omega) (by omega)
  have b1 := ol 268439040 (by decide) (by decide); have b2 := ol 268439064 (by decide) (by decide); have b3 := ol 268439448 (by decide) (by decide)
  refine (seg0 chC hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem qp (al_mem (rW qx8) (al_mem d1 (al_mem qp8
    (al_mem b1 (al_mem (dp8 _ (by decide) (by decide)) (al_mem (dp _ (by decide) (by decide)) (al_mem b2 (al_mem (dp8 _ (by decide) (by decide)) (al_mem (dp _ (by decide) (by decide))
    (al_mem (rW qa) (al_mem d2 (al_mem d3 (al_mem qa
    (al_mem b1 (al_mem (da _ (by decide) (by decide)) (al_mem (dp8 _ (by decide) (by decide)) (al_mem (dp _ (by decide) (by decide))
    (al_mem b2 (al_mem (da _ (by decide) (by decide)) (al_mem (dp8 _ (by decide) (by decide)) (al_mem (dp _ (by decide) (by decide))
    (al_mem b3 (al_mem (da _ (by decide) (by decide)) (al_mem (dp8 _ (by decide) (by decide)) (al_mem (dp _ (by decide) (by decide))
    (al_mem (rW qb) (al_mem d4 (al_mem d5 (al_mem d6 (al_mem qb (al_mem qx (al_mem ql nofun)))))))))))))))))))))))))))))))))).mono
    fun m' h' => ⟨_, ?_, ?_, h'.of ?_⟩
  · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · show R 13 + 16 = _
    rw [hp, UInt64.ofNat_add]; rfl
  · rw [cpM_cons hx.mem.bm ho h]
    show writeN (writeN (writeN (writeN (writeN (writeN M (R 13) (R 0) 8) (R 13 + 8) (readZ M (R 6 + 8) 8) 8)
      (readZ M 268439064 8 + (((R 13 - readZ M 268439040 8) >>> 4) >>> 6) <<< 3) (readZ M (readZ M 268439064 8 + (((R 13 - readZ M 268439040 8) >>> 4) >>> 6) <<< 3) 8 ||| (1 : UInt64) <<< (((R 13 - readZ M 268439040 8) >>> 4) &&& 63)) 8)
      (readZ M 268439064 8 + readZ M 268439448 8 + (((R 13 - readZ M 268439040 8) >>> 4) >>> 6) <<< 3) (readZ M (readZ M 268439064 8 + readZ M 268439448 8 + (((R 13 - readZ M 268439040 8) >>> 4) >>> 6) <<< 3) 8 ||| (1 : UInt64) <<< (((R 13 - readZ M 268439040 8) >>> 4) &&& 63)) 8)
      (R 6) (R 13 ||| 15) 8) (R 13 + 18446744073709551608) (R 13 ||| 1) 8 = _
    rw [show readZ M 268439064 8 + (((R 13 - readZ M 268439040 8) >>> 4) >>> 6) <<< 3 = UInt64.ofNat wa from Ea,
      show readZ M 268439064 8 + readZ M 268439448 8 + (((R 13 - readZ M 268439040 8) >>> 4) >>> 6) <<< 3 = UInt64.ofNat wb from Eb, show R 6 + 8 = _ from E68, show R 13 + 8 = _ from E98,
      show R 13 + 18446744073709551608 = _ from EP, hp, h6, h0, show UInt64.ofNat p ||| 15 = _ from tag_or (t := 15) h.p16 (by decide) (by omega), show UInt64.ofNat p ||| 1 = _ from tag_or (t := 1) h.p16 (by decide) (by omega)]
    rw [readZ_8, readZ_8, readZ_8, readZ_8, marked_cons hx.mem.bm ho cp.1 cp.2 ea eb wa1 wb1 wab, show (UInt64.ofNat p - read64 M 268439040) >>> 4 = granule M (UInt64.ofNat p) from rfl]
    simp only [writeN8]
    congr 2
    rw [wr_comm (a := p + 8) (b := wa) (by omega) (by omega) (by omega), wr_comm (a := p) (b := wa) (by omega) (by omega) (by omega),
      wr_comm (a := p + 8) (b := wb) (by omega) (by omega) (by omega), wr_comm (a := p) (b := wb) (by omega) (by omega) (by omega)]

/-- The next copy leaves the rest of memory alone. -/
theorem Ag.next (hA : G.toBm.At M) (ho : G.Ok) {x p : Nat} (h : Plc G x p 16) (h1 : G.ts + 16 ≤ p) (u : UInt64) : Ag G M (write64 (cpM true M x p 16) (UInt64.ofNat (p - 8)) u) := fun a l a1 a2 => by
  have ⟨_, tp⟩ := h.top ho
  have := h.dst
  rw [wr_other (by omega) l (by
    apply Classical.byContradiction; intro q
    exact a1 (.inr (.inl ⟨by omega, by omega⟩)))]
  exact (cpM_ok hA ho h true).ag h a l a1 a2

theorem Ag.tr {M' M'' : Nat → UInt8} (h : Ag G M M') (h' : Ag G M' M'') : Ag G M M'' := fun a h1 h2 h3 => (h' a h1 h2 h3).trans (h a h1 h2 h3)

/-- **Along the list**, from behind a cons's copy to the end of `copy_object`. -/
theorem ch_ok {K : (Nat → UInt8) → Nat → Prop} (hK : Chk G K) (hz : z.2.1 = G.gs) : ∀ (n : Nat) {p : Nat} {M : Nat → UInt8} {R : Nat → UInt64} {m : X}, G.te - p ≤ n → Cpx code base A G sp 8 M R → K M p → R 13 = UInt64.ofNat p →
    Pt A sp 8 z 1057 M R [v, r0, r1, r2, r3] m → Rch code base (fun m' => ∃ M' p' R', Chn G M p M' p' ∧ Cpx code base A G sp 8 M' R' ∧ Kp R R' ∧ R' 13 = UInt64.ofNat p' ∧ R' 0 = v ∧ Pt A sp 8 z 1631 M' R' [r0, r1, r2, r3] m') m
  | n, p, M, R, m, hn, hx, hk, hp, H => by
    have ⟨h1, h2⟩ := hK.at_ hk
    -- out
    have out : ∀ {R1 : Nat → UInt64} {m1 : X}, Kp R R1 → R1 13 = R 13 → Pt A sp 8 z 1524 M R1 [v, r0, r1, r2, r3] m1 →
        Rch code base (fun m' => ∃ M' p' R', Chn G M p M' p' ∧ Cpx code base A G sp 8 M' R' ∧ Kp R R' ∧ R' 13 = UInt64.ofNat p' ∧ R' 0 = v ∧ Pt A sp 8 z 1631 M' R' [r0, r1, r2, r3] m') m1 := fun {R1 m1} k e H1 => by
      have hx1 := hx.kp k
      refine (seg0 chE hx.tab hx.stk.F rfl hx1.r12 hx1.r14 H1 nofun).mono fun m2 H2 => ?_
      refine ⟨M, p, _, .stop, hx1.kp ?_, k.trans ?_, ?_, ?_, H2⟩
      · exact .of hx1.r12 hx1.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · exact .of hx1.r12 hx1.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · exact e.trans hp
      · rfl
    refine (ch_ptr hx H hp h1 h2).trans fun m1 ⟨R1, k1, a13, h⟩ => ?_
    rcases h with ⟨x, tg_, ad, xl, x1, x2, a6, H1⟩ | H1
    case inr => exact out k1 a13 H1
    have hF : G.F x := .inl ⟨x1, x2⟩
    refine (ch_bits (hx.kp k1) H1 a6 hF).trans fun m2 ⟨R2, k2, b13, h⟩ => ?_
    have k2 := k1.trans k2
    have b13 := b13.trans a13
    rcases h with ⟨s1, s2, b6, H2⟩ | H2
    case inr => exact out k2 b13 H2
    have hI : Isp G M (read64 M (UInt64.ofNat (p - 8))) x true := ⟨tg_, ad, xl, hF, s1, s2⟩
    have al := hx.ok.al
    have x16 : x % 16 = 0 := by have := congrArg UInt64.toNat ad; rw [hi60, on xl] at this; omega
    have hH : ∀ i, i < 8 → G.H (x + i) := fun i hi => .inl ⟨by omega, by omega⟩
    refine (ch_first (hx.kp k2) hz hH (b6.trans a6) H2).trans fun m3 ⟨R3, k3, c13, _, c6, c0, H3⟩ => ?_
    have k3 := k2.trans k3
    have c13 := (c13.trans b13)
    rw [b13, hp] at H3
    by_cases hf : Fw G (UInt64.ofNat p) (read64 M (UInt64.ofNat x))
    · rw [ite_eq_left hf] at H3; exact out k3 c13 H3
    · rw [ite_eq_right hf] at H3
      obtain ⟨hP, hk'⟩ := hK.nx hk hx.mem.bm hI hf
      refine (ch_copy (hx.kp k3) H3 hP (c13.trans hp) h1 c6 c0).trans fun m4 ⟨R4, k4, d13, H4⟩ => ?_
      have k4 := k3.trans k4
      have ag := Ag.next hx.mem.bm hx.ok hP h1 (UInt64.ofNat (p + 1))
      have := hP.dst
      cases n with
      | zero => omega
      | succ n =>
        exact (ch_ok hK hz n (by omega) ((hx.mv ag).kp k4) hk' d13 H4).mono fun m5 ⟨M', p', R', c, hx', k', e1, e2, H'⟩ => ⟨M', p', R', .next hI hf hP c, hx', k4.trans k', e1, e2, H'⟩
end
end Mvmproof.Gcp
