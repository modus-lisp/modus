import Mvmproof.Proofs.CollObj
import Mvmproof.Proofs.Vec
import Mvmproof.Proofs.MulDiv

/-!
# `scan_word`

A word is taken for a pointer (`Isp`) if its tag is a cons's or an object's, its address is in the space being left or in the lock arena, an object starts there,
and the object is a cons exactly if the tag says so.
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

section
variable {code : List UInt8} {base A : Nat} {sp : UInt64} {M : Nat → UInt8} {R : Nat → UInt64} {r0 r1 r2 r3 : UInt64} {m : X} {z : Sgt} {G : Geo}

/-- At the way out: nothing written. -/
def Out (A : Nat) (sp : UInt64) (z : Sgt) (M : Nat → UInt8) (R : Nat → UInt64) (r0 r1 r2 : UInt64) (m' : X) : Prop :=
  ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 0 = r0 ∧ R' 2 = r1 ∧ Pt A sp 7 z 409 M R' [r2] m'

/-- Is the address where objects are taken from? -/
theorem sw_range (hx : Cpx code base A G sp 7 M R) (k : Bool) (H : Pt A sp 7 z (if k then 37 else 222) M R [r0, r1, r2] m) {x : Nat} (hx6 : R 6 &&& 0xFFFFFFFFFFFFFFF0 = UInt64.ofNat x) (hl : x < 2 ^ 64) :
    Rch code base (fun m' => (G.F x ∧ ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 6 = R 6 ∧ R' 0 = UInt64.ofNat x ∧ Pt A sp 7 z (if k then 118 else 303) M R' [r0, r1, r2] m') ∨
      (¬ G.F x ∧ Out A sp z M R r0 r1 r2 m')) m := by
  have ne := hx.ok.ne
  obtain ⟨blo, bhi, bla, blb⟩ := hx.ok.lim
  have lt2 : ∀ {b : Nat}, x < b → b < 2 ^ 64 → UInt64.ofNat x < UInt64.ofNat b := fun h h' => by rw [UInt64.lt_iff_toNat_lt, on hl, on h']; exact h
  have nlt2 : ∀ {b : Nat}, ¬ x < b → b < 2 ^ 64 → ¬ UInt64.ofNat x < UInt64.ofNat b := fun h h' => by rw [UInt64.lt_iff_toNat_lt, on hl, on h']; exact h
  have l3 : (Ex.x 3).w (Vl.at A sp M R [r0, r1, r2] m) = UInt64.ofNat G.lo := hx.lo
  have l1 : (Ex.x 1).w (Vl.at A sp M R [r0, r1, r2] m) = UInt64.ofNat G.hi := hx.hi
  have l6 : (Ex.and (.x 6) (.k 18446744073709551600)).w (Vl.at A sp M R [r0, r1, r2] m) = UInt64.ofNat x := hx6
  have lf : (Ex.ld (.mem 0) (.k 268439496) 8).w (Vl.at A sp M R [r0, r1, r2] m) = read64 M 268439496 := readZ_8 _ _
  have la' : ∀ {a : Nat}, read64 M (arW M) = UInt64.ofNat a → (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77952)) 8).w (Vl.at A sp M R [r0, r1, r2] m) = UInt64.ofNat a := fun h => by
    rw [← h]; show readZ M (readZ M 268438952 8 + 77952) 8 = _; rw [readZ_8, readZ_8]; rfl
  have lb' : ∀ {a : Nat}, read64 M (arW M + 8) = UInt64.ofNat a → (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77960)) 8).w (Vl.at A sp M R [r0, r1, r2] m) = UInt64.ofNat a := fun h => by
    rw [← h]; show readZ M (readZ M 268438952 8 + 77960) 8 = _; rw [readZ_8, readZ_8]; unfold arW; rw [UInt64.add_assoc]; rfl
  have o1 : (Cn.off (.k 268439496) 8).holds (Vl.at A sp M R [r0, r1, r2] m) sp 7 := hx.offLow (a := 268439496) (by decide) (by decide)
  have o2 : (Cn.off (.k 268438952) 8).holds (Vl.at A sp M R [r0, r1, r2] m) sp 7 := hx.offLow (a := 268438952) (by decide) (by decide)
  have o3 : (Cn.off (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77952)) 8).holds (Vl.at A sp M R [r0, r1, r2] m) sp 7 := fun i hi => by
    show Ofr sp 7 (readZ M 268438952 8 + 77952 + i.toUInt64).toNat
    rw [readZ_8]; exact hx.stk.arwR i (by omega)
  have o4 : (Cn.off (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77960)) 8).holds (Vl.at A sp M R [r0, r1, r2] m) sp 7 := fun i hi => by
    show Ofr sp 7 (readZ M 268438952 8 + 77960 + i.toUInt64).toNat
    have := hx.stk.arwR (8 + i) (by omega)
    rw [readZ_8]; unfold arW at this
    rw [show (8 + i).toUInt64 = UInt64.ofNat 8 + i.toUInt64 from UInt64.ofNat_add _ _, ← UInt64.add_assoc, UInt64.add_assoc (read64 M _)] at this
    exact this
  cases k with
  | true =>
    by_cases c1 : x < G.lo
    · have p1 := q_lt (sp := sp) (cap := 7) l6 l3 _ (t1 (lt2 c1 blo))
      by_cases c4 : read64 M 268439496 = 0
      · have ar := hx.mem.ar; rw [ite_eq_left (show read64 M 0x10000FC8 = 0 from c4)] at ar
        refine (seg0 swC3 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem o1 (al_mem (q_eq lf rfl _ (t1 c4)) nofun)))).mono fun _ h => .inr ⟨fun q => ?_, _, ?_, ?_, ?_, ?_, h⟩
        · rcases q with q | q <;> omega
        · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rfl
        · rfl
        · rfl
      · obtain ⟨a, b, bla, blb, ar1, ar2, ab⟩ := hx.mem.arE (show ¬ read64 M 0x10000FC8 = 0 from c4) ⟨bla, blb⟩
        have la : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77952)) 8).w (Vl.at A sp M R [r0, r1, r2] m) = UInt64.ofNat a := la' ar1
        have lb : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77960)) 8).w (Vl.at A sp M R [r0, r1, r2] m) = UInt64.ofNat b := lb' ar2
        by_cases c5 : x < a
        · refine (seg0 swC5 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem o1 (al_mem (q_eq lf rfl _ (f1 c4)) (al_mem o2 (al_mem o3 (al_mem (q_lt l6 la _ (t1 (lt2 c5 bla))) nofun))))))).mono fun _ h => .inr ⟨fun q => ?_, _, ?_, ?_, ?_, ?_, h⟩
          · rcases q with q | q <;> omega
          · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
          · rfl
          · rfl
          · rfl
        · by_cases c6 : x < b
          · refine (seg0 swC1 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem o1 (al_mem (q_eq lf rfl _ (f1 c4)) (al_mem o2 (al_mem o3 (al_mem (q_lt l6 la _ (f1 (nlt2 c5 bla))) (al_mem o4 (al_mem (q_lt l6 lb _ (t1 (lt2 c6 blb))) nofun))))))))).mono fun _ h => .inl ⟨.inr ⟨by omega, by omega⟩, _, ?_, ?_, ?_, ?_, h⟩
            · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
            · rfl
            · rfl
            · exact hx6
          · refine (seg0 swC6 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem o1 (al_mem (q_eq lf rfl _ (f1 c4)) (al_mem o2 (al_mem o3 (al_mem (q_lt l6 la _ (f1 (nlt2 c5 bla))) (al_mem o4 (al_mem (q_lt l6 lb _ (f1 (nlt2 c6 blb))) nofun))))))))).mono fun _ h => .inr ⟨fun q => ?_, _, ?_, ?_, ?_, ?_, h⟩
            · rcases q with q | q <;> omega
            · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
            · rfl
            · rfl
            · rfl
    · have p1 := q_lt (sp := sp) (cap := 7) l6 l3 _ (f1 (nlt2 c1 blo))
      by_cases c2 : x < G.hi
      · refine (seg0 swC0 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem (q_lt l6 l1 _ (t1 (lt2 c2 bhi))) nofun))).mono fun _ h => .inl ⟨.inl ⟨by omega, c2⟩, _, ?_, ?_, ?_, ?_, h⟩
        · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rfl
        · rfl
        · exact hx6
      · have p2 := q_lt (sp := sp) (cap := 7) l6 l1 _ (f1 (nlt2 c2 bhi))
        by_cases c4 : read64 M 268439496 = 0
        · have ar := hx.mem.ar; rw [ite_eq_left (show read64 M 0x10000FC8 = 0 from c4)] at ar
          refine (seg0 swC4 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem p2 (al_mem o1 (al_mem (q_eq lf rfl _ (t1 c4)) nofun))))).mono fun _ h => .inr ⟨fun q => ?_, _, ?_, ?_, ?_, ?_, h⟩
          · rcases q with q | q <;> omega
          · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
          · rfl
          · rfl
          · rfl
        · obtain ⟨a, b, bla, blb, ar1, ar2, ab⟩ := hx.mem.arE (show ¬ read64 M 0x10000FC8 = 0 from c4) ⟨bla, blb⟩
          have la : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77952)) 8).w (Vl.at A sp M R [r0, r1, r2] m) = UInt64.ofNat a := la' ar1
          have lb : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77960)) 8).w (Vl.at A sp M R [r0, r1, r2] m) = UInt64.ofNat b := lb' ar2
          by_cases c5 : x < a
          · refine (seg0 swC7 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem p2 (al_mem o1 (al_mem (q_eq lf rfl _ (f1 c4)) (al_mem o2 (al_mem o3 (al_mem (q_lt l6 la _ (t1 (lt2 c5 bla))) nofun)))))))).mono fun _ h => .inr ⟨fun q => ?_, _, ?_, ?_, ?_, ?_, h⟩
            · rcases q with q | q <;> omega
            · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
            · rfl
            · rfl
            · rfl
          · by_cases c6 : x < b
            · refine (seg0 swC2 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem p2 (al_mem o1 (al_mem (q_eq lf rfl _ (f1 c4)) (al_mem o2 (al_mem o3 (al_mem (q_lt l6 la _ (f1 (nlt2 c5 bla))) (al_mem o4 (al_mem (q_lt l6 lb _ (t1 (lt2 c6 blb))) nofun)))))))))).mono fun _ h => .inl ⟨.inr ⟨by omega, by omega⟩, _, ?_, ?_, ?_, ?_, h⟩
              · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
              · rfl
              · rfl
              · exact hx6
            · refine (seg0 swC8 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem p2 (al_mem o1 (al_mem (q_eq lf rfl _ (f1 c4)) (al_mem o2 (al_mem o3 (al_mem (q_lt l6 la _ (f1 (nlt2 c5 bla))) (al_mem o4 (al_mem (q_lt l6 lb _ (f1 (nlt2 c6 blb))) nofun)))))))))).mono fun _ h => .inr ⟨fun q => ?_, _, ?_, ?_, ?_, ?_, h⟩
              · rcases q with q | q <;> omega
              · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
              · rfl
              · rfl
              · rfl
  | false =>
    by_cases c1 : x < G.lo
    · have p1 := q_lt (sp := sp) (cap := 7) l6 l3 _ (t1 (lt2 c1 blo))
      by_cases c4 : read64 M 268439496 = 0
      · have ar := hx.mem.ar; rw [ite_eq_left (show read64 M 0x10000FC8 = 0 from c4)] at ar
        refine (seg0 swO3 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem o1 (al_mem (q_eq lf rfl _ (t1 c4)) nofun)))).mono fun _ h => .inr ⟨fun q => ?_, _, ?_, ?_, ?_, ?_, h⟩
        · rcases q with q | q <;> omega
        · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rfl
        · rfl
        · rfl
      · obtain ⟨a, b, bla, blb, ar1, ar2, ab⟩ := hx.mem.arE (show ¬ read64 M 0x10000FC8 = 0 from c4) ⟨bla, blb⟩
        have la : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77952)) 8).w (Vl.at A sp M R [r0, r1, r2] m) = UInt64.ofNat a := la' ar1
        have lb : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77960)) 8).w (Vl.at A sp M R [r0, r1, r2] m) = UInt64.ofNat b := lb' ar2
        by_cases c5 : x < a
        · refine (seg0 swO5 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem o1 (al_mem (q_eq lf rfl _ (f1 c4)) (al_mem o2 (al_mem o3 (al_mem (q_lt l6 la _ (t1 (lt2 c5 bla))) nofun))))))).mono fun _ h => .inr ⟨fun q => ?_, _, ?_, ?_, ?_, ?_, h⟩
          · rcases q with q | q <;> omega
          · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
          · rfl
          · rfl
          · rfl
        · by_cases c6 : x < b
          · refine (seg0 swO1 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem o1 (al_mem (q_eq lf rfl _ (f1 c4)) (al_mem o2 (al_mem o3 (al_mem (q_lt l6 la _ (f1 (nlt2 c5 bla))) (al_mem o4 (al_mem (q_lt l6 lb _ (t1 (lt2 c6 blb))) nofun))))))))).mono fun _ h => .inl ⟨.inr ⟨by omega, by omega⟩, _, ?_, ?_, ?_, ?_, h⟩
            · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
            · rfl
            · rfl
            · exact hx6
          · refine (seg0 swO6 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem o1 (al_mem (q_eq lf rfl _ (f1 c4)) (al_mem o2 (al_mem o3 (al_mem (q_lt l6 la _ (f1 (nlt2 c5 bla))) (al_mem o4 (al_mem (q_lt l6 lb _ (f1 (nlt2 c6 blb))) nofun))))))))).mono fun _ h => .inr ⟨fun q => ?_, _, ?_, ?_, ?_, ?_, h⟩
            · rcases q with q | q <;> omega
            · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
            · rfl
            · rfl
            · rfl
    · have p1 := q_lt (sp := sp) (cap := 7) l6 l3 _ (f1 (nlt2 c1 blo))
      by_cases c2 : x < G.hi
      · refine (seg0 swO0 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem (q_lt l6 l1 _ (t1 (lt2 c2 bhi))) nofun))).mono fun _ h => .inl ⟨.inl ⟨by omega, c2⟩, _, ?_, ?_, ?_, ?_, h⟩
        · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rfl
        · rfl
        · exact hx6
      · have p2 := q_lt (sp := sp) (cap := 7) l6 l1 _ (f1 (nlt2 c2 bhi))
        by_cases c4 : read64 M 268439496 = 0
        · have ar := hx.mem.ar; rw [ite_eq_left (show read64 M 0x10000FC8 = 0 from c4)] at ar
          refine (seg0 swO4 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem p2 (al_mem o1 (al_mem (q_eq lf rfl _ (t1 c4)) nofun))))).mono fun _ h => .inr ⟨fun q => ?_, _, ?_, ?_, ?_, ?_, h⟩
          · rcases q with q | q <;> omega
          · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
          · rfl
          · rfl
          · rfl
        · obtain ⟨a, b, bla, blb, ar1, ar2, ab⟩ := hx.mem.arE (show ¬ read64 M 0x10000FC8 = 0 from c4) ⟨bla, blb⟩
          have la : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77952)) 8).w (Vl.at A sp M R [r0, r1, r2] m) = UInt64.ofNat a := la' ar1
          have lb : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77960)) 8).w (Vl.at A sp M R [r0, r1, r2] m) = UInt64.ofNat b := lb' ar2
          by_cases c5 : x < a
          · refine (seg0 swO7 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem p2 (al_mem o1 (al_mem (q_eq lf rfl _ (f1 c4)) (al_mem o2 (al_mem o3 (al_mem (q_lt l6 la _ (t1 (lt2 c5 bla))) nofun)))))))).mono fun _ h => .inr ⟨fun q => ?_, _, ?_, ?_, ?_, ?_, h⟩
            · rcases q with q | q <;> omega
            · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
            · rfl
            · rfl
            · rfl
          · by_cases c6 : x < b
            · refine (seg0 swO2 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem p2 (al_mem o1 (al_mem (q_eq lf rfl _ (f1 c4)) (al_mem o2 (al_mem o3 (al_mem (q_lt l6 la _ (f1 (nlt2 c5 bla))) (al_mem o4 (al_mem (q_lt l6 lb _ (t1 (lt2 c6 blb))) nofun)))))))))).mono fun _ h => .inl ⟨.inr ⟨by omega, by omega⟩, _, ?_, ?_, ?_, ?_, h⟩
              · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
              · rfl
              · rfl
              · exact hx6
            · refine (seg0 swO8 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem p1 (al_mem p2 (al_mem o1 (al_mem (q_eq lf rfl _ (f1 c4)) (al_mem o2 (al_mem o3 (al_mem (q_lt l6 la _ (f1 (nlt2 c5 bla))) (al_mem o4 (al_mem (q_lt l6 lb _ (f1 (nlt2 c6 blb))) nofun)))))))))).mono fun _ h => .inr ⟨fun q => ?_, _, ?_, ?_, ?_, ?_, h⟩
              · rcases q with q | q <;> omega
              · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
              · rfl
              · rfl
              · rfl

/-- The collector shifts the granule's number as a signed one. -/
theorem sar6 {g : UInt64} (h : g.toNat < 2 ^ 63) : Sh.val .sar g 6 = g >>> 6 := by
  apply UInt64.toNat_inj.mp
  have := nt_sar (a := g) (n := 6) (by decide) h
  rw [UInt64.toNat_shiftRight, show (6 : UInt64).toNat % 64 = 6 from rfl, Nat.shiftRight_eq_div_pow, ← this]; rfl

/-- The marks. -/
theorem sw_bits (hx : Cpx code base A G sp 7 M R) (k : Bool) (H : Pt A sp 7 z (if k then 118 else 303) M R [r0, r1, r2] m) {x : Nat} (h0 : R 0 = UInt64.ofNat x) (hF : G.F x) :
    Rch code base (fun m' => (bitAt M G.b G.pb x = true ∧ bitAt M G.c G.pb x = k ∧ ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 0 = R 6 ∧
        Pt A sp 7 z 410 M R' [UInt64.ofNat A + (if k then 212 else 397), r0, r1, r2] m') ∨
      (¬ (bitAt M G.b G.pb x = true ∧ bitAt M G.c G.pb x = k) ∧ Out A sp z M R r0 r1 r2 m')) m := by
  have ho := hx.ok
  have cx := ho.cov x (hF.elim .inl fun q => .inr (.inr q))
  have hA := hx.mem.bm
  obtain ⟨wa, ea, wa1, wa2, -, -⟩ := bw_ok hA ho false cx.1 cx.2
  obtain ⟨wb, eb, wb1, wb2, -, -⟩ := bw_ok hA ho true cx.1 cx.2
  have hg : (granule M (UInt64.ofNat x)).toNat < 2 ^ 63 := by rw [granule_eq hA ho.bm cx.1 cx.2]; have := ho.bm.pe; unfold gr; omega
  have eg : (Ex.shr (.sub (.x 0) (.ld (.mem 0) (.k 268439040) 8)) 4).w (Vl.at A sp M R [r0, r1, r2] m) = granule M (UInt64.ofNat x) := by
    show (R 0 - readZ M _ 8) >>> 4 = _; rw [readZ_8, h0]; rfl
  have Ea : (Ex.add (.ld (.mem 0) (.k 268439064) 8) (.shl (.sar (Ex.shr (.sub (.x 0) (.ld (.mem 0) (.k 268439040) 8)) 4) 6) 3)).w (Vl.at A sp M R [r0, r1, r2] m) = UInt64.ofNat wa := by
    rw [← ea, Ex.w_add, Ex.w_shl, Ex.w_sar, eg]
    show readZ M _ 8 + (Sh.val .sar _ 6) <<< 3 = _
    rw [readZ_8, sar6 hg]; unfold bitWord; rw [ite_eq_right (by decide), UInt64.add_zero]; rfl
  have Eb : (Ex.add (.add (.ld (.mem 0) (.k 268439064) 8) (.ld (.mem 0) (.k 268439448) 8)) (.shl (.sar (Ex.shr (.sub (.x 0) (.ld (.mem 0) (.k 268439040) 8)) 4) 6) 3)).w (Vl.at A sp M R [r0, r1, r2] m) = UInt64.ofNat wb := by
    rw [← eb, Ex.w_add, Ex.w_shl, Ex.w_sar, eg]
    show readZ M _ 8 + readZ M _ 8 + (Sh.val .sar _ 6) <<< 3 = _
    rw [readZ_8, readZ_8, sar6 hg]; unfold bitWord; rw [ite_eq_left rfl]; rfl
  have Qa : ∀ b, bitAt M G.b G.pb x = b → (Cn.q (.bit (.ld (.mem 0) (Ex.add (.ld (.mem 0) (.k 268439064) 8) (.shl (.sar (Ex.shr (.sub (.x 0) (.ld (.mem 0) (.k 268439040) 8)) 4) 6) 3)) 8) (Ex.shr (.sub (.x 0) (.ld (.mem 0) (.k 268439040) 8)) 4)) b).holds (Vl.at A sp M R [r0, r1, r2] m) sp 7 := fun b h => by
    show ((readZ M ((Ex.add (.ld (.mem 0) (.k 268439064) 8) (.shl (.sar (Ex.shr (.sub (.x 0) (.ld (.mem 0) (.k 268439040) 8)) 4) 6) 3)).w (Vl.at A sp M R [r0, r1, r2] m)) 8 >>> ((Ex.shr (.sub (.x 0) (.ld (.mem 0) (.k 268439040) 8)) 4).w (Vl.at A sp M R [r0, r1, r2] m) &&& 63)) &&& 1 == 1) = b
    rw [Ea, eg, readZ_8, ← ea, bit_read hA ho.bm false cx.1 cx.2]; exact h
  have Qb : ∀ b, bitAt M G.c G.pb x = b → (Cn.q (.bit (.ld (.mem 0) (Ex.add (.add (.ld (.mem 0) (.k 268439064) 8) (.ld (.mem 0) (.k 268439448) 8)) (.shl (.sar (Ex.shr (.sub (.x 0) (.ld (.mem 0) (.k 268439040) 8)) 4) 6) 3)) 8) (Ex.shr (.sub (.x 0) (.ld (.mem 0) (.k 268439040) 8)) 4)) b).holds (Vl.at A sp M R [r0, r1, r2] m) sp 7 := fun b h => by
    show ((readZ M ((Ex.add (.add (.ld (.mem 0) (.k 268439064) 8) (.ld (.mem 0) (.k 268439448) 8)) (.shl (.sar (Ex.shr (.sub (.x 0) (.ld (.mem 0) (.k 268439040) 8)) 4) 6) 3)).w (Vl.at A sp M R [r0, r1, r2] m)) 8 >>> ((Ex.shr (.sub (.x 0) (.ld (.mem 0) (.k 268439040) 8)) 4).w (Vl.at A sp M R [r0, r1, r2] m) &&& 63)) &&& 1 == 1) = b
    rw [Eb, eg, readZ_8, ← eb, bit_read hA ho.bm true cx.1 cx.2]; exact h
  have o1 : (Cn.off (.k 268439040) 8).holds (Vl.at A sp M R [r0, r1, r2] m) sp 7 := hx.offLow (a := 268439040) (by decide) (by decide)
  have o2 : (Cn.off (.k 268439064) 8).holds (Vl.at A sp M R [r0, r1, r2] m) sp 7 := hx.offLow (a := 268439064) (by decide) (by decide)
  have o3 : (Cn.off (.k 268439448) 8).holds (Vl.at A sp M R [r0, r1, r2] m) sp 7 := hx.offLow (a := 268439448) (by decide) (by decide)
  have oa := c_off (sp := sp) (cap := 7) (n := 8) Ea (by omega) fun i hi => (hx.stk.bmW (wa2 i hi)).r
  have ob := c_off (sp := sp) (cap := 7) (n := 8) Eb (by omega) fun i hi => (hx.stk.bmW (wb2 i hi)).r
  cases k with
  | true =>
    cases s1 : bitAt M G.b G.pb x with
    | false =>
      refine (seg0 swCS hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem o2 (al_mem oa (al_mem (Qa _ s1) nofun))))).mono fun _ h => .inr ⟨fun q => Bool.noConfusion q.1, _, ?_, ?_, ?_, ?_, h⟩
      · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · rfl
      · rfl
      · rfl
    | true =>
      cases s2 : bitAt M G.c G.pb x with
      | false =>
        refine (seg0 swCK hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem o2 (al_mem oa (al_mem (Qa _ s1) (al_mem o1 (al_mem o2 (al_mem o3 (al_mem ob (al_mem (Qb _ s2) nofun)))))))))).mono fun _ h => .inr ⟨fun q => Bool.noConfusion q.2, _, ?_, ?_, ?_, ?_, h⟩
        · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rfl
        · rfl
        · rfl
      | true =>
        refine (seg0 swCG hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem o2 (al_mem oa (al_mem (Qa _ s1) (al_mem o1 (al_mem o2 (al_mem o3 (al_mem ob (al_mem (Qb _ s2) nofun)))))))))).mono fun _ h => .inl ⟨rfl, rfl, _, ?_, ?_, ?_, h⟩
        · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rfl
        · rfl
  | false =>
    cases s1 : bitAt M G.b G.pb x with
    | false =>
      refine (seg0 swOS hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem o2 (al_mem oa (al_mem (Qa _ s1) nofun))))).mono fun _ h => .inr ⟨fun q => Bool.noConfusion q.1, _, ?_, ?_, ?_, ?_, h⟩
      · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · rfl
      · rfl
      · rfl
    | true =>
      cases s2 : bitAt M G.c G.pb x with
      | false =>
        refine (seg0 swOG hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem o2 (al_mem oa (al_mem (Qa _ s1) (al_mem o1 (al_mem o2 (al_mem o3 (al_mem ob (al_mem (Qb _ s2) nofun)))))))))).mono fun _ h => .inl ⟨rfl, rfl, _, ?_, ?_, ?_, h⟩
        · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rfl
        · rfl
      | true =>
        refine (seg0 swOK hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem o1 (al_mem o2 (al_mem oa (al_mem (Qa _ s1) (al_mem o1 (al_mem o2 (al_mem o3 (al_mem ob (al_mem (Qb _ s2) nofun)))))))))).mono fun _ h => .inr ⟨fun q => Bool.noConfusion q.2, _, ?_, ?_, ?_, ?_, h⟩
        · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rfl
        · rfl
        · rfl

/-- Back in `scan_word`: the word is written. -/
theorem sw_back (hx : Cpx code base A G sp 7 M R) (k : Bool) (H : Pt A sp 7 z 1153 M R [UInt64.ofNat A + (if k then 212 else 397), r0, r1, r2] m) (h0 : ∀ i : Nat, i < 8 → Ofw sp 7 (r0 + i.toUInt64).toNat) :
    Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 0 = r0 ∧ R' 2 = r1 ∧ Pt A sp 7 z 409 (write64 M r0 (R 0)) R' [r2] m') m := by
  have a4 := at0_ok H (n := 4) rfl hx.r12 hx.r14
  have rg : ∀ p, p < 16 → p ≠ 4 → m.reg p = ((Cs.at0 3).g p).w (Vl.at A sp M R [r0, r1, r2] m) := fun p h1 h2 => (a4.reg p h1 h2).trans (match p, h1 with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
    | p + 16, h => absurd h (by omega))
  cases k with
  | true =>
    refine (goes_run (ρ := Vl.at A sp M R [r0, r1, r2] m) cpR1 hx.tab hx.stk.F rfl rfl H.rip ⟨H.stk, rg, rfl, FgOk.none, rfl⟩ (al_mem h0 nofun)).mono fun m' ⟨h1, h2⟩ =>
      ⟨_, ?_, ?_, ?_, ?_, ⟨h1, h2.stk, h2.reg, h2.fs.trans H.sg⟩⟩
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
    · rfl
    · rfl
  | false =>
    refine (goes_run (ρ := Vl.at A sp M R [r0, r1, r2] m) cpR2 hx.tab hx.stk.F rfl rfl H.rip ⟨H.stk, rg, rfl, FgOk.none, rfl⟩ (al_mem h0 nofun)).mono fun m' ⟨h1, h2⟩ =>
      ⟨_, ?_, ?_, ?_, ?_, ⟨h1, h2.stk, h2.reg, h2.fs.trans H.sg⟩⟩
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
    · rfl
    · rfl

/-- **What `scan_word` does** to memory `M` and the end `p` of the copies, for the word at `c`. -/
inductive Scan (G : Geo) (M : Nat → UInt8) (p c : Nat) : (Nat → UInt8) → Nat → Prop
  /-- it is no pointer -/
  | stay : (∀ x k, ¬ Isp G M (read64 M (UInt64.ofNat c)) x k) → Scan G M p c M p
  /-- its object has been copied, to `y` -/
  | seen {x y k} : Isp G M (read64 M (UInt64.ofNat c)) x k → read64 M (UInt64.ofNat x) = UInt64.ofNat (y + 15) → y % 16 = 0 → G.ts ≤ y → y < p →
      Scan G M p c (write64 M (UInt64.ofNat c) (UInt64.ofNat (y + tg k))) p
  /-- its object is copied -/
  | copy {x n k} : Isp G M (read64 M (UInt64.ofNat c)) x k → ¬ Fw G (UInt64.ofNat p) (read64 M (UInt64.ofNat x)) → Plc G x p n → osz k (read64 M (UInt64.ofNat x)) = UInt64.ofNat n →
      Scan G M p c (write64 (cpM k M x p n) (UInt64.ofNat c) (UInt64.ofNat (p + tg k))) (p + n)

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

/-- A copy found: the word's new value. -/
theorem cp_found (hx : Cpx code base A G sp 7 M R) (H : Pt A sp 7 z 1098 M R [r0, r1, r2, r3] m) {y t : Nat} (h0 : R 0 = UInt64.ofNat (y + 15)) (hy : y % 16 = 0) (hl : y + 15 < 2 ^ 64)
    (ht : R 2 &&& 15 = UInt64.ofNat t) (ht' : t < 16) (hn : y < G.lo ∨ G.hi ≤ y) :
    Rch code base (fun m' => ∃ R', Kp R R' ∧ R' 13 = R 13 ∧ R' 0 = UInt64.ofNat (y + t) ∧ Pt A sp 7 z 1153 M R' [r0, r1, r2, r3] m') m := by
  have e : R 0 &&& 0xFFFFFFFFFFFFFFF0 = UInt64.ofNat y := by
    apply UInt64.toNat_inj.mp; rw [hi60, h0, on hl, on (by omega)]; omega
  obtain ⟨blo, bhi, -, -⟩ := hx.ok.lim
  have l0 : (Ex.and (.x 0) (.k 18446744073709551600)).w (Vl.at A sp M R [r0, r1, r2, r3] m) = UInt64.ofNat y := e
  have l3 : (Ex.x 3).w (Vl.at A sp M R [r0, r1, r2, r3] m) = UInt64.ofNat G.lo := hx.lo
  have l1 : (Ex.x 1).w (Vl.at A sp M R [r0, r1, r2, r3] m) = UInt64.ofNat G.hi := hx.hi
  have r : (R 0 &&& 0xFFFFFFFFFFFFFFF0) ||| (R 2 &&& 15) = UInt64.ofNat (y + t) := by rw [e, ht]; exact tag_or hy ht' (by omega)
  by_cases c1 : y < G.lo
  · refine (seg0 cpF0 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem (q_lt l0 l3 _ (t1 ?_)) nofun)).mono fun _ h => ⟨_, ?_, ?_, ?_, h⟩
    · rw [UInt64.lt_iff_toNat_lt, on (by omega), on blo]; exact c1
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
    · exact r
  · refine (seg0 cpF1 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem (q_lt l0 l3 _ (f1 ?_)) (al_mem (q_lt l0 l1 _ (f1 ?_)) nofun))).mono fun _ h => ⟨_, ?_, ?_, ?_, h⟩
    · rw [UInt64.lt_iff_toNat_lt, on (by omega), on blo]; exact c1
    · rw [UInt64.lt_iff_toNat_lt, on (by omega), on bhi]; omega
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
    · exact r

/-- **`scan_word`.** -/
theorem sw_ok (hx : Cpx code base A G sp 7 M R) (hz : z.2.1 = G.gs) (H : Pt A sp 7 z 0 M R [r0] m) {p c : Nat} (hp : R 13 = UInt64.ofNat p) (hpt : p ≤ G.te) (hc : R 0 = UInt64.ofNat c) (hcl : c + 8 ≤ 2 ^ 64)
    (hco : ∀ i, i < 8 → Ofr sp 7 (c + i)) (hcw : ∀ x k, Isp G M (read64 M (UInt64.ofNat c)) x k → ∀ i, i < 8 → ¬ Oth.R (c + i))
    (hs : ∀ x k, Isp G M (read64 M (UInt64.ofNat c)) x k → Fw G (UInt64.ofNat p) (read64 M (UInt64.ofNat x)) → ∃ y, read64 M (UInt64.ofNat x) = UInt64.ofNat (y + 15) ∧ y % 16 = 0 ∧ G.ts ≤ y ∧ y < p)
    (hn : ∀ x k, Isp G M (read64 M (UInt64.ofNat c)) x k → ¬ Fw G (UInt64.ofNat p) (read64 M (UInt64.ofNat x)) → ∃ n, Plc G x p n ∧ osz k (read64 M (UInt64.ofNat x)) = UInt64.ofNat n) :
    Rch code base (fun m' => ∃ M' p' R', Scan G M p c M' p' ∧ Kp R R' ∧ R' 13 = UInt64.ofNat p' ∧ R' 0 = R 0 ∧ R' 2 = R 2 ∧ Pt A sp 7 z 409 M' R' [r0] m') m := by
  have ho := hx.ok
  generalize hw : read64 M (UInt64.ofNat c) = w at hs hn hcw
  have oc : ∀ i : Nat, i < 8 → Ofr sp 7 (R 0 + i.toUInt64).toNat := fun i hi => by rw [hc, an (by omega)]; exact hco i hi
  have lw : readZ M (R 0) 8 = w := by rw [readZ_8, hc, hw]
  have l15 : (Ex.and (.ld (.mem 0) (.x 0) 8) (.k 15)).w (Vl.at A sp M R [r0] m) = w &&& 15 := congrArg (· &&& (15 : UInt64)) lw
  -- no pointer
  have out : ∀ {R1 : Nat → UInt64} {m' : X}, Kp R R1 → R1 13 = R 13 → (∀ x k, ¬ Isp G M w x k) → Out A sp z M R1 (R 0) (R 2) r0 m' →
      ∃ M' p' R', Scan G M p c M' p' ∧ Kp R R' ∧ R' 13 = UInt64.ofNat p' ∧ R' 0 = R 0 ∧ R' 2 = R 2 ∧ Pt A sp 7 z 409 M' R' [r0] m' := fun k0 k13 hno ⟨R', k, a1, a2, a3, h⟩ =>
    ⟨M, p, R', .stay (by rw [hw]; exact hno), k0.trans k, by rw [a1, k13, hp], a2, a3, h⟩
  have main : ∀ (k : Bool) (R1 : Nat → UInt64) (m1 : X), w &&& 15 = UInt64.ofNat (tg k) → Kp R R1 → R1 13 = R 13 → R1 6 = w → Pt A sp 7 z (if k then 37 else 222) M R1 [R 0, R 2, r0] m1 →
      Rch code base (fun m' => ∃ M' p' R', Scan G M p c M' p' ∧ Kp R R' ∧ R' 13 = UInt64.ofNat p' ∧ R' 0 = R 0 ∧ R' 2 = R 2 ∧ Pt A sp 7 z 409 M' R' [r0] m') m1 := by
    intro k R1 m1 ht k1 a13 a6 H1
    have kk : ∀ k' : Bool, w &&& 15 = UInt64.ofNat (tg k') → k = k' := fun k' h' => by
      rw [ht] at h'; cases k <;> cases k' <;> first | rfl | exact absurd h' (by decide)
    have ew : w &&& 0xFFFFFFFFFFFFFFF0 = UInt64.ofNat (w &&& 0xFFFFFFFFFFFFFFF0).toNat := (UInt64.ofNat_toNat).symm
    have hl := toNat_lt64 (w &&& 0xFFFFFFFFFFFFFFF0)
    have x16 : (w &&& 0xFFFFFFFFFFFFFFF0).toNat % 16 = 0 := by rw [hi60]; omega
    generalize (w &&& 0xFFFFFFFFFFFFFFF0).toNat = x at ew hl x16
    have ux : ∀ x' k', Isp G M w x' k' → x' = x ∧ k' = k := fun x' k' h => ⟨by
      have e := h.adr.symm.trans ew
      have e := congrArg UInt64.toNat e
      rwa [on h.lt, on hl] at e, (kk k' h.tag).symm⟩
    refine (sw_range (hx.kp k1) k H1 (by rw [a6]; exact ew) hl).trans fun m2 h => ?_
    rcases h with ⟨hF, R2, k2, b13, b6, b0, H2⟩ | ⟨hF, h⟩
    case inr => exact .done (out k1 a13 (fun x' k' q => hF (by have := (ux x' k' q).1; subst this; exact q.src)) h)
    have k2 := k1.trans k2
    have b13 := b13.trans a13
    have b6 := b6.trans a6
    refine (sw_bits (hx.kp k2) k H2 b0 hF).trans fun m3 h => ?_
    rcases h with ⟨s1, s2, R3, k3, c13, c0, H3⟩ | ⟨hS, h⟩
    case inr => exact .done (out k2 b13 (fun x' k' q => hS (by have := ux x' k' q; obtain ⟨rfl, rfl⟩ := this; exact ⟨q.start, q.kind⟩)) h)
    have hI : Isp G M w x k := ⟨ht, ew, hl, hF, s1, s2⟩
    have ocw : ∀ i : Nat, i < 8 → Ofw sp 7 (R 0 + i.toUInt64).toNat := fun i hi => ⟨(oc i hi).1, (oc i hi).2, by rw [hc, an (by omega)]; exact hcw x k hI i hi⟩
    have k3 := k2.trans k3
    have c13 := (c13.trans b13).trans hp
    have c0 := c0.trans b6
    have al := ho.al
    have hH : ∀ i, i < 8 → G.H (x + i) := fun i hi => hF.elim (fun q => .inl ⟨by omega, by omega⟩) fun q => .inr (.inr ⟨by omega, by omega⟩)
    refine (cp_first (hx.kp k3) hz hH (by rw [c0]; exact ew) H3).trans fun m4 ⟨R4, k4, d13, d2, d6, d0, H4⟩ => ?_
    have k4 := k3.trans k4
    have d13 := d13.trans c13
    have d2 := d2.trans c0
    rw [c13] at H4
    have wr : ∀ {M1 : Nat → UInt8} {R5 : Nat → UInt64} {v p' : Nat} {m5 : X}, Kp R R5 → G.At M1 → G.Stk M1 sp 7 → R5 13 = UInt64.ofNat p' → R5 0 = UInt64.ofNat v →
        Scan G M p c (write64 M1 (UInt64.ofNat c) (UInt64.ofNat v)) p' → Pt A sp 7 z 1153 M1 R5 [UInt64.ofNat A + (if k then 212 else 397), R 0, R 2, r0] m5 →
        Rch code base (fun m' => ∃ M' p' R', Scan G M p c M' p' ∧ Kp R R' ∧ R' 13 = UInt64.ofNat p' ∧ R' 0 = R 0 ∧ R' 2 = R 2 ∧ Pt A sp 7 z 409 M' R' [r0] m') m5 :=
      fun {M1 R5 v p' m5} k5 g1 g2 e13 e0 hSc H5 => by
        have hx5 : Cpx code base A G sp 7 M1 R5 := ⟨hx.tab, hx.ok, g1, g2, (hx.kp k5).r12, (hx.kp k5).r14, (hx.kp k5).lo, (hx.kp k5).hi⟩
        refine (sw_back hx5 k H5 ocw).mono fun m6 ⟨R6, k6, f13, f0, f2, H6⟩ => ⟨_, _, R6, hSc, k5.trans k6, f13.trans e13, f0, f2, ?_⟩
        rw [e0, hc] at H6; exact H6
    by_cases hf : Fw G (UInt64.ofNat p) (read64 M (UInt64.ofNat x))
    · rw [ite_eq_left hf] at H4
      obtain ⟨y, y1, y2, y3, y4⟩ := hs x k hI hf
      have hft := ho.ft
      have hpe := ho.bm.pe
      have ycov := (ho.cov y (.inr (.inl ⟨y3, by omega⟩))).2
      have pal := ho.al.2.2.2.2.2.2
      refine (cp_found (hx.kp k4) H4 (y := y) (t := tg k) (by rw [d0, y1]) y2 (by omega) (by rw [d2]; exact ht) (by cases k <;> decide) (by omega)).trans fun m5 ⟨R5, k5, e13, e0, H5⟩ => ?_
      exact wr (k4.trans k5) hx.mem hx.stk (e13.trans d13) e0 (.seen (by rw [hw]; exact hI) y1 y2 y3 y4) H5
    · rw [ite_eq_right hf] at H4
      obtain ⟨n, hP, hsz⟩ := hn x k hI hf
      have ⟨tx, tp⟩ := hP.top ho
      obtain ⟨blo, bhi, -, -⟩ := ho.lim
      have n16 := hP.n16
      have ap := hP.apart ho
      have hk : ∀ {u : UInt64}, u &&& 15 = UInt64.ofNat (tg k) → (k = true ↔ u &&& 15 = 1) := fun {u} e => by rw [e]; cases k <;> decide
      refine (cp_size (hx.kp k4) H4 (cons := k) (hk (by rw [d2]; exact ht)) (fun _ g1 g2 => ?_)).trans fun m5 ⟨R5, k5, e13, e9, e2, e6, e8, H5⟩ => ?_
      · rw [d6, UInt64.lt_iff_toNat_lt, on hl, on blo] at g1
        rw [d6, UInt64.lt_iff_toNat_lt, on hl, on bhi] at g2
        rw [d6, d0, hsz, ← UInt64.ofNat_add, UInt64.le_iff_toNat_le, on (by omega), on bhi]
        have := hP.src; have := ho.fl; omega
      rw [d0, hsz] at e13 e8
      rw [d13] at e9 e13
      rw [d2] at e2
      rw [d6] at e6
      refine (cp_words ((hx.kp k4).kp k5) H5 hP e9 e6 e8 (by rw [e2]; exact ew) (hk (by rw [e2]; exact ht)) (fun q => ?_)).trans fun m6 ⟨R6, k6, f13, f0, H6⟩ => ?_
      · subst q
        have := congrArg UInt64.toNat hsz
        rw [on (by omega)] at this; exact this.symm
      have hg := hx.mv ((cpM_ok hx.mem.bm ho hP k).ag hP)
      exact wr ((k4.trans k5).trans k6) hg.mem hg.stk (by rw [f13, e13, ← UInt64.ofNat_add]) f0 (.copy (by rw [hw]; exact hI) hf hP hsz) H6
  by_cases t1' : w &&& 15 = 1
  · refine (seg0 swT1 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem (fun i hi => (oc i hi)) (al_mem (q_eq l15 rfl _ (t1 t1')) nofun))).trans fun m' h => main true _ m' t1' ?_ ?_ ?_ h
    · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
    · exact lw
  · by_cases t9 : w &&& 15 = 9
    · refine (seg0 swT9 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem (fun i hi => (oc i hi)) (al_mem (q_eq l15 rfl _ (f1 t1')) (al_mem (q_eq l15 rfl _ (t1 t9)) nofun)))).trans fun m' h => main false _ m' t9 ?_ ?_ ?_ h
      · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · rfl
      · exact lw
    · refine (seg0 swT0 hx.tab hx.stk.F rfl hx.r12 hx.r14 H (al_mem (fun i hi => (oc i hi)) (al_mem (q_eq l15 rfl _ (f1 t1')) (al_mem (q_eq l15 rfl _ (f1 t9)) nofun)))).mono fun m' h =>
        out (R1 := R) (fun _ _ => rfl) rfl (fun x k q => by cases k <;> first | exact t9 q.tag | exact t1' q.tag) ⟨_, ?_, ?_, ?_, ?_, h⟩
      · exact .of hx.r12 hx.r14 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · rfl
      · rfl
      · rfl
end
end Mvmproof.Gcp
