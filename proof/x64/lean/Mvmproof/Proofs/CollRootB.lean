import Mvmproof.Proofs.CollRootA

/-!
# The other threads, and the arena's slices

The second piece (`rtB`) when there is nothing to look at there: no other thread runs or waits, and every slice is unused or empty.  The slots of the thread table and the
slices are gone through and passed over.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca]

goes_def bI := Cs.goes rtB 14 [8] 0 (Cs.at0 0) []
goes_def bE0 := Cs.goes rtB 14 [8, 81, 421] 8 (Cs.at0 0) [true, true]
goes_def bE1 := Cs.goes rtB 14 [8, 81, 421] 8 (Cs.at0 0) [false, true]
goes_def bN0 := Cs.goes rtB 14 [8, 81, 421] 8 (Cs.at0 0) [true, false]
goes_def bN1 := Cs.goes rtB 14 [8, 81, 421] 8 (Cs.at0 0) [false, false]
goes_def bS0 := Cs.goes rtB 14 [8, 81, 421] 81 (Cs.at0 0) [true]
goes_def bS1 := Cs.goes rtB 14 [8, 81, 421] 81 (Cs.at0 0) [false, true]
goes_def bS2 := Cs.goes rtB 14 [8, 81, 421] 81 (Cs.at0 0) [false, false, true]
goes_def bJ := Cs.goes rtB 14 [429] 421 (Cs.at0 0) []
goes_def bF := Cs.goes rtB 14 [429, 479, 927] 429 (Cs.at0 0) [true]
goes_def bG := Cs.goes rtB 14 [429, 479, 927] 429 (Cs.at0 0) [false]
goes_def bT0 := Cs.goes rtB 14 [429, 479, 927] 479 (Cs.at0 0) [true]
goes_def bT1 := Cs.goes rtB 14 [429, 479, 927] 479 (Cs.at0 0) [false, true]
goes_def bT2 := Cs.goes rtB 14 [429, 479, 927] 479 (Cs.at0 0) [false, false, true]
goes_def bT3 := Cs.goes rtB 14 [429, 479, 927] 479 (Cs.at0 0) [false, false, false, true]
goes_def bZ := Cs.goes rtB 14 [] 927 (Cs.at0 0) [true]
goes_def bZ1 := Cs.goes rtB 14 [] 927 (Cs.at0 0) [false, true]
goes_def bZ2 := Cs.goes rtB 14 [] 927 (Cs.at0 0) [false, false, true]

section
variable {C : Rcx} {T T' : Nat → Prop} {B pc : Nat} {M M' : Nat → UInt8} {R R' : Nat → UInt64} {st : List UInt64} {m m' : X}

/-- The thread table, its slots and how many there are, the slices and how many. -/
def Rcx.tb (C : Rcx) : UInt64 := C.r (C.bp + 18446744073709551608)
def Rcx.sl (C : Rcx) (i : Nat) : UInt64 := UInt64.ofNat i <<< 7 + 256 + C.tb
def Rcx.sN (C : Rcx) : UInt64 := if C.r (C.tb + 248) = 0 then 16 else C.r (C.tb + 248)
def Rcx.sc (C : Rcx) (i : Nat) : UInt64 := C.r (C.tb + 88) + (40960 : UInt64) + (UInt64.ofNat i <<< (6 : UInt64))

/-- **Nothing to look at.** -/
structure Rcx.BOk (C : Rcx) : Prop where
  tb : C.Kw (C.bp + 18446744073709551608)
  me : C.Kw (C.bp + 18446744073709551600)
  /-- the word the loops count in -/
  w : ∀ i : Nat, i < 8 → C.W (C.bp + 18446744073709551584 + i.toUInt64).toNat
  w64 : (C.bp + 18446744073709551584).toNat + 8 < 2 ^ 64
  n : C.Kw (C.tb + 248)
  n56 : C.sN.toNat < 2 ^ 56
  /-- a slot is this thread's, or its state is 0 (it takes no part), or no stack is published there (its thread is being made, and holds nothing) -/
  sl : ∀ i, i < C.sN.toNat → UInt64.ofNat (i + 1) <<< 1 = C.r (C.bp + 18446744073709551600) ∨ (C.Kw (C.sl i + 104) ∧ (C.r (C.sl i + 104) = 0 ∨ C.Kw (C.sl i + 112) ∧ C.r (C.sl i + 112) = 0))
  c : C.Kw (C.tb + 96)
  c56 : (C.r (C.tb + 96)).toNat < 2 ^ 56
  cb : C.Kw (C.tb + 88)
  /-- a slice is unused, or its pointer is not in it, or nothing is in it -/
  sc : ∀ i, i < (C.r (C.tb + 96)).toNat → C.Kw (C.sc i) ∧ C.Kw (C.sc i + 48) ∧ C.Kw (C.sc i + 16) ∧
    (C.r (C.sc i) = 0 ∨ C.r (C.sc i + 48) ≤ C.r (C.sc i) ∨ C.r (C.sc i + 16) + C.r (C.sc i) < C.r (C.sc i + 48))
  /-- objects are taken from the arena: it is no root; or nothing is in it -/
  ar : C.Kw (C.tb + 136)
  on : C.r (C.tb + 136) ≠ 0 ∨ C.Kw (C.r (C.tb + 88) + 48128) ∧ C.Kw (C.r (C.tb + 88) + 48136) ∧ C.r (C.r (C.tb + 88) + 48136) ≤ C.r (C.r (C.tb + 88) + 48128)

theorem On.loc (h : On C T B pc M R st m) (n : UInt64) : (Ex.add (.x 5) (.k n)).w (Vl.at B C.sp M R st m) = C.bp + n := congrArg (· + n) h.bp

theorem succ_w (i : Nat) : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := (UInt64.ofNat_add _ _).symm

/-- The slots. -/
theorem On.slots (hT : RtAt C.code C.base B rtB) (ho : C.Ok) (hk : C.BOk) : ∀ (j i : Nat) {M : Nat → UInt8} {R : Nat → UInt64} {m : X}, C.sN.toNat - i ≤ j → i ≤ C.sN.toNat → On C T B 8 M R [] m → read64 M (C.bp + 18446744073709551584) = UInt64.ofNat i →
    Reaches C.code C.base (fun m' => ∃ M' R', On C T B 421 M' R' [] m') m
  | j, i, M, R, m, hj, hi, h, hv => by
    have n56 := hk.n56
    have a0 := h.rdW ho (h.loc _) hk.w hv
    have a1 := h.rd ho (h.loc _) hk.tb
    have a2 := h.rd ho (e := .add (.ld (.mem 0) (.add (.x 5) (.k 18446744073709551608)) 8) (.k 248)) (a := C.tb + 248) (congrArg (· + (248 : UInt64)) a1.2) hk.n
    have lt : (UInt64.ofNat i < C.sN) = (i < C.sN.toNat) := by rw [UInt64.lt_iff_toNat_lt, on (by omega)]
    by_cases hl : i < C.sN.toNat
    · have go : Reaches C.code C.base (fun m' => ∃ M' R', On C T B 81 M' R' [] m' ∧ read64 M' (C.bp + 18446744073709551584) = UInt64.ofNat (i + 1) ∧ R' 6 = C.sl i ∧ R' 7 = UInt64.ofNat (i + 1)) m := by
        by_cases e : C.r (C.tb + 248) = 0
        · have q := q_lt (ρ := Vl.at B C.sp M R [] m) (sp := C.sp) (cap := 14) a0.2 (b := .k 16) (v := C.sN) (by unfold Rcx.sN; rw [ite_eq_left e]; rfl) true (t1 (lt ▸ hl))
          refine (h.runW bN1 hT ho rfl (.of rfl rfl rfl rfl rfl rfl rfl) rfl (al_mem a0.1 (al_mem a1.1 (al_mem a2.1 (al_mem (q_eq a2.2 rfl true (t1 e)) (al_mem q (al_mem a1.1 (al_mem a0.1 nofun))))))) (h.loc _) hk.w hk.w64).mono fun m1 H =>
            ⟨_, _, H, ?_, ?_, ?_⟩
          · rw [read64_write64, ← succ_w, ← a0.2]; rfl
          · show Ex.w _ (.add (.add (.shl _ 7) (.k 256)) _) = _
            rw [Ex.w_add, Ex.w_add, Ex.w_shl, a0.2, a1.2]; rfl
          · show Ex.w _ (.add _ _) = _
            rw [Ex.w_add, a0.2, ← succ_w]; rfl
        · have q := q_lt (ρ := Vl.at B C.sp M R [] m) (sp := C.sp) (cap := 14) a0.2 (v := C.sN) (a2.2.trans (by unfold Rcx.sN; rw [ite_eq_right e])) true (t1 (lt ▸ hl))
          refine (h.runW bN0 hT ho rfl (.of rfl rfl rfl rfl rfl rfl rfl) rfl (al_mem a0.1 (al_mem a1.1 (al_mem a2.1 (al_mem (q_eq a2.2 rfl false (f1 e)) (al_mem q (al_mem a1.1 (al_mem a0.1 nofun))))))) (h.loc _) hk.w hk.w64).mono fun m1 H =>
            ⟨_, _, H, ?_, ?_, ?_⟩
          · rw [read64_write64, ← succ_w, ← a0.2]; rfl
          · show Ex.w _ (.add (.add (.shl _ 7) (.k 256)) _) = _
            rw [Ex.w_add, Ex.w_add, Ex.w_shl, a0.2, a1.2]; rfl
          · show Ex.w _ (.add _ _) = _
            rw [Ex.w_add, a0.2, ← succ_w]; rfl
      refine go.trans fun m1 ⟨M1, R1, H1, v1, e6, e7⟩ => ?_
      have b0 := H1.rd ho (H1.loc _) hk.me
      have e7' : (Ex.shl (.x 7) 1).w (Vl.at B C.sp M1 R1 [] m1) = UInt64.ofNat (i + 1) <<< 1 := congrArg (· <<< (1 : UInt64)) e7
      have back : Reaches C.code C.base (fun m' => ∃ R', On C T B 8 M1 R' [] m') m1 := by
        by_cases s0 : UInt64.ofNat (i + 1) <<< 1 = C.r (C.bp + 18446744073709551600)
        · exact (H1.run bS0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem b0.1 (al_mem (q_eq e7' b0.2 true (t1 s0)) nofun))).mono fun m2 H => ⟨_, H⟩
        · obtain ⟨k1, k2⟩ := (hk.sl i hl).resolve_left s0
          have b1 := H1.rd ho (e := .add (.x 6) (.k 104)) (a := C.sl i + 104) (congrArg (· + (104 : UInt64)) e6) k1
          by_cases s1 : C.r (C.sl i + 104) = 0
          · exact (H1.run bS1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem b0.1 (al_mem (q_eq e7' b0.2 false (f1 s0)) (al_mem b1.1 (al_mem (q_eq b1.2 rfl true (t1 s1)) nofun))))).mono fun m2 H => ⟨_, H⟩
          · obtain ⟨k3, k4⟩ := k2.resolve_left s1
            have b2 := H1.rd ho (e := .add (.x 6) (.k 112)) (a := C.sl i + 112) (congrArg (· + (112 : UInt64)) e6) k3
            exact (H1.run bS2 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem b0.1 (al_mem (q_eq e7' b0.2 false (f1 s0)) (al_mem b1.1 (al_mem (q_eq b1.2 rfl false (f1 s1)) (al_mem b2.1 (al_mem (q_eq b2.2 rfl true (t1 k4)) nofun))))))).mono fun m2 H => ⟨_, H⟩
      refine back.trans fun m2 ⟨R2, H2⟩ => ?_
      cases j with
      | zero => omega
      | succ j => exact On.slots hT ho hk j (i + 1) (by omega) hl H2 v1
    · by_cases e : C.r (C.tb + 248) = 0
      · have q := q_lt (ρ := Vl.at B C.sp M R [] m) (sp := C.sp) (cap := 14) a0.2 (b := .k 16) (v := C.sN) (by unfold Rcx.sN; rw [ite_eq_left e]; rfl) false (f1 (lt ▸ hl))
        exact (h.run bE1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a0.1 (al_mem a1.1 (al_mem a2.1 (al_mem (q_eq a2.2 rfl true (t1 e)) (al_mem q nofun)))))).mono fun m1 H => ⟨_, _, H⟩
      · have q := q_lt (ρ := Vl.at B C.sp M R [] m) (sp := C.sp) (cap := 14) a0.2 (v := C.sN) (a2.2.trans (by unfold Rcx.sN; rw [ite_eq_right e])) false (f1 (lt ▸ hl))
        exact (h.run bE0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a0.1 (al_mem a1.1 (al_mem a2.1 (al_mem (q_eq a2.2 rfl false (f1 e)) (al_mem q nofun)))))).mono fun m1 H => ⟨_, _, H⟩

/-- The slices. -/
theorem On.slices (hT : RtAt C.code C.base B rtB) (ho : C.Ok) (hk : C.BOk) : ∀ (j i : Nat) {M : Nat → UInt8} {R : Nat → UInt64} {m : X}, (C.r (C.tb + 96)).toNat - i ≤ j → i ≤ (C.r (C.tb + 96)).toNat → On C T B 429 M R [] m → read64 M (C.bp + 18446744073709551584) = UInt64.ofNat i →
    Reaches C.code C.base (fun m' => ∃ M' R', On C T B 927 M' R' [] m') m
  | j, i, M, R, m, hj, hi, h, hv => by
    have n56 := hk.c56
    have a0 := h.rdW ho (h.loc _) hk.w hv
    have a1 := h.rd ho (h.loc _) hk.tb
    have a2 := h.rd ho (e := .add (.ld (.mem 0) (.add (.x 5) (.k 18446744073709551608)) 8) (.k 96)) (a := C.tb + 96) (congrArg (· + (96 : UInt64)) a1.2) hk.c
    have a3 := h.rd ho (e := .add (.ld (.mem 0) (.add (.x 5) (.k 18446744073709551608)) 8) (.k 88)) (a := C.tb + 88) (congrArg (· + (88 : UInt64)) a1.2) hk.cb
    have lt : (UInt64.ofNat i < C.r (C.tb + 96)) = (i < (C.r (C.tb + 96)).toNat) := by rw [UInt64.lt_iff_toNat_lt, on (by omega)]
    by_cases hl : i < (C.r (C.tb + 96)).toNat
    · have go : Reaches C.code C.base (fun m' => ∃ M' R', On C T B 479 M' R' [] m' ∧ read64 M' (C.bp + 18446744073709551584) = UInt64.ofNat (i + 1) ∧ R' 6 = C.sc i) m := by
        refine (h.runW bG hT ho rfl (.of rfl rfl rfl rfl rfl rfl rfl) rfl (al_mem a0.1 (al_mem a1.1 (al_mem a2.1 (al_mem (q_lt a0.2 a2.2 true (t1 (lt ▸ hl))) (al_mem a3.1 (al_mem a0.1 nofun)))))) (h.loc _) hk.w hk.w64).mono fun m1 H =>
            ⟨_, _, H, ?_, ?_⟩
        · rw [read64_write64, ← succ_w, ← a0.2]; rfl
        · show Ex.w _ (.add (.add _ (.k 40960)) (.shl _ 6)) = _
          rw [Ex.w_add, Ex.w_add, Ex.w_shl, a0.2, a3.2]; rfl
      refine go.trans fun m1 ⟨M1, R1, H1, v1, e6⟩ => ?_
      obtain ⟨k0, k1, k2, k3⟩ := hk.sc i hl
      have b0 := H1.rd ho (e := .x 6) e6 k0
      have b1 := H1.rd ho (e := .add (.x 6) (.k 48)) (a := C.sc i + 48) (congrArg (· + (48 : UInt64)) e6) k1
      have b2 := H1.rd ho (e := .add (.x 6) (.k 16)) (a := C.sc i + 16) (congrArg (· + (16 : UInt64)) e6) k2
      have b3 : (Ex.add (.ld (.mem 0) (.add (.x 6) (.k 16)) 8) (.ld (.mem 0) (.x 6) 8)).w (Vl.at B C.sp M1 R1 [] m1) = C.r (C.sc i + 16) + C.r (C.sc i) := by rw [Ex.w_add, b2.2, b0.2]
      have back : Reaches C.code C.base (fun m' => ∃ R', On C T B 429 M1 R' [] m') m1 := by
        by_cases s0 : C.r (C.sc i) = 0
        · exact (H1.run bT0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem b0.1 (al_mem (q_eq b0.2 rfl true (t1 s0)) nofun))).mono fun m2 H => ⟨_, H⟩
        by_cases s1 : C.r (C.sc i + 48) < C.r (C.sc i)
        · exact (H1.run bT1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem b0.1 (al_mem (q_eq b0.2 rfl false (f1 s0)) (al_mem b1.1 (al_mem (q_lt b1.2 b0.2 true (t1 s1)) nofun))))).mono fun m2 H => ⟨_, H⟩
        by_cases s2 : C.r (C.sc i + 48) ≤ C.r (C.sc i + 16) + C.r (C.sc i)
        · have s3 : ¬ C.r (C.sc i) < C.r (C.sc i + 48) := by
            have := (k3.resolve_left s0).resolve_right fun q => by rw [UInt64.lt_iff_toNat_lt] at q; rw [UInt64.le_iff_toNat_le] at s2; omega
            rw [UInt64.lt_iff_toNat_lt]; rw [UInt64.le_iff_toNat_le] at this; omega
          have q2 : (Cn.q (.le (.ld (.mem 0) (.add (.x 6) (.k 48)) 8) (.add (.ld (.mem 0) (.add (.x 6) (.k 16)) 8) (.ld (.mem 0) (.x 6) 8))) true).holds (Vl.at B C.sp M1 R1 [] m1) C.sp 14 := by
            show decide (_ ≤ _) = true; rw [b1.2, b3]; exact decide_eq_true s2
          exact (H1.run bT3 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem b0.1 (al_mem (q_eq b0.2 rfl false (f1 s0)) (al_mem b1.1 (al_mem (q_lt b1.2 b0.2 false (f1 s1)) (al_mem b2.1 (al_mem q2 (al_mem (q_lt b0.2 b1.2 false (f1 s3)) nofun)))))))).mono fun m2 H => ⟨_, H⟩
        · have q2 : (Cn.q (.le (.ld (.mem 0) (.add (.x 6) (.k 48)) 8) (.add (.ld (.mem 0) (.add (.x 6) (.k 16)) 8) (.ld (.mem 0) (.x 6) 8))) false).holds (Vl.at B C.sp M1 R1 [] m1) C.sp 14 := by
            show decide (_ ≤ _) = false; rw [b1.2, b3]; exact decide_eq_false s2
          exact (H1.run bT2 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem b0.1 (al_mem (q_eq b0.2 rfl false (f1 s0)) (al_mem b1.1 (al_mem (q_lt b1.2 b0.2 false (f1 s1)) (al_mem b2.1 (al_mem q2 nofun))))))).mono fun m2 H => ⟨_, H⟩
      refine back.trans fun m2 ⟨R2, H2⟩ => ?_
      cases j with
      | zero => omega
      | succ j => exact On.slices hT ho hk j (i + 1) (by omega) hl H2 v1
    · exact (h.run bF hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a0.1 (al_mem a1.1 (al_mem a2.1 (al_mem (q_lt a0.2 a2.2 false (f1 (lt ▸ hl))) nofun))))).mono fun m1 H => ⟨_, _, H⟩

/-- **The piece is passed.** -/
theorem On.partB (h : On C T B 0 M R [] m) (hT : RtAt C.code C.base B rtB) (ho : C.Ok) (hk : C.BOk) : Reaches C.code C.base (fun m' => ∃ M' R', On C T B 1374 M' R' [] m') m := by
  refine (h.runW bI hT ho rfl (.of rfl rfl rfl rfl rfl rfl rfl) rfl (al_mem (h.rdW ho (h.loc _) hk.w rfl).1 nofun) (h.loc _) hk.w hk.w64).trans fun m1 H1 => ?_
  refine (On.slots hT ho hk _ 0 (Nat.le_refl _) (Nat.zero_le _) H1 (read64_write64 _ _ _)).trans fun m2 ⟨M2, R2, H2⟩ => ?_
  refine (H2.runW bJ hT ho rfl (.of rfl rfl rfl rfl rfl rfl rfl) rfl (al_mem (H2.rdW ho (H2.loc _) hk.w rfl).1 nofun) (H2.loc _) hk.w hk.w64).trans fun m3 H3 => ?_
  refine (On.slices hT ho hk _ 0 (Nat.le_refl _) (Nat.zero_le _) H3 (read64_write64 _ _ _)).trans fun m4 ⟨M4, R4, H4⟩ => ?_
  have a1 := H4.rd ho (H4.loc _) hk.tb
  have a2 := H4.rd ho (e := .add (.ld (.mem 0) (.add (.x 5) (.k 18446744073709551608)) 8) (.k 136)) (a := C.tb + 136) (congrArg (· + (136 : UInt64)) a1.2) hk.ar
  by_cases on : C.r (C.tb + 136) = 0
  · obtain ⟨k1, k2, le⟩ := hk.on.resolve_left fun h => h on
    have a3 := H4.rd ho (e := .add (.ld (.mem 0) (.add (.x 5) (.k 18446744073709551608)) 8) (.k 88)) (a := C.tb + 88) (congrArg (· + (88 : UInt64)) a1.2) hk.cb
    have b1 := H4.rd ho (e := .add (.ld (.mem 0) (.add (.ld (.mem 0) (.add (.x 5) (.k 18446744073709551608)) 8) (.k 88)) 8) (.k 48128)) (a := C.r (C.tb + 88) + 48128) (congrArg (· + (48128 : UInt64)) a3.2) k1
    have b2 := H4.rd ho (e := .add (.ld (.mem 0) (.add (.ld (.mem 0) (.add (.x 5) (.k 18446744073709551608)) 8) (.k 88)) 8) (.k 48136)) (a := C.r (C.tb + 88) + 48136) (congrArg (· + (48136 : UInt64)) a3.2) k2
    have q0 := q_eq (sp := C.sp) (cap := 14) (b := .k 0) a2.2 rfl true (t1 on)
    by_cases z : C.r (C.r (C.tb + 88) + 48128) = 0
    · exact (H4.run bZ1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a1.1 (al_mem a2.1 (al_mem q0 (al_mem a3.1 (al_mem b1.1 (al_mem (q_eq b1.2 rfl true (t1 z)) nofun))))))).mono fun m5 H5 => ⟨_, _, H5⟩
    · exact (H4.run bZ2 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a1.1 (al_mem a2.1 (al_mem q0 (al_mem a3.1 (al_mem b1.1 (al_mem (q_eq b1.2 rfl false (f1 z)) (al_mem b2.1
        (al_mem (q_lt b1.2 b2.2 false (f1 (UInt64.not_lt.mpr le))) nofun))))))))).mono fun m5 H5 => ⟨_, _, H5⟩
  · exact (H4.run bZ hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a1.1 (al_mem a2.1 (al_mem (q_eq a2.2 rfl false (f1 on)) nofun)))).mono fun m5 H5 => ⟨_, _, H5⟩
end
end Mvmproof.Gcp
