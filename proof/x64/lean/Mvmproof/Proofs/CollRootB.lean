import Mvmproof.Proofs.CollStop

/-!
# The other threads, and the arena's slices

The second piece (`rtB`).  The slots of the thread table are gone through; for each other thread that has published a stack its roots are looked at (`On.thread`), the others are passed over.
The slices are gone through and passed over: each is unused or empty.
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

/-- What the scan of the thread table, of the slices and of the arena asks. -/
structure Rcx.BOk (C : Rcx) : Prop where
  tb : C.Kw (C.bp + 18446744073709551608)
  me : C.Kw (C.bp + 18446744073709551600)
  /-- the word the loops count in -/
  w : ∀ i : Nat, i < 8 → C.W (C.bp + 18446744073709551584 + i.toUInt64).toNat
  w64 : (C.bp + 18446744073709551584).toNat + 8 < 2 ^ 64
  n : C.Kw (C.tb + 248)
  n56 : C.sN.toNat < 2 ^ 56
  /-- a slot is this thread's, or its state is 0 (it takes no part), or no stack is published there (its thread is being made, and holds nothing); or that thread is stopped -/
  sl : ∀ i, i < C.sN.toNat → UInt64.ofNat (i + 1) <<< 1 = C.r (C.bp + 18446744073709551600) ∨ (C.Kw (C.sl i + 104) ∧ (C.r (C.sl i + 104) = 0 ∨ C.Kw (C.sl i + 112) ∧ (C.r (C.sl i + 112) = 0 ∨ C.TOk (C.sl i) ∧ (∀ j : Nat, j < 8 → C.W (C.w5 + j.toUInt64).toNat) ∧ C.w5.toNat + 8 < 2 ^ 64)))
  c : C.Kw (C.tb + 96)
  c56 : (C.r (C.tb + 96)).toNat < 2 ^ 56
  cb : C.Kw (C.tb + 88)
  /-- a slice is unused, or its pointer is not in it, or nothing is in it -/
  sc : ∀ i, i < (C.r (C.tb + 96)).toNat → C.Kw (C.sc i) ∧ C.Kw (C.sc i + 48) ∧ C.Kw (C.sc i + 16) ∧
    (C.r (C.sc i) = 0 ∨ C.r (C.sc i + 48) ≤ C.r (C.sc i) ∨ C.r (C.sc i + 16) + C.r (C.sc i) < C.r (C.sc i + 48))
  /-- objects are taken from the arena: it is no root; or nothing is in it -/
  ar : C.Kw (C.tb + 136)
  on : C.r (C.tb + 136) ≠ 0 ∨ C.Kw (C.r (C.tb + 88) + 48128) ∧ C.Kw (C.r (C.tb + 88) + 48136) ∧ C.r (C.r (C.tb + 88) + 48136) ≤ C.r (C.r (C.tb + 88) + 48128)

/-- The roots of the thread whose record is slot `i`, if it is another one that has published a stack. -/
def Rcx.RB1 (C : Rcx) (i c : Nat) : Prop := UInt64.ofNat (i + 1) <<< 1 ≠ C.r (C.bp + 18446744073709551600) ∧ C.r (C.sl i + 104) ≠ 0 ∧ C.r (C.sl i + 112) ≠ 0 ∧ C.TR (C.sl i) c
/-- **The roots of the threads that are stopped**, from slot `i` on. -/
def Rcx.RB (C : Rcx) (i c : Nat) : Prop := ∃ k, i ≤ k ∧ k < C.sN.toNat ∧ C.RB1 k c
theorem Rcx.RB.next {i c : Nat} (h : C.RB i c) : C.RB1 i c ∨ C.RB (i + 1) c := by
  obtain ⟨k, h1, h2, h3⟩ := h
  rcases Nat.eq_or_lt_of_le h1 with rfl | l
  · exact .inl h3
  · exact .inr ⟨k, l, h2, h3⟩

theorem succ_w (i : Nat) : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := (UInt64.ofNat_add _ _).symm

/-- The slots. -/
theorem On.slots (hT : RtAt C.code C.base B rtB) (ho : C.Ok) (hA : B + 7695 = C.A) (hB : B + 1374 < 2 ^ 64) (hk : C.BOk) (hX : ∀ a, ¬ C.Xb a) (hd : ∀ c, C.RB 0 c → C.D c) : ∀ (j i : Nat) {T : Nat → Prop} {M : Nat → UInt8} {R : Nat → UInt64} {m : X}, C.sN.toNat - i ≤ j → i ≤ C.sN.toNat → On C T B 8 M R [] m → read64 M (C.bp + 18446744073709551584) = UInt64.ofNat i →
    Reaches C.code C.base (fun m' => ∃ M' R', On C (fun c => T c ∨ C.RB i c) B 421 M' R' [] m') m
  | j, i, T, M, R, m, hj, hi, h, hv => by
    have n56 := hk.n56
    have a0 := h.rdW ho (h.loc _) hk.w hv
    have a1 := h.rd ho (h.loc _) hk.tb
    have a2 := h.rd ho (e := .add (.ld (.mem 0) (.add (.x 5) (.k 18446744073709551608)) 8) (.k 248)) (a := C.tb + 248) (congrArg (· + (248 : UInt64)) a1.2) hk.n
    have lt : (UInt64.ofNat i < C.sN) = (i < C.sN.toNat) := by rw [UInt64.lt_iff_toNat_lt, on (by omega)]
    by_cases hl : i < C.sN.toNat
    · have go : Reaches C.code C.base (fun m' => ∃ M' R', On C T B 81 M' R' [] m' ∧ read64 M' (C.bp + 18446744073709551584) = UInt64.ofNat (i + 1) ∧ R' 6 = C.sl i ∧ R' 7 = UInt64.ofNat (i + 1)) m := by
        by_cases e : C.r (C.tb + 248) = 0
        · have q := q_lt (ρ := Vl.at B C.sp M R [] m) (sp := C.sp) (cap := 14) a0.2 (b := .k 16) (v := C.sN) (by unfold Rcx.sN; rw [ite_eq_left e]; rfl) true (t1 (lt ▸ hl))
          refine (h.runW bN1 hT ho rfl (.of rfl rfl rfl rfl rfl rfl rfl) rfl (al_mem a0.1 (al_mem a1.1 (al_mem a2.1 (al_mem (q_eq a2.2 rfl true (t1 e)) (al_mem q (al_mem a1.1 (al_mem a0.1 nofun))))))) (h.loc _) hk.w hk.w64 fun b _ _ => hX b).mono fun m1 H =>
            ⟨_, _, H, ?_, ?_, ?_⟩
          · rw [read64_write64, ← succ_w, ← a0.2]; rfl
          · show Ex.w _ (.add (.add (.shl _ 7) (.k 256)) _) = _
            rw [Ex.w_add, Ex.w_add, Ex.w_shl, a0.2, a1.2]; rfl
          · show Ex.w _ (.add _ _) = _
            rw [Ex.w_add, a0.2, ← succ_w]; rfl
        · have q := q_lt (ρ := Vl.at B C.sp M R [] m) (sp := C.sp) (cap := 14) a0.2 (v := C.sN) (a2.2.trans (by unfold Rcx.sN; rw [ite_eq_right e])) true (t1 (lt ▸ hl))
          refine (h.runW bN0 hT ho rfl (.of rfl rfl rfl rfl rfl rfl rfl) rfl (al_mem a0.1 (al_mem a1.1 (al_mem a2.1 (al_mem (q_eq a2.2 rfl false (f1 e)) (al_mem q (al_mem a1.1 (al_mem a0.1 nofun))))))) (h.loc _) hk.w hk.w64 fun b _ _ => hX b).mono fun m1 H =>
            ⟨_, _, H, ?_, ?_, ?_⟩
          · rw [read64_write64, ← succ_w, ← a0.2]; rfl
          · show Ex.w _ (.add (.add (.shl _ 7) (.k 256)) _) = _
            rw [Ex.w_add, Ex.w_add, Ex.w_shl, a0.2, a1.2]; rfl
          · show Ex.w _ (.add _ _) = _
            rw [Ex.w_add, a0.2, ← succ_w]; rfl
      refine go.trans fun m1 ⟨M1, R1, H1, v1, e6, e7⟩ => ?_
      have b0 := H1.rd ho (H1.loc _) hk.me
      have e7' : (Ex.shl (.x 7) 1).w (Vl.at B C.sp M1 R1 [] m1) = UInt64.ofNat (i + 1) <<< 1 := congrArg (· <<< (1 : UInt64)) e7
      have no : ∀ {M' : Nat → UInt8} {R' : Nat → UInt64} {m' : X}, On C T B 8 M' R' [] m' → (∀ c, ¬ C.RB1 i c) → On C (fun c => T c ∨ C.RB1 i c) B 8 M' R' [] m' := fun H n => H.mono fun c hc => hc.elim id fun q => absurd q (n c)
      have back : Reaches C.code C.base (fun m' => ∃ M' R', On C (fun c => T c ∨ C.RB1 i c) B 8 M' R' [] m' ∧ read64 M' (C.bp + 18446744073709551584) = UInt64.ofNat (i + 1)) m1 := by
        by_cases s0 : UInt64.ofNat (i + 1) <<< 1 = C.r (C.bp + 18446744073709551600)
        · exact (H1.run bS0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem b0.1 (al_mem (q_eq e7' b0.2 true (t1 s0)) nofun))).mono fun m2 H => ⟨_, _, no H fun c q => q.1 s0, v1⟩
        · obtain ⟨k1, k2⟩ := (hk.sl i hl).resolve_left s0
          have b1 := H1.rd ho (e := .add (.x 6) (.k 104)) (a := C.sl i + 104) (congrArg (· + (104 : UInt64)) e6) k1
          by_cases s1 : C.r (C.sl i + 104) = 0
          · exact (H1.run bS1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem b0.1 (al_mem (q_eq e7' b0.2 false (f1 s0)) (al_mem b1.1 (al_mem (q_eq b1.2 rfl true (t1 s1)) nofun))))).mono fun m2 H => ⟨_, _, no H fun c q => q.2.1 s1, v1⟩
          · obtain ⟨k3, k4⟩ := k2.resolve_left s1
            have b2 := H1.rd ho (e := .add (.x 6) (.k 112)) (a := C.sl i + 112) (congrArg (· + (112 : UInt64)) e6) k3
            by_cases s2 : C.r (C.sl i + 112) = 0
            · exact (H1.run bS2 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem b0.1 (al_mem (q_eq e7' b0.2 false (f1 s0)) (al_mem b1.1 (al_mem (q_eq b1.2 rfl false (f1 s1)) (al_mem b2.1 (al_mem (q_eq b2.2 rfl true (t1 s2)) nofun))))))).mono fun m2 H => ⟨_, _, no H fun c q => q.2.2.1 s2, v1⟩
            obtain ⟨tk, w5, l5⟩ := k4.resolve_left s2
            have b3 := H1.rd ho (e := .add (.x 6) (.k 56)) (a := C.sl i + 56) (congrArg (· + (56 : UInt64)) e6) tk.w
            have b4 := (H1.rdW ho (H1.loc _) w5 rfl).1
            refine (H1.runW sI hT ho rfl (.of rfl rfl rfl rfl rfl rfl rfl) rfl (al_mem b0.1 (al_mem (q_eq e7' b0.2 false (f1 s0)) (al_mem b1.1 (al_mem (q_eq b1.2 rfl false (f1 s1)) (al_mem b2.1 (al_mem (q_eq b2.2 rfl false (f1 s2))
              (al_mem b3.1 (al_mem b4 nofun)))))))) (H1.loc _) w5 l5 fun b _ _ => hX b).trans fun m2 H2 => ?_
            rw [b3.2] at H2
            have v4 : read64 (write64 M1 (C.bp + 18446744073709551576) (C.r (C.sl i + 56))) (C.bp + 18446744073709551584) = UInt64.ofNat (i + 1) := by
              rw [← v1]
              refine read64_agree fun k hk => write64_other _ _ _ _ ?_
              have hk' : k.toUInt64.toNat = k := toU (by omega)
              have := toNat_lt64 C.bp
              simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow, hk'] at *; omega
            let S : Nat → Prop := fun b => ∃ k : Nat, k < 8 ∧ (b = (C.bp + 18446744073709551584 + k.toUInt64).toNat ∨ b = (C.w5 + k.toUInt64).toNat)
            have hS : ∀ b, S b → C.W b ∧ b < 2 ^ 64 := fun b ⟨k, hk', q⟩ => by
              rcases q with rfl | rfl
              · exact ⟨hk.w k hk', toNat_lt64 _⟩
              · exact ⟨w5 k hk', toNat_lt64 _⟩
            refine ((H2.hold S).thread (r := C.sl i) hT (ho.kpt hS) hA hB e6 ⟨tk.w, tk.sp, tk.tp, tk.c, tk.c', tk.mv, ⟨tk.hf.d, tk.hf.c, tk.hf.s⟩⟩ (fun k hk => ⟨k, hk, .inr rfl⟩) (read64_write64 _ _ _)
              fun c hc => hd c ⟨i, Nat.zero_le _, hl, s0, s1, s2, hc⟩).mono fun m3 ⟨M3, R3, H3⟩ => ?_
            obtain ⟨H3, ek⟩ := H3.free hX
            exact ⟨M3, R3, H3.mono fun c hc => hc.imp id fun q => q.2.2.2, (read64_agree fun k hk => ek _ ⟨k, hk, .inl rfl⟩).trans v4⟩
      refine back.trans fun m2 ⟨M2, R2, H2, v2⟩ => ?_
      cases j with
      | zero => omega
      | succ j =>
        exact (On.slots hT ho hA hB hk hX hd j (i + 1) (by omega) hl H2 v2).mono fun m3 ⟨M3, R3, H3⟩ => ⟨M3, R3, H3.mono fun c hc => hc.elim (fun q => .inl (.inl q)) fun q => q.next.elim (fun q => .inl (.inr q)) .inr⟩
    · by_cases e : C.r (C.tb + 248) = 0
      · have q := q_lt (ρ := Vl.at B C.sp M R [] m) (sp := C.sp) (cap := 14) a0.2 (b := .k 16) (v := C.sN) (by unfold Rcx.sN; rw [ite_eq_left e]; rfl) false (f1 (lt ▸ hl))
        exact (h.run bE1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a0.1 (al_mem a1.1 (al_mem a2.1 (al_mem (q_eq a2.2 rfl true (t1 e)) (al_mem q nofun)))))).mono fun m1 H => ⟨_, _, H.mono fun c hc => hc.elim id fun ⟨_, h1, h2, _⟩ => absurd (Nat.lt_of_le_of_lt h1 h2) hl⟩
      · have q := q_lt (ρ := Vl.at B C.sp M R [] m) (sp := C.sp) (cap := 14) a0.2 (v := C.sN) (a2.2.trans (by unfold Rcx.sN; rw [ite_eq_right e])) false (f1 (lt ▸ hl))
        exact (h.run bE0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a0.1 (al_mem a1.1 (al_mem a2.1 (al_mem (q_eq a2.2 rfl false (f1 e)) (al_mem q nofun)))))).mono fun m1 H => ⟨_, _, H.mono fun c hc => hc.elim id fun ⟨_, h1, h2, _⟩ => absurd (Nat.lt_of_le_of_lt h1 h2) hl⟩

/-- The slices. -/
theorem On.slices (hT : RtAt C.code C.base B rtB) (ho : C.Ok) (hk : C.BOk) (hX : ∀ a, ¬ C.Xb a) : ∀ (j i : Nat) {M : Nat → UInt8} {R : Nat → UInt64} {m : X}, (C.r (C.tb + 96)).toNat - i ≤ j → i ≤ (C.r (C.tb + 96)).toNat → On C T B 429 M R [] m → read64 M (C.bp + 18446744073709551584) = UInt64.ofNat i →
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
        refine (h.runW bG hT ho rfl (.of rfl rfl rfl rfl rfl rfl rfl) rfl (al_mem a0.1 (al_mem a1.1 (al_mem a2.1 (al_mem (q_lt a0.2 a2.2 true (t1 (lt ▸ hl))) (al_mem a3.1 (al_mem a0.1 nofun)))))) (h.loc _) hk.w hk.w64 fun b _ _ => hX b).mono fun m1 H =>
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
      | succ j => exact On.slices hT ho hk hX j (i + 1) (by omega) hl H2 v1
    · exact (h.run bF hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a0.1 (al_mem a1.1 (al_mem a2.1 (al_mem (q_lt a0.2 a2.2 false (f1 (lt ▸ hl))) nofun))))).mono fun m1 H => ⟨_, _, H⟩

/-- **The piece is passed.** -/
theorem On.partB (h : On C T B 0 M R [] m) (hT : RtAt C.code C.base B rtB) (ho : C.Ok) (hA : B + 7695 = C.A) (hB : B + 1374 < 2 ^ 64) (hk : C.BOk) (hX : ∀ a, ¬ C.Xb a) (hd : ∀ c, C.RB 0 c → C.D c) :
    Reaches C.code C.base (fun m' => ∃ M' R', On C (fun c => T c ∨ C.RB 0 c) B 1374 M' R' [] m') m := by
  refine (h.runW bI hT ho rfl (.of rfl rfl rfl rfl rfl rfl rfl) rfl (al_mem (h.rdW ho (h.loc _) hk.w rfl).1 nofun) (h.loc _) hk.w hk.w64 fun b _ _ => hX b).trans fun m1 H1 => ?_
  refine (On.slots hT ho hA hB hk hX hd _ 0 (Nat.le_refl _) (Nat.zero_le _) H1 (read64_write64 _ _ _)).trans fun m2 ⟨M2, R2, H2⟩ => ?_
  refine (H2.runW bJ hT ho rfl (.of rfl rfl rfl rfl rfl rfl rfl) rfl (al_mem (H2.rdW ho (H2.loc _) hk.w rfl).1 nofun) (H2.loc _) hk.w hk.w64 fun b _ _ => hX b).trans fun m3 H3 => ?_
  refine (On.slices hT ho hk hX _ 0 (Nat.le_refl _) (Nat.zero_le _) H3 (read64_write64 _ _ _)).trans fun m4 ⟨M4, R4, H4⟩ => ?_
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
