import Mvmproof.Proofs.CollSwapRun

/-!
# After the scan loop: the words for the other threads

The slices' block is told where the arena starts again, the arena's end is 0, the free pointer and the limit are put where other threads look for them.
-/
namespace Mvmproof.Gcp
open Mvmproof

goes_def sD7 := Cs.goes swD 15 [202] 145 (Cs.at 0) []
goes_def sD8 := Cs.goes swD 15 [213] 202 (Cs.at 0) []
goes_def sD9 := Cs.goes swD 15 [227] 213 (Cs.at 0) []
goes_def sDa := Cs.goes swD 15 [231] 227 (Cs.at 0) []
goes_def sDb := Cs.goes swD 15 [248] 231 (Cs.at 0) []
goes_def sDc := Cs.goes swD 15 [260] 248 (Cs.at 0) []
goes_def sDd := Cs.goes swD 15 [] 260 (Cs.at 0) [true]

variable [Gca]

section
variable {C : Rcx} {M1 M : Nat → UInt8} {p : Nat} {Z : Nat → Prop} {V : Nat → UInt64} {B : Nat} {R : Nat → UInt64} {m : X}

def cbE : Ex := .ld (.mem 0) (.add (.x 6) (.k 88)) 8
/-- 33 words of the slices' block: where the arena starts again, and 16 pairs of zeros. -/
def nl : List (Nat × Ex × Ex) := (List.range 32).reverse.map (fun i => (i + 12, .add cbE (.k (UInt64.ofNat (47152 + 64 * (i / 2) + 8 * (i % 2)))), .k 0)) ++ [(11, .add cbE (.k 48136), .x 8)]

theorem sD7' : ∃ s', Goes none swD 15 [202] 145 (Cs.at 0) [] (202, s', .off (.add (.x 6) (.k 88)) 8 :: nl.reverse.map fun q => .offw q.2.1 8) ∧ s'.st = [] ∧ s'.m = nest nl ∧ s'.g 5 = .x 5 ∧ s'.g 12 = .x 12 ∧ s'.g 14 = .x 14 ∧ s'.g 6 = .x 6 :=
  ⟨_, sD7, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sets_rng {ρ : Vl} (a : Nat → Ex) (l : List (Nat × Ex × Ex)) (j : Nat) : ∀ n, sets ρ V ((List.range n).reverse.map (fun i => (i + 12, a i, .k 0)) ++ l) j = if 12 ≤ j ∧ j < n + 12 then 0 else sets ρ V l j
  | 0 => by rw [ite_eq_right (by omega)]; rfl
  | n + 1 => by
    rw [List.range_succ, List.reverse_append]
    show (if j = n + 12 then 0 else sets ρ V ((List.range n).reverse.map (fun i => (i + 12, a i, .k 0)) ++ l) j) = _
    rw [sets_rng a l j n]
    by_cases e : j = n + 12
    · rw [ite_eq_left e, ite_eq_left (by omega)]
    · rw [ite_eq_right e]
      by_cases e' : 12 ≤ j ∧ j < n + 12
      · rw [ite_eq_left e', ite_eq_left (by omega)]
      · rw [ite_eq_right e', ite_eq_right (by omega)]

/-- What is in the words then. -/
def Vf (V : Nat → UInt64) (la : UInt64) (j : Nat) : UInt64 := if 12 ≤ j ∧ j < 44 then 0 else if j = 11 then la else V j

section
variable [Oth]
/-- The words of the other threads' slices. -/
theorem Fr.d3 (hb0 : bareM = false) (h : Fr C M1 p) (hZ : ∀ y, Z y → C.G.Qz y) (hT : CAt C.code C.base B none swD) (hM : Mm C M1 Z V M) (hR : Rd C p R) (h6 : R 6 = C.tb) (h8 : R 8 = UInt64.ofNat C.G.la) (H : Pt B C.sp 15 C.z 145 M R [] m) :
    Rch C.code C.base (Tl C M1 Z (set (Vf V (UInt64.ofNat C.G.la)) 10 0) (Rd C p) B 213) m := by
  have ⟨ho, hf, hA, h0, _, _, _, _⟩ := h
  have s1 : Rch C.code C.base (Tl C M1 Z (Vf V (UInt64.ofNat C.G.la)) (fun R => Rd C p R ∧ R 6 = C.tb) B 202) m := by
    obtain ⟨s', g, e1, e2, e5, e12, e14, e6⟩ := sD7'
    have a1 := hM.rd hf ho h0 (a := C.tb + 88) (by simp [Rcx.rd0, hb0]) (ρ := Vl.at B C.sp M R [] m) rfl (e := .add (.x 6) (.k 88)) (congrArg (· + (88 : UInt64)) h6)
    have cb : cbE.w (Vl.at B C.sp M R [] m) = C.cb := a1.2
    have hl : ∀ q ∈ nl, (q.1 < nW ∧ 10 ≤ q.1) ∧ q.2.1.w (Vl.at B C.sp M R [] m) = C.wd q.1 := fun q hq => by
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
        have hi := List.mem_range.mp (List.mem_reverse.mp hi)
        exact ⟨⟨nW_i hb0 (by show i + 12 < 44; omega), by show 10 ≤ i + 12; omega⟩, congrArg (· + UInt64.ofNat (47152 + 64 * (i / 2) + 8 * (i % 2))) cb⟩
      · obtain rfl := List.mem_singleton.mp hq
        exact ⟨⟨nW_i hb0 (by decide), by decide⟩, congrArg (· + (48136 : UInt64)) cb⟩
    refine Tl.go g hT h.F e1 H (al_mem a1.1 fun c hc => ?_) ?_ ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
      have := hl q (List.mem_reverse.mp hq)
      exact hf.wr ho this.1.1 (.inr this.1.2) this.2
    · rw [e2]
      have := hM.nest hf ho hZ (ρ := Vl.at B C.sp M R [] m) rfl nl fun q hq => ⟨(hl q hq).1.1, (hl q hq).2⟩
      refine ⟨this.fr, this.zr, fun i hi => (this.v i hi).trans ?_⟩
      unfold nl; rw [sets_rng]; unfold Vf
      show _ = if 12 ≤ i ∧ i < 32 + 12 then _ else _
      congr 1
      show (if i = 11 then R 8 else V i) = _
      rw [h8]
    · show (s'.g 5).w _ = _; rw [e5]; exact hR.r5
    · show (s'.g 12).w _ = _; rw [e12]; exact hR.r12
    · show (s'.g 14).w _ = _; rw [e14]; exact hR.r14
    · show (s'.g 6).w _ = _; rw [e6]; exact h6
  refine s1.trans fun m1 ⟨M2, R2, h2, ⟨hR2, e6⟩, H2⟩ => ?_
  -- the arena's end: 0
  have eA : (Ex.add (.x 6) (.k 136)).w (Vl.at B C.sp M2 R2 [] m1) = C.wd 10 := congrArg (· + (136 : UInt64)) e6
  refine Tl.go sD8 hT h.F rfl H2 (al_mem (hf.wr ho (i := 10) (nW_i hb0 (by decide)) (by decide) eA) nofun) ?_ ⟨hR2.r5, hR2.r12, hR2.r14⟩
  exact h2.wr hf ho hZ (i := 10) (nW_i hb0 (by decide)) eA _
end

/-- With no other thread running, any of the words. -/
theorem wrN (hf : C.Fin0) (ho : C.Ok) {i : Nat} (hi : i < nW) {ρ : Vl} {e : Ex} (he : e.w ρ = C.wd i) : (Cn.offw e 8).holds ρ C.sp 15 := fun j hj => by
  rw [he]; exact ⟨(ho.kp _ ((hf.kw i hi).1 j hj)).2.2.2.2, id, id⟩

/-- **The free pointer, the limit, the flag**: to the registers. -/
theorem Fr.d4 (hb0 : bareM = false) (hf' : C.Fin) (h : Fr C M1 p) (hZ : ∀ y, Z y → C.G.Qz y) (hT : CAt C.code C.base B none swD) (hM : Mm C M1 Z V M) (hR : Rd C p R) (H : Pt B C.sp 15 C.z 213 M R [] m) :
    Reaches C.code C.base (Tl C M1 Z (set (set (set (set V 4 (UInt64.ofNat p)) 5 (UInt64.ofNat (C.lm p))) 8 (V 3)) 6 0) (Rd C p) B 2331) m := by
  have ⟨ho, hf, hA, h0, _, _, _, _⟩ := h
  have s2 : Reaches C.code C.base (Tl C M1 Z V (Rd C p) B 213) m := .done ⟨_, _, hM, hR, H⟩
  refine s2.trans fun m2 ⟨M3, R3, h3, hR3, H3⟩ => ?_
  have s3 : Reaches C.code C.base (Tl C M1 Z (set V 4 (UInt64.ofNat p)) (fun R => Rd C p R ∧ R 0 = 0x10000040) B 227) m2 := by
    have eA : (Ex.k 0x10000070).w (Vl.at B C.sp M3 R3 [] m2) = C.wd 4 := rfl
    refine Rch.reaches (Tl.go sD9 hT h.F rfl H3 (al_mem (wrN hf ho (i := 4) (nW_i hb0 (by decide)) eA) nofun) ?_ ⟨⟨hR3.r5, hR3.r12, hR3.r14⟩, rfl⟩)
    show Mm C M1 Z _ (write64 M3 (Ex.w _ _) (R3 12))
    rw [hR3.r12]; exact h3.wr hf ho hZ (i := 4) (nW_i hb0 (by decide)) eA _
  refine s3.trans fun m3 ⟨M4, R4, h4, ⟨hR4, e0⟩, H4⟩ => ?_
  have s4 : Reaches C.code C.base (Tl C M1 Z (set (set V 4 (UInt64.ofNat p)) 5 (UInt64.ofNat (C.lm p))) (Rd C p) B 231) m3 := by
    have eA : (Ex.add (.x 0) (.k 56)).w (Vl.at B C.sp M4 R4 [] m3) = C.wd 5 := (congrArg (· + (56 : UInt64)) e0).trans rfl
    refine Rch.reaches (Tl.go sDa hT h.F rfl H4 (al_mem (wrN hf ho (i := 5) (nW_i hb0 (by decide)) eA) nofun) ?_ ⟨hR4.r5, hR4.r12, hR4.r14⟩)
    show Mm C M1 Z _ (write64 M4 (Ex.w _ _) (R4 14))
    rw [hR4.r14]; exact h4.wr hf ho hZ (i := 5) (nW_i hb0 (by decide)) eA _
  refine s4.trans fun m4 ⟨M5, R5, h5, hR5, H5⟩ => ?_
  have s5 : Reaches C.code C.base (Tl C M1 Z (set (set (set V 4 (UInt64.ofNat p)) 5 (UInt64.ofNat (C.lm p))) 8 (V 3)) (Rd C p) B 248) m4 := by
    have eA : (Ex.add (.x 41) (.k 0x10005010)).w (Vl.at B C.sp M5 R5 [] m4) = C.wd 8 := congrArg (· + (0x10005010 : UInt64)) (show m4.fs = C.z.1 from congrArg Prod.fst H5.sg)
    have b := h5.rdw hf ho (i := 3) (nW_4 (by decide)) (ρ := Vl.at B C.sp M5 R5 [] m4) rfl (e := .k 0x10000060) rfl
    refine Rch.reaches (Tl.go sDb hT h.F rfl H5 (al_mem b.1 (al_mem (wrN hf ho (i := 8) (nW_i hb0 (by decide)) eA) nofun)) ?_ ⟨hR5.r5, hR5.r12, hR5.r14⟩)
    show Mm C M1 Z _ (write64 M5 (Ex.w _ _) (Ex.w _ _))
    rw [b.2]; exact h5.wr hf ho hZ (i := 8) (nW_i hb0 (by decide)) eA _
  refine s5.trans fun m5 ⟨M6, R6, h6, hR6, H6⟩ => ?_
  have s6 : Reaches C.code C.base (Tl C M1 Z (set (set (set (set V 4 (UInt64.ofNat p)) 5 (UInt64.ofNat (C.lm p))) 8 (V 3)) 6 0) (Rd C p) B 260) m5 :=
    Rch.reaches <| Tl.go sDc hT h.F rfl H6 (al_mem (wrN hf ho (i := 6) (nW_i hb0 (by decide)) rfl) nofun) (h6.wr hf ho hZ (i := 6) (nW_i hb0 (by decide)) rfl _) ⟨hR6.r5, hR6.r12, hR6.r14⟩
  refine s6.trans fun m6 ⟨M7, R7, h7, hR7, H7⟩ => ?_
  have a1 := h7.rd hf ho h0 (a := 0x10000DA8) (by simp [Rcx.rd0, hb0]) (ρ := Vl.at B C.sp M7 R7 [] m6) rfl (e := .k 0x10000DA8) rfl
  have a2 := h7.rdT hb0 hf' ho h0 (ρ := Vl.at B C.sp M7 R7 [] m6) rfl (e := .add (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0x130c8)) (congrArg (· + (0x130c8 : UInt64)) a1.2)
  exact Rch.reaches <| Tl.go sDd hT h.F rfl H7 (al_mem a1.1 (al_mem a2.1 (al_mem (q_eq a2.2 rfl true (t1 rfl)) nofun))) h7 ⟨hR7.r5, hR7.r12, hR7.r14⟩
end
end Mvmproof.Gcp
