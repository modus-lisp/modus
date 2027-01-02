import Mvmproof.Proofs.CollFull

/-!
# After the scan loop: the pieces run

From the end of the loop to the return, for one thread and no old space: the marks of the space that is left are cleared (`Fr.a`), the spaces are swapped and the
limit is set (`Fr.sw`), the lock arena and its marks are cleared (`Fr.d1`, `Fr.d2`).  The words for the other threads: `CollSwapWds.lean`.
-/
namespace Mvmproof.Gcp
open Mvmproof

goes_at oLoop sA0 := Cs.goes swA 15 [1028] 401 (Cs.at0 1) [false, false, false, true]
goes_at oLoop sA3 := Cs.goes swA 15 [1028] 401 (Cs.at0 1) [false, true, false, true]
goes_at oLoop sA1 := Cs.goes swA 15 [1070] 1028 (Cs.at0 0) []
goes_at oLoop sA2 := Cs.goes swA 15 [1585] 1070 (Cs.at0 0) []
goes_at oSwB sB := Cs.goes swB 15 [] 0 (Cs.at0 0) [false, false, true, false, false, true]
goes_at oSwB sB1 := Cs.goes swB 15 [] 0 (Cs.at0 0) [true, false, true, true, false, true]
goes_at oSwC sC0 := Cs.goes swC 15 [74] 0 (Cs.at0 0) [false, false]
goes_at oSwC sC4 := Cs.goes swC 15 [74] 0 (Cs.at0 0) [true, false]
goes_at oSwC sC1 := Cs.goes swC 15 [78] 74 (Cs.at0 0) []
goes_def sC2 := Cs.goes swC 15 [] 78 (Cs.at0 0) [true, true, true]
goes_def sC5 := Cs.goes swC 15 [] 78 (Cs.at0 0) [true, true, false]
goes_def sC7 := Cs.goes swC 15 [] 78 (Cs.at0 0) [true, false, true]
goes_def sC3 := Cs.goes swC 15 [] 78 (Cs.at0 0) [false, true, true]
goes_def sC6 := Cs.goes swC 15 [] 78 (Cs.at0 0) [false, true, false]
goes_def sC8 := Cs.goes swC 15 [] 78 (Cs.at0 0) [false, false, true]
goes_def sD0 := Cs.goes swD 15 [12] 0 (Cs.at 0) []
goes_def sD1 := Cs.goes swD 15 [21] 12 (Cs.at 0) []
goes_def sD2 := Cs.goes swD 15 [25] 21 (Cs.at 0) []
goes_def sD3 := Cs.goes swD 15 [68] 25 (Cs.at 0) [false, false]
goes_def sDz := Cs.goes swD 15 [213] 25 (Cs.at 0) [false, true]
goes_def sD4 := Cs.goes swD 15 [112] 68 (Cs.at 0) []
goes_def sD5 := Cs.goes swD 15 [131] 112 (Cs.at 0) []
goes_def sD6 := Cs.goes swD 15 [145] 131 (Cs.at 0) []

/-! The kernel's own: the limit, and the count of collections. -/
own_at oSwC kL0 := 15 78 2619 (Cs.at0 0) [true]
own_at oSwC kL1 := 15 78 2619 (Cs.at0 0) [false]

variable [Gca] [Oth]

omit [Gca] [Oth] in
theorem shr7 {n : Nat} (h : n < 2 ^ 64) : UInt64.ofNat n >>> (UInt64.ofNat 7 &&& 63) = UInt64.ofNat (n / 128) := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftRight, on h, on (by omega), show (UInt64.ofNat 7 &&& 63).toNat % 64 = 7 from rfl, Nat.shiftRight_eq_div_pow]
omit [Gca] [Oth] in
theorem ofs {a b : Nat} (h : b ≤ a) : UInt64.ofNat a - UInt64.ofNat b = UInt64.ofNat (a - b) := (UInt64.ofNat_sub h).symm

/-- What is so all the way.  `M1`: memory at the end of the loop, `p`: the end of the copies. -/
structure Fr (C : Rcx) (M1 : Nat → UInt8) (p : Nat) : Prop where
  ho : C.Ok
  hf : C.Fin0
  at_ : C.G.At C.M0
  k : ∀ y, C.K y → M1 y = C.M0 y
  d88 : read64 M1 0x10000D88 = 0
  p1 : C.G.ts ≤ p
  p2 : p ≤ C.G.te
  F : Fit C.sp 15

/-- The registers that stay. -/
structure Rg (C : Rcx) (p : Nat) (R : Nat → UInt64) : Prop where
  r3 : R 3 = UInt64.ofNat C.G.lo
  r5 : R 5 = C.bp
  r13 : R 13 = UInt64.ofNat p

section
variable {C : Rcx} {M1 M : Nat → UInt8} {p : Nat} {Z : Nat → Prop} {V : Nat → UInt64} {B : Nat} {R : Nat → UInt64} {m : X}

/-- Filling. -/
theorem offb_ok {ρ : Vl} {e n : Ex} {a k : Nat} (he : e.w ρ = UInt64.ofNat a) (hn : (n.w ρ).toNat = k) (h64 : a + k ≤ 2 ^ 64) (h : ∀ y, a ≤ y → y < a + k → Ofw C.sp 15 y) : (Cn.offb e n).holds ρ C.sp 15 := fun i hi => by
  rw [hn] at hi; rw [he, an (by omega)]; exact h _ (by omega) (by omega)

theorem Rcx.Fin0.mk64 (hf : C.Fin0) (ho : C.Ok) (k : Bool) : C.G.base k + (C.G.lo - C.G.pb) / 128 + (C.G.hi - C.G.lo) / 128 < 2 ^ 64 ∧ C.G.base k + (C.G.la - C.G.pb) / 128 + (C.G.lb - C.G.la) / 128 < 2 ^ 64 := by
  have := ho.ok.bm.bk k; have := hf.cv; have := ho.ok.ne; unfold Bm.len at *; omega

theorem Fr.b (h : Fr C M1 p) : C.r 0x10000E18 = UInt64.ofNat C.G.b := h.at_.bm.b
theorem Fr.c (h : Fr C M1 p) : C.r 0x10000E18 + C.r 0x10000F98 = UInt64.ofNat C.G.c := h.at_.bm.c
theorem Fr.pb (h : Fr C M1 p) : C.r 0x10000E00 = UInt64.ofNat C.G.pb := h.at_.bm.pb

theorem Fr.off88 (h : Fr C M1 p) (hM : Mm C M1 Z V M) {ρ : Vl} (hρ : ρ.m 0 = M) : (Cn.off (.k 0x10000D88) 8).holds ρ C.sp 15 ∧ (Ex.ld (.mem 0) (.k 0x10000D88) 8).w ρ = 0 := by
  have ⟨ho, hf, _, _, h88, _, _, _⟩ := h
  have r := (ho.rt _ hf.d88.1).2.2
  have e : ∀ i : Nat, i < 8 → ((0x10000D88 : UInt64) + i.toUInt64).toNat = 0x10000D88 + i := fun i hi => an (a := 0x10000D88) (i := i) (by omega)
  refine ⟨fun i hi => by show Ofr C.sp 15 ((0x10000D88 : UInt64) + i.toUInt64).toNat; rw [e i hi]; exact ⟨(r i hi).2.2.2.2, ho.rO _ hf.d88.1 i hi⟩, ?_⟩
  show readZ (ρ.m 0) 0x10000D88 8 = 0
  rw [readZ_8, hρ, ← h88]
  refine read64_agree fun i hi => ?_
  rw [e i hi]
  refine hM.fr _ (by omega) ?_
  rintro (q | ⟨j, hj, q⟩)
  · exact (hf.qz ho q).elim (r i hi).2.1 (r i hi).1
  · exact (r i hi).2.2.1 (Kw.at (hf.kw j hj).1 (hf.kw j hj).2 q)

/-- **The marks of the space that is left are cleared.** -/
theorem Fr.a (h : Fr C M1 p) (hs : ∀ y, C.G.Qz y → Ofw C.sp 15 y) (hT : CAt C.code C.base B (some oLoop) swA) (hM : Mm C M1 (fun _ => False) V M) (hR : Rg C p R) (h10 : R 10 = UInt64.ofNat p)
    (h12 : R 12 = 0) (h14 : R 14 = 0) (H : Pt B C.sp 15 C.z 401 M R [0] m) :
    Rch C.code C.base (Tl C M1 (fun y => ∃ k, C.G.Mk k C.G.lo (C.G.hi - C.G.lo) y) V (fun R => Rg C p R ∧ R 12 = 0 ∧ R 14 = 0) B 1585) m := by
  have ⟨ho, hf, hA, h0, _, _, _, _⟩ := h
  have lim := ho.ok.lim; have ne := ho.ok.ne; have cv := hf.cv
  have qz : ∀ k y, C.G.base k + (C.G.lo - C.G.pb) / 128 ≤ y → y < C.G.base k + (C.G.lo - C.G.pb) / 128 + (C.G.hi - C.G.lo) / 128 → C.G.Qz y := fun k y a b => .inl ⟨k, .inl ⟨a, b⟩⟩
  have mf := (hf.mk64 ho false).1; have mt := (hf.mk64 ho true).1
  have bf : C.G.base false = C.G.b := rfl
  have bt : C.G.base true = C.G.c := rfl
  have cnt : ((UInt64.ofNat ((C.G.hi - C.G.lo) / 128))).toNat = (C.G.hi - C.G.lo) / 128 := on (by omega)
  have s1 : Rch C.code C.base (Tl C M1 (C.G.Mk false C.G.lo (C.G.hi - C.G.lo)) V (fun R => (Rg C p R ∧ R 12 = 0 ∧ R 14 = 0) ∧ R 2 = UInt64.ofNat ((C.G.hi - C.G.lo) / 128)) B 1028) m := by
    have g := hM.gate hf ho h0 hA.gate (ρ := Vl.at B C.sp M R [0] m) rfl (H.gs ho.gs)
    have a := fun a ha => hM.rd hf ho h0 (a := a) ha (ρ := Vl.at B C.sp M R [0] m) rfl (e := .k a) rfl
    have a1 := a 0x10000F08 (by simp [Rcx.rd0])
    have a2 := a 0x10000050 (by simp [Rcx.rd0])
    have a3 := a 0x10000E00 (by simp [Rcx.rd0])
    have a4 := a 0x10000E18 (by simp [Rcx.rd0])
    have a5 := h.off88 hM (ρ := Vl.at B C.sp M R [0] m) rfl
    have eN : (Ex.shr (.ld (.mem 0) (.k 0x10000050) 8) 7).w (Vl.at B C.sp M R [0] m) = UInt64.ofNat ((C.G.hi - C.G.lo) / 128) := by
      rw [Ex.w_shr, a2.2, hf.n, shr7 (by omega)]
    have eA : (Ex.add (.ld (.mem 0) (.k 0x10000E18) 8) (.shr (.sub (.x 3) (.ld (.mem 0) (.k 0x10000E00) 8)) 7)).w (Vl.at B C.sp M R [0] m) = UInt64.ofNat (C.G.base false + (C.G.lo - C.G.pb) / 128) := by
      rw [Ex.w_add, Ex.w_shr, Ex.w_sub, a3.2, a4.2, h.b, h.pb, show (Ex.x 3).w (Vl.at B C.sp M R [0] m) = _ from hR.r3, ofs cv.1, shr7 (by omega), ← UInt64.ofNat_add, bf]
    have c0 := q_lt (ρ := Vl.at B C.sp M R [0] m) (sp := C.sp) (cap := 15) (a := .x 10) (b := .x 13) (u := R 10) (v := R 13) rfl rfl false (f1 (by rw [h10, hR.r13]; exact UInt64.lt_irrefl _))
    have o := offb_ok eA (by rw [eN, cnt]) (by omega) fun y p1 p2 => hs _ (qz _ y p1 p2)
    have mm : Mm C M1 (C.G.Mk false C.G.lo (C.G.hi - C.G.lo)) V (stosUp M ((Ex.add (.ld (.mem 0) (.k 0x10000E18) 8) (.shr (.sub (.x 3) (.ld (.mem 0) (.k 0x10000E00) 8)) 7)).w (Vl.at B C.sp M R [0] m)) 0 1
        ((Ex.shr (.ld (.mem 0) (.k 0x10000050) 8) 7).w (Vl.at B C.sp M R [0] m)).toNat) := by
      rw [eA, eN, cnt]
      exact hM.fill hf ho (by omega) (qz _) fun y q => .inr q
    rcases g.2 with g2 | ⟨g2, g3, g4⟩
    · exact Tl.go0 sA0 hT h.F rfl H rfl h12 h14 (al_mem c0 (al_mem g.1 (al_mem (q_eq g2 rfl true (t1 rfl)) (al_mem a1.1 (al_mem (q_eq a1.2 rfl true (t1 hf.reg)) (al_mem a2.1 (al_mem a5.1 (al_mem (q_eq a5.2 rfl true (t1 rfl)) (al_mem a3.1 (al_mem a4.1
        (al_mem o nofun))))))))))) mm ⟨⟨⟨hR.r3, hR.r5, hR.r13⟩, rfl, rfl⟩, eN⟩
    · have a1 := hM.rd hf ho h0 (a := 0x10000F08) (by simp [Rcx.rd0]) (ρ := Vl.at B C.sp M R [0] m) rfl (e := pcE) g4
      exact Tl.go0 sA3 hT h.F rfl H rfl h12 h14 (al_mem c0 (al_mem g.1 (al_mem (q_eq rfl rfl false (f1 g2)) (al_mem g3 (al_mem a1.1 (al_mem (q_eq a1.2 rfl true (t1 hf.reg)) (al_mem a2.1 (al_mem a5.1 (al_mem (q_eq a5.2 rfl true (t1 rfl)) (al_mem a3.1 (al_mem a4.1
        (al_mem o nofun)))))))))))) mm ⟨⟨⟨hR.r3, hR.r5, hR.r13⟩, rfl, rfl⟩, eN⟩
  refine s1.trans fun m1 ⟨M2, R2, h2, ⟨⟨hR2, e12, e14⟩, e2⟩, H2⟩ => ?_
  have s2 : Rch C.code C.base (Tl C M1 (fun y => ∃ k, C.G.Mk k C.G.lo (C.G.hi - C.G.lo) y) V (fun R => Rg C p R ∧ R 12 = 0 ∧ R 14 = 0) B 1070) m1 := by
    have a := fun a ha => h2.rd hf ho h0 (a := a) ha (ρ := Vl.at B C.sp M2 R2 [] m1) rfl (e := .k a) rfl
    have a3 := a 0x10000E00 (by simp [Rcx.rd0])
    have a4 := a 0x10000E18 (by simp [Rcx.rd0])
    have a5 := a 0x10000F98 (by simp [Rcx.rd0])
    have eN : (Ex.x 2).w (Vl.at B C.sp M2 R2 [] m1) = UInt64.ofNat ((C.G.hi - C.G.lo) / 128) := e2
    have eA : (Ex.add (.add (.ld (.mem 0) (.k 0x10000E18) 8) (.ld (.mem 0) (.k 0x10000F98) 8)) (.shr (.sub (.x 3) (.ld (.mem 0) (.k 0x10000E00) 8)) 7)).w (Vl.at B C.sp M2 R2 [] m1) = UInt64.ofNat (C.G.base true + (C.G.lo - C.G.pb) / 128) := by
      rw [Ex.w_add, Ex.w_add, Ex.w_shr, Ex.w_sub, a3.2, a4.2, a5.2, h.c, h.pb, show (Ex.x 3).w (Vl.at B C.sp M2 R2 [] m1) = _ from hR2.r3, ofs cv.1, shr7 (by omega), ← UInt64.ofNat_add, bt]
    refine Tl.go0 sA1 hT h.F rfl H2 rfl e12 e14 (al_mem a3.1 (al_mem a4.1 (al_mem a5.1 (al_mem (offb_ok eA (by rw [eN, cnt]) (by omega) fun y p1 p2 => hs _ (qz _ y p1 p2)) nofun)))) ?_ ⟨⟨hR2.r3, hR2.r5, hR2.r13⟩, rfl, rfl⟩
    show Mm C M1 _ V (stosUp M2 (Ex.w _ _) 0 1 (Ex.w _ _).toNat)
    rw [eA, eN, cnt]
    refine h2.fill hf ho (by omega) (qz _) fun y ⟨k, q⟩ => ?_
    cases k
    · exact .inl q
    · exact .inr q
  refine s2.trans fun m2 ⟨M3, R3, h3, ⟨hR3, e12, e14⟩, H3⟩ => ?_
  exact Tl.go0 sA2 hT h.F rfl H3 rfl e12 e14 nofun h3 ⟨⟨hR3.r3, hR3.r5, hR3.r13⟩, rfl, rfl⟩

/-- **No space is being set up.** -/
theorem Fr.nb (h : Fr C M1 p) (hT : CAt C.code C.base B (some oSwB) swB) (hM : Mm C M1 Z V M) (hR : Rg C p R) (h12 : R 12 = 0) (h14 : R 14 = 0) (H : Pt B C.sp 15 C.z 0 M R [] m) :
    Rch C.code C.base (Tl C M1 Z V (fun R => Rg C p R ∧ R 12 = 0 ∧ R 14 = 0) B 1502) m := by
  have ⟨ho, hf, hA, h0, _, _, _, _⟩ := h
  have g := hM.gate hf ho h0 hA.gate (ρ := Vl.at B C.sp M R [] m) rfl (H.gs ho.gs)
  have a := fun a ha => hM.rd hf ho h0 (a := a) ha (ρ := Vl.at B C.sp M R [] m) rfl (e := .k a) rfl
  have a1 := a 0x10000F08 (by simp [Rcx.rd0])
  have a2 := a 0x10000C88 (by simp [Rcx.rd0])
  have a5 := h.off88 hM (ρ := Vl.at B C.sp M R [] m) rfl
  have c2 := q_eq (ρ := Vl.at B C.sp M R [] m) (sp := C.sp) (cap := 15) (a := .sar (.ld (.mem 0) (.k 0x10000C88) 8) 1) (b := .x 3) (u := Sh.val .sar (C.r 0x10000C88) 1) (v := R 3) (by rw [Ex.w_sar, a2.2]; rfl) rfl false (f1 (by rw [hR.r3]; exact hf.c88))
  rcases g.2 with g2 | ⟨g2, g3, g4⟩
  · exact Tl.go0 sB hT h.F rfl H rfl h12 h14 (al_mem g.1 (al_mem (q_eq g2 rfl true (t1 rfl)) (al_mem a1.1 (al_mem (q_eq a1.2 rfl true (t1 hf.reg)) (al_mem a2.1 (al_mem c2
      (al_mem g.1 (al_mem (q_eq g2 rfl true (t1 rfl)) (al_mem a1.1 (al_mem (q_eq a1.2 rfl true (t1 hf.reg)) (al_mem a5.1 (al_mem (q_eq a5.2 rfl true (t1 rfl)) nofun)))))))))))) hM ⟨⟨hR.r3, hR.r5, hR.r13⟩, rfl, rfl⟩
  · have a1 := hM.rd hf ho h0 (a := 0x10000F08) (by simp [Rcx.rd0]) (ρ := Vl.at B C.sp M R [] m) rfl (e := pcE) g4
    exact Tl.go0 sB1 hT h.F rfl H rfl h12 h14 (al_mem g.1 (al_mem (q_eq rfl rfl false (f1 g2)) (al_mem g3 (al_mem a1.1 (al_mem (q_eq a1.2 rfl true (t1 hf.reg)) (al_mem a2.1 (al_mem c2
      (al_mem g.1 (al_mem (q_eq rfl rfl false (f1 g2)) (al_mem g3 (al_mem a1.1 (al_mem (q_eq a1.2 rfl true (t1 hf.reg)) (al_mem a5.1 (al_mem (q_eq a5.2 rfl true (t1 rfl)) nofun)))))))))))))) hM ⟨⟨hR.r3, hR.r5, hR.r13⟩, rfl, rfl⟩

/-- **The spaces are swapped.** -/
theorem Fr.sw0 (h : Fr C M1 p) (hZ : ∀ y, Z y → C.G.Qz y) (hT : CAt C.code C.base B (some oSwC) swC) (hM : Mm C M1 Z V M) (hV : V 1 = UInt64.ofNat C.G.ts) (hR : Rg C p R) (h12 : R 12 = 0) (h14 : R 14 = 0) (H : Pt B C.sp 15 C.z 0 M R [] m) :
    Rch C.code C.base (Tl C M1 Z (set (set V 0 (UInt64.ofNat C.G.ts)) 1 (UInt64.ofNat C.G.lo)) (fun R => (Rg C p R ∧ R 12 = 0 ∧ R 14 = 0) ∧ R 6 = 0x10000040) B 78) m := by
  have ⟨ho, hf, hA, h0, _, p1, p2, _⟩ := h
  have s1 : Rch C.code C.base (Tl C M1 Z (set V 0 (UInt64.ofNat C.G.ts)) (fun R => (Rg C p R ∧ R 12 = 0 ∧ R 14 = 0) ∧ R 6 = 0x10000040) B 74) m := by
    have g := hM.gate hf ho h0 hA.gate (ρ := Vl.at B C.sp M R [] m) rfl (H.gs ho.gs)
    have a1 := hM.rd hf ho h0 (a := 0x10000F08) (by simp [Rcx.rd0]) (ρ := Vl.at B C.sp M R [] m) rfl (e := .k 0x10000F08) rfl
    have b1 := hM.rdw hf ho (i := 1) (nW_4 (by decide)) (ρ := Vl.at B C.sp M R [] m) rfl (e := .k 0x10000048) rfl
    have mm : Mm C M1 Z (set V 0 (UInt64.ofNat C.G.ts)) (write64 M 0x10000040 ((Ex.ld (.mem 0) (.k 0x10000048) 8).w (Vl.at B C.sp M R [] m))) := by
      rw [b1.2, hV]
      exact hM.wr hf ho hZ (i := 0) (nW_4 (by decide)) rfl _
    rcases g.2 with g2 | ⟨g2, g3, g4⟩
    · exact Tl.go0 sC0 hT h.F rfl H rfl h12 h14 (al_mem g.1 (al_mem (q_eq g2 rfl true (t1 rfl)) (al_mem a1.1 (al_mem (q_eq a1.2 rfl true (t1 hf.reg)) (al_mem b1.1 (al_mem (hf.wr ho (i := 0) (nW_4 (by decide)) (by decide) rfl) nofun)))))) mm ⟨⟨⟨hR.r3, hR.r5, hR.r13⟩, rfl, rfl⟩, rfl⟩
    · have a1 := hM.rd hf ho h0 (a := 0x10000F08) (by simp [Rcx.rd0]) (ρ := Vl.at B C.sp M R [] m) rfl (e := pcE) g4
      exact Tl.go0 sC4 hT h.F rfl H rfl h12 h14 (al_mem g.1 (al_mem (q_eq rfl rfl false (f1 g2)) (al_mem g3 (al_mem a1.1 (al_mem (q_eq a1.2 rfl true (t1 hf.reg)) (al_mem b1.1 (al_mem (hf.wr ho (i := 0) (nW_4 (by decide)) (by decide) rfl) nofun))))))) mm ⟨⟨⟨hR.r3, hR.r5, hR.r13⟩, rfl, rfl⟩, rfl⟩
  refine s1.trans fun m1 ⟨M2, R2, h2, ⟨⟨hR2, e12, e14⟩, e6⟩, H2⟩ => ?_
  have eA : (Ex.add (.x 6) (.k 8)).w (Vl.at B C.sp M2 R2 [] m1) = C.wd 1 := by rw [Ex.w_add, show (Ex.x 6).w (Vl.at B C.sp M2 R2 [] m1) = _ from e6]; rfl
  refine Tl.go0 sC1 hT h.F rfl H2 rfl e12 e14 (al_mem (hf.wr ho (i := 1) (nW_4 (by decide)) (by decide) eA) nofun) ?_ ⟨⟨⟨hR2.r3, hR2.r5, hR2.r13⟩, rfl, rfl⟩, e6⟩
  show Mm C M1 Z _ (write64 M2 (Ex.w _ _) (R2 3))
  rw [hR2.r3]
  exact h2.wr hf ho hZ (i := 1) (nW_4 (by decide)) eA _
/-- The registers from the swap on. -/
structure Rd (C : Rcx) (p : Nat) (R : Nat → UInt64) : Prop where
  r5 : R 5 = C.bp
  r12 : R 12 = UInt64.ofNat p
  r14 : R 14 = UInt64.ofNat (C.lm p)

/-- What the swap leaves to add up. -/
theorem Fr.ends (h : Fr C M1 p) {ρ : Vl} (b0 : (Ex.ld (.mem 0) (.x 6) 8).w ρ = UInt64.ofNat C.G.ts) (b1 : (Ex.ld (.mem 0) (.add (.x 6) (.k 16)) 8).w ρ = UInt64.ofNat (C.G.hi - C.G.lo)) :
    (Ex.shr (.ld (.mem 0) (.add (.x 6) (.k 16)) 8) 4).w ρ = UInt64.ofNat ((C.G.hi - C.G.lo) / 16) ∧
    ((C.G.hi - C.G.lo) / 16 ≤ 0x1000000 → (Ex.sub (.add (.ld (.mem 0) (.x 6) 8) (.ld (.mem 0) (.add (.x 6) (.k 16)) 8)) (.shr (.ld (.mem 0) (.add (.x 6) (.k 16)) 8) 4)).w ρ = UInt64.ofNat C.lim) ∧
    (¬ (C.G.hi - C.G.lo) / 16 ≤ 0x1000000 → (Ex.add (.add (.ld (.mem 0) (.x 6) 8) (.ld (.mem 0) (.add (.x 6) (.k 16)) 8)) (.k 18446744073692774400)).w ρ = UInt64.ofNat C.lim) := by
  have hf := h.hf; have lim := h.ho.ok.lim; have ne := h.ho.ok.ne; have hte := hf.te; have tl := h.ho.wf.lt
  have en : (Ex.shr (.ld (.mem 0) (.add (.x 6) (.k 16)) 8) 4).w ρ = UInt64.ofNat ((C.G.hi - C.G.lo) / 16) := by
    rw [Ex.w_shr, b1]; apply UInt64.toNat.inj
    rw [UInt64.toNat_shiftRight, on (by omega), on (by omega), show (UInt64.ofNat 4 &&& 63).toNat % 64 = 4 from rfl, Nat.shiftRight_eq_div_pow]
  refine ⟨en, fun e => ?_, fun e => ?_⟩
  · have rs : rsv (C.G.hi - C.G.lo) = (C.G.hi - C.G.lo) / 16 := Nat.min_eq_left e
    rw [Ex.w_sub, Ex.w_add, b0, b1, en, ← UInt64.ofNat_add, ofs (by omega), Rcx.lim, rs]
  · have rs : rsv (C.G.hi - C.G.lo) = 0x1000000 := Nat.min_eq_right (by omega)
    rw [Ex.w_add, Ex.w_add, b0, b1, ← UInt64.ofNat_add, show ∀ x : UInt64, x + (Ex.k 18446744073692774400).w ρ = x - UInt64.ofNat 0x1000000 from fun x => by rw [UInt64.sub_eq_add_neg]; rfl,
      ofs (by omega), Rcx.lim, rs]

/-- **The swap in the kernel**: all but what is kept for the collector can be given out again, and the collection is counted. -/
theorem Fr.swB (hb : bareM = true) (h : Fr C M1 p) (hZ : ∀ y, Z y → C.G.Qz y) (hT : CAt C.code C.base B (some oSwC) swC) (hM : Mm C M1 Z V M) (hV : V 1 = UInt64.ofNat C.G.ts) (hR : Rg C p R) (h12 : R 12 = 0) (h14 : R 14 = 0) (H : Pt B C.sp 15 C.z 0 M R [] m) :
    Rch C.code C.base (Tl C M1 Z (set (set (set V 0 (UInt64.ofNat C.G.ts)) 1 (UInt64.ofNat C.G.lo)) 3 (V 3 + 1)) (Rd C p) B 2619) m := by
  have ⟨ho, hf, hA, h0, _, p1, p2, _⟩ := h
  have lim := ho.ok.lim; have ne := ho.ok.ne; have hte := hf.te; have tl := ho.wf.lt
  refine (h.sw0 hZ hT hM hV hR h12 h14 H).trans fun m2 ⟨M3, R3, h3, ⟨⟨hR3, e12, e14⟩, e6⟩, H3⟩ => ?_
  have b0 := h3.rdw hf ho (i := 0) (nW_4 (by decide)) (ρ := Vl.at B C.sp M3 R3 [] m2) rfl (e := .x 6) e6
  have b1 := h3.rd hf ho h0 (a := 0x10000050) (by simp [Rcx.rd0]) (ρ := Vl.at B C.sp M3 R3 [] m2) rfl (e := .add (.x 6) (.k 16)) (by rw [Ex.w_add, show (Ex.x 6).w (Vl.at B C.sp M3 R3 [] m2) = _ from e6]; rfl)
  rw [hf.n] at b1
  obtain ⟨en, l1, l2⟩ := h.ends (b0.2.trans (show _ = UInt64.ofNat C.G.ts from rfl)) b1.2
  have eA : (Ex.add (.x 6) (.k 32)).w (Vl.at B C.sp M3 R3 [] m2) = C.wd 3 := by rw [Ex.w_add, show (Ex.x 6).w (Vl.at B C.sp M3 R3 [] m2) = _ from e6]; rfl
  have b3 := h3.rdw hf ho (i := 3) (nW_4 (by decide)) (ρ := Vl.at B C.sp M3 R3 [] m2) rfl eA
  have w3 := hf.wr ho (i := 3) (nW_4 (by decide)) (.inl (by decide)) eA
  have mm : Mm C M1 Z (set (set (set V 0 (UInt64.ofNat C.G.ts)) 1 (UInt64.ofNat C.G.lo)) 3 (V 3 + 1)) (write64 M3 ((Ex.add (.x 6) (.k 32)).w (Vl.at B C.sp M3 R3 [] m2)) ((Ex.add (.ld (.mem 0) (.add (.x 6) (.k 32)) 8) (.k 1)).w (Vl.at B C.sp M3 R3 [] m2))) := by
    rw [Ex.w_add _ (.k 1), b3.2]
    exact h3.wr hf ho hZ (i := 3) (nW_4 (by decide)) eA _
  by_cases e : (C.G.hi - C.G.lo) / 16 ≤ 0x1000000
  · refine Tl.goR0 (kL0.rn hT hb) h.F rfl H3 rfl e12 e14 (al_mem b0.1 (al_mem b1.1 (al_mem ?_ (al_mem w3 nofun)))) mm ⟨hR3.r5, hR3.r13, (l1 e).trans (by rw [C.lm_b hb])⟩
    show decide (Ex.w _ _ ≤ UInt64.ofNat 0x1000000) = true
    rw [en]; exact decide_eq_true (by rw [UInt64.le_iff_toNat_le, on (by omega), on (by omega)]; exact e)
  · refine Tl.goR0 (kL1.rn hT hb) h.F rfl H3 rfl e12 e14 (al_mem b0.1 (al_mem b1.1 (al_mem ?_ (al_mem w3 nofun)))) mm ⟨hR3.r5, hR3.r13, (l2 e).trans (by rw [C.lm_b hb])⟩
    show decide (Ex.w _ _ ≤ UInt64.ofNat 0x1000000) = false
    rw [en]; exact decide_eq_false (by rw [UInt64.le_iff_toNat_le, on (by omega), on (by omega)]; exact e)

/-- **The spaces are swapped**, and the registers for taking objects are set.  If the copies are not below the new limit, that is where it ends. -/
theorem Fr.sw (hb0 : bareM = false) (h : Fr C M1 p) (hZ : ∀ y, Z y → C.G.Qz y) (hT : CAt C.code C.base B (some oSwC) swC) (hM : Mm C M1 Z V M) (hV : V 1 = UInt64.ofNat C.G.ts) (hR : Rg C p R) (h12 : R 12 = 0) (h14 : R 14 = 0) (H : Pt B C.sp 15 C.z 0 M R [] m) :
    Rch C.code C.base (fun m' => (p < C.lim ∧ Tl C M1 Z (set (set V 0 (UInt64.ofNat C.G.ts)) 1 (UInt64.ofNat C.G.lo)) (fun R => R 5 = C.bp ∧ R 12 = UInt64.ofNat p ∧ R 14 = UInt64.ofNat (C.lm p) ∧ R 6 = 0x10000040) B 288 m') ∨ C.lim ≤ p ∧ ∃ M R, Pt (B + 167) C.sp 15 C.z 0 M R [] m') m := by
  have ⟨ho, hf, hA, h0, _, p1, p2, _⟩ := h
  have lim := ho.ok.lim; have ne := ho.ok.ne; have cv := hf.cv; have hte := hf.te; have tl := ho.wf.lt
  refine (h.sw0 hZ hT hM hV hR h12 h14 H).trans fun m2 ⟨M3, R3, h3, ⟨⟨hR3, e12, e14⟩, e6⟩, H3⟩ => ?_
  have b0 := h3.rdw hf ho (i := 0) (nW_4 (by decide)) (ρ := Vl.at B C.sp M3 R3 [] m2) rfl (e := .x 6) e6
  have b1 := h3.rd hf ho h0 (a := 0x10000050) (by simp [Rcx.rd0]) (ρ := Vl.at B C.sp M3 R3 [] m2) rfl (e := .add (.x 6) (.k 16)) (by rw [Ex.w_add, show (Ex.x 6).w (Vl.at B C.sp M3 R3 [] m2) = _ from e6]; rfl)
  rw [hf.n] at b1
  have b0' := b0.2.trans (show _ = UInt64.ofNat C.G.ts from rfl)
  have en : (Ex.shr (.ld (.mem 0) (.add (.x 6) (.k 16)) 8) 4).w (Vl.at B C.sp M3 R3 [] m2) = UInt64.ofNat ((C.G.hi - C.G.lo) / 16) := by
    rw [Ex.w_shr, b1.2]; apply UInt64.toNat.inj
    rw [UInt64.toNat_shiftRight, on (by omega), on (by omega), show (UInt64.ofNat 4 &&& 63).toNat % 64 = 4 from rfl, Nat.shiftRight_eq_div_pow]
  have k16 : (0x1000000 : UInt64) = UInt64.ofNat 0x1000000 := rfl
  have tm := hf.tm
  -- what may be given out before the next collection
  have eB : (Ex.add (.add (.shl (.sub (.x 13) (.ld (.mem 0) (.x 6) 8)) 1) (.x 13)) (.k 536870912)).w (Vl.at B C.sp M3 R3 [] m2) = UInt64.ofNat (p + 2 * (p - C.G.ts) + 0x20000000) := by
    rw [Ex.w_add, Ex.w_add, Ex.w_shl, Ex.w_sub, b0', show (Ex.x 13).w (Vl.at B C.sp M3 R3 [] m2) = _ from hR3.r13, ofs p1, show (UInt64.ofNat (p - C.G.ts)) <<< (UInt64.ofNat 1 &&& 63) = UInt64.ofNat (2 * (p - C.G.ts)) from ?_]
    · show _ + _ + UInt64.ofNat 0x20000000 = _
      rw [← UInt64.ofNat_add, ← UInt64.ofNat_add, Nat.add_comm (2 * _)]
    · apply UInt64.toNat.inj
      rw [UInt64.toNat_shiftLeft, on (by omega), on (by omega), show (UInt64.ofNat 1 &&& 63).toNat % 64 = 1 from rfl, Nat.shiftLeft_eq]; omega
  by_cases e : (C.G.hi - C.G.lo) / 16 ≤ 0x1000000
  · have rs : rsv (C.G.hi - C.G.lo) = (C.G.hi - C.G.lo) / 16 := Nat.min_eq_left e
    have eL : (Ex.sub (.add (.ld (.mem 0) (.x 6) 8) (.ld (.mem 0) (.add (.x 6) (.k 16)) 8)) (.shr (.ld (.mem 0) (.add (.x 6) (.k 16)) 8) 4)).w (Vl.at B C.sp M3 R3 [] m2) = UInt64.ofNat C.lim := by
      rw [Ex.w_sub, Ex.w_add, b0', b1.2, en, ← UInt64.ofNat_add, ofs (by omega), Rcx.lim, rs]
    by_cases lt : p < C.lim
    · have l2 := C.lm_lt lt
      by_cases bl : p + 2 * (p - C.G.ts) + 0x20000000 < C.lim
      · have el : C.lm p = p + 2 * (p - C.G.ts) + 0x20000000 := (C.lm_h hb0 p).trans <| Nat.min_eq_right (by omega)
        refine (Tl.go0 sC7 (hT.no hb0) h.F rfl H3 rfl e12 e14 (al_mem b0.1 (al_mem b1.1 (al_mem ?_ (al_mem b0.1 (al_mem (q_lt eB eL true (t1 ?_)) (al_mem (q_lt (u := R3 13) rfl eB true (t1 ?_)) nofun)))))) h3 ⟨hR3.r5, hR3.r13, eB.trans (by rw [el]), e6⟩).mono fun _ h => .inl ⟨lt, h⟩
        · show decide (Ex.w _ _ ≤ (0x1000000 : UInt64)) = true
          rw [en, k16]; exact decide_eq_true (by rw [UInt64.le_iff_toNat_le, on (by omega), on (by omega)]; exact e)
        · rw [UInt64.lt_iff_toNat_lt, on (by omega), on (by unfold Rcx.lim; omega)]; exact bl
        · rw [hR3.r13, UInt64.lt_iff_toNat_lt, on (by omega), on (by omega)]; omega
      · have el : C.lm p = C.lim := (C.lm_h hb0 p).trans <| Nat.min_eq_left (by omega)
        refine (Tl.go0 sC2 (hT.no hb0) h.F rfl H3 rfl e12 e14 (al_mem b0.1 (al_mem b1.1 (al_mem ?_ (al_mem b0.1 (al_mem (q_lt eB eL false (f1 ?_)) (al_mem (q_lt (u := R3 13) rfl eL true (t1 ?_)) nofun)))))) h3 ⟨hR3.r5, hR3.r13, eL.trans (by rw [el]), e6⟩).mono fun _ h => .inl ⟨lt, h⟩
        · show decide (Ex.w _ _ ≤ (0x1000000 : UInt64)) = true
          rw [en, k16]; exact decide_eq_true (by rw [UInt64.le_iff_toNat_le, on (by omega), on (by omega)]; exact e)
        · rw [UInt64.lt_iff_toNat_lt, on (by omega), on (by unfold Rcx.lim; omega)]; exact bl
        · rw [hR3.r13]; rw [UInt64.lt_iff_toNat_lt, on (by omega), on (by unfold Rcx.lim; omega)]; exact lt
    · refine (Tl.go0 (P := fun _ => True) sC5 (hT.no hb0) h.F rfl H3 rfl e12 e14 (al_mem b0.1 (al_mem b1.1 (al_mem ?_ (al_mem b0.1 (al_mem (q_lt eB eL false (f1 ?_)) (al_mem (q_lt (u := R3 13) rfl eL false (f1 ?_)) nofun)))))) h3 trivial).mono fun _ ⟨_, _, _, _, H4⟩ => .inr ⟨Nat.le_of_not_lt lt, _, _, H4.re rfl rfl⟩
      · show decide (Ex.w _ _ ≤ (0x1000000 : UInt64)) = true
        rw [en, k16]; exact decide_eq_true (by rw [UInt64.le_iff_toNat_le, on (by omega), on (by omega)]; exact e)
      · rw [UInt64.lt_iff_toNat_lt, on (by omega), on (by unfold Rcx.lim; omega)]; omega
      · rw [hR3.r13]; rw [UInt64.lt_iff_toNat_lt, on (by omega), on (by unfold Rcx.lim; omega)]; exact lt
  · have rs : rsv (C.G.hi - C.G.lo) = 0x1000000 := Nat.min_eq_right (by omega)
    have eL : (Ex.add (.add (.ld (.mem 0) (.x 6) 8) (.ld (.mem 0) (.add (.x 6) (.k 16)) 8)) (.k 18446744073692774400)).w (Vl.at B C.sp M3 R3 [] m2) = UInt64.ofNat C.lim := by
      rw [Ex.w_add, Ex.w_add, b0', b1.2, ← UInt64.ofNat_add, show ∀ x : UInt64, x + (Ex.k 18446744073692774400).w (Vl.at B C.sp M3 R3 [] m2) = x - UInt64.ofNat 0x1000000 from fun x => by rw [UInt64.sub_eq_add_neg]; rfl,
        ofs (by omega), Rcx.lim, rs]
    by_cases lt : p < C.lim
    · have l2 := C.lm_lt lt
      by_cases bl : p + 2 * (p - C.G.ts) + 0x20000000 < C.lim
      · have el : C.lm p = p + 2 * (p - C.G.ts) + 0x20000000 := (C.lm_h hb0 p).trans <| Nat.min_eq_right (by omega)
        refine (Tl.go0 sC8 (hT.no hb0) h.F rfl H3 rfl e12 e14 (al_mem b0.1 (al_mem b1.1 (al_mem ?_ (al_mem b0.1 (al_mem (q_lt eB eL true (t1 ?_)) (al_mem (q_lt (u := R3 13) rfl eB true (t1 ?_)) nofun)))))) h3 ⟨hR3.r5, hR3.r13, eB.trans (by rw [el]), e6⟩).mono fun _ h => .inl ⟨lt, h⟩
        · show decide (Ex.w _ _ ≤ (0x1000000 : UInt64)) = false
          rw [en, k16]; exact decide_eq_false (by rw [UInt64.le_iff_toNat_le, on (by omega), on (by omega)]; exact e)
        · rw [UInt64.lt_iff_toNat_lt, on (by omega), on (by unfold Rcx.lim; omega)]; exact bl
        · rw [hR3.r13, UInt64.lt_iff_toNat_lt, on (by omega), on (by omega)]; omega
      · have el : C.lm p = C.lim := (C.lm_h hb0 p).trans <| Nat.min_eq_left (by omega)
        refine (Tl.go0 sC3 (hT.no hb0) h.F rfl H3 rfl e12 e14 (al_mem b0.1 (al_mem b1.1 (al_mem ?_ (al_mem b0.1 (al_mem (q_lt eB eL false (f1 ?_)) (al_mem (q_lt (u := R3 13) rfl eL true (t1 ?_)) nofun)))))) h3 ⟨hR3.r5, hR3.r13, eL.trans (by rw [el]), e6⟩).mono fun _ h => .inl ⟨lt, h⟩
        · show decide (Ex.w _ _ ≤ (0x1000000 : UInt64)) = false
          rw [en, k16]; exact decide_eq_false (by rw [UInt64.le_iff_toNat_le, on (by omega), on (by omega)]; exact e)
        · rw [UInt64.lt_iff_toNat_lt, on (by omega), on (by unfold Rcx.lim; omega)]; exact bl
        · rw [hR3.r13]; rw [UInt64.lt_iff_toNat_lt, on (by omega), on (by unfold Rcx.lim; omega)]; exact lt
    · refine (Tl.go0 (P := fun _ => True) sC6 (hT.no hb0) h.F rfl H3 rfl e12 e14 (al_mem b0.1 (al_mem b1.1 (al_mem ?_ (al_mem b0.1 (al_mem (q_lt eB eL false (f1 ?_)) (al_mem (q_lt (u := R3 13) rfl eL false (f1 ?_)) nofun)))))) h3 trivial).mono fun _ ⟨_, _, _, _, H4⟩ => .inr ⟨Nat.le_of_not_lt lt, _, _, H4.re rfl rfl⟩
      · show decide (Ex.w _ _ ≤ (0x1000000 : UInt64)) = false
        rw [en, k16]; exact decide_eq_false (by rw [UInt64.le_iff_toNat_le, on (by omega), on (by omega)]; exact e)
      · rw [UInt64.lt_iff_toNat_lt, on (by omega), on (by unfold Rcx.lim; omega)]; omega
      · rw [hR3.r13]; rw [UInt64.lt_iff_toNat_lt, on (by omega), on (by unfold Rcx.lim; omega)]; exact lt

/-- What was used is counted, the collection too. -/
theorem Fr.d0 (hb0 : bareM = false) (h : Fr C M1 p) (hZ : ∀ y, Z y → C.G.Qz y) (hT : CAt C.code C.base B none swD) (hM : Mm C M1 Z V M) (hV : V 0 = UInt64.ofNat C.G.ts) (hR : Rd C p R) (h6 : R 6 = 0x10000040)
    (H : Pt B C.sp 15 C.z 0 M R [] m) :
    Rch C.code C.base (Tl C M1 Z (set (set V 2 (V 2 - UInt64.ofNat (p - C.G.ts) <<< 1)) 3 (V 3 + 1)) (Rd C p) B 25) m := by
  have ⟨ho, hf, hA, h0, _, p1, p2, _⟩ := h
  have lim := ho.ok.lim
  have s0 : Rch C.code C.base (Tl C M1 Z V (fun R => (Rd C p R ∧ R 6 = 0x10000040) ∧ R 0 = UInt64.ofNat (p - C.G.ts) <<< 1) B 12) m := by
    have b0 := hM.rdw hf ho (i := 0) (nW_4 (by decide)) (ρ := Vl.at B C.sp M R [] m) rfl (e := .x 6) h6
    refine Tl.go sD0 hT h.F rfl H (al_mem b0.1 nofun) hM ⟨⟨⟨hR.r5, hR.r12, hR.r14⟩, h6⟩, ?_⟩
    show Ex.w _ (.shl (.sub (.x 12) (.ld (.mem 0) (.x 6) 8)) 1) = _
    rw [Ex.w_shl, Ex.w_sub, b0.2, hV, show (Ex.x 12).w (Vl.at B C.sp M R [] m) = _ from hR.r12, ofs p1]; rfl
  refine s0.trans fun m1 ⟨M2, R2, h2, ⟨⟨hR2, e6⟩, e0⟩, H2⟩ => ?_
  have s1 : Rch C.code C.base (Tl C M1 Z (set V 2 (V 2 - UInt64.ofNat (p - C.G.ts) <<< 1)) (fun R => Rd C p R ∧ R 6 = 0x10000040) B 21) m1 := by
    have b0 := h2.rdw hf ho (i := 2) (nW_4 (by decide)) (ρ := Vl.at B C.sp M2 R2 [] m1) rfl (e := .k 0x10000D38) (Rcx.wd2 hb0).symm
    refine Tl.go sD1 hT h.F rfl H2 (al_mem (hf.wr ho (i := 2) (nW_4 (by decide)) (by decide) (Rcx.wd2 hb0).symm) nofun) ?_ ⟨⟨hR2.r5, hR2.r12, hR2.r14⟩, e6⟩
    show Mm C M1 Z _ (write64 M2 0x10000D38 (Ex.w _ (.sub (.ld (.mem 0) (.k 0x10000D38) 8) (.x 0))))
    rw [Ex.w_sub, b0.2, show (Ex.x 0).w (Vl.at B C.sp M2 R2 [] m1) = _ from e0]
    exact h2.wr hf ho hZ (i := 2) (nW_4 (by decide)) (Rcx.wd2 hb0).symm _
  refine s1.trans fun m2 ⟨M3, R3, h3, ⟨hR3, e6⟩, H3⟩ => ?_
  have eA : (Ex.add (.x 6) (.k 32)).w (Vl.at B C.sp M3 R3 [] m2) = C.wd 3 := by rw [Ex.w_add, show (Ex.x 6).w (Vl.at B C.sp M3 R3 [] m2) = _ from e6]; rfl
  have b0 := h3.rdw hf ho (i := 3) (nW_4 (by decide)) (ρ := Vl.at B C.sp M3 R3 [] m2) rfl eA
  refine Tl.go sD2 hT h.F rfl H3 (al_mem (hf.wr ho (i := 3) (nW_4 (by decide)) (by decide) eA) nofun) ?_ ⟨hR3.r5, hR3.r12, hR3.r14⟩
  show Mm C M1 Z _ (write64 M3 (Ex.w _ _) (Ex.w _ (.add (.ld (.mem 0) (.add (.x 6) (.k 32)) 8) (.k 1))))
  rw [Ex.w_add _ (.k 1), b0.2]
  exact h3.wr hf ho hZ (i := 3) (nW_4 (by decide)) eA _

/-- Where the arena is, if anything is in it. -/
theorem Fr.d1 (hb0 : bareM = false) (h : Fr C M1 p) (hT : CAt C.code C.base B none swD) (hM : Mm C M1 Z V M) (ne0 : C.r (C.wd 10) ≠ 0) (hV' : V 10 = C.r (C.wd 10)) (hR : Rd C p R) (H : Pt B C.sp 15 C.z 25 M R [] m) :
    Rch C.code C.base (Tl C M1 Z V (fun R => Rd C p R ∧ R 6 = C.tb ∧ R 8 = UInt64.ofNat C.G.la ∧ R 9 = UInt64.ofNat C.G.lb) B 68) m := by
  have ⟨ho, hf, hA, h0, _, p1, p2, _⟩ := h
  have lim := ho.ok.lim
  have loc : ∀ n, (Ex.add (.x 5) (.k n)).w (Vl.at B C.sp M R [] m) = C.bp + n := fun n => by rw [Ex.w_add, show (Ex.x 5).w (Vl.at B C.sp M R [] m) = _ from hR.r5]; rfl
  have a1 := hM.rd hf ho h0 (a := C.bp + 18446744073709551592) (by simp [Rcx.rd0, hb0]) (ρ := Vl.at B C.sp M R [] m) rfl (loc _)
  have a2 := hM.rd hf ho h0 (a := C.bp + 18446744073709551608) (by simp [Rcx.rd0, hb0]) (ρ := Vl.at B C.sp M R [] m) rfl (loc _)
  have tb : ∀ n, (Ex.add (.ld (.mem 0) (.add (.x 5) (.k 18446744073709551608)) 8) (.k n)).w (Vl.at B C.sp M R [] m) = C.tb + n := fun n => by rw [Ex.w_add, a2.2]; rfl
  have a3 := hM.rd hf ho h0 (a := C.tb + 128) (by simp [Rcx.rd0, hb0]) (ρ := Vl.at B C.sp M R [] m) rfl (tb _)
  have b1 := hM.rdw hf ho (i := 10) (nW_i hb0 (by decide)) (ρ := Vl.at B C.sp M R [] m) rfl (tb 136)
  have e10 : arW C.M0 + 8 = C.wd 10 := by show _ = C.tb + 136; rw [hf.tb hb0, arW, UInt64.add_assoc, UInt64.add_assoc]; rfl
  have lbla : read64 C.M0 (arW C.M0) = UInt64.ofNat C.G.la ∧ read64 C.M0 (arW C.M0 + 8) = UInt64.ofNat C.G.lb := by
    have := hA.ar; rw [ite_eq_right (hf.fc hb0)] at this
    exact this.resolve_right fun q => ne0 (by rw [← e10]; exact q.2)
  have b1' := b1.2.trans (hV'.trans (show C.r (C.wd 10) = UInt64.ofNat C.G.lb by rw [← lbla.2, e10]))
  have la : C.r (C.tb + 128) = UInt64.ofNat C.G.la := by
    rw [← lbla.1, show arW C.M0 = C.tb + 128 by rw [hf.tb hb0, UInt64.add_assoc]; rfl]
  refine Tl.go sD3 hT h.F rfl H (al_mem a1.1 (al_mem (q_eq a1.2 rfl false (f1 (hf.arm hb0))) (al_mem a2.1 (al_mem b1.1 (al_mem (q_eq b1' rfl false (f1 ?_)) (al_mem a3.1 (al_mem b1.1 nofun))))))) hM
    ⟨⟨hR.r5, hR.r12, hR.r14⟩, a2.2, a3.2.trans la, b1'⟩
  intro e; exact ne0 (hV'.symm.trans (b1.2.symm.trans (b1'.trans e)))

/-- Nothing is in it: on to where the flag is given back. -/
theorem Fr.dz (hb0 : bareM = false) (h : Fr C M1 p) (hT : CAt C.code C.base B none swD) (hM : Mm C M1 Z V M) (hV' : V 10 = 0) (hR : Rd C p R) (H : Pt B C.sp 15 C.z 25 M R [] m) :
    Rch C.code C.base (Tl C M1 Z V (Rd C p) B 213) m := by
  have ⟨ho, hf, hA, h0, _, p1, p2, _⟩ := h
  have loc : ∀ n, (Ex.add (.x 5) (.k n)).w (Vl.at B C.sp M R [] m) = C.bp + n := fun n => by rw [Ex.w_add, show (Ex.x 5).w (Vl.at B C.sp M R [] m) = _ from hR.r5]; rfl
  have a1 := hM.rd hf ho h0 (a := C.bp + 18446744073709551592) (by simp [Rcx.rd0, hb0]) (ρ := Vl.at B C.sp M R [] m) rfl (loc _)
  have a2 := hM.rd hf ho h0 (a := C.bp + 18446744073709551608) (by simp [Rcx.rd0, hb0]) (ρ := Vl.at B C.sp M R [] m) rfl (loc _)
  have tb : ∀ n, (Ex.add (.ld (.mem 0) (.add (.x 5) (.k 18446744073709551608)) 8) (.k n)).w (Vl.at B C.sp M R [] m) = C.tb + n := fun n => by rw [Ex.w_add, a2.2]; rfl
  have b1 := hM.rdw hf ho (i := 10) (nW_i hb0 (by decide)) (ρ := Vl.at B C.sp M R [] m) rfl (tb 136)
  exact Tl.go sDz hT h.F rfl H (al_mem a1.1 (al_mem (q_eq a1.2 rfl false (f1 (hf.arm hb0))) (al_mem a2.1 (al_mem b1.1 (al_mem (q_eq (b1.2.trans hV') rfl true (t1 rfl)) nofun))))) hM ⟨hR.r5, hR.r12, hR.r14⟩

/-- **The lock arena and its marks are cleared.** -/
theorem Fr.d2 (hb0 : bareM = false) (h : Fr C M1 p) (hs : ∀ y, C.G.Qz y → Ofw C.sp 15 y) (hT : CAt C.code C.base B none swD) (hM : Mm C M1 (fun y => ∃ k, C.G.Mk k C.G.lo (C.G.hi - C.G.lo) y) V M) (hR : Rd C p R) (h6 : R 6 = C.tb)
    (h8 : R 8 = UInt64.ofNat C.G.la) (h9 : R 9 = UInt64.ofNat C.G.lb) (H : Pt B C.sp 15 C.z 68 M R [] m) :
    Rch C.code C.base (Tl C M1 C.G.Qz V (fun R => Rd C p R ∧ R 6 = C.tb ∧ R 8 = UInt64.ofNat C.G.la) B 145) m := by
  have ⟨ho, hf, hA, h0, _, p1, p2, _⟩ := h
  have lim := ho.ok.lim; have ne := ho.ok.ne; have cv := hf.cv
  have qz : ∀ k y, C.G.base k + (C.G.la - C.G.pb) / 128 ≤ y → y < C.G.base k + (C.G.la - C.G.pb) / 128 + (C.G.lb - C.G.la) / 128 → C.G.Qz y := fun k y a b => .inl ⟨k, .inr ⟨a, b⟩⟩
  have mf := (hf.mk64 ho false).2; have mt := (hf.mk64 ho true).2
  have bf : C.G.base false = C.G.b := rfl
  have bt : C.G.base true = C.G.c := rfl
  have cnt : ((UInt64.ofNat ((C.G.lb - C.G.la) / 128))).toNat = (C.G.lb - C.G.la) / 128 := on (by omega)
  have s1 : Rch C.code C.base (Tl C M1 (fun y => (∃ k, C.G.Mk k C.G.lo (C.G.hi - C.G.lo) y) ∨ C.G.Mk false C.G.la (C.G.lb - C.G.la) y) V
      (fun R => (Rd C p R ∧ R 6 = C.tb ∧ R 8 = UInt64.ofNat C.G.la ∧ R 9 = UInt64.ofNat C.G.lb) ∧ R 10 = UInt64.ofNat (C.G.base false + (C.G.la - C.G.pb) / 128) ∧ R 11 = UInt64.ofNat ((C.G.lb - C.G.la) / 128)) B 112) m := by
    have a := fun a ha => hM.rd hf ho h0 (a := a) ha (ρ := Vl.at B C.sp M R [] m) rfl (e := .k a) rfl
    have a3 := a 0x10000E00 (by simp [Rcx.rd0, hb0])
    have a4 := a 0x10000E18 (by simp [Rcx.rd0, hb0])
    have eN : (Ex.shr (.sub (.x 9) (.x 8)) 7).w (Vl.at B C.sp M R [] m) = UInt64.ofNat ((C.G.lb - C.G.la) / 128) := by
      rw [Ex.w_shr, Ex.w_sub, show (Ex.x 9).w (Vl.at B C.sp M R [] m) = _ from h9, show (Ex.x 8).w (Vl.at B C.sp M R [] m) = _ from h8, ofs ne.2.2, shr7 (by omega)]
    have eA : (Ex.add (.shr (.sub (.x 8) (.ld (.mem 0) (.k 0x10000E00) 8)) 7) (.ld (.mem 0) (.k 0x10000E18) 8)).w (Vl.at B C.sp M R [] m) = UInt64.ofNat (C.G.base false + (C.G.la - C.G.pb) / 128) := by
      rw [Ex.w_add, Ex.w_shr, Ex.w_sub, a3.2, a4.2, h.b, h.pb, show (Ex.x 8).w (Vl.at B C.sp M R [] m) = _ from h8, ofs cv.2.2.1, shr7 (by omega), UInt64.add_comm, ← UInt64.ofNat_add, bf]
    refine Tl.go sD4 hT h.F rfl H (al_mem a3.1 (al_mem a4.1 (al_mem (offb_ok eA (by rw [eN, cnt]) (by omega) fun y p1 p2 => hs _ (qz _ y p1 p2)) nofun))) ?_ ⟨⟨⟨hR.r5, hR.r12, hR.r14⟩, h6, h8, h9⟩, eA, eN⟩
    show Mm C M1 _ V (stosUp M (Ex.w _ _) 0 1 (Ex.w _ _).toNat)
    rw [eA, eN, cnt]
    exact hM.fill hf ho (by omega) (qz _) fun y q => q
  refine s1.trans fun m1 ⟨M2, R2, h2, ⟨⟨hR2, e6, e8, e9⟩, e10, e11⟩, H2⟩ => ?_
  have s2 : Rch C.code C.base (Tl C M1 (fun y => ∃ k, C.G.Mk k C.G.lo (C.G.hi - C.G.lo) y ∨ C.G.Mk k C.G.la (C.G.lb - C.G.la) y) V
      (fun R => Rd C p R ∧ R 6 = C.tb ∧ R 8 = UInt64.ofNat C.G.la ∧ R 9 = UInt64.ofNat C.G.lb) B 131) m1 := by
    have a5 := h2.rd hf ho h0 (a := 0x10000F98) (by simp [Rcx.rd0, hb0]) (ρ := Vl.at B C.sp M2 R2 [] m1) rfl (e := .k 0x10000F98) rfl
    have eN : (Ex.x 11).w (Vl.at B C.sp M2 R2 [] m1) = UInt64.ofNat ((C.G.lb - C.G.la) / 128) := e11
    have eA : (Ex.add (.x 10) (.ld (.mem 0) (.k 0x10000F98) 8)).w (Vl.at B C.sp M2 R2 [] m1) = UInt64.ofNat (C.G.base true + (C.G.la - C.G.pb) / 128) := by
      rw [Ex.w_add, a5.2, show (Ex.x 10).w (Vl.at B C.sp M2 R2 [] m1) = _ from e10, UInt64.ofNat_add, bf, ← h.b, UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat ((C.G.la - C.G.pb) / 128)), ← UInt64.add_assoc, h.c, ← UInt64.ofNat_add, bt]
    refine Tl.go sD5 hT h.F rfl H2 (al_mem a5.1 (al_mem (offb_ok eA (by rw [eN, cnt]) (by omega) fun y p1 p2 => hs _ (qz _ y p1 p2)) nofun)) ?_ ⟨⟨hR2.r5, hR2.r12, hR2.r14⟩, e6, e8, e9⟩
    show Mm C M1 _ V (stosUp M2 (Ex.w _ _) 0 1 (Ex.w _ _).toNat)
    rw [eA, eN, cnt]
    refine h2.fill hf ho (by omega) (qz _) fun y ⟨k, q⟩ => ?_
    rcases q with q | q
    · exact .inl (.inl ⟨k, q⟩)
    · cases k
      · exact .inl (.inr q)
      · exact .inr q
  refine s2.trans fun m2 ⟨M3, R3, h3, ⟨hR3, e6, e8, e9⟩, H3⟩ => ?_
  have eA : (Ex.x 8).w (Vl.at B C.sp M3 R3 [] m2) = UInt64.ofNat C.G.la := e8
  have eN : ((Ex.sub (.x 9) (.x 8)).w (Vl.at B C.sp M3 R3 [] m2)).toNat = C.G.lb - C.G.la := by rw [Ex.w_sub, eA, show (Ex.x 9).w (Vl.at B C.sp M3 R3 [] m2) = _ from e9, ofs ne.2.2, on (by omega)]
  refine Tl.go sD6 hT h.F rfl H3 (al_mem (offb_ok eA eN (by omega) fun y p1 p2 => hs _ (.inr ⟨p1, by omega⟩)) nofun) ?_ ⟨⟨hR3.r5, hR3.r12, hR3.r14⟩, e6, e8⟩
  show Mm C M1 _ V (stosUp M3 (Ex.w _ _) 0 1 (Ex.w _ _).toNat)
  rw [eN, eA]
  exact h3.fill hf ho (by omega) (fun y a b => .inr ⟨a, by omega⟩) fun y q => q.imp id fun ⟨a, b⟩ => ⟨a, by omega⟩
end
end Mvmproof.Gcp
