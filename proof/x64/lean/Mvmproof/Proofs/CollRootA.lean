import Mvmproof.Proofs.CollRsRun

/-!
# This thread's roots

The first piece (`rtA`): the stack, the eight fixed words, the values beyond the first, the frames of the handlers.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Oth]

/-- A word when the first root is looked at. -/
abbrev Rcx.r (C : Rcx) (a : UInt64) : UInt64 := read64 C.M0 a

/-! ## The frames of the handlers

Each frame has a word that may point to an object.  They are in the window, or in a block of their own; a window of 0 stands for the first thread's. -/

/-- The window. -/
def Rcx.hb (C : Rcx) (w : UInt64) : UInt64 := if w = 0 then C.r 0x10000D60 >>> 8 <<< 8 else w
/-- The first of them, and how many. -/
def Rcx.hs (C : Rcx) (b : UInt64) : UInt64 := if C.r (b + 0x10000C60) >>> 1 = 0 then b + 0x10000C78 else C.r (b + 0x10000C60) >>> 1 + 8
def Rcx.hn (C : Rcx) (b : UInt64) : Nat := if b = 0 then 0 else nn (C.r (b + 0x10000C58) >>> 1)
def Rcx.HF (C : Rcx) (w : UInt64) (c : Nat) : Prop := Evr (C.hs (C.hb w)) 16 (C.hn (C.hb w)) c

structure Rcx.HfOk (C : Rcx) (w : UInt64) : Prop where
  d : w = 0 → C.Kw 0x10000D60
  c : C.hb w ≠ 0 → C.Kw (C.hb w + 0x10000C58)
  s : 0 < C.hn (C.hb w) → C.Kw (C.hb w + 0x10000C60)

section
variable {C : Rcx} {T T' : Nat → Prop} {B pc : Nat} {M M' : Nat → UInt8} {R R' : Nat → UInt64} {st st0 : List UInt64} {m m' : X} {t : Rt} {s : List Nat} {n : Nat} {o : Option Nat}

/-- A run whose end is known as far as it matters. -/
def Gvs (o : Option Nat) (t : Rt) (s : List Nat) (n pc : Nat) (or : List Bool) (pc' : Nat) (cs : List Cn) (gs : List (Nat × Ex)) : Prop :=
  ∃ s', Goes o t 15 s pc (Cs.at0 n) or (pc', s', cs) ∧ Rk s' ∧ s'.st = (Cs.at0 n).st ∧ ∀ q ∈ gs, s'.g q.1 = q.2

omit [Gca] [Oth] in
theorem Gvs.mk {pc' : Nat} {or : List Bool} {cs : List Cn} {gs : List (Nat × Ex)} {s' : Cs} (h : Goes o t 15 s pc (Cs.at0 n) or (pc', s', cs)) (h1 : Rk s') (h2 : s'.st = (Cs.at0 n).st) (h3 : ∀ q ∈ gs, s'.g q.1 = q.2) :
    Gvs o t s n pc or pc' cs gs := ⟨s', h, h1, h2, h3⟩

theorem On.gvs {pc' : Nat} {or : List Bool} {cs : List Cn} {gs : List (Nat × Ex)} (h : On C T B pc M R st m) (hg : Gvs o t s n pc or pc' cs gs) (hT : CAt C.code C.base B o t) (hn : st.length = n)
    (hcs : ∀ c ∈ cs, c.holds (Vl.at B C.sp M R st m) C.sp 15) (hl : n ≤ 4000 := by omega) :
    Rch C.code C.base (fun m' => ∃ R', On C T B pc' M R' st m' ∧ ∀ q ∈ gs, R' q.1 = q.2.w (Vl.at B C.sp M R st m)) m := by
  obtain ⟨s', h1, h2, h3, h4⟩ := hg
  refine (h.run h1 hT hn h2 hcs hl).mono fun m1 H => ⟨fun p => (s'.g p).w (Vl.at B C.sp M R st m), ?_, fun q hq => congrArg (Ex.w _) (h4 q hq)⟩
  rw [h3, st_at hn hl] at H; exact H

/-- The window's number in register `q`, or the first thread's. -/
def hB (q : Nat) (z : Bool) : Ex := if z then .shl (.shr (.ld (.mem 0) (.k 0x10000D60) 8) 8) 8 else .x q
def hP (q : Nat) (z : Bool) : List Cn := .q (.eq (.x q) (.k 0)) z :: if z then [.off (.k 0x10000D60) 8, .q (.eq (hB q true) (.k 0)) false] else []
def hC (b : Ex) : Ex := .shr (.ld (.mem 0) (.add b (.k 0x10000C58)) 8) 1
def hE (b : Ex) : Ex := .shr (.ld (.mem 0) (.add b (.k 0x10000C60)) 8) 1

/-- The runs from the question whether the window is 0 to the loop at `L`, or past it. -/
structure HfL (o : Option Nat) (t : Rt) (s : List Nat) (n p0 L ret E cl q : Nat) : Prop where
  z : Gvs o t s n p0 [false, true] E [.q (.eq (.x q) (.k 0)) true, .off (.k 0x10000D60) 8, .q (.eq (hB q true) (.k 0)) true] []
  a : ∀ z, Gvs o t s n p0 (if z then [false, false, true] else [true, true]) E (hP q z ++ [.off (.add (hB q z) (.k 0x10000C58)) 8, .q (.sl (.k 0) (hC (hB q z))) false]) []
  b : ∀ z, Gvs o t s n p0 (if z then [false, false, false, true] else [true, false, true]) L
    (hP q z ++ [.off (.add (hB q z) (.k 0x10000C58)) 8, .q (.sl (.k 0) (hC (hB q z))) true, .off (.add (hB q z) (.k 0x10000C60)) 8, .q (.eq (hE (hB q z)) (.k 0)) true])
    [(7, .add (hB q z) (.k 0x10000C78)), (10, hC (hB q z))]
  c : ∀ z, Gvs o t s n p0 (if z then [false, false, false, false] else [true, false, false]) L
    (hP q z ++ [.off (.add (hB q z) (.k 0x10000C58)) 8, .q (.sl (.k 0) (hC (hB q z))) true, .off (.add (hB q z) (.k 0x10000C60)) 8, .q (.eq (hE (hB q z)) (.k 0)) false])
    [(7, .add (hE (hB q z)) (.k 8)), (10, hC (hB q z))]
  l : CntL o t s n L ret E cl 16

omit [Gca] [Oth] in
theorem mem_app {P : Cn → Prop} {l l' : List Cn} (h : ∀ x ∈ l, P x) (h' : ∀ x ∈ l', P x) : ∀ x ∈ l ++ l', P x := fun x hx => (List.mem_append.mp hx).elim (h x) (h' x)

/-- **The frames.** -/
theorem On.hf {p0 L ret E cl q : Nat} {w : UInt64} (hH : HfL o t s n p0 L ret E cl q) (h : On C T B p0 M R st m) (hT : CAt C.code C.base B o t) (ho : C.Ok) (hA : B + cl = C.A) (hn : st.length = n) (hn7 : n ≤ 7) (hr : loc (B + ret) < 2 ^ 64)
    (hq : (Ex.x q).w (Vl.at B C.sp M R st m) = w) (hk : C.HfOk w) (hd : ∀ c, C.HF w c → C.D c) : Rch C.code C.base (fun m' => ∃ M' R', On C (fun c => T c ∨ C.HF w c) B E M' R' st m') m := by
  have dz : w = 0 → (Cn.off (.k 0x10000D60) 8).holds (Vl.at B C.sp M R st m) C.sp 15 ∧ (hB q true).w (Vl.at B C.sp M R st m) = C.hb w := fun e => by
    have := h.rd ho (e := .k 0x10000D60) (a := 0x10000D60) rfl (hk.d e)
    refine ⟨this.1, ?_⟩
    show (Ex.ld (.mem 0) (.k 0x10000D60) 8).w _ >>> 8 <<< 8 = _
    rw [this.2]; unfold Rcx.hb; rw [ite_eq_left e]
  by_cases z : C.hb w = 0
  · have e : w = 0 := by unfold Rcx.hb at z; split at z <;> assumption
    refine (h.gvs hH.z hT hn (al_mem (q_eq hq rfl true (t1 e)) (al_mem (dz e).1 (al_mem (q_eq (dz e).2 rfl true (t1 z)) nofun)))).mono fun m1 ⟨R1, H1, _⟩ => ⟨M, R1, H1.mono fun c hc => hc.elim id fun ⟨i, h1, _⟩ => ?_⟩
    rw [show C.hn (C.hb w) = 0 from ite_eq_left z] at h1; exact absurd h1 (Nat.not_lt_zero _)
  · -- the window, and what is asked on the way to it
    have eB : ∀ z', z' = decide (w = 0) → (hB q z').w (Vl.at B C.sp M R st m) = C.hb w ∧ ∀ c ∈ hP q z', c.holds (Vl.at B C.sp M R st m) C.sp 15 := fun z' e' => by
      by_cases e : w = 0
      · rw [decide_eq_true e] at e'; subst e'
        exact ⟨(dz e).2, al_mem (q_eq hq rfl true (t1 e)) (al_mem (dz e).1 (al_mem (q_eq (dz e).2 rfl false (f1 z)) nofun))⟩
      · rw [decide_eq_false e] at e'; subst e'
        exact ⟨by unfold Rcx.hb; rw [ite_eq_right e]; exact hq, al_mem (q_eq hq rfl false (f1 e)) nofun⟩
    obtain ⟨eb, hp⟩ := eB _ rfl
    have r1 := h.rd ho (e := .add (hB q (decide (w = 0))) (.k 0x10000C58)) (a := C.hb w + 0x10000C58) (by rw [Ex.w_add, eb]; rfl) (hk.c z)
    have ec : (hC (hB q (decide (w = 0)))).w (Vl.at B C.sp M R st m) = C.r (C.hb w + 0x10000C58) >>> 1 := by
      show (Ex.ld _ _ 8).w _ >>> 1 = _; rw [r1.2]
    have en : C.hn (C.hb w) = nn (C.r (C.hb w + 0x10000C58) >>> 1) := ite_eq_right z
    have qs : ∀ b, decide (0 < C.hn (C.hb w)) = b → (Cn.q (.sl (.k 0) (hC (hB q (decide (w = 0))))) b).holds (Vl.at B C.sp M R st m) C.sp 15 := fun b e =>
      q_sl (u := 0) rfl ec b (by rw [nn_slt, ← en]; exact e)
    by_cases c0 : 0 < C.hn (C.hb w)
    · have r2 := h.rd ho (e := .add (hB q (decide (w = 0))) (.k 0x10000C60)) (a := C.hb w + 0x10000C60) (by rw [Ex.w_add, eb]; rfl) (hk.s c0)
      have ee : (hE (hB q (decide (w = 0)))).w (Vl.at B C.sp M R st m) = C.r (C.hb w + 0x10000C60) >>> 1 := by
        show (Ex.ld _ _ 8).w _ >>> 1 = _; rw [r2.2]
      have go : Rch C.code C.base (fun m' => ∃ R', On C T B L M R' st m' ∧ R' 7 = C.hs (C.hb w) ∧ R' 10 = C.r (C.hb w + 0x10000C58) >>> 1) m := by
        by_cases e0 : C.r (C.hb w + 0x10000C60) >>> 1 = 0
        · refine (h.gvs (hH.b _) hT hn (mem_app hp (al_mem r1.1 (al_mem (qs _ (decide_eq_true c0)) (al_mem r2.1 (al_mem (q_eq ee rfl true (t1 e0)) nofun)))))).mono fun m1 ⟨R1, H1, g⟩ => ⟨R1, H1, ?_, ?_⟩
          · refine (g _ List.mem_cons_self).trans ?_
            unfold Rcx.hs; rw [ite_eq_left e0]; show (Ex.add _ _).w _ = _; rw [Ex.w_add, eb]; rfl
          · exact (g _ (.tail _ (.head _))).trans ec
        · refine (h.gvs (hH.c _) hT hn (mem_app hp (al_mem r1.1 (al_mem (qs _ (decide_eq_true c0)) (al_mem r2.1 (al_mem (q_eq ee rfl false (f1 e0)) nofun)))))).mono fun m1 ⟨R1, H1, g⟩ => ⟨R1, H1, ?_, ?_⟩
          · refine (g _ List.mem_cons_self).trans ?_
            unfold Rcx.hs; rw [ite_eq_right e0]; show (Ex.add _ _).w _ = _; rw [Ex.w_add, ee]; rfl
          · exact (g _ (.tail _ (.head _))).trans ec
      refine go.trans fun m1 ⟨R1, H1, e7, e10⟩ => ?_
      exact On.cnt hH.l (by decide) hT ho hA hn7 hr _ H1 hn e7 (by rw [e10, ← en]) c0 hd
    · refine (h.gvs (hH.a _) hT hn (mem_app hp (al_mem r1.1 (al_mem (qs _ (decide_eq_false c0)) nofun)))).mono fun m1 ⟨R1, H1, _⟩ => ⟨M, R1, H1.mono fun c hc => hc.elim id fun ⟨i, h1, _⟩ => absurd h1 (by omega)⟩
end

/-! ## The runs -/

goes_def aHz := Cs.goes rtA 15 [484, 510] 389 (Cs.at0 0) [false, true]
goes_def aHa0 := Cs.goes rtA 15 [484, 510] 389 (Cs.at0 0) [true, true]
goes_def aHa1 := Cs.goes rtA 15 [484, 510] 389 (Cs.at0 0) [false, false, true]
goes_def aHb0 := Cs.goes rtA 15 [484, 510] 389 (Cs.at0 0) [true, false, true]
goes_def aHb1 := Cs.goes rtA 15 [484, 510] 389 (Cs.at0 0) [false, false, false, true]
goes_def aHc0 := Cs.goes rtA 15 [484, 510] 389 (Cs.at0 0) [true, false, false]
goes_def aHc1 := Cs.goes rtA 15 [484, 510] 389 (Cs.at0 0) [false, false, false, false]
theorem aH : HfL none rtA [484, 510] 0 389 484 492 510 8250 7 where
  z := .mk aHz (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide)
  a := fun | true => .mk aHa1 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide) | false => .mk aHa0 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide)
  b := fun | true => .mk aHb1 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide) | false => .mk aHb0 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide)
  c := fun | true => .mk aHc1 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide) | false => .mk aHc0 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide)
  l := ⟨by goes_ok, fun | true => by goes_ok | false => by goes_ok⟩

theorem aU : UpL (some oRtA) rtA [134, 163, 510] 0 134 154 163 8250 2 [.off (.x 7) 8] := ⟨by goes_ok, by goes_ok, by goes_ok⟩
theorem aM : CntL (some oRtA) rtA [354, 380] 0 354 362 380 8250 8 := ⟨by goes_ok, fun | true => by goes_ok | false => by goes_ok⟩
goes_at oRtA aA0 := Cs.goes rtA 15 [67] 0 (Cs.at0 0) [false, true]
goes_at oRtA aA1 := Cs.goes rtA 15 [67] 0 (Cs.at0 0) [false, false]
goes_at oRtA aA2 := Cs.goes rtA 15 [67] 0 (Cs.at0 0) [true, true]
goes_at oRtA aA3 := Cs.goes rtA 15 [67] 0 (Cs.at0 0) [true, false]
goes_def aB0 := Cs.goes rtA 15 [134] 67 (Cs.at0 0) [false, true]
goes_def aB1 := Cs.goes rtA 15 [134] 67 (Cs.at0 0) [false, false, true]
/-! The kernel's own: the stack's end is in the region's block. -/
own_at oRtA aO0 := 15 67 134 (Cs.at0 0) [true]
own_at oRtA aO1 := 15 67 134 (Cs.at0 0) [false, true]
goes_at oRtA aM0 := Cs.goes rtA 15 [354, 380] 283 (Cs.at0 0) [false, true]
goes_at oRtA aM2 := Cs.goes rtA 15 [354, 380] 283 (Cs.at0 0) [false, false]
goes_at oRtA aM1 := Cs.goes rtA 15 [354, 380] 283 (Cs.at0 0) [true]
goes_def aW := Cs.goes rtA 15 [389] 380 (Cs.at0 0) []
goes_def aZ := Cs.goes rtA 15 [521] 510 (Cs.at0 0) [false]

/-- The words that are always roots, and the place the run comes back to from each. -/
def fixR : List (Nat × Nat) := [(163, 0x10000FA0), (178, 0x10000FB0), (193, 0x10000D88), (208, 0x10000080), (223, 0x10000088), (238, 0x10000148), (253, 0x10000170), (268, 0x10000F00)]
theorem fixR_at (i : Nat) (q : Nat × Nat) (h : fixR[i]? = some q) : q.1 = 163 + 15 * i := by
  have hi : i < 8 := (List.getElem?_eq_some_iff.mp h).1
  have k : ∀ i, i < 8 → (fixR.getD i (0, 0)).1 = 163 + 15 * i := by decide
  have := k i hi
  rwa [List.getD_eq_getElem?_getD, h] at this
theorem aF : ∀ q ∈ fixR, Goes (some oRtA) rtA 15 [] q.1 (Cs.at0 0) [] (8250, Cs.cl 0 (q.1 + 15) (.k (UInt64.ofNat q.2)), []) := by
  intro q hq
  simp only [fixR, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> goes_ok

section
variable {C : Rcx} {T T' : Nat → Prop} {B pc : Nat} {M M' : Nat → UInt8} {R R' : Nat → UInt64} {st : List UInt64} {m m' : X}

theorem On.fix (hT : CAt C.code C.base B (some oRtA) rtA) (ho : C.Ok) (hA : B + 8250 = C.A) : ∀ (l : List (Nat × Nat)) {pc : Nat} {T : Nat → Prop} {M : Nat → UInt8} {R : Nat → UInt64} {m : X}, (∀ q ∈ l, q ∈ fixR) → (∀ q ∈ l, C.D q.2) →
    (∀ i q, l[i]? = some q → q.1 = pc + 15 * i) → On C T B pc M R [] m → Rch C.code C.base (fun m' => ∃ M' R', On C (fun c => T c ∨ ∃ q ∈ l, c = q.2) B (pc + 15 * l.length) M' R' [] m') m
  | [], pc, T, M, R, m, _, _, _, h => .done ⟨M, R, h.mono fun c hc => hc.elim id fun ⟨_, h1, _⟩ => absurd h1 List.not_mem_nil⟩
  | q :: l, pc, T, M, R, m, hl, hd, hp, h => by
    have e : q.1 = pc := hp 0 q rfl
    have k := hl q (.head _)
    have lt := hT.lt (pc := pc + 15) (by rw [← e]; exact (show ∀ q ∈ fixR, q.1 + 15 ≤ rtA.bytes.length by decide +kernel) q k) (by rw [← e]; exact (show ∀ q ∈ fixR, (some oRtA).all (· + (q.1 + 15) ≤ 11942) = true by decide) q k)
    have g := aF q k
    rw [e] at g
    refine (h.call g hT ho hA rfl (by decide) lt nofun rfl (hd q (.head _))).trans fun m1 ⟨M1, R1, H1, _⟩ => ?_
    refine (On.fix hT ho hA l (fun x hx => hl x (.tail _ hx)) (fun x hx => hd x (.tail _ hx)) (fun i x hx => by rw [hp (i + 1) x hx]; omega) H1).mono fun m2 ⟨M2, R2, H2⟩ => ⟨M2, R2, ?_⟩
    have H3 : On C _ B (pc + 15 * (l.length + 1)) M2 R2 [] m2 := ⟨H2.rs, H2.cx, H2.bp, H2.pt.re (by omega) rfl⟩
    refine H3.mono fun c hc => ?_
    rcases hc with hc | ⟨x, h1, h2⟩
    · exact .inl (.inl hc)
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact .inl (.inr h2)
      · exact .inr ⟨x, h1, h2⟩

/-! ## The values beyond the first

As many as the word at 0x90 of the window says, less the first, but no more than the 20 there is room for. -/

def Rcx.mn (C : Rcx) (w : UInt64) : Nat := min (nn (C.r (w + 0x10000090) >>> 1 + 18446744073709551615)) 20
def Rcx.MV (C : Rcx) (w : UInt64) (c : Nat) : Prop := Evr (w + 0x10000098) 8 (C.mn w) c

/-- The stack's end: in the thread's record; in the kernel, in the region's block. -/
def Rcx.sE (C : Rcx) : UInt64 := if bareM then C.r (rgn C.M0 + 24) else C.r (C.r (C.bp + 18446744073709551568) + 120)

/-- Where the thread's stack begins.  The kernel has no record of the thread, and no handlers' frames. -/
structure Rcx.AOk (C : Rcx) (s0 : UInt64) : Prop where
  /-- the frame's words: that the threads' roots are looked at, the record -/
  f1 : bareM = false → C.Kw (C.bp + 18446744073709551592)
  f2 : bareM = false → C.Kw (C.bp + 18446744073709551568)
  on : bareM = false → C.r (C.bp + 18446744073709551592) ≠ 0
  /-- the record's word with the stack's end -/
  se : bareM = false → C.Kw (C.r (C.bp + 18446744073709551568) + 120)
  /-- the region's word with the stack pointer, 0 if it is the collector's own -/
  rs : C.Kw (rgn C.M0 + 40) ∧ C.Kw (rgn C.M0 + 24)
  s0 : if C.r (rgn C.M0 + 40) = 0 then s0 = C.bp else s0 = C.r (rgn C.M0 + 40) ∧ C.sE - s0 ≤ 0x1000000
  /-- the window's number -/
  w : C.Kw (C.z.1 + 0x10000C30)
  mv : C.Kw (C.r (C.z.1 + 0x10000C30) + 0x10000090)
  hf : bareM = false → C.HfOk (C.r (C.z.1 + 0x10000C30))

/-- The roots of this thread. -/
def Rcx.RA (C : Rcx) (s0 : UInt64) (c : Nat) : Prop :=
  Rng s0 C.sE c ∨ (∃ q ∈ fixR, c = q.2) ∨ C.MV (C.r (C.z.1 + 0x10000C30)) c ∨ bareM = false ∧ C.HF (C.r (C.z.1 + 0x10000C30)) c

/-- **This thread's roots are looked at.** -/
theorem On.partA {s0 : UInt64} (h : On C T B 0 M R [] m) (hT : CAt C.code C.base B (some oRtA) rtA) (ho : C.Ok) (hA : B + 8250 = C.A) (hk : C.AOk s0) (hd : ∀ c, C.RA s0 c → C.D c) :
    Rch C.code C.base (fun m' => ∃ M' R', On C (fun c => T c ∨ C.RA s0 c) B 521 M' R' [] m') m := by
  have lo : ∀ a : UInt64, (a.toNat, 8) ∈ lowOwn → a.toNat + 8 ≤ 2 ^ 64 → C.Kw a := fun a h1 h2 i hi => ho.own _ (.inl ⟨_, h1, by
    show a.toNat ≤ _ ∧ _ < a.toNat + 8
    have := an (a := a.toNat) (i := i) (by omega); rw [UInt64.ofNat_toNat] at this; omega⟩)
  -- the region's block
  have s1 : Rch C.code C.base (fun m' => ∃ R', On C T B 67 M R' [] m' ∧ R' 0 = rgn C.M0) m := by
    have hk0 := lo 0x10000F08 (by decide) (by decide)
    have r1 := h.rd ho (e := .k 0x10000F08) (a := 0x10000F08) rfl hk0
    obtain ⟨g0, g | ⟨g, g1, g'⟩⟩ := h.cx.gat (ρ := Vl.at B C.sp M R [] m) rfl (h.pt.gs ho.gs)
    · by_cases e : C.r 0x10000F08 = 0
      · exact (h.run aA1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem g0 (al_mem (q_eq g rfl true (t1 rfl)) (al_mem r1.1 (al_mem (q_eq r1.2 rfl true (t1 e)) nofun))))).mono fun m1 H => ⟨_, H, (ite_eq_left e).symm⟩
      · exact (h.run aA0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem g0 (al_mem (q_eq g rfl true (t1 rfl)) (al_mem r1.1 (al_mem (q_eq r1.2 rfl false (f1 e)) nofun))))).mono fun m1 H => ⟨_, H, r1.2.trans (ite_eq_right e).symm⟩
    · have r2 := h.rd ho (e := pcE) (a := 0x10000F08) g' hk0
      by_cases e : C.r 0x10000F08 = 0
      · exact (h.run aA3 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem g0 (al_mem (q_eq rfl rfl false (f1 g)) (al_mem g1 (al_mem r2.1 (al_mem (q_eq r2.2 rfl true (t1 e)) nofun)))))).mono fun m1 H => ⟨_, H, (ite_eq_left e).symm⟩
      · exact (h.run aA2 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem g0 (al_mem (q_eq rfl rfl false (f1 g)) (al_mem g1 (al_mem r2.1 (al_mem (q_eq r2.2 rfl false (f1 e)) nofun)))))).mono fun m1 H => ⟨_, H, r2.2.trans (ite_eq_right e).symm⟩
  refine s1.trans fun m1 ⟨R1, H1, e0⟩ => ?_
  -- the stack
  have a0 := H1.rd ho (e := .add (.x 0) (.k 24)) (a := rgn C.M0 + 24) (congrArg (· + (24 : UInt64)) e0) hk.rs.2
  have a4 := H1.rd ho (e := .add (.x 0) (.k 40)) (a := rgn C.M0 + 40) (congrArg (· + (40 : UInt64)) e0) hk.rs.1
  have hs := hk.s0
  have s2 : Rch C.code C.base (fun m' => ∃ R', On C T B 134 M R' [] m' ∧ R' 7 = s0 ∧ R' 2 = C.sE) m1 := by
    cases hb : bareM with
    | true =>
      have es : C.sE = C.r (rgn C.M0 + 24) := ite_eq_left hb
      by_cases e : C.r (rgn C.M0 + 40) = 0
      · rw [ite_eq_left e] at hs
        exact (H1.runR (aO0.rn hT hb) rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a0.1 (al_mem a4.1 (al_mem (q_eq a4.2 rfl true (t1 e)) nofun)))).mono fun m2 H =>
          ⟨_, H, H1.bp.trans hs.symm, a0.2.trans es.symm⟩
      · rw [ite_eq_right e] at hs
        refine (H1.runR (aO1.rn hT hb) rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a0.1 (al_mem a4.1 (al_mem (q_eq a4.2 rfl false (f1 e)) (al_mem ?_ nofun))))).mono fun m2 H =>
          ⟨_, H, a4.2.trans hs.1.symm, a0.2.trans es.symm⟩
        show decide (Ex.w _ (.sub _ _) ≤ _) = true
        have q := hs.2; rw [hs.1, es] at q
        rw [Ex.w_sub, a0.2, a4.2]; exact decide_eq_true q
    | false =>
    have es : C.sE = C.r (C.r (C.bp + 18446744073709551568) + 120) := by unfold Rcx.sE; rw [hb]; rfl
    have a1 := H1.rd ho (e := .add (.x 5) (.k 18446744073709551592)) (a := C.bp + 18446744073709551592) (congrArg (· + (18446744073709551592 : UInt64)) H1.bp) (hk.f1 hb)
    have a2 := H1.rd ho (e := .add (.x 5) (.k 18446744073709551568)) (a := C.bp + 18446744073709551568) (congrArg (· + (18446744073709551568 : UInt64)) H1.bp) (hk.f2 hb)
    have a3 := H1.rd ho (e := .add (.ld (.mem 0) (.add (.x 5) (.k 18446744073709551568)) 8) (.k 120)) (a := C.r (C.bp + 18446744073709551568) + 120) (congrArg (· + (120 : UInt64)) a2.2) (hk.se hb)
    by_cases e : C.r (rgn C.M0 + 40) = 0
    · rw [ite_eq_left e] at hs
      exact (H1.run aB0 (hT.no hb) rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a0.1 (al_mem a1.1 (al_mem (q_eq a1.2 rfl false (f1 (hk.on hb))) (al_mem a2.1 (al_mem a3.1 (al_mem a4.1 (al_mem (q_eq a4.2 rfl true (t1 e)) nofun)))))))).mono fun m2 H =>
        ⟨_, H, H1.bp.trans hs.symm, a3.2.trans es.symm⟩
    · rw [ite_eq_right e] at hs
      refine (H1.run aB1 (hT.no hb) rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a0.1 (al_mem a1.1 (al_mem (q_eq a1.2 rfl false (f1 (hk.on hb))) (al_mem a2.1 (al_mem a3.1 (al_mem a4.1 (al_mem (q_eq a4.2 rfl false (f1 e)) (al_mem ?_ nofun))))))))).mono fun m2 H =>
        ⟨_, H, a4.2.trans hs.1.symm, a3.2.trans es.symm⟩
      show decide (Ex.w _ (.sub _ _) ≤ _) = true
      have q := hs.2; rw [hs.1, es] at q
      rw [Ex.w_sub, a3.2, a4.2]; exact decide_eq_true q
  refine s2.trans fun m2 ⟨R2, H2, e7, e2⟩ => ?_
  refine (On.up aU (.inr rfl) (.inl rfl) hT ho hA (by decide) hT.lt _ H2 rfl e7 e2 (Nat.le_refl _) fun c hc => hd c (.inl hc)).trans fun m3 ⟨M3, R3, H3⟩ => ?_
  -- the fixed words
  refine (On.fix hT ho hA fixR (fun _ h => h) (fun q hq => hd _ (.inr (.inl ⟨q, hq, rfl⟩))) fixR_at H3).trans fun m4 ⟨M4, R4, H4⟩ => ?_
  -- the values
  have s5 : Rch C.code C.base (fun m' => ∃ M' R', On C (fun c => ((T c ∨ Rng s0 C.sE c) ∨ ∃ q ∈ fixR, c = q.2) ∨ C.MV (C.r (C.z.1 + 0x10000C30)) c) B 380 M' R' [] m') m4 := by
    have a1 := H4.rd ho (e := .add (.x 41) (.k 0x10000C30)) (a := C.z.1 + 0x10000C30) (congrArg (· + (0x10000C30 : UInt64)) H4.fs) hk.w
    have a2 := H4.rd ho (e := .add (.ld (.mem 0) (.add (.x 41) (.k 0x10000C30)) 8) (.k 0x10000090)) (a := C.r (C.z.1 + 0x10000C30) + 0x10000090) (congrArg (· + (0x10000090 : UInt64)) a1.2) hk.mv
    have a3 : (Ex.add (.shr (.ld (.mem 0) (.add (.ld (.mem 0) (.add (.x 41) (.k 0x10000C30)) 8) (.k 0x10000090)) 8) 1) (.k 18446744073709551615)).w (Vl.at B C.sp M4 R4 [] m4) = C.r (C.r (C.z.1 + 0x10000C30) + 0x10000090) >>> 1 + 18446744073709551615 :=
      congrArg (fun x : UInt64 => x >>> 1 + 18446744073709551615) a2.2
    generalize hv : C.r (C.r (C.z.1 + 0x10000C30) + 0x10000090) >>> 1 + 18446744073709551615 = v at a3
    have mn : C.mn (C.r (C.z.1 + 0x10000C30)) = min (nn v) 20 := by unfold Rcx.mn; rw [hv]
    by_cases c0 : 0 < C.mn (C.r (C.z.1 + 0x10000C30))
    · have c1 : 0 < nn v := by rw [mn] at c0; omega
      by_cases c2 : 20 < nn v
      · refine (H4.run aM2 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a1.1 (al_mem a2.1 (al_mem (q_sl (u := 0) rfl a3 true (by rw [nn_slt]; exact decide_eq_true c1)) (al_mem (q_sl (u := 20) rfl a3 true (by rw [nn_slt20]; exact decide_eq_true c2)) (al_mem a1.1 nofun)))))).trans fun m5 H5 => ?_
        exact On.cnt aM (by decide) hT ho hA (by decide) hT.lt _ H5 rfl (congrArg (· + (0x10000098 : UInt64)) a1.2) (by rw [mn, Nat.min_eq_right (Nat.le_of_lt c2)]; rfl) c0 fun c hc => hd c (.inr (.inr (.inl hc)))
      · refine (H4.run aM0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a1.1 (al_mem a2.1 (al_mem (q_sl (u := 0) rfl a3 true (by rw [nn_slt]; exact decide_eq_true c1)) (al_mem (q_sl (u := 20) rfl a3 false (by rw [nn_slt20]; exact decide_eq_false c2)) (al_mem a1.1 nofun)))))).trans fun m5 H5 => ?_
        exact On.cnt aM (by decide) hT ho hA (by decide) hT.lt _ H5 rfl (congrArg (· + (0x10000098 : UInt64)) a1.2) (by rw [mn, Nat.min_eq_left (Nat.le_of_not_lt c2)]; exact congrArg nn a3) c0 fun c hc => hd c (.inr (.inr (.inl hc)))
    · have c1 : ¬ 0 < nn v := by rw [mn] at c0; omega
      exact (H4.run aM1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a1.1 (al_mem a2.1 (al_mem (q_sl (u := 0) rfl a3 false (by rw [nn_slt]; exact decide_eq_false c1)) nofun)))).mono fun m5 H5 =>
        ⟨_, _, H5.mono fun c hc => hc.elim id fun ⟨i, h1, _⟩ => absurd h1 (by show ¬ i < C.mn _; omega)⟩
  refine s5.trans fun m5 ⟨M5, R5, H5⟩ => ?_
  -- the frames
  cases hb : bareM with
  | true =>
    have z : loc (B + 521) = loc (B + 380) := by
      obtain ⟨o', e, rfl, -⟩ := hT.b hb; cases e
      rw [loc_b hb, loc_b hb]; exact congrArg (gcA + ·) (by decide +kernel)
    refine .done ⟨M5, R5, On.mono ⟨H5.rs, H5.cx, H5.bp, H5.pt.zero z⟩ fun c hc => ?_⟩
    rcases hc with h | h | h | h | h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h
    · exact absurd (hb.symm.trans h.1) Bool.noConfusion
  | false =>
  have a1 := H5.rd ho (e := .add (.x 41) (.k 0x10000C30)) (a := C.z.1 + 0x10000C30) (congrArg (· + (0x10000C30 : UInt64)) H5.fs) hk.w
  refine (H5.run aW (hT.no hb) rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a1.1 nofun)).trans fun m6 H6 => ?_
  refine (On.hf aH H6 (hT.no hb) ho hA rfl (by decide) hT.lt a1.2 (hk.hf hb) fun c hc => hd c (.inr (.inr (.inr ⟨hb, hc⟩)))).trans fun m7 ⟨M7, R7, H7⟩ => ?_
  have a1 := H7.rd ho (e := .add (.x 5) (.k 18446744073709551592)) (a := C.bp + 18446744073709551592) (congrArg (· + (18446744073709551592 : UInt64)) H7.bp) (hk.f1 hb)
  refine (H7.run aZ (hT.no hb) rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a1.1 (al_mem (q_eq a1.2 rfl false (f1 (hk.on hb))) nofun))).mono fun m8 H8 => ⟨_, _, H8.mono fun c hc => ?_⟩
  rcases hc with h | h | h | h | h
  · exact .inl (.inl (.inl (.inl h)))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inr h.2
end
end Mvmproof.Gcp
