import A64proof.Proofs.CollEntry

/-!
# From the end of the scan loop to the return

`Ret`: what a collection leaves.  The marks of the space that is left are cleared (`Rcx.cl`), the space's block has the bounds of the other one, the counters are counted, the
registers are what their words of the frame have become, and it returns.  `fin_ok`: it gets there; the clock is read once more.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-! ## Bytes are cleared -/

/-- The bytes from `a` to `e` are 0. -/
def zf (M : Nat → UInt8) (a e : Nat) (y : Nat) : UInt8 := if a ≤ y ∧ y < e then 0 else M y

theorem zf_nil {M : Nat → UInt8} {a : Nat} : zf M a a = M := by funext y; unfold zf; rw [ite_eq_right (by omega)]
theorem zf_8 {M : Nat → UInt8} {s a : Nat} (h : s ≤ a) (l : a + 8 ≤ 2 ^ 64) : write64 (zf M s a) (UInt64.ofNat a) 0 = zf M s (a + 8) := by
  funext y
  by_cases c : a ≤ y ∧ y < a + 8
  · have : (UInt64.ofNat y - UInt64.ofNat a).toNat < 8 ∧ y < 2 ^ 64 := by
      refine ⟨?_, by omega⟩
      rw [dist (by omega) (by omega), ite_eq_left c.1]; omega
    unfold write64; rw [ite_eq_left this]; unfold zf; rw [ite_eq_left (by omega), UInt64.zero_shiftRight]; rfl
  · rw [wr_other l (by omega)]; unfold zf
    by_cases d : s ≤ y ∧ y < a
    · rw [ite_eq_left d, ite_eq_left (by omega)]
    · rw [ite_eq_right d, ite_eq_right (by omega)]
theorem zf_1 {M : Nat → UInt8} {s a : Nat} (h : s ≤ a) (l : a < 2 ^ 64) : writeN (zf M s a) (UInt64.ofNat a) 0 1 = zf M s (a + 1) := by
  funext y
  rw [wr1 l]; unfold zf
  by_cases c : y = a
  · rw [ite_eq_left c, ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right c]
    by_cases d : s ≤ y ∧ y < a
    · rw [ite_eq_left d, ite_eq_left (by omega)]
    · rw [ite_eq_right d, ite_eq_right (by omega)]

/-- All but x9 are the same. -/
def S9 (R R' : Nat → UInt64) : Prop := ∀ i, i < 32 → i ≠ 9 → R' i = R i
theorem S9.trans {R R' R'' : Nat → UInt64} (h : S9 R R') (h' : S9 R' R'') : S9 R R'' := fun i a b => (h' i a b).trans (h i a b)
theorem Rg.s9 {G : Geo} {R R' : Nat → UInt64} (h : Rg G R) (k : S9 R R') : Rg G R' := by
  have g : ∀ i, i < 32 ∧ i ≠ 9 → R' i = R i := fun i a => k i a.1 a.2
  exact ⟨by rw [g 2 (by decide)]; exact h.r2, by rw [g 3 (by decide)]; exact h.r3, by rw [g 5 (by decide)]; exact h.r5, by rw [g 6 (by decide)]; exact h.r6, by rw [g 8 (by decide)]; exact h.r8,
    by rw [g 7 (by decide)]; exact h.c, by rw [g 19 (by decide)]; exact h.lo, by rw [g 20 (by decide)]; exact h.hi, by rw [g 22 (by decide)]; exact h.ts,
    by rw [g 22 (by decide), g 25 (by decide)]; exact h.te, by rw [g 27 (by decide)]; exact h.pb, by rw [g 28 (by decide)]; exact h.b⟩

section
variable {code : List UInt32} {base B : Nat} {z : Fx} {G : Geo} {M : Nat → UInt8} {q r s e : Nat} {f f' : Option Fg}

theorem s9_run {A : Nat} {N : Nat → UInt8} {R : Nat → UInt64} {k : UInt64} (hr : Rg G R) {f : Option Fg} {g : Ex} : S9 R (fun i => (({ Cs.c0.ss 9 (.add (.x 9) (.k k)) with fl := f, m := g } : Cs).gs i).w (Vl.at A z N R)) := fun i h1 h2 => by
  have : (({ Cs.c0.ss 9 (.add (.x 9) (.k k)) with fl := f, m := g } : Cs).gs i) = Cs.c0.gs i := by
    show (Cs.c0.r.set 9 _).getD i _ = Cs.c0.r.getD i _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h2)]
  show Ex.w _ _ = _
  rw [this]; exact c0_ok hr i h1

/-- **The loop that clears 8 bytes a round**: it stops with less than 8 left. -/
theorem fill8 [Oth] (hT : RtAt code base B finAW finAT)
    (r0 : Cs.goes finAT [r, q] q Cs.c0 [true] = (r, { Cs.c0 with fl := f }, [.q (.lt (.x 9) (.x 11)) false]))
    (r1 : Cs.goes finAT [r, q] q Cs.c0 [false] = (q, { Cs.c0.ss 9 (.add (.x 9) (.k 8)) with fl := f, m := .wr (.mem 0) (.x 9) (.k 0) 8 }, [.q (.lt (.x 9) (.x 11)) true]))
    (t0 : Cs.goesT finAT [r, q] q Cs.c0 [true] = []) (t1 : Cs.goesT finAT [r, q] q Cs.c0 [false] = [(.x 9, 8)]) (hD : ∀ y, s ≤ y → y < e → ¬ Oth.W y)
    (e64 : e < 2 ^ 64) (e7 : 7 ≤ e) : ∀ (n a : Nat) (R : Nat → UInt64) (m : A64proof.A), e - a ≤ n → s ≤ a → a ≤ e → Rg G R → (R 9).toNat = a → (R 11).toNat = e - 7 → Pt B z q (zf M s a) R m →
    Rch code base (fun m' => ∃ a' R', s ≤ a' ∧ a' ≤ e ∧ S9 R R' ∧ (R' 9).toNat = a' ∧ Pt B z r (zf M s a') R' m') m
  | n, a, R, m, hn, h1, h2, hr, h9, h11, H => by
    by_cases c : a < e - 7
    · refine (segQ r1 t1 hT rfl rfl rfl (c0_ok hr) H (al_mem (q_lt h9 h11 (dT c)) nofun) (off_in h9 (by omega) (fun y _ _ => Oth.nd (hD y (by omega) (by omega))) off_nil) (off_in h9 (by omega) (fun y _ _ => Oth.nr (hD y (by omega) (by omega))) off_nil)).trans fun m1 H1 => ?_
      cases n with
      | zero => omega
      | succ n =>
        have S := s9_run (z := z) (A := B) (N := zf M s a) (k := 8) (f := f) (g := .wr (.mem 0) (.x 9) (.k 0) 8) hr
        refine (fill8 hT r0 r1 t0 t1 hD e64 e7 n (a + 8) _ m1 (by omega) (by omega) (by omega) (hr.s9 S) ?_ ((congrArg UInt64.toNat (S 11 (by decide) (by decide))).trans h11) ?_).mono fun m2 ⟨a', R', x1, x2, x3, x4, x5⟩ => ⟨a', R', x1, x2, S.trans x3, x4, x5⟩
        · exact addN (x := R 9) (y := 8) h9 rfl (by omega)
        · have : ({ Cs.c0.ss 9 (.add (.x 9) (.k 8)) with fl := f, m := .wr (.mem 0) (.x 9) (.k 0) 8 } : Cs).m.mm (Vl.at B z (zf M s a) R) = zf M s (a + 8) := by
            show write64 (zf M s a) (R 9) 0 = _
            rw [of_n h9]; exact zf_8 h1 (by omega)
          rw [this] at H1; exact H1
    · exact (segQ r0 t0 hT rfl rfl rfl (c0_ok hr) H (al_mem (q_lt h9 h11 (dF c)) nofun) off_nil).mono fun m1 H1 => ⟨a, _, h1, h2, fun i hi _ => c0_ok hr i hi, h9, H1⟩

/-- **The loop that clears 1**: to the end. -/
theorem fill1 [Oth] (hT : RtAt code base B finAW finAT)
    (r0 : Cs.goes finAT [r, q] q Cs.c0 [true] = (r, { Cs.c0 with fl := f }, [.q (.lt (.x 9) (.x 10)) false]))
    (r1 : Cs.goes finAT [r, q] q Cs.c0 [false] = (q, { Cs.c0.ss 9 (.add (.x 9) (.k 1)) with fl := f, m := .wr (.mem 0) (.x 9) (.k 0) 1 }, [.q (.lt (.x 9) (.x 10)) true]))
    (t0 : Cs.goesT finAT [r, q] q Cs.c0 [true] = []) (t1 : Cs.goesT finAT [r, q] q Cs.c0 [false] = [(.x 9, 1)]) (hD : ∀ y, s ≤ y → y < e → ¬ Oth.W y)
    (e64 : e < 2 ^ 64) : ∀ (n a : Nat) (R : Nat → UInt64) (m : A64proof.A), e - a ≤ n → s ≤ a → a ≤ e → Rg G R → (R 9).toNat = a → (R 10).toNat = e → Pt B z q (zf M s a) R m →
    Rch code base (fun m' => ∃ R', S9 R R' ∧ Pt B z r (zf M s e) R' m') m
  | n, a, R, m, hn, h1, h2, hr, h9, h11, H => by
    by_cases c : a < e
    · refine (segQ r1 t1 hT rfl rfl rfl (c0_ok hr) H (al_mem (q_lt h9 h11 (dT c)) nofun) (off_in h9 (by omega) (fun y _ _ => Oth.nd (hD y (by omega) (by omega))) off_nil) (off_in h9 (by omega) (fun y _ _ => Oth.nr (hD y (by omega) (by omega))) off_nil)).trans fun m1 H1 => ?_
      cases n with
      | zero => omega
      | succ n =>
        have S := s9_run (z := z) (A := B) (N := zf M s a) (k := 1) (f := f) (g := .wr (.mem 0) (.x 9) (.k 0) 1) hr
        refine (fill1 hT r0 r1 t0 t1 hD e64 n (a + 1) _ m1 (by omega) (by omega) (by omega) (hr.s9 S) ?_ ((congrArg UInt64.toNat (S 10 (by decide) (by decide))).trans h11) ?_).mono fun m2 ⟨R', x3, x5⟩ => ⟨R', S.trans x3, x5⟩
        · exact addN (x := R 9) (y := 1) h9 rfl (by omega)
        · have : ({ Cs.c0.ss 9 (.add (.x 9) (.k 1)) with fl := f, m := .wr (.mem 0) (.x 9) (.k 0) 1 } : Cs).m.mm (Vl.at B z (zf M s a) R) = zf M s (a + 1) := by
            show writeN (zf M s a) (R 9) 0 1 = _
            rw [of_n h9]; exact zf_1 h1 (by omega)
          rw [this] at H1; exact H1
    · have : a = e := by omega
      subst this
      exact (segQ r0 t0 hT rfl rfl rfl (c0_ok hr) H (al_mem (q_lt h9 h11 (dF c)) nofun) off_nil).mono fun m1 H1 => ⟨_, fun i hi _ => c0_ok hr i hi, H1⟩
end

/-! ## The end -/

/-- Where the marks of the space that is left begin and end, in the bitmap `k`. -/
def Geo.mb (G : Geo) (k : Bool) : Nat := G.base k + (G.lo - G.pb) / 128
def Geo.me (G : Geo) (k : Bool) : Nat := G.mb k + (G.hi - G.lo) / 128
/-- Memory with them cleared. -/
def Rcx.cl (C : Rcx) (M : Nat → UInt8) : Nat → UInt8 := zf (zf M (C.G.mb false) (C.G.me false)) (C.G.mb true) (C.G.me true)

/-- What is kept free at the end of a space of `n` bytes. -/
def rsv (n : Nat) : Nat := min (n / 16) 0x1000000

/-- Where the end's pieces are. -/
structure Rcx.FinC (C : Rcx) : Prop where
  z : RtAt C.code C.base (C.A + 4 * 2587) finZW finZT
  a : RtAt C.code C.base (C.A + 4 * 2680) finAW finAT
  b : RtAt C.code C.base (C.A + 4 * 2864) finBW finBT
  c : RtAt C.code C.base (C.A + 4 * 2918) finCW finCT
  d : RtAt C.code C.base (C.A + 4 * 3247) finDW finDT
  t : fetch C.code C.base (C.A + 4 * 3285) = some clkW9
  e : RtAt C.code C.base (C.A + 4 * 3286) finEW finET
  f : RtAx C.code C.base (C.A + 4 * 3427) finFW finFT

/-- What the end needs besides `Rcx.All`: the words are where nothing is cleared, and those the collector counts and swaps are no roots; no space is being set up, if this one is the first thread's. -/
structure Rcx.Fin (C : Rcx) : Prop where
  loc : C.Loc
  off : ∀ i, i < 52 → ∀ y, Bw (C.ea i) y → ¬ C.G.In y
  kw : ∀ i, 29 ≤ i → i < 52 → i ≠ 50 → C.Kw (C.ea i)
  col : C.r 0x10000EE0 = 1
  od : C.rb = 0x10000040 → C.r 0x10000D88 = 0
  c88 : C.rb = 0x10000040 → sarW (C.r 0x10000C88) 1 ≠ UInt64.ofNat C.G.lo
  c : (sarW (C.r 0x10000E40) 1).toNat = C.G.c
  sz : C.G.te = C.G.ts + (C.G.hi - C.G.lo)
  te : C.G.te < 2 ^ 64
  cv : C.G.pb ≤ C.G.lo ∧ C.G.hi ≤ C.G.pe
  /-- the bitmaps do not begin at the very bottom of memory -/
  b7 : 7 ≤ C.G.b ∧ 7 ≤ C.G.c

/-- The same, but nothing is said of the words that all who collect use: others may write them. -/
structure Rcx.Fin0 (C : Rcx) : Prop where
  loc : C.Loc
  off : ∀ i, i < 52 → ∀ y, Bw (C.ea i) y → ¬ C.G.In y
  kw : ∀ i, 29 ≤ i → i < 52 → i ≠ 50 → ¬ Cmn i → C.Kw (C.ea i)
  od : C.rb = 0x10000040 → C.r 0x10000D88 = 0
  c88 : C.rb = 0x10000040 → sarW (C.r 0x10000C88) 1 ≠ UInt64.ofNat C.G.lo
  c : (sarW (C.r 0x10000E40) 1).toNat = C.G.c
  sz : C.G.te = C.G.ts + (C.G.hi - C.G.lo)
  te : C.G.te < 2 ^ 64
  cv : C.G.pb ≤ C.G.lo ∧ C.G.hi ≤ C.G.pe
  b7 : 7 ≤ C.G.b ∧ 7 ≤ C.G.c
theorem Rcx.Fin.q {C : Rcx} (h : C.Fin) : C.Fin0 := ⟨h.loc, h.off, fun i a b c _ => h.kw i a b c, h.od, h.c88, h.c, h.sz, h.te, h.cv, h.b7⟩
instance {C : Rcx} : CoeOut C.Fin C.Fin0 := ⟨Rcx.Fin.q⟩

/-- What a collection leaves; `M1` is memory at the end of the scan loop, `p` the end of the copies. -/
structure Ret (C : Rcx) (p : Nat) (M1 : Nat → UInt8) (m : A64proof.A) : Prop where
  em : ∃ V, Em C (C.cl M1) V m.mem ∧ (∀ i, i < 28 → V i = read64 M1 (C.ea i)) ∧ V 29 = 0 ∧ V 30 = 0 ∧ V 32 = UInt64.ofNat C.G.ts <<< (1 : Nat).toUInt64 ∧ V 33 = UInt64.ofNat C.G.lo <<< (1 : Nat).toUInt64 ∧
    V 34 = C.r (C.rb + 32) + 2 ∧ ∀ i, 40 ≤ i → i < 52 → i ≠ 50 → V i = C.r (C.ea i)
  /-- the registers are what their words have become -/
  reg : ∀ i, i < 28 → m.reg (frO.getD i 0) = read64 M1 (C.ea i)
  x18 : m.reg 18 = C.x18
  x24 : (m.reg 24).toNat = p
  x25 : (m.reg 25).toNat = C.G.te - rsv (C.G.hi - C.G.lo)
  sp : m.sp = UInt64.ofNat C.sp + 304
  /-- it returns to where x30 says -/
  pc : m.pc = read64 M1 (C.ea 26)
  fx : (m.tp, m.q) = C.z

def ksl : List Nat := [2, 3, 5, 6, 7, 8, 18, 19, 20, 21, 22, 25, 27, 28, 31]
/-- The registers from the end of the scan loop to the swap. -/
structure Ks (C : Rcx) (p : Nat) (R : Nat → UInt64) : Prop where
  rg : Rg C.G R
  sp : R 31 = UInt64.ofNat C.sp
  r21 : (R 21).toNat = p
  r18 : R 18 = C.x18

section
variable {C : Rcx} {L : List Ob} {S : Nat → Prop} {p pc pc' B : Nat} {M M1 : Nat → UInt8} {R R' : Nat → UInt64} {m : A64proof.A} {W : List UInt32} {t : List I} {stop : List Nat} {s' : Cs} {or : List Bool} {cs : List Cn} {lT : List (Ex × Nat)}

theorem Ks.kp (h : Ks C p R) (g : ∀ r ∈ ksl, R' r = R r) : Ks C p R' :=
  ⟨⟨by rw [g 2 (by decide)]; exact h.rg.r2, by rw [g 3 (by decide)]; exact h.rg.r3, by rw [g 5 (by decide)]; exact h.rg.r5, by rw [g 6 (by decide)]; exact h.rg.r6, by rw [g 8 (by decide)]; exact h.rg.r8,
    by rw [g 7 (by decide)]; exact h.rg.c, by rw [g 19 (by decide)]; exact h.rg.lo, by rw [g 20 (by decide)]; exact h.rg.hi, by rw [g 22 (by decide)]; exact h.rg.ts,
    by rw [g 22 (by decide), g 25 (by decide)]; exact h.rg.te, by rw [g 27 (by decide)]; exact h.rg.pb, by rw [g 28 (by decide)]; exact h.rg.b⟩,
    by rw [g 31 (by decide)]; exact h.sp, by rw [g 21 (by decide)]; exact h.r21, by rw [g 18 (by decide)]; exact h.r18⟩
theorem Ks.s9 (h : Ks C p R) (g : S9 R R') : Ks C p R' := h.kp fun r hr => by
  have : ∀ r ∈ ksl, r < 32 ∧ r ≠ 9 := by decide
  exact g r (this r hr).1 (this r hr).2

/-- A run that writes nothing and keeps them. -/
theorem Ks.run [Oth] (h : Ks C p R) (hT : RtAt C.code C.base B W t) (H : Pt B C.z pc M R m) (hg : Cs.goes t stop pc Cs.c0 or = (pc', s', cs)) (hgT : Cs.goesT t stop pc Cs.c0 or = lT) (hk : (∀ r ∈ ksl, s'.gs r = Cs.c0.gs r ∧ r < 32) ∧ s'.m = .mem 0)
    (hcs : ∀ c ∈ cs, c.holds (Vl.at B C.z M R)) (ho : OffE Oth.D (Vl.at B C.z M R) lT) : Rch C.code C.base (fun m' => Ks C p (fun i => (s'.gs i).w (Vl.at B C.z M R)) ∧ Pt B C.z pc' M (fun i => (s'.gs i).w (Vl.at B C.z M R)) m') m := by
  refine (segQ hg hgT hT rfl rfl rfl (c0_ok h.rg) H hcs ho (by rw [hk.2]; exact off_nil)).mono fun m1 H1 => ⟨h.kp fun r hr => ?_, ?_⟩
  · show Ex.w _ _ = _; rw [(hk.1 r hr).1]; exact c0_ok h.rg r (hk.1 r hr).2
  · rw [hk.2] at H1; exact H1

/-! ### What is in the words -/

theorem Ended.kb [Oth] (he : Ended C L S p M1) (hC : C.Alb) {a : Nat} (k : C.K a) : M1 a = C.M0 a := by
  obtain ⟨a1, b, c⟩ := hC.ok.kp _ k
  refine he.rest _ a1 b c fun d hd q => ?_
  have := ((hC.ok.rt d hd).2.2 (a - d) (by omega)).2.2.1
  rw [show d + (a - d) = a by omega] at this
  exact this k
theorem Ended.kw [Oth] (he : Ended C L S p M1) (hC : C.Alb) {a : UInt64} (h : C.Kw a) : read64 M1 a = C.r a := read64_agree fun j hj => he.kb hC (h j hj)
theorem Ended.look [Oth] (he : Ended C L S p M1) (hC : C.Alb) : C.Look M1 := hC.lk fun _ k => he.kb hC k
theorem Ended.wv [Oth] (he : Ended C L S p M1) (hC : C.Alb) (hf : C.Fin) {i : Nat} (h1 : 29 ≤ i) (h2 : i < 52) (h3 : i ≠ 50) : read64 M1 (C.ea i) = C.r (C.ea i) := he.kw hC (hf.kw i h1 h2 h3)
theorem Ended.wq [Oth] (he : Ended C L S p M1) (hC : C.Alb) (hf : C.Fin0) {i : Nat} (h1 : 29 ≤ i) (h2 : i < 52) (h3 : i ≠ 50) (h4 : ¬ Cmn i) : read64 M1 (C.ea i) = C.r (C.ea i) := he.kw hC (hf.kw i h1 h2 h3 h4)
theorem Ended.w0 (he : Ended C L S p M1) {a : UInt64} (hd : C.D a.toNat ∧ ¬ C.W a.toNat) (h0 : C.r a = 0) : read64 M1 a = 0 := by
  have := he.rt _ hd.1 hd.2
  rw [UInt64.ofNat_toNat, h0] at this
  refine this.non fun x k q => ?_
  have a := q.eq; cases k <;> simp [tg] at a
theorem Ended.w50 [Oth] (he : Ended C L S p M1) (hC : C.Alb) (hf : C.Fin0) (e : C.rb = 0x10000040) : read64 M1 (C.ea 50) = 0 := he.w0 (a := 0x10000D88) (hC.dx _ (by decide)) (hf.od e)
theorem Ended.w28 [Oth] (he : Ended C L S p M1) (hC : C.All) : read64 M1 (C.ea 28) = 0 := by
  rcases hC.kz with k | d
  · exact (he.kw hC.toAlb k).trans hC.z0
  · exact he.w0 d hC.z0
theorem Geo.mb_in {G : Geo} (cv : G.pb ≤ G.lo ∧ G.hi ≤ G.pe) (ne : G.lo ≤ G.hi) {k : Bool} {y : Nat} (h1 : G.mb k ≤ y) (h2 : y < G.me k) : G.In y := by
  unfold Geo.me Geo.mb at *
  have : (G.lo - G.pb) / 128 + (G.hi - G.lo) / 128 ≤ G.len := by unfold Bm.len; omega
  unfold Bm.In; cases k
  · have : G.base false = G.b := rfl; exact .inl ⟨by omega, by omega⟩
  · have : G.base true = G.c := rfl; exact .inr ⟨by omega, by omega⟩
/-- The bytes that are cleared are those with the marks of the space that is left. -/
theorem Geo.mb_gr {G : Geo} (cv : G.pb ≤ G.lo ∧ G.hi ≤ G.pe) {k : Bool} {y : Nat} (h1 : G.mb k ≤ y) (h2 : y < G.me k) : ∃ z, G.lo ≤ z ∧ z < G.hi ∧ y = G.base k + gr G.pb z / 8 := by
  unfold Geo.me Geo.mb at *
  exact ⟨G.lo + 128 * (y - (G.base k + (G.lo - G.pb) / 128)), by omega, by omega, by unfold gr; omega⟩
/-- Clearing leaves the words alone. -/
theorem zf_out [Oth] {k : Bool} (hC : C.Alb) (hf : C.Fin0) {y : Nat} (h : ¬ C.G.In y) : zf M (C.G.mb k) (C.G.me k) y = M y := by
  unfold zf; rw [ite_eq_right fun q => h (Geo.mb_in hf.cv hC.ok.ok.ne.1 q.1 q.2)]
theorem cl_out [Oth] (hC : C.Alb) (hf : C.Fin0) {y : Nat} (h : ¬ C.G.In y) : C.cl M y = M y := (zf_out hC hf h).trans (zf_out hC hf h)
theorem cl_word [Oth] (hC : C.Alb) (hf : C.Fin0) {i : Nat} (hi : i < 52) : read64 (C.cl M) (C.ea i) = read64 M (C.ea i) := rd_bytes (hf.loc.tp i hi) fun y hy => cl_out hC hf (hf.off i hi y hy)
theorem cl_kp [Oth] (he : Ended C L S p M1) (hC : C.Alb) (hf : C.Fin0) : ∀ a, C.K a → C.cl M1 a = C.M0 a := fun a k => (cl_out hC hf (hC.ok.kp a k).2.1).trans (he.kb hC k)

/-- **One bitmap's marks are cleared.** -/
theorem Ks.clr [Oth] {q q1 q2 : Nat} {f f' : Option Fg} (h : Ks C p R) (hC : C.Alb) (hf : C.Fin0) (hT : RtAt C.code C.base B finAW finAT) (k : Bool)
    (r0 : Cs.goes finAT [q1, q] q Cs.c0 [true] = (q1, { Cs.c0 with fl := f }, [.q (.lt (.x 9) (.x 11)) false]))
    (r1 : Cs.goes finAT [q1, q] q Cs.c0 [false] = (q, { Cs.c0.ss 9 (.add (.x 9) (.k 8)) with fl := f, m := .wr (.mem 0) (.x 9) (.k 0) 8 }, [.q (.lt (.x 9) (.x 11)) true]))
    (r2 : Cs.goes finAT [q2, q1] q1 Cs.c0 [true] = (q2, { Cs.c0 with fl := f' }, [.q (.lt (.x 9) (.x 10)) false]))
    (r3 : Cs.goes finAT [q2, q1] q1 Cs.c0 [false] = (q1, { Cs.c0.ss 9 (.add (.x 9) (.k 1)) with fl := f', m := .wr (.mem 0) (.x 9) (.k 0) 1 }, [.q (.lt (.x 9) (.x 10)) true]))
    (t0 : Cs.goesT finAT [q1, q] q Cs.c0 [true] = []) (t1 : Cs.goesT finAT [q1, q] q Cs.c0 [false] = [(.x 9, 8)]) (t2 : Cs.goesT finAT [q2, q1] q1 Cs.c0 [true] = []) (t3 : Cs.goesT finAT [q2, q1] q1 Cs.c0 [false] = [(.x 9, 1)])
    {v : UInt64} (hv : v.toNat = C.G.base k) (h9 : R 9 = v + (R 19 - R 27) >>> (7 : Nat).toUInt64) (h10 : R 10 = R 9 + R 25 >>> (7 : Nat).toUInt64) (h11 : R 11 = R 10 + 18446744073709551609)
    (H : Pt B C.z q M R m) : Rch C.code C.base (fun m' => ∃ R', Ks C p R' ∧ Pt B C.z q2 (zf M (C.G.mb k) (C.G.me k)) R' m') m := by
  have ne := hC.ok.ok.ne.1; have cv := hf.cv; have sz := hf.sz; have te := hf.te
  have bm := hC.ok.ok.bm
  have l : (C.G.lo - C.G.pb) / 128 + (C.G.hi - C.G.lo) / 128 ≤ C.G.len := by unfold Bm.len; omega
  have b64 : C.G.base k + C.G.len < 2 ^ 64 ∧ 7 ≤ C.G.base k := by
    refine ⟨bm.bk k, ?_⟩
    have := hf.b7
    cases k
    · have : C.G.base false = C.G.b := rfl; omega
    · have : C.G.base true = C.G.c := rfl; omega
  have s7 : ∀ x : UInt64, (x >>> (7 : Nat).toUInt64).toNat = x.toNat / 128 := fun x => by rw [UInt64.toNat_shiftRight, show (7 : Nat).toUInt64.toNat % 64 = 7 from rfl, Nat.shiftRight_eq_div_pow]
  have e25 : (R 25).toNat = C.G.hi - C.G.lo := by
    have : R 25 = (R 22 + R 25) - R 22 := by rw [UInt64.add_comm, UInt64.add_sub_cancel]
    rw [this, subN h.rg.te h.rg.ts (by omega)]; omega
  have a9 : (R 9).toNat = C.G.mb k := by
    rw [h9]; exact addN hv (by rw [s7, subN h.rg.lo h.rg.pb cv.1]) (by omega)
  have a10 : (R 10).toNat = C.G.me k := by
    rw [h10]; exact addN a9 (by rw [s7, e25]) (by unfold Geo.mb; omega)
  have a11 : (R 11).toNat = C.G.me k - 7 := by
    have := u64 (R 10)
    rw [h11, UInt64.toNat_add, a10]; show (_ + 18446744073709551609) % 2 ^ 64 = _
    rw [a10] at this; unfold Geo.me Geo.mb at *; omega
  have lt : C.G.me k < 2 ^ 64 := by rw [← a10]; exact u64 _
  have g7 : 7 ≤ C.G.me k := by unfold Geo.me Geo.mb; omega
  have le : C.G.mb k ≤ C.G.me k := Nat.le_add_right _ _
  have dm : ∀ y, C.G.mb k ≤ y → y < C.G.me k → ¬ Oth.W y := fun y a b => by
    obtain ⟨z, h1, h2, rfl⟩ := Geo.mb_gr cv a b
    exact hC.ok.oI k z (.inl ⟨h1, h2⟩)
  refine (fill8 (s := C.G.mb k) (z := C.z) (M := M) hT r0 r1 t0 t1 dm lt g7 _ _ R m (Nat.le_refl _) (Nat.le_refl _) le h.rg a9 a11 (by rw [zf_nil]; exact H)).trans fun m1 ⟨a', R1, x1, x2, x3, x4, x5⟩ => ?_
  exact (fill1 hT r2 r3 t2 t3 dm lt _ a' R1 m1 (Nat.le_refl _) x1 x2 (h.rg.s9 x3) x4 (by rw [x3 10 (by decide) (by decide)]; exact a10) x5).mono fun m2 ⟨R2, y1, y2⟩ => ⟨R2, (h.s9 x3).s9 y1, y2⟩

/-- What the end reads, after the scan loop. -/
theorem Ended.o49 [Oth] (he : Ended C L S p M1) (hC : C.Alb) (hf : C.Fin0) : (sarW (read64 M1 0x10000E40) 1).toNat = C.G.c :=
  (congrArg (fun w => (sarW w 1).toNat) (he.wq hC hf (i := 49) (by decide) (by decide) (by decide) (by decide))).trans hf.c

/-- **The block is looked up** in one of the end's pieces: it comes into x16. -/
theorem Ks.block [Oth] {q q1 : Nat} {s0 s1 : Cs} (h : Ks C p R) (hT : RtAt C.code C.base B W t) (H : Pt B C.z q M R m) (hC : C.Alb) (hl : ∀ a, C.K a → M a = C.M0 a)
    (g0 : Cs.goes t [q1] q Cs.c0 [true, false] = (q1, s0, [gtQ true, .q (.eq (.ld (.mem 0) (.k 0x10000F08) 8) (.k 0)) true])) (g1 : Cs.goes t [q1] q Cs.c0 [false, true] = (q1, s1, [gtQ false, .q (.eq lkE (.k 0)) false]))
    (t0 : Cs.goesT t [q1] q Cs.c0 [true, false] = [(.k 268439544, 4), (.k 268439304, 8)]) (t1 : Cs.goesT t [q1] q Cs.c0 [false, true] = [(.k 268439544, 4), (.add (.k 268500968) (.x 41), 8), (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16), 8),
      (.add (.k 268439304) (.shl (.ld (.mem 0) (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16)) 8) 2), 8)])
    (k0 : (∀ r ∈ ksl, s0.gs r = Cs.c0.gs r ∧ r < 32) ∧ s0.m = .mem 0) (k1 : (∀ r ∈ ksl, s1.gs r = Cs.c0.gs r ∧ r < 32) ∧ s1.m = .mem 0) (e0 : s0.gs 16 = .k 0x10000040) (e1 : s1.gs 16 = lkE) :
    Rch C.code C.base (fun m' => ∃ R', Ks C p R' ∧ R' 16 = C.rb ∧ Pt B C.z q1 M R' m') m := by
  rcases hC.ask hl B R with ⟨q, q', e⟩ | ⟨q, q', w⟩
  · exact (h.run hT H g0 t0 k0 q q').mono fun m1 ⟨k, H1⟩ => ⟨_, k, by show (s0.gs 16).w _ = _; rw [e0]; exact e.symm, H1⟩
  · exact (h.run hT H g1 t1 k1 q q').mono fun m1 ⟨k, H1⟩ => ⟨_, k, by show (s1.gs 16).w _ = _; rw [e1]; exact w, H1⟩

theorem fin_0 [Oth] (he : Ended C L S p M1) (hC : C.Alb) (hf : C.Fin0) (hc : C.FinC) (h : Ks C p R) (h26 : (R 26).toNat = p) (H : Pt (C.A + 4 * 2487) C.z 100 M1 R m) (o : C.Oq := by exact .none) :
    Rch C.code C.base (fun m' => ∃ R', Ks C p R' ∧ (R' 9 = R' 28 + (R' 19 - R' 27) >>> (7 : Nat).toUInt64 ∧ R' 10 = R' 9 + R' 25 >>> (7 : Nat).toUInt64 ∧ R' 11 = R' 10 + 18446744073709551609) ∧ Pt (C.A + 4 * 2680) C.z 50 M1 R' m') m := by
  have : Rch C.code C.base (fun m' => ∃ R', Ks C p R' ∧ (R' 0).toNat = p ∧ Pt (C.A + 4 * 2680) C.z 0 M1 R' m') m :=
    (h.run hc.z (H.next (A' := C.A + 4 * 2587) (pc' := 0) (by omega)) gZ gZT (by decide) nofun off_nil).mono fun m1 ⟨k1, H1⟩ => ⟨_, k1, h26, H1.next (by omega)⟩
  refine this.trans fun m1 ⟨R1, k1, e0, H1⟩ => ?_
  refine (k1.run hc.a H1 gA gAT (by decide) (al_mem (q_lt (u := p) (v := p) e0 k1.r21 (dF (by omega))) nofun) off_nil).trans fun m2 ⟨k2, H2⟩ => ?_
  refine (k2.block hc.a H2 hC (fun _ k => he.kb hC k) gAo gAt gAoT gAtT (by decide) (by decide) rfl rfl).trans fun m3 ⟨R3, k3, e16, H3⟩ => ?_
  by_cases e : C.rb = 0x10000040
  · exact (k3.run hc.a H3 gPo gPoT (by decide) (al_mem (q_e (a := .x 16) (b := .k 0x10000040) (u := R3 16) (v := 0x10000040) true rfl rfl (dT (e16.trans e))) (al_mem (q_e (u := 0) (v := 0) true ((readZ_8 _ _).trans (he.w50 hC hf e)) rfl rfl) nofun)) (off_w (a := C.ea 50) rfl (o.w 50 (by decide) (by decide)) off_nil)).mono fun m2 ⟨k2, H2⟩ => ⟨_, k2, ⟨rfl, rfl, rfl⟩, H2⟩
  · exact (k3.run hc.a H3 gPt gPtT (by decide) (al_mem (q_e (a := .x 16) (b := .k 0x10000040) (u := R3 16) (v := 0x10000040) false rfl rfl (dF fun q => e (e16.symm.trans q))) nofun) off_nil).mono fun m2 ⟨k2, H2⟩ => ⟨_, k2, ⟨rfl, rfl, rfl⟩, H2⟩

theorem fin_1 [Oth] (hf : C.Fin0) (hC : C.Alb) (hc : C.FinC) (h : Ks C p R) (e : (sarW (readZ M 0x10000E40 8) 1).toNat = C.G.c) (H : Pt (C.A + 4 * 2680) C.z 60 M R m) (o : C.Oq := by exact .none) :
    Rch C.code C.base (fun m' => ∃ R', Ks C p R' ∧ Pt (C.A + 4 * 2864) C.z 0 (zf M (C.G.mb true) (C.G.me true)) R' m') m := by
  have : Rch C.code C.base (fun m' => ∃ R', Ks C p R' ∧ (R' 9 = sarW (readZ M 0x10000E40 8) 1 + (R' 19 - R' 27) >>> (7 : Nat).toUInt64 ∧ R' 10 = R' 9 + R' 25 >>> (7 : Nat).toUInt64 ∧ R' 11 = R' 10 + 18446744073709551609) ∧
      Pt (C.A + 4 * 2680) C.z 70 M R' m') m := (h.run hc.a H gB gBT (by decide) nofun (off_w (a := C.ea 49) rfl (o.w 49 (by decide) (by decide)) off_nil)).mono fun m4 ⟨k4, H4⟩ => ⟨_, k4, ⟨rfl, rfl, rfl⟩, H4⟩
  refine this.trans fun m1 ⟨R1, k1, ⟨a, b, c⟩, H1⟩ => ?_
  refine (k1.clr hC hf hc.a true gN0 gN1 gO0 gO1 gN0T gN1T gO0T gO1T e a b c H1).trans fun m5 ⟨R5, k5, H5⟩ => ?_
  exact (k5.run hc.a H5 gC gCT (by decide) nofun off_nil).mono fun m6 ⟨k6, H6⟩ => ⟨_, k6, H6.next (by omega)⟩

theorem fin_2 [Oth] (he : Ended C L S p M1) (hC : C.Alb) (hf : C.Fin0) (hc : C.FinC) (h : Ks C p R) (H : Pt (C.A + 4 * 2864) C.z 0 (C.cl M1) R m) (o : C.Oq := by exact .none) :
    Rch C.code C.base (fun m' => ∃ R', Ks C p R' ∧ Pt (C.A + 4 * 3247) C.z 0 (C.cl M1) R' m') m := by
  have lk := cl_kp he hC hf
  have c50 : C.rb = 0x10000040 → read64 (C.cl M1) 0x10000D88 = 0 := fun e => (cl_word hC hf (i := 50) (by decide)).trans (he.w50 hC hf e)
  have c51 : read64 (C.cl M1) 0x10000C88 = C.r 0x10000C88 := (cl_word hC hf (i := 51) (by decide)).trans (he.wq hC hf (i := 51) (by decide) (by decide) (by decide) (by decide))
  have : Rch C.code C.base (fun m' => ∃ R', Ks C p R' ∧ Pt (C.A + 4 * 2918) C.z 0 (C.cl M1) R' m') m := by
    refine (h.block hc.b H hC lk gDo gDt gDoT gDtT (by decide) (by decide) rfl rfl).trans fun m3 ⟨R3, k3, e16, H3⟩ => ?_
    by_cases e : C.rb = 0x10000040
    · exact (k3.run hc.b H3 gQo gQoT (by decide) (al_mem (q_e (a := .x 16) (b := .k 0x10000040) (u := R3 16) (v := 0x10000040) true rfl rfl (dT (e16.trans e)))
        (al_mem (q_e (u := sarW (C.r 0x10000C88) 1) (v := UInt64.ofNat C.G.lo) false (congrArg (fun w => sarW w 1) ((readZ_8 _ _).trans c51)) (of_n k3.rg.lo) (dF (hf.c88 e))) nofun)) (off_w (a := C.ea 51) rfl (o.w 51 (by decide) (by decide)) off_nil)).mono fun m7 ⟨k7, H7⟩ => ⟨_, k7, H7.next (by omega)⟩
    · exact (k3.run hc.b H3 gQt gQtT (by decide) (al_mem (q_e (a := .x 16) (b := .k 0x10000040) (u := R3 16) (v := 0x10000040) false rfl rfl (dF fun q => e (e16.symm.trans q))) nofun) off_nil).mono fun m7 ⟨k7, H7⟩ => ⟨_, k7, H7.next (by omega)⟩
  refine this.trans fun m7 ⟨R7, k7, H7⟩ => ?_
  refine (k7.block hc.c H7 hC lk gEo gEt gEoT gEtT (by decide) (by decide) rfl rfl).trans fun m3 ⟨R3, k3, e16, H3⟩ => ?_
  by_cases e : C.rb = 0x10000040
  · exact (k3.run hc.c H3 gRo gRoT (by decide) (al_mem (q_e (a := .x 16) (b := .k 0x10000040) (u := R3 16) (v := 0x10000040) true rfl rfl (dT (e16.trans e))) (al_mem (q_e (u := 0) (v := 0) true ((readZ_8 _ _).trans (c50 e)) rfl rfl) nofun)) (off_w (a := C.ea 50) rfl (o.w 50 (by decide) (by decide)) off_nil)).mono fun m8 ⟨k8, H8⟩ => ⟨_, k8, H8.next (by omega)⟩
  · exact (k3.run hc.c H3 gRt gRtT (by decide) (al_mem (q_e (a := .x 16) (b := .k 0x10000040) (u := R3 16) (v := 0x10000040) false rfl rfl (dF fun q => e (e16.symm.trans q))) nofun) off_nil).mono fun m8 ⟨k8, H8⟩ => ⟨_, k8, H8.next (by omega)⟩

/-- **To the swap.** -/
theorem fin_clear [Oth] (he : Ended C L S p M1) (hC : C.Alb) (hf : C.Fin0) (hc : C.FinC) (h : Ks C p R) (h26 : (R 26).toNat = p) (H : Pt (C.A + 4 * 2487) C.z 100 M1 R m) (o : C.Oq := by exact .none) :
    Rch C.code C.base (fun m' => ∃ R', Ks C p R' ∧ Pt (C.A + 4 * 3247) C.z 0 (C.cl M1) R' m') m := by
  refine (fin_0 he hC hf hc h h26 H o).trans fun m1 ⟨R1, k1, ⟨a, b, c⟩, H1⟩ => ?_
  refine (k1.clr hC hf hc.a false gL0 gL1 gM0 gM1 gL0T gL1T gM0T gM1T k1.rg.b a b c H1).trans fun m3 ⟨R3, k3, H3⟩ => ?_
  refine (fin_1 hf hC hc k3 ?_ H3 o).trans fun m4 ⟨R4, k4, H4⟩ => fin_2 he hC hf hc k4 H4 o
  rw [readZ_8, show read64 (zf M1 (C.G.mb false) (C.G.me false)) 0x10000E40 = read64 M1 0x10000E40 from rd_bytes (a := C.ea 49) (hf.loc.tp 49 (by decide)) fun y hy => zf_out hC hf (hf.off 49 (by decide) y hy)]
  exact he.o49 hC hf

/-! ### The swap, the counters, the registers -/

theorem Ks.r25 [Oth] (h : Ks C p R) (hC : C.Alb) (hf : C.Fin0) : (R 25).toNat = C.G.hi - C.G.lo := by
  have := hC.ok.ok.ne.1; have := hf.sz
  have : R 25 = (R 22 + R 25) - R 22 := by rw [UInt64.add_comm, UInt64.add_sub_cancel]
  rw [this, subN h.rg.te h.rg.ts (by omega)]; omega

/-- The registers after the swap. -/
structure Kt (C : Rcx) (p : Nat) (R : Nat → UInt64) : Prop where
  sp : R 31 = UInt64.ofNat C.sp
  r18 : R 18 = C.x18
  r24 : (R 24).toNat = p
  r25 : (R 25).toNat = C.G.te - rsv (C.G.hi - C.G.lo)

abbrev swL : List (Nat × Ex × Ex) := [(34, .add (.x 16) (.k 32), .add (.ld (.mem 0) (.add (.x 16) (.k 32)) 8) (.k 2)), (33, .add (.x 16) (.k 8), .shl (.x 19) 1), (32, .x 16, .shl (.x 22) 1)]
variable {P : Nat → UInt8} {V : Nat → UInt64}

theorem fin_d [Oth] (hC : C.Alb) (hf : C.Fin0) (hc : C.FinC) (h : Ks C p R) (lk : ∀ a, C.K a → M a = C.M0 a) (he : Em C P V M) (H : Pt (C.A + 4 * 3247) C.z 0 M R m) (o : C.Oq := by exact .none) (rw' : Unr (· < 40) C.ea := by exact .nr) :
    Rch C.code C.base (fun m' => ∃ R' V', Kt C p R' ∧ Em C P V' m'.mem ∧ (∀ i, i < 52 → i ≠ 32 → i ≠ 33 → i ≠ 34 → V' i = V i) ∧ V' 32 = UInt64.ofNat C.G.ts <<< (1 : Nat).toUInt64 ∧ V' 33 = UInt64.ofNat C.G.lo <<< (1 : Nat).toUInt64 ∧
      V' 34 = V 34 + 2 ∧ Pt (C.A + 4 * 3285) C.z 0 m'.mem R' m') m := by
  have hl := hf.loc
  refine (h.block hc.d H hC lk gSo gSt gSoT gStT (by decide) (by decide) rfl rfl).trans fun m ⟨R, h, e16, H⟩ => ?_
  have a34 : (Ex.add (.x 16) (.k 32)).w (Vl.at (C.A + 4 * 3247) C.z M R) = C.ea 34 := by show R 16 + 32 = _; rw [e16]; rfl
  have a33 : (Ex.add (.x 16) (.k 8)).w (Vl.at (C.A + 4 * 3247) C.z M R) = C.ea 33 := by show R 16 + 8 = _; rw [e16]; rfl
  have q34 : (Ex.ld (.mem 0) (.add (.x 16) (.k 32)) 8).w (Vl.at (C.A + 4 * 3247) C.z M R) = V 34 := he.ld rfl 34 (by decide) a34
  have hs : ∀ q ∈ swL, q.1 < 40 ∧ q.2.1.w (Vl.at (C.A + 4 * 3247) C.z M R) = C.ea q.1 := al1 ⟨by decide, a34⟩ (al1 ⟨by decide, a33⟩ (al1 ⟨by decide, e16⟩ nofun))
  have h1 := he.nest hl (ρ := Vl.at (C.A + 4 * 3247) C.z M R) rfl swL hs
  have r25 := h.r25 hC hf
  have ne := hC.ok.ok.ne.1; have sz := hf.sz; have te := hf.te
  have s4 : (R 25 >>> (4 : Nat).toUInt64).toNat = (C.G.hi - C.G.lo) / 16 := by rw [UInt64.toNat_shiftRight, show (4 : Nat).toUInt64.toNat % 64 = 4 from rfl, Nat.shiftRight_eq_div_pow, r25]
  have hfi : ∀ {m1 : A64proof.A} {R1 : Nat → UInt64}, Pt (C.A + 4 * 3247) C.z 38 ((nest swL).mm (Vl.at (C.A + 4 * 3247) C.z M R)) R1 m1 → Kt C p R1 →
      ∃ R' V', Kt C p R' ∧ Em C P V' m1.mem ∧ (∀ i, i < 52 → i ≠ 32 → i ≠ 33 → i ≠ 34 → V' i = V i) ∧ V' 32 = UInt64.ofNat C.G.ts <<< (1 : Nat).toUInt64 ∧ V' 33 = UInt64.ofNat C.G.lo <<< (1 : Nat).toUInt64 ∧
        V' 34 = V 34 + 2 ∧ Pt (C.A + 4 * 3285) C.z 0 m1.mem R' m1 := fun {m1 R1} H1 k => by
    refine ⟨R1, _, k, by rw [H1.mem]; exact h1, fun i _ a b c => ?_, ?_, ?_, ?_, (Pt.me H1).next (by omega)⟩
    · simp only [sets, set, a, b, c, ite_false]
    · show R 22 <<< _ = _; rw [of_n h.rg.ts]
    · show R 19 <<< _ = _; rw [of_n h.rg.lo]
    · show Ex.w _ _ + 2 = _; rw [q34]
  by_cases c : (C.G.hi - C.G.lo) / 16 < 16777216
  · refine (segQ gF gFT hc.d rfl rfl rfl (c0_ok h.rg) H (al_mem (q_lt (v := 16777216) s4 rfl (dT c)) nofun) (o.at_ [(.x 16, 32), (.add (.x 16) (.k 8), 33), (.add (.x 16) (.k 32), 34)] (by decide) (al1 ⟨by decide, e16⟩ (al1 ⟨by decide, a33⟩ (al1 ⟨by decide, a34⟩ nofun)))) (rw'.nest swL hs)).mono fun m1 H1 => hfi H1 ⟨h.sp, h.r18, h.r21, ?_⟩
    show (R 22 + R 25 - R 25 >>> (4 : Nat).toUInt64).toNat = _
    rw [subN h.rg.te s4 (by omega)]; unfold rsv; omega
  · refine (segQ gG gGT hc.d rfl rfl rfl (c0_ok h.rg) H (al_mem (q_lt (v := 16777216) s4 rfl (dF c)) nofun) (o.at_ [(.x 16, 32), (.add (.x 16) (.k 8), 33), (.add (.x 16) (.k 32), 34)] (by decide) (al1 ⟨by decide, e16⟩ (al1 ⟨by decide, a33⟩ (al1 ⟨by decide, a34⟩ nofun)))) (rw'.nest swL hs)).mono fun m1 H1 => hfi H1 ⟨h.sp, h.r18, h.r21, ?_⟩
    show (R 22 + R 25 + 18446744073692774400).toNat = _
    rw [UInt64.toNat_add, h.rg.te]; show (_ + 18446744073692774400) % 2 ^ 64 = _; unfold rsv; omega

abbrev tmD : Ex := .sub (.shl (.x 9) 1) (.ld (.mem 0) (.k 0x1000FF00) 8)
abbrev cnD : Ex := .shl (.sub (.x 21) (.x 22)) 1
abbrev wnA : Ex := .add (.k 0x10005628) (.x 41)
/-- What the counters get; the longest time only if it is longer. -/
abbrev cnL (b : Bool) : List (Nat × Ex × Ex) := [(29, wnA, .k 0), (38, .k 0x1000FF20, .add (.ld (.mem 0) (.k 0x1000FF20) 8) cnD), (39, .k 0x1000FF28, cnD)] ++ (if b then [(36, .k 0x1000FF10, tmD)] else []) ++
  [(35, .k 0x1000FF08, .add (.ld (.mem 0) (.k 0x1000FF08) 8) tmD), (37, .k 0x1000FF18, tmD)]

abbrev nmE : Nms := [(.add (.x 31) (.k 16), 28), (wnA, 29), (.k 0x1000FF20, 38), (.k 0x1000FF28, 39), (.k 0x1000FF10, 36), (.k 0x1000FF08, 35), (.k 0x1000FF18, 37)]

theorem fin_e [Oth] [Oth.Nr] (hf : C.Fin) (hc : C.FinC) (h : Kt C p R) (he : Em C P V M) (h28 : V 28 = 0) (H : Pt (C.A + 4 * 3286) C.z 0 M R m) (o : C.Oe := by exact .none) :
    Rch C.code C.base (fun m' => ∃ R' V', Kt C p R' ∧ Em C P V' m'.mem ∧ (∀ i, i < 52 → i ≠ 29 → ¬ (35 ≤ i ∧ i ≤ 39) → V' i = V i) ∧ V' 29 = 0 ∧ Pt (C.A + 4 * 3427) C.z 0 m'.mem R' m') m := by
  have hl := hf.loc
  have n28 : (Ex.add (.x 31) (.k 16)).w (Vl.at (C.A + 4 * 3286) C.z M R) = C.ea 28 := by show R 31 + 16 = _; rw [h.sp]; rfl
  have q28 : (Ex.ld (.mem 0) (.add (.x 31) (.k 16)) 8).w (Vl.at (C.A + 4 * 3286) C.z M R) = 0 := (he.ld rfl 28 (by decide) n28).trans h28
  have hn : ∀ b, ∀ q ∈ cnL b, q.1 < 40 ∧ q.2.1.w (Vl.at (C.A + 4 * 3286) C.z M R) = C.ea q.1 := fun b => by
    cases b
    · exact al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ nofun))))
    · exact al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ nofun)))))
  have hfi : ∀ (b : Bool) {m1 : A64proof.A} {R1 : Nat → UInt64}, Pt (C.A + 4 * 3286) C.z 141 ((nest (cnL b)).mm (Vl.at (C.A + 4 * 3286) C.z M R)) R1 m1 → Kt C p R1 →
      ∃ R' V', Kt C p R' ∧ Em C P V' m1.mem ∧ (∀ i, i < 52 → i ≠ 29 → ¬ (35 ≤ i ∧ i ≤ 39) → V' i = V i) ∧ V' 29 = 0 ∧ Pt (C.A + 4 * 3427) C.z 0 m1.mem R' m1 := fun b {m1 R1} H1 k => by
    refine ⟨R1, _, k, by rw [H1.mem]; exact he.nest hl rfl _ (hn b), fun i hi a c => ?_, ?_, (Pt.me H1).next (by omega)⟩
    · refine sets_non ?_
      have : ∀ b, ∀ i, i < 52 → i ≠ 29 → ¬ (35 ≤ i ∧ i ≤ 39) → (cnL b).find? (fun q => q.1 == i) = none := by decide
      exact this b i hi a c
    · cases b <;> rfl
  have nm : ∀ x ∈ nmE, x.2 < 52 ∧ x.1.w (Vl.at (C.A + 4 * 3286) C.z M R) = C.ea x.2 :=
    al1 ⟨by decide, n28⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ nofun))))))
  cases c : (Qn.lt (.ld (.mem 0) (.k 0x1000FF10) 8) tmD).val (Vl.at (C.A + 4 * 3286) C.z M R) with
  | false =>
    exact (segQ gH gHT hc.e rfl rfl rfl init_ok H (cs_ok hl _ [.q (.lt (.ld (.mem 0) (.k 0x1000FF10) 8) tmD) false, .q (.eq (.ld (.mem 0) (.add (.x 31) (.k 16)) 8) (.k 1)) false] (by decide) nm
      (al_mem c (al_mem (q_e (u := 0) (v := 1) false q28 rfl rfl) nofun))) (o.at_ ((.k 0x1000FF00, 31) :: nmE) (by decide) (al1 ⟨by decide, rfl⟩ nm))).mono fun m1 H1 => hfi false H1 ⟨h.sp, h.r18, h.r24, h.r25⟩
  | true =>
    exact (segQ gI gIT hc.e rfl rfl rfl init_ok H (cs_ok hl _ [.q (.lt (.ld (.mem 0) (.k 0x1000FF10) 8) tmD) true, .q (.eq (.ld (.mem 0) (.add (.x 31) (.k 16)) 8) (.k 1)) false] (by decide) nm
      (al_mem c (al_mem (q_e (u := 0) (v := 1) false q28 rfl rfl) nofun))) (o.at_ ((.k 0x1000FF00, 31) :: nmE) (by decide) (al1 ⟨by decide, rfl⟩ nm))).mono fun m1 H1 => hfi true H1 ⟨h.sp, h.r18, h.r24, h.r25⟩

/-- The machine where the registers are back. -/
def gJl : Cs := (Cs.goes finFT [26] 0 Cs.init []).2.1
/-- The frame's words. -/
def frN : Nms := (List.range 28).map fun i => (.add (.x 31) (.k (UInt64.ofNat (if i < 18 then 64 + 8 * i else 72 + 8 * i))), i)

theorem fin_f [Oth] [Oth.Nr] (hf : C.Fin) (hc : C.FinC) (h : Kt C p R) (he : Em C P V M) (H : Pt (C.A + 4 * 3427) C.z 0 M R m) (o : C.Oe := by exact .none) :
    Rch C.code C.base (fun m' => Em C P (set V 30 (V 30 + 18446744073709551615)) m'.mem ∧ (∀ i, i < 28 → m'.reg (frO.getD i 0) = V i) ∧ m'.reg 18 = C.x18 ∧ m'.reg 24 = R 24 ∧ m'.reg 25 = R 25 ∧ m'.sp = UInt64.ofNat C.sp + 304 ∧
      m'.pc = V 26 ∧ (m'.tp, m'.q) = C.z) m := by
  have hl := hf.loc
  have nf : ∀ x ∈ frN, x.2 < 28 ∧ x.1.w (Vl.at (C.A + 4 * 3427) C.z M R) = C.ea x.2 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi := List.mem_range.mp hi
    refine ⟨hi, ?_⟩
    show R 31 + _ = C.ea i
    rw [h.sp, ea_fr hi]; rfl
  have q30 : (Ex.ld (.mem 0) (.k 0x10000EE0) 8).w (Vl.at (C.A + 4 * 3427) C.z M R) = V 30 := he.ld rfl 30 (by decide) rfl
  have h1 := he.wr hl (i := 30) (by decide) (a := 0x10000EE0) rfl (V 30 + 18446744073709551615)
  refine (segX gJ gJT hc.f rfl rfl rfl init_ok H (cs_ok hl ((.k 0x10000EE0, 30) :: frN) [] (by decide) (List.forall_mem_cons.mpr ⟨⟨by decide, rfl⟩, fun x hx => ⟨Nat.lt_trans (nf x hx).1 (by decide), (nf x hx).2⟩⟩) nofun) (o.at_ ((.k 0x10000EE0, 30) :: frN) (by decide) (List.forall_mem_cons.mpr ⟨⟨by decide, rfl⟩, fun x hx => ⟨Nat.lt_trans (nf x hx).1 (by decide), (nf x hx).2⟩⟩))).trans fun m1 H1 => ?_
  refine (ret_ok hc.f (pc := 26) rfl H1).mono fun m2 H2 => ?_
  have rg : ∀ i, i < 28 → m2.reg (frO.getD i 0) = V i := fun i hi => by
    have gd : ∀ i, i < 28 → (gJl.gs (frO.getD i 0) = .ld (.mem 0) (.add (.x 31) (.k (UInt64.ofNat (if i < 18 then 64 + 8 * i else 72 + 8 * i)))) 8 ∧ frO.getD i 0 < 31) := by decide
    obtain ⟨g1, g2⟩ := gd i hi
    have r := H2.reg (frO.getD i 0) (by omega)
    unfold A64proof.A.rs at r; rw [ite_eq_right (by omega)] at r
    rw [r]
    show (gJl.gs (frO.getD i 0)).w _ = _
    rw [g1]
    exact he.ld rfl i (by omega) (by show R 31 + _ = _; rw [h.sp, ea_fr hi]; rfl)
  refine ⟨?_, rg, ?_, ?_, ?_, ?_, ?_, H2.fx⟩
  · rw [H2.mem]
    have : ((Ex.mem 0).wr (Ex.k 268439264) (((Ex.mem 0).ld (Ex.k 268439264) 8).add (Ex.k 18446744073709551615)) 8).mm (Vl.at (C.A + 4 * 3427) C.z M R) = write64 M 0x10000EE0 (V 30 + 18446744073709551615) := by
      show write64 M 0x10000EE0 (Ex.w _ _ + _) = _; rw [q30]; rfl
    exact this ▸ h1
  · exact (H2.reg 18 (by decide)).trans h.r18
  · exact H2.reg 24 (by decide)
  · exact H2.reg 25 (by decide)
  · exact (H2.reg 31 (by decide)).trans (by show R 31 + 304 = _; rw [h.sp])
  · exact H2.pc.trans ((H2.reg 30 (by decide)).symm.trans (rg 26 (by decide)))

/-- The machine after the clock has been read into x9. -/
theorem Pt.clk {A : Nat} {z : Fx} {M : Nat → UInt8} {R : Nat → UInt64} {m : A64proof.A} (H : Pt A z 0 M R m) (a : Ans) : Pt (A + 4) z 0 M (upd R 9 a.ret) (m.clkret9 a) := by
  refine ⟨?_, fun i hi => ?_, H.mem, H.fx⟩
  · show m.pc + 4 = _; rw [H.pc]; exact pc_next (A := A) 0
  · rw [← show upd m.rs 9 a.ret i = upd R 9 a.ret i by unfold upd; split; rfl; exact H.reg i hi]
    unfold A64proof.A.rs A64proof.A.clkret9 upd
    by_cases h : i = 9
    · subst h; rfl
    · simp only [h, ite_false]

/-- **From the end of the scan loop to the return**: the clock is read once. -/
theorem fin_ok [Oth] [Oth.Nr] {κ : Nat → Ans} {l : List KEv} (he : Ended C L S p M1) (hC : C.All) (hf : C.Fin) (hc : C.FinC) (h : Ks C p R) (h26 : (R 26).toNat = p) (H : Pt (C.A + 4 * 2487) C.z 100 M1 R m) (o : C.Oe := by exact .none) :
    RchK κ C.code C.base m l (fun m' l' => (∃ N, l' = ⟨clkCall false, N⟩ :: l) ∧ Ret C p M1 m') := by
  have HB := hC.toAlb
  have w : ∀ i, i < 52 → read64 (C.cl M1) (C.ea i) = read64 M1 (C.ea i) := fun i hi => cl_word HB hf hi
  refine ((fin_clear he HB hf hc h h26 H o).trans fun m1 ⟨R1, k1, H1⟩ =>
    fin_d HB hf hc k1 (cl_kp he HB hf) Em.start H1 o).kt.bind fun m1 l1 ⟨⟨R1, V1, k1, e1, a1, a2, a3, a4, H1⟩, el⟩ => ?_
  subst el
  have lt : C.A + 4 * 3286 < 2 ^ 64 := by have := hc.e.top; omega
  refine (RchK.clk9 (κ := κ) (l := l1) (m := m1) (by rw [H1.pc, on (by omega)]; exact hc.t)).bind fun m2 l2 ⟨e2, e3⟩ => ?_
  subst e2; subst e3
  have k2 : Kt C p (upd R1 9 (κ l1.length).ret) := ⟨k1.sp, k1.r18, k1.r24, k1.r25⟩
  refine ((fin_e hf hc k2 e1 ?_ ((H1.clk _).next (by omega)) o).trans fun m3 ⟨R3, V3, k3, e3, b1, b2, H3⟩ => (fin_f hf hc k3 e3 H3 o).mono fun m4 ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ => ?_).kt.mono fun m5 l5 ⟨x, y⟩ => ⟨⟨m1.mem, y⟩, x⟩
  · rw [a1 28 (by decide) (by decide) (by decide) (by decide)]; exact (w 28 (by decide)).trans (he.w28 hC)
  · have lo : ∀ i, i < 28 → V3 i = read64 M1 (C.ea i) := fun i hi => by
      rw [b1 i (by omega) (by omega) (by omega), a1 i (by omega) (by omega) (by omega) (by omega)]; exact w i (by omega)
    refine ⟨⟨_, d1, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, fun i h1 h2 h3 => ?_⟩, fun i hi => (d2 i hi).trans (lo i hi), d3, by rw [d4]; exact k3.r24, by rw [d5]; exact k3.r25, d6, d7.trans (lo 26 (by decide)), d8⟩
    · unfold set; rw [ite_eq_right (by omega)]; exact lo i hi
    · exact b2
    · show V3 30 + _ = 0
      rw [b1 30 (by decide) (by decide) (by decide), a1 30 (by decide) (by decide) (by decide) (by decide)]
      show read64 (C.cl M1) (C.ea 30) + 18446744073709551615 = 0
      rw [w 30 (by decide), he.wv HB hf (by decide) (by decide) (by decide), show C.r (C.ea 30) = 1 from hf.col]; rfl
    · exact (b1 32 (by decide) (by decide) (by decide)).trans a2
    · exact (b1 33 (by decide) (by decide) (by decide)).trans a3
    · refine (b1 34 (by decide) (by decide) (by decide)).trans (a4.trans ?_)
      show read64 (C.cl M1) (C.ea 34) + 2 = _
      rw [w 34 (by decide), he.wv HB hf (by decide) (by decide) (by decide)]; rfl
    · unfold set
      rw [ite_eq_right (by omega), b1 i h2 (by omega) (by omega), a1 i h2 (by omega) (by omega) (by omega)]
      exact (w i h2).trans (he.wv HB hf (by omega) h2 h3)
end
end A64proof.Gcr
