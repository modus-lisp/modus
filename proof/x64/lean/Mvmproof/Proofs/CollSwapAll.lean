import Mvmproof.Proofs.CollSwapWds

/-!
# A collection, from the first root to the return

`Fr.e`: the registers are taken from the frame and the collector returns.  `fin_ok`: from the end of the scan loop to there.  `coll_ok`: from the first root to there.
-/
namespace Mvmproof.Gcp
open Mvmproof

goes_def sE := Cs.goes swE 13 [42] 3 (Cs.at 13) []

variable [Gca]

/-- A word of the collector's frame: 12 registers and the return address, from RBP up. -/
def Rcx.fp (C : Rcx) (i : Nat) : UInt64 := UInt64.ofNat (C.bp.toNat + 8 * i)
/-- Which register is in which. -/
def frR : List (Nat × Nat) := [(5, 0), (13, 1), (11, 2), (10, 3), (2, 4), (1, 5), (3, 6), (9, 7), (8, 8), (7, 9), (6, 10), (0, 11)]

/-- What is in the words that are written, when the collector returns; `V`: before. -/
def Vz (C : Rcx) (p : Nat) (V : Nat → UInt64) : Nat → UInt64 :=
  set (set (set (set (set (set (set (Vf (set (set (set (set V 0 (UInt64.ofNat C.G.ts)) 1 (UInt64.ofNat C.G.lo)) 2 (V 2 - UInt64.ofNat (p - C.G.ts) <<< 1)) 3 (V 3 + 1)) (UInt64.ofNat C.G.la)) 10 0)
    4 (UInt64.ofNat p)) 5 (UInt64.ofNat (C.lm p))) 8 (V 3 + 1)) 6 0) 9 0) 7 (V 7 - 1)

/-- The collector has returned.  `M1`: memory at the end of the scan loop, `N`: memory now, off the stack above the return address. -/
structure Ret (C : Rcx) (p : Nat) (M1 N : Nat → UInt8) (m : X) : Prop where
  mm : Mm C M1 C.G.Qz (Vz C p fun i => C.r (C.wd i)) N
  /-- the collector's own stack is what is below where RSP is now -/
  mem : ∀ a, Off C.sp 15 a → Off (C.bp + 104) 13 a → m.mem a = N a
  rip : m.rip = (read64 M1 (C.fp 12)).toNat
  rsp : m.reg 4 = C.bp + 104
  reg : ∀ q ∈ frR, m.reg q.1 = read64 M1 (C.fp q.2)
  r12 : m.reg 12 = UInt64.ofNat p
  r14 : m.reg 14 = UInt64.ofNat (C.lm p)
  sg : Sgs m = C.z
  lt : p < C.lim

section
variable {C : Rcx} {M1 M : Nat → UInt8} {p : Nat} {Z : Nat → Prop} {V : Nat → UInt64} {B : Nat} {R : Nat → UInt64} {m : X}

theorem Fr.fb [Oth] (h : Fr C M1 p) {i : Nat} (hi : i < 13) {b : Nat} (h1 : C.bp.toNat + 8 * i ≤ b) (h2 : b < C.bp.toNat + 8 * i + 8) : Off C.sp 15 b ∧ ¬ C.Q b ∧ ¬ C.K b ∧ b < 2 ^ 64 := by
  have r := h.ho.rt _ (h.hf.fr i hi)
  have := r.2.2 (b - (C.bp.toNat + 8 * i)) (by omega)
  rw [show C.bp.toNat + 8 * i + (b - (C.bp.toNat + 8 * i)) = b by omega] at this
  refine ⟨this.2.2.2.2, ?_, this.2.2.1, by omega⟩
  rintro (q | ⟨j, hj, q⟩)
  · exact (h.hf.qz h.ho q).elim this.2.1 this.1
  · exact this.2.2.1 (Kw.at (h.hf.kw j hj).1 (h.hf.kw j hj).2 q)

/-- What the return asks of the layout. -/
theorem Fr.lay [Oth] (h : Fr C M1 p) : C.bp.toNat + 104 < 2 ^ 64 ∧ (∀ i, i < 44 → C.Kw (C.wd i) ∧ (C.wd i).toNat + 8 ≤ 2 ^ 64) ∧ (∀ i, i < 13 → ∀ b, C.bp.toNat + 8 * i ≤ b → b < C.bp.toNat + 8 * i + 8 → Off C.sp 15 b ∧ ¬ C.Q b ∧ ¬ C.K b ∧ b < 2 ^ 64) ∧
    Ap (C.wd 7) (C.wd 9) ∧ (∀ y, C.K y → Off C.sp 15 y) ∧ ∀ {Z : Nat → Prop} {V : Nat → UInt64} {M : Nat → UInt8}, (∀ y, Z y → C.G.Qz y) → Mm C M1 Z V M → ∀ {i : Nat}, i < 44 → ∀ {a : UInt64}, a = C.wd i → ∀ v, Mm C M1 Z (set V i v) (write64 M a v) :=
  ⟨by have := (h.ho.rt _ (h.hf.fr 12 (by decide))).2.1; omega, h.hf.kw, fun _ hi _ => h.fb hi, h.hf.apn (by decide) (by decide) (by decide), fun y hy => (h.ho.kp y hy).2.2.2.2, fun hZ hM _ hi _ ha v => hM.wr h.hf h.ho hZ hi ha v⟩

/-- **The registers, and back**, whatever other threads do meanwhile, if they have nothing to do with the frame and with the two words that are written.  (`Oth.none` in `h`: that was so all the way for a collector that is alone; what the others may write now is more than while it had the flag.) -/
theorem Fr.e [Oth] {z : Sgt} (hz : z.1 = C.z.1) (h : @Fr .none C M1 p) (fr : ∀ y, C.bp.toNat ≤ y → y < C.bp.toNat + 104 → Oth.Free y) (fw : ∀ i, i = 7 ∨ i = 9 → ∀ y, Bw (C.wd i) y → Oth.Free y) (hZ : ∀ y, Z y → C.G.Qz y) (hT : RtAt C.code C.base B swE) (hM : Mm C M1 Z V M) (hR : Rd C p R) (H : Pt B C.sp 15 z 0 M R [] m) :
    Rch C.code C.base (fun m' => ∃ N, Mm C M1 Z (set (set V 9 0) 7 (V 7 - 1)) N ∧ (∀ a, Off C.sp 15 a → Off (C.bp + 104) 13 a → m'.mem a = N a) ∧ m'.rip = (read64 M1 (C.fp 12)).toNat ∧ m'.reg 4 = C.bp + 104 ∧
      (∀ q ∈ frR, m'.reg q.1 = read64 M1 (C.fp q.2)) ∧ m'.reg 12 = UInt64.ofNat p ∧ m'.reg 14 = UInt64.ofNat (C.lm p) ∧ Sgs m' = z) m := by
  obtain ⟨b64, kw, fb, a79, kO, wr⟩ := @Fr.lay _ _ _ _ .none h
  have sp' : (C.bp + 104).toNat = C.bp.toNat + 104 := by rw [UInt64.toNat_add]; show (_ + 104) % 2 ^ 64 = _; omega
  have K := H.stk
  -- RSP: the frame
  have F : Fit (C.bp + 104) 13 := ⟨by omega, fun y hy => by unfold Off at hy; rw [sp'] at hy; exact fr y (by omega) (by omega)⟩
  have s1 : Rch C.code C.base (Pt B (C.bp + 104) 13 z 3 m.mem R ((List.range 13).map fun i => read64 M1 (C.fp i))) m := by
    have tl := Tail.start hT.ok
    have hge := hT.ge
    refine Rch.atF H.rip (by omega) (Tail.fetch hT (b := [72, 137, 236]) (i := .i (.movRR 4 5)) tl) (tame_of rfl ⟨nofun, nofun, nofun⟩) ⟨_, .movRR⟩ fun m' h' => .done ?_
    cases h'
    have w : ∀ i, i < 13 → read64 m.mem (C.bp + 104 - UInt64.ofNat (8 * (12 - i + 1))) = read64 M1 (C.fp i) := fun i hi => by
      have e : C.bp + 104 - UInt64.ofNat (8 * (12 - i + 1)) = C.fp i := UInt64.toNat.inj (by rw [down_toNat (by omega), sp']; unfold Rcx.fp; rw [on (by omega)]; omega)
      rw [e]
      refine rd_agree (by omega) fun b h1 h2 => ?_
      have := fb i hi b h1 h2
      exact (K.oth b this.1).trans (hM.fr b this.2.2.2 this.2.1)
    refine ⟨rfl, ⟨fun _ _ => rfl, ?_, ?_, by show 13 ≤ 13; omega, fun _ _ => rfl⟩, fun q h1 h2 => ?_, H.sg⟩
    · show upd m.reg 4 (m.reg 5) 4 = C.bp + 104 - 104
      rw [upd_eq, H.reg 5 (by decide) (by decide), hR.r5, UInt64.add_sub_cancel]
    · exact ⟨w 0 (by decide), w 1 (by decide), w 2 (by decide), w 3 (by decide), w 4 (by decide), w 5 (by decide), w 6 (by decide), w 7 (by decide), w 8 (by decide), w 9 (by decide), w 10 (by decide),
        w 11 (by decide), w 12 (by decide), trivial⟩
    · show upd _ _ _ _ = _
      rw [upd_ne h2]; exact H.reg q h1 h2
  refine s1.trans fun m1 H1 => ?_
  -- the two words are not in the frame
  have nf : ∀ i, i < 44 → ∀ y, Bw (C.wd i) y → Off (C.bp + 104) 13 y := fun i hi y hy => by
    have k := Kw.at (kw i hi).1 (kw i hi).2 hy
    by_cases c : C.bp.toNat ≤ y ∧ y < C.bp.toNat + 104
    · exact absurd k (fb ((y - C.bp.toNat) / 8) (by omega) y (by omega) (by omega)).2.2.1
    · unfold Off; rw [sp']; omega
  have off : ∀ i, i < 44 → i = 7 ∨ i = 9 → ∀ {ρ : Vl} {e : Ex}, e.w ρ = C.wd i → (Cn.offw e 8).holds ρ (C.bp + 104) 13 := fun i hi h79 ρ e he j hj => by
    have b := Bw.of (kw i hi).2 hj
    rw [he]; exact ⟨nf i hi _ b, fw i h79 _ b⟩
  have eA : (Ex.add (.x 41) (.k 0x10005628)).w (Vl.at B (C.bp + 104) m.mem R ((List.range 13).map fun i => read64 M1 (C.fp i)) m1) = C.wd 9 :=
    congrArg (· + (0x10005628 : UInt64)) (show m1.fs = C.z.1 from (congrArg Prod.fst H1.sg).trans hz)
  have s2 := (seg sE hT F rfl H1 (al_mem (off 9 (by decide) (.inr rfl) eA) (al_mem (off 7 (by decide) (.inl rfl) rfl) (al_mem (fun i hi => by
    have a := a79
    have b := Bw.of (kw 7 (by decide)).2 hi
    have l := (kw 9 (by decide)).2
    show 8 ≤ (C.wd 7 + i.toUInt64 - Ex.w _ _).toNat
    rw [eA, UInt64.toNat_sub]
    unfold Ap at a; unfold Bw at b
    have := toNat_lt64 (C.wd 7 + i.toUInt64)
    omega) nofun))))
  refine s2.trans fun m2 H2 => ?_
  -- the return
  obtain ⟨t, ht⟩ : ∃ t, Rt.from swE 42 = some (([0xc3], .ret) :: t) := ⟨_, rfl⟩
  have tl := from_tail (Tail.start hT.ok) ht
  rw [Nat.zero_add] at tl
  have := hT.ge
  refine Rch.atF H2.rip (by omega) (tl.fetch hT) (tameR (q := (m2.reg 4, 8)) rfl fun k hk => (stk_free F (k := 0) (by decide) H2.stk.rsp k hk).1) ⟨_, .ret⟩ fun m' h' => .done ?_
  cases h'
  have K2 := H2.stk
  have rsp := K2.rsp
  have w1 : read64 m2.mem (m2.reg 4) = read64 M1 (C.fp 12) := by rw [rsp]; exact K2.words.1
  have rg := fun q (h1 : q < 16) (h2 : q ≠ 4) => (upd_ne (f := m2.reg) h2 (m2.reg 4 + 8)).trans (H2.reg q h1 h2)
  refine ⟨_, wr hZ (wr hZ hM (i := 9) (by decide) eA 0) (i := 7) (by decide) (a := 0x10000EE0) rfl (V 7 - 1), fun a h1 h2 => ?_, congrArg UInt64.toNat w1, ?_, ?_, (rg 12 (by decide) (by decide)).trans hR.r12, (rg 14 (by decide) (by decide)).trans hR.r14, H2.sg⟩
  · refine (K2.oth a h2).trans ?_
    show writeN (writeN m.mem _ 0 8) 0x10000EE0 (readZ m.mem 0x10000EE0 8 + 18446744073709551615) 8 a = writeN (writeN M _ 0 8) 0x10000EE0 _ 8 a
    have v : readZ m.mem 0x10000EE0 8 + 18446744073709551615 = V 7 - 1 := by
      rw [readZ_8, UInt64.sub_eq_add_neg, ← hM.v 7 (by decide)]
      exact congrArg (· + (18446744073709551615 : UInt64)) (read64_agree fun i hi => K.oth _ (kO _ ((kw 7 (by decide)).1 i hi)))
    rw [v]
    exact writeN_eq _ _ _ (writeN_eq _ _ _ (K.oth a h1))
  · show upd m2.reg 4 (m2.reg 4 + 8) 4 = _
    rw [upd_eq, rsp]
    show C.bp + 104 - UInt64.ofNat 8 + 8 = _
    exact UInt64.sub_add_cancel _ _
  · intro q hq
    have hq' : q.1 < 16 ∧ q.1 ≠ 4 := (by decide : ∀ q ∈ frR, q.1 < 16 ∧ q.1 ≠ 4) q hq
    refine (rg q.1 hq'.1 hq'.2).trans ?_
    simp only [frR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The pieces after the loop. -/
structure Rcx.CodeS (C : Rcx) : Prop where
  a : RtAt C.code C.base (C.A - 4074) swA
  b : RtAt C.code C.base (C.A - 2489) swB
  c : RtAt C.code C.base (C.A - 987) swC
  x : RtAt C.code C.base (C.A - 820) swX
  d : RtAt C.code C.base (C.A - 699) swD
  e : RtAt C.code C.base (C.A + 1632) swE

section
variable [Oth]
theorem Tl.next {P : (Nat → UInt64) → Prop} {pc B' pc' : Nat} (h : Tl C M1 Z V P B pc m) (e : B + pc = B' + pc') : Tl C M1 Z V P B' pc' m :=
  h.elim fun M h => h.elim fun R ⟨h1, h2, h3⟩ => ⟨M, R, h1, h2, h3.re e rfl⟩

theorem Ended.k {L : List Ob} {S : Nat → Prop} (he : Ended C L S p M1) (ho : C.Ok) {y : Nat} (hk : C.K y) : M1 y = C.M0 y := by
  obtain ⟨h1, h2, h3, h4, -⟩ := ho.kp y hk
  refine he.rest y h1 h2 h3 h4 fun c hc q => ?_
  have := ((ho.rt c hc).2.2 (y - c) (by omega)).2.2.1
  rw [show c + (y - c) = y by omega] at this
  exact this hk

/-- What it starts from. -/
theorem Ended.fr {L : List Ob} {S : Nat → Prop} (he : Ended C L S p M1) (ho : C.Ok) (hf : C.Fin0) (hA : C.G.At C.M0) (hF : Fit C.sp 15) : Fr C M1 p := by
  refine ⟨ho, hf, hA, fun y hk => he.k ho hk, ?_, he.inv.lay.le.1, ?_, hF⟩
  · have r := he.rt _ hf.d88.1
    rw [show read64 C.M0 (UInt64.ofNat 0x10000D88) = 0 from hf.d88.2] at r
    rcases r with ⟨-, e⟩ | ⟨o, -, i, -⟩
    · exact e
    · have := i.tag; cases h : o.k <;> rw [h] at this <;> exact absurd this (by decide)
  · exact he.inv.pte ho.wf ho.ok

/-- What is in the words that are written, at the release. -/
def Vy (C : Rcx) (p : Nat) : Nat → UInt64 :=
  set (Vf (set (set (set (set (fun i => C.r (C.wd i)) 0 (UInt64.ofNat C.G.ts)) 1 (UInt64.ofNat C.G.lo)) 2 (C.r (C.wd 2) - UInt64.ofNat (p - C.G.ts) <<< 1)) 3 (C.r (C.wd 3) + 1)) (UInt64.ofNat C.G.la)) 10 0

/-- At the release: the spaces are swapped, the marks and the arena cleared.  Or the heap is too full, and what comes is the message. -/
def Rcx.Rlz (C : Rcx) (M1 : Nat → UInt8) (p : Nat) (m : X) : Prop :=
  (p < C.lim ∧ Tl C M1 C.G.Qz (Vy C p) (Rd C p) (C.A - 699) 213 m) ∨ C.lim ≤ p ∧ ∃ M R, Pt (C.A - 820) C.sp 15 C.z 0 M R [] m

/-- **From the end of the loop to the release**, whatever other threads do meanwhile. -/
theorem mid_ok {L : List Ob} {S : Nat → Prop} (ho : C.Ok) (hf : C.Fin0) (hA : C.G.At C.M0) (hc : C.CodeS) (lo : 8250 ≤ C.A) (he : Ended C L S p M1) (hx : Cpx C.code C.base C.A C.G C.sp 15 M1 R) (h13 : R 13 = UInt64.ofNat p) (h10 : R 10 = UInt64.ofNat p)
    (h5 : R 5 = C.bp) (H : Pt (C.A - 4074) C.sp 15 C.z 401 M1 R [0] m) : Rch C.code C.base (C.Rlz M1 p) m := by
  have h := he.fr ho hf hA hx.stk.F
  have hs : ∀ y, C.G.Qz y → Ofw C.sp 15 y := fun y q => (hf.qz ho q).elim hx.stk.bmW hx.stk.heapW
  have zl : ∀ y, (∃ k, C.G.Mk k C.G.lo (C.G.hi - C.G.lo) y) → C.G.Qz y := fun y ⟨k, q⟩ => .inl ⟨k, .inl q⟩
  have m0 : Mm C M1 (fun _ => False) (fun i => C.r (C.wd i)) M1 := ⟨fun _ _ _ => rfl, fun _ _ q => q.elim, fun i hi => read64_agree fun j hj => he.k ho ((hf.kw i hi).1 j hj)⟩
  have ne := ho.ok.ne; have cv := hf.cv
  have ts0 : C.r (C.wd 1) = UInt64.ofNat C.G.ts := by
    have := hA.ts; unfold rgn at this; rwa [ite_eq_left (show read64 C.M0 0x10000F08 = 0 from hf.reg)] at this
  refine (h.a hs hc.a m0 ⟨hx.lo, h5, h13⟩ h10 hx.r12 hx.r14 H).trans fun m1 t1 => ?_
  obtain ⟨M2, R2, h2, ⟨hR2, a2, b2⟩, H2⟩ := t1.next (B' := C.A - 2489) (pc' := 0) (by omega)
  refine (h.nb hc.b h2 hR2 a2 b2 H2).trans fun m2 t2 => ?_
  obtain ⟨M3, R3, h3, ⟨hR3, a3, b3⟩, H3⟩ := t2.next (B' := C.A - 987) (pc' := 0) (by omega)
  refine (h.sw zl hc.c h3 ts0 hR3 a3 b3 H3).trans fun m3 t3 => ?_
  rcases t3 with ⟨lt, t3⟩ | o
  rotate_left
  · exact .done (.inr ⟨o.1, by rw [show C.A - 987 + 167 = C.A - 820 by omega] at o; exact o.2⟩)
  obtain ⟨M4, R4, h4, ⟨a4, b4, c4, d4⟩, H4⟩ := t3.next (B' := C.A - 699) (pc' := 0) (by omega)
  refine (h.d0 zl hc.d h4 rfl ⟨a4, b4, c4⟩ d4 H4).trans fun m4 ⟨M5, R5, h5, hR5, H5⟩ => ?_
  have ar : Rch C.code C.base (Tl C M1 C.G.Qz (Vy C p) (Rd C p) (C.A - 699) 213) m4 := by
    by_cases e : C.r (C.wd 10) = 0
    · obtain ⟨le, e11, sl⟩ := hf.lb.resolve_left fun q => q e
      refine (h.dz hc.d h5 e hR5 H5).mono fun m5 ⟨M6, R6, h6, a6, H6⟩ => ⟨M6, R6, h6.eqv (fun y q => ?_) fun i hi => ?_, a6, H6⟩
      · rcases q with ⟨k, q | q⟩ | q
        · exact ⟨k, q⟩
        · unfold Geo.Mk at q; rw [le, Nat.sub_self] at q; omega
        · omega
      · unfold Vy Vf
        by_cases i10 : i = 10
        · subst i10; exact e
        by_cases i11 : i = 11
        · subst i11; exact e11
        by_cases i12 : 12 ≤ i
        · exact ((((ite_eq_right (by omega)).trans (ite_eq_right (by omega))).trans (ite_eq_right (by omega))).trans (ite_eq_right (by omega))).trans ((sl i i12 hi).trans ((ite_eq_right i10).trans (ite_eq_left ⟨i12, hi⟩)).symm)
        · exact (((ite_eq_right i10).trans (ite_eq_right fun q => i12 q.1)).trans (ite_eq_right i11)).symm
    · refine (h.d1 hc.d h5 e rfl hR5 H5).trans fun m4 ⟨M5, R5, h5, ⟨hR5, a5, b5, c5⟩, H5⟩ => ?_
      refine (h.d2 hs hc.d h5 hR5 a5 b5 c5 H5).trans fun m5 ⟨M6, R6, h6, ⟨hR6, a6, b6⟩, H6⟩ => ?_
      exact h.d3 (fun _ q => q) hc.d h6 hR6 a6 b6 H6
  exact ar.mono fun m5 h => .inl ⟨lt, h⟩
end

/-- **From the end of the loop to the return**, or to where a heap that is too full ends the process. -/
theorem fin_ok {L : List Ob} {S : Nat → Prop} (ho : C.Ok) (hf : C.Fin) (hA : C.G.At C.M0) (hc : C.CodeS) (lo : 8250 ≤ C.A) (he : Ended C L S p M1) (hx : Cpx C.code C.base C.A C.G C.sp 15 M1 R) (h13 : R 13 = UInt64.ofNat p) (h10 : R 10 = UInt64.ofNat p)
    (h5 : R 5 = C.bp) (H : Pt (C.A - 4074) C.sp 15 C.z 401 M1 R [0] m) : Reaches C.code C.base (fun m' => (∃ N, Ret C p M1 N m') ∨ C.lim ≤ p ∧ Spent C.code C.base m') m := by
  have h := he.fr ho hf.toFin0 hA hx.stk.F
  refine (mid_ok ho hf.toFin0 hA hc lo he hx h13 h10 h5 H).reaches.trans fun m5 t5 => ?_
  rcases t5 with ⟨lt, M6, R6, h6, hR6, H6⟩ | ⟨le, _, _, H6⟩
  rotate_left
  · exact (full_ok hc.x h.F.le H6).mono fun _ h => .inr ⟨le, h⟩
  refine (h.d4 hf (fun _ q => q) hc.d h6 hR6 H6).trans fun m6 t6 => ?_
  obtain ⟨M7, R7, h7, hR7, H7⟩ := t6.next (B' := C.A + 1632) (pc' := 0) (by omega)
  exact (h.e rfl (fun _ _ _ => ⟨id, id⟩) (fun _ _ _ _ => ⟨id, id⟩) (fun _ q => q) hc.e h7 hR7 H7).reaches.mono fun m7 ⟨N, n1, n2, n3, n4, n5, n6, n7, n8⟩ => .inl ⟨N, n1, n2, n3, n4, n5, n6, n7, n8, lt⟩

/-- **A collection**: from the first root to the return, or, if what can be reached is too much, to the end of the process. -/
theorem coll_ok {s0 : UInt64} (hC : C.All s0) (hf : C.Fin) (hc : C.Code) (hc' : C.CodeS) (hx : Cpx C.code C.base C.A C.G C.sp 15 C.M0 R) (h13 : R 13 = UInt64.ofNat C.G.ts) (h5 : R 5 = C.bp) (H : Pt (C.A - 8250) C.sp 15 C.z 0 C.M0 R [] m) :
    Reaches C.code C.base (fun m' => (∃ L S p M1 N, Ended C L S p M1 ∧ Ret C p M1 N m') ∨ C.Over ∧ Spent C.code C.base m') m :=
  (roots_ok hC hc hx h13 h5 H).reaches.trans fun _ ⟨L, S, p, M1, _, he, x1, e13, e10, e5, H1⟩ =>
    (fin_ok hC.ok hf hC.at_ hc' hc.lo he x1 e13 e10 e5 H1).mono fun _ h => h.imp (fun ⟨N, h⟩ => ⟨L, S, p, M1, N, he, h⟩) fun h => ⟨⟨L, p, he.inv.cps, h.1⟩, h.2⟩
end
end Mvmproof.Gcp
