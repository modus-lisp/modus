import Mvmproof.Proofs.CollSwapWds

/-!
# A collection, from the first root to the return

`Fr.e`: the registers are taken from the frame and the collector returns.  `fin_ok`: from the end of the scan loop to there.  `coll_ok`: from the first root to there.
-/
namespace Mvmproof.Gcp
open Mvmproof

goes_def sE := Cs.goes swE 13 [42] 3 (Cs.at 13) []
/-- The way out, in the hosted collector. -/
abbrev oSwE : Nat := 11899
own_at oSwE kE := 13 3 42 (Cs.at 13) []

variable [Gca]

/-- A word of the collector's frame: 12 registers and the return address, from RBP up. -/
def Rcx.fp (C : Rcx) (i : Nat) : UInt64 := UInt64.ofNat (C.bp.toNat + 8 * i)
/-- Which register is in which. -/
def frR : List (Nat × Nat) := [(5, 0), (13, 1), (11, 2), (10, 3), (2, 4), (1, 5), (3, 6), (9, 7), (8, 8), (7, 9), (6, 10), (0, 11)]

/-- What is in the words that are written, when the collector returns; `V`: before.  The kernel: the spaces, the count, and that no collection is under way. -/
def Vz (C : Rcx) (p : Nat) (V : Nat → UInt64) : Nat → UInt64 := if bareM then set (set (set (set V 0 (UInt64.ofNat C.G.ts)) 1 (UInt64.ofNat C.G.lo)) 3 (V 3 + 1)) 2 0 else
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
  /-- the kernel does not ask -/
  lt : bareM = false → p < C.lim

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
theorem Fr.lay [Oth] (h : Fr C M1 p) : C.bp.toNat + 104 < 2 ^ 64 ∧ (∀ i, i < nW → C.Kw (C.wd i) ∧ (C.wd i).toNat + 8 ≤ 2 ^ 64) ∧ (∀ i, i < 13 → ∀ b, C.bp.toNat + 8 * i ≤ b → b < C.bp.toNat + 8 * i + 8 → Off C.sp 15 b ∧ ¬ C.Q b ∧ ¬ C.K b ∧ b < 2 ^ 64) ∧
    (bareM = false → Ap (C.wd 7) (C.wd 9)) ∧ (∀ y, C.K y → Off C.sp 15 y) ∧ ∀ {Z : Nat → Prop} {V : Nat → UInt64} {M : Nat → UInt8}, (∀ y, Z y → C.G.Qz y) → Mm C M1 Z V M → ∀ {i : Nat}, i < nW → ∀ {a : UInt64}, a = C.wd i → ∀ v, Mm C M1 Z (set V i v) (write64 M a v) :=
  ⟨by have := (h.ho.rt _ (h.hf.fr 12 (by decide))).2.1; omega, h.hf.kw, fun _ hi _ => h.fb hi, fun hb => h.hf.apn (nW_i hb (by decide)) (nW_i hb (by decide)) (by decide), fun y hy => (h.ho.kp y hy).2.2.2.2, fun hZ hM _ hi _ ha v => hM.wr h.hf h.ho hZ hi ha v⟩

/-- The instruction at the start of a piece. -/
theorem _root_.Mvmproof.Gcp.CAt.movsp {code : List UInt8} {base : Nat} (hT : CAt code base B (some oSwE) swE) :
    base ≤ loc (B + 0) ∧ fetch (loc (B + 0)) (code.drop (loc (B + 0) - base)) = some (.movRR 4 5, 3) ∧ loc (B + 3) = loc (B + 0) + 3 := by
  cases hb : bareM with
  | false =>
    have hT := hT.h hb; have tl := Tail.start hT.ok; have := hT.ge
    rw [loc_h hb, loc_h hb]
    exact ⟨by omega, Tail.fetch hT (b := [72, 137, 236]) (i := .i (.movRR 4 5)) tl, rfl⟩
  | true =>
    obtain ⟨o', e, rfl, k⟩ := hT.b hb; cases e
    have e1 : phi (oSwE + 0) = 6697 := by decide +kernel
    have e2 : phi (oSwE + 3) = 6700 := by decide +kernel
    rw [loc_b hb, loc_b hb, e1, e2]
    have hr : (match Rt.from colB 6697 with | some (([72, 137, 236], .i (.movRR 4 5)) :: _) => true | _ => false) = true := by decide +kernel
    split at hr
    · rename_i t ht
      have tl := from_tail (Tail.start k.ok) ht
      rw [Nat.zero_add] at tl
      exact ⟨Nat.le_trans k.ge (Nat.le_add_right _ _), tl.fetch k, rfl⟩
    · cases hr

/-- **RSP: the frame**, from where the registers are taken. -/
theorem Fr.e0 {o1 : Oth} [Oth] {z : Sgt} (h : @Fr _ o1 C M1 p) (hF : Fit C.sp 15) (F : Fit (C.bp + 104) 13) (hT : CAt C.code C.base B (some oSwE) swE) (hM : Mm C M1 Z V M) (hR : Rd C p R) (H : Pt B C.sp 15 z 0 M R [] m) :
    Rch C.code C.base (Pt B (C.bp + 104) 13 z 3 m.mem R ((List.range 13).map fun i => read64 M1 (C.fp i))) m := by
  obtain ⟨b64, kw, fb, -, kO, wr⟩ := @Fr.lay _ _ _ _ o1 h
  have sp' : (C.bp + 104).toNat = C.bp.toNat + 104 := by rw [UInt64.toNat_add]; show (_ + 104) % 2 ^ 64 = _; omega
  have K := H.stk
  obtain ⟨f1, f2, f3⟩ := hT.movsp
  refine Rch.atF H.rip f1 f2 (tame_of rfl ⟨nofun, nofun, nofun⟩) ⟨_, .movRR⟩ fun m' h' => .done ?_
  cases h'
  have w : ∀ i, i < 13 → read64 m.mem (C.bp + 104 - UInt64.ofNat (8 * (12 - i + 1))) = read64 M1 (C.fp i) := fun i hi => by
    have e : C.bp + 104 - UInt64.ofNat (8 * (12 - i + 1)) = C.fp i := UInt64.toNat.inj (by rw [down_toNat (by omega), sp']; unfold Rcx.fp; rw [on (by omega)]; omega)
    rw [e]
    refine rd_agree (by omega) fun b h1 h2 => ?_
    have := fb i hi b h1 h2
    exact (K.oth b this.1).trans (hM.fr b this.2.2.2 this.2.1)
  refine ⟨f3.symm, ⟨fun _ _ => rfl, ?_, ?_, by show 13 ≤ 13; omega, fun _ _ => rfl⟩, fun q h1 h2 => ?_, H.sg, fun hb => ⟨(H.kb hb).1, fun y hy => ?_⟩⟩
  · show upd m.reg 4 (m.reg 5) 4 = C.bp + 104 - 104
    rw [upd_eq, H.reg 5 (by decide) (by decide), hR.r5, UInt64.add_sub_cancel]
  · exact ⟨w 0 (by decide), w 1 (by decide), w 2 (by decide), w 3 (by decide), w 4 (by decide), w 5 (by decide), w 6 (by decide), w 7 (by decide), w 8 (by decide), w 9 (by decide), w 10 (by decide),
      w 11 (by decide), w 12 (by decide), trivial⟩
  · show upd _ _ _ _ = _
    rw [upd_ne h2]; exact H.reg q h1 h2
  · obtain ⟨r, e⟩ := (H.kb hb).2 y hy
    exact ⟨r, (K.oth y (Classical.byContradiction fun q => (hF.fr y q).2 r)).trans e⟩

/-- The words that are written are not in the frame. -/
theorem Fr.nfr [Oth] (h : Fr C M1 p) {i : Nat} (hi : i < nW) {y : Nat} (hy : Bw (C.wd i) y) : Off (C.bp + 104) 13 y := by
  obtain ⟨b64, kw, fb, -, -, -⟩ := h.lay
  have sp' : (C.bp + 104).toNat = C.bp.toNat + 104 := by rw [UInt64.toNat_add]; show (_ + 104) % 2 ^ 64 = _; omega
  have k := Kw.at (kw i hi).1 (kw i hi).2 hy
  by_cases c : C.bp.toNat ≤ y ∧ y < C.bp.toNat + 104
  · exact absurd k (fb ((y - C.bp.toNat) / 8) (by omega) y (by omega) (by omega)).2.2.1
  · unfold Off; rw [sp']; omega

/-- **The return.** -/
theorem Fr.er [Oth] {code : List UInt8} {base : Nat} {sp r : UInt64} {z : Sgt} (F : Fit sp 13) (hT : CAt code base B (some oSwE) swE) (H : Pt B sp 13 z 42 M R [r] m) :
    Rch code base (fun m' => m'.mem = m.mem ∧ m'.rip = r.toNat ∧ m'.reg 4 = sp ∧ (∀ q, q < 16 → q ≠ 4 → m'.reg q = R q) ∧ Sgs m' = z) m := by
  obtain ⟨g1, g2⟩ := hT.ret (pc := 42) (isRet_ok (by decide +kernel)) fun o' e => by cases e; exact isRet_ok (by decide +kernel)
  refine Rch.atF H.rip g1 g2 (tameR (q := (m.reg 4, 8)) rfl fun k hk => (stk_free F (k := 0) (by decide) H.stk.rsp k hk).1) ⟨_, .ret⟩ fun m' h' => .done ?_
  cases h'
  have rsp := H.stk.rsp
  have w1 : read64 m.mem (m.reg 4) = r := by rw [rsp]; exact H.stk.words.1
  refine ⟨rfl, congrArg UInt64.toNat w1, ?_, fun q h1 h2 => (upd_ne (f := m.reg) h2 (m.reg 4 + 8)).trans (H.reg q h1 h2), H.sg⟩
  show upd m.reg 4 (m.reg 4 + 8) 4 = _
  rw [upd_eq, rsp]
  show sp - UInt64.ofNat 8 + 8 = _
  exact UInt64.sub_add_cancel _ _

/-- What is known at the return. -/
def Rcx.Out (C : Rcx) (M1 : Nat → UInt8) (Z : Nat → Prop) (V : Nat → UInt64) (p : Nat) (z : Sgt) (m' : X) : Prop :=
  ∃ N, Mm C M1 Z V N ∧ (∀ a, Off C.sp 15 a → Off (C.bp + 104) 13 a → m'.mem a = N a) ∧ m'.rip = (read64 M1 (C.fp 12)).toNat ∧ m'.reg 4 = C.bp + 104 ∧
      (∀ q ∈ frR, m'.reg q.1 = read64 M1 (C.fp q.2)) ∧ m'.reg 12 = UInt64.ofNat p ∧ m'.reg 14 = UInt64.ofNat (C.lm p) ∧ Sgs m' = z

/-- **The registers, and back**, whatever other threads do meanwhile, if they have nothing to do with the frame and with the two words that are written.  (`o1`, in `h`: what they had to do with it until then; nothing all the way for a collector that is alone; what the others may write now is more than while it had the flag.) -/
theorem Fr.e {o1 : Oth} [Oth] (hb0 : bareM = false) {z : Sgt} (hz : z.1 = C.z.1) (h : @Fr _ o1 C M1 p) (fr : ∀ y, C.bp.toNat ≤ y → y < C.bp.toNat + 104 → Oth.Free y) (hF : Fit C.sp 15) (fw : ∀ i, i = 7 ∨ i = 9 → ∀ y, Bw (C.wd i) y → Oth.Free y) (hZ : ∀ y, Z y → C.G.Qz y) (hT : CAt C.code C.base B (some oSwE) swE) (hM : Mm C M1 Z V M) (hR : Rd C p R) (H : Pt B C.sp 15 z 0 M R [] m) :
    Rch C.code C.base (C.Out M1 Z (set (set V 9 0) 7 (V 7 - 1)) p z) m := by
  obtain ⟨b64, kw, fb, a79, kO, wr⟩ := @Fr.lay _ _ _ _ o1 h
  have a79 := a79 hb0
  have sp' : (C.bp + 104).toNat = C.bp.toNat + 104 := by rw [UInt64.toNat_add]; show (_ + 104) % 2 ^ 64 = _; omega
  have K := H.stk
  have F : Fit (C.bp + 104) 13 := ⟨by omega, fun y hy => by unfold Off at hy; rw [sp'] at hy; exact fr y (by omega) (by omega)⟩
  refine (h.e0 hF F hT hM hR H).trans fun m1 H1 => ?_
  have h7 := nW_i hb0 (i := 7) (by decide); have h9 := nW_i hb0 (i := 9) (by decide)
  have off : ∀ i, i < nW → i = 7 ∨ i = 9 → ∀ {ρ : Vl} {e : Ex}, e.w ρ = C.wd i → (Cn.offw e 8).holds ρ (C.bp + 104) 13 := fun i hi h79 ρ e he j hj => by
    have b := Bw.of (kw i hi).2 hj
    rw [he]; exact ⟨@Fr.nfr _ _ _ _ o1 h _ hi _ b, fw i h79 _ b⟩
  have eA : (Ex.add (.x 41) (.k 0x10005628)).w (Vl.at B (C.bp + 104) m.mem R ((List.range 13).map fun i => read64 M1 (C.fp i)) m1) = C.wd 9 :=
    congrArg (· + (0x10005628 : UInt64)) (show m1.fs = C.z.1 from (congrArg Prod.fst H1.sg).trans hz)
  have s2 := (seg sE (hT.no hb0) F rfl H1 (al_mem (off 9 h9 (.inr rfl) eA) (al_mem (off 7 h7 (.inl rfl) rfl) (al_mem (fun i hi => by
    have a := a79
    have b := Bw.of (kw 7 h7).2 hi
    have l := (kw 9 h9).2
    show 8 ≤ (C.wd 7 + i.toUInt64 - Ex.w _ _).toNat
    rw [eA, UInt64.toNat_sub]
    unfold Ap at a; unfold Bw at b
    have := toNat_lt64 (C.wd 7 + i.toUInt64)
    omega) nofun))))
  refine s2.trans fun m2 H2 => (Fr.er F hT H2).mono fun m' ⟨e1, e2, e3, e4, e5⟩ => ?_
  refine ⟨_, wr hZ (wr hZ hM (i := 9) h9 eA 0) (i := 7) h7 (a := 0x10000EE0) rfl (V 7 - 1), fun a h1 h2 => ?_, e2, e3, fun q hq => ?_, (e4 12 (by decide) (by decide)).trans hR.r12, (e4 14 (by decide) (by decide)).trans hR.r14, e5⟩
  · rw [e1]; refine (H2.stk.oth a h2).trans ?_
    show writeN (writeN m.mem _ 0 8) 0x10000EE0 (readZ m.mem 0x10000EE0 8 + 18446744073709551615) 8 a = writeN (writeN M _ 0 8) 0x10000EE0 _ 8 a
    have v : readZ m.mem 0x10000EE0 8 + 18446744073709551615 = V 7 - 1 := by
      rw [readZ_8, UInt64.sub_eq_add_neg, ← hM.v 7 h7]
      exact congrArg (· + (18446744073709551615 : UInt64)) (read64_agree fun i hi => K.oth _ (kO _ ((kw 7 h7).1 i hi)))
    rw [v]
    exact writeN_eq _ _ _ (writeN_eq _ _ _ (K.oth a h1))
  · have hq' : q.1 < 16 ∧ q.1 ≠ 4 := (by decide : ∀ q ∈ frR, q.1 < 16 ∧ q.1 ≠ 4) q hq
    refine (e4 q.1 hq'.1 hq'.2).trans ?_
    simp only [frR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The same in the kernel**, which writes one word on the way: no collection is under way. -/
theorem Fr.eB {o1 : Oth} [Oth] (hb : bareM = true) {z : Sgt} (h : @Fr _ o1 C M1 p) (fr : ∀ y, C.bp.toNat ≤ y → y < C.bp.toNat + 104 → Oth.Free y) (hF : Fit C.sp 15) (fw : ∀ y, Bw (C.wd 2) y → Oth.Free y) (hZ : ∀ y, Z y → C.G.Qz y) (hT : CAt C.code C.base B (some oSwE) swE) (hM : Mm C M1 Z V M) (hR : Rd C p R) (H : Pt B C.sp 15 z 0 M R [] m) :
    Rch C.code C.base (C.Out M1 Z (set V 2 0) p z) m := by
  obtain ⟨b64, kw, fb, -, kO, wr⟩ := @Fr.lay _ _ _ _ o1 h
  have sp' : (C.bp + 104).toNat = C.bp.toNat + 104 := by rw [UInt64.toNat_add]; show (_ + 104) % 2 ^ 64 = _; omega
  have K := H.stk
  have F : Fit (C.bp + 104) 13 := ⟨by omega, fun y hy => by unfold Off at hy; rw [sp'] at hy; exact fr y (by omega) (by omega)⟩
  refine (h.e0 hF F hT hM hR H).trans fun m1 H1 => ?_
  have h2 := nW_4 (i := 2) (by decide)
  have eA : (0x10000D28 : UInt64) = C.wd 2 := (Rcx.wd2b hb).symm
  have s2 := segR1 (kE.rn hT hb) F rfl H1 (al_mem (fun j hj => by
    have b := Bw.of (kw 2 h2).2 hj
    show Ofw _ _ ((0x10000D28 : UInt64) + j.toUInt64).toNat
    rw [eA]; exact ⟨@Fr.nfr _ _ _ _ o1 h _ h2 _ b, fw _ b⟩) nofun)
  refine s2.trans fun m2 H2 => (Fr.er F hT H2).mono fun m' ⟨e1, e2, e3, e4, e5⟩ => ?_
  refine ⟨_, wr hZ hM (i := 2) h2 eA 0, fun a h1 h2 => ?_, e2, e3, fun q hq => ?_, (e4 12 (by decide) (by decide)).trans hR.r12, (e4 14 (by decide) (by decide)).trans hR.r14, e5⟩
  · rw [e1]; refine (H2.stk.oth a h2).trans ?_
    show writeN m.mem 0x10000D28 0 8 a = writeN M 0x10000D28 0 8 a
    exact writeN_eq _ _ _ (K.oth a h1)
  · have hq' : q.1 < 16 ∧ q.1 ≠ 4 := (by decide : ∀ q ∈ frR, q.1 < 16 ∧ q.1 ≠ 4) q hq
    refine (e4 q.1 hq'.1 hq'.2).trans ?_
    simp only [frR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The pieces after the loop.  The kernel has no message and no arena. -/
structure Rcx.CodeS (C : Rcx) : Prop where
  a : CAt C.code C.base (C.A - 4074) (some oLoop) swA
  b : CAt C.code C.base (C.A - 2489) (some oSwB) swB
  c : CAt C.code C.base (C.A - 987) (some oSwC) swC
  x : bareM = false → RtAt C.code C.base (C.A - 820) swX
  d : bareM = false → RtAt C.code C.base (C.A - 699) swD
  e : CAt C.code C.base (C.A + 1632) (some oSwE) swE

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

/-- The marks of the space that is left are cleared, and no space is being set up. -/
theorem mid_0 {L : List Ob} {S : Nat → Prop} (ho : C.Ok) (hf : C.Fin0) (hA : C.G.At C.M0) (hc : C.CodeS) (lo : 8250 ≤ C.A) (he : Ended C L S p M1) (hx : Cpx C.code C.base C.A C.G C.sp 15 M1 R) (h13 : R 13 = UInt64.ofNat p) (h10 : R 10 = UInt64.ofNat p)
    (h5 : R 5 = C.bp) (H : Pt (C.A - 4074) C.sp 15 C.z 401 M1 R [0] m) :
    Rch C.code C.base (Tl C M1 (fun y => ∃ k, C.G.Mk k C.G.lo (C.G.hi - C.G.lo) y) (fun i => C.r (C.wd i)) (fun R => Rg C p R ∧ R 12 = 0 ∧ R 14 = 0) (C.A - 987) 0) m := by
  have h := he.fr ho hf hA hx.stk.F
  have hs : ∀ y, C.G.Qz y → Ofw C.sp 15 y := fun y q => (hf.qz ho q).elim hx.stk.bmW hx.stk.heapW
  have m0 : Mm C M1 (fun _ => False) (fun i => C.r (C.wd i)) M1 := ⟨fun _ _ _ => rfl, fun _ _ q => q.elim, fun i hi => read64_agree fun j hj => he.k ho ((hf.kw i hi).1 j hj)⟩
  refine (h.a hs hc.a m0 ⟨hx.lo, h5, h13⟩ h10 hx.r12 hx.r14 H).trans fun m1 t1 => ?_
  obtain ⟨M2, R2, h2, ⟨hR2, a2, b2⟩, H2⟩ := t1.next (B' := C.A - 2489) (pc' := 0) (by omega)
  exact (h.nb hc.b h2 hR2 a2 b2 H2).mono fun m2 t2 => t2.next (by omega)

theorem Rcx.Fin0.ts0 (hf : C.Fin0) (hA : C.G.At C.M0) : C.r (C.wd 1) = UInt64.ofNat C.G.ts := by
  have := hA.ts; unfold rgn at this; rwa [ite_eq_left (show read64 C.M0 0x10000F08 = 0 from hf.reg)] at this

/-- **From the end of the loop to the release**, whatever other threads do meanwhile. -/
theorem mid_ok (hb0 : bareM = false) {L : List Ob} {S : Nat → Prop} (ho : C.Ok) (hf : C.Fin0) (hA : C.G.At C.M0) (hc : C.CodeS) (lo : 8250 ≤ C.A) (he : Ended C L S p M1) (hx : Cpx C.code C.base C.A C.G C.sp 15 M1 R) (h13 : R 13 = UInt64.ofNat p) (h10 : R 10 = UInt64.ofNat p)
    (h5 : R 5 = C.bp) (H : Pt (C.A - 4074) C.sp 15 C.z 401 M1 R [0] m) : Rch C.code C.base (C.Rlz M1 p) m := by
  have h := he.fr ho hf hA hx.stk.F
  have hs : ∀ y, C.G.Qz y → Ofw C.sp 15 y := fun y q => (hf.qz ho q).elim hx.stk.bmW hx.stk.heapW
  have zl : ∀ y, (∃ k, C.G.Mk k C.G.lo (C.G.hi - C.G.lo) y) → C.G.Qz y := fun y ⟨k, q⟩ => .inl ⟨k, .inl q⟩
  refine (mid_0 ho hf hA hc lo he hx h13 h10 h5 H).trans fun m2 ⟨M3, R3, h3, ⟨hR3, a3, b3⟩, H3⟩ => ?_
  refine (h.sw hb0 zl hc.c h3 (hf.ts0 hA) hR3 a3 b3 H3).trans fun m3 t3 => ?_
  rcases t3 with ⟨lt, t3⟩ | o
  rotate_left
  · exact .done (.inr ⟨o.1, by rw [show C.A - 987 + 167 = C.A - 820 by omega] at o; exact o.2⟩)
  obtain ⟨M4, R4, h4, ⟨a4, b4, c4, d4⟩, H4⟩ := t3.next (B' := C.A - 699) (pc' := 0) (by omega)
  refine (h.d0 hb0 zl ((hc.d hb0).c hb0) h4 rfl ⟨a4, b4, c4⟩ d4 H4).trans fun m4 ⟨M5, R5, h5, hR5, H5⟩ => ?_
  have ar : Rch C.code C.base (Tl C M1 C.G.Qz (Vy C p) (Rd C p) (C.A - 699) 213) m4 := by
    by_cases e : C.r (C.wd 10) = 0
    · obtain ⟨le, e11, sl⟩ := (hf.lb hb0).resolve_left fun q => q e
      refine (h.dz hb0 ((hc.d hb0).c hb0) h5 e hR5 H5).mono fun m5 ⟨M6, R6, h6, a6, H6⟩ => ⟨M6, R6, h6.eqv (fun y q => ?_) fun i hi => ?_, a6, H6⟩
      · rcases q with ⟨k, q | q⟩ | q
        · exact ⟨k, q⟩
        · unfold Geo.Mk at q; rw [le, Nat.sub_self] at q; omega
        · omega
      · have hi0 := hi
        rw [nW_h hb0] at hi
        unfold Vy Vf
        by_cases i10 : i = 10
        · subst i10; exact e
        by_cases i11 : i = 11
        · subst i11; exact e11
        by_cases i12 : 12 ≤ i
        · exact ((((ite_eq_right (by omega)).trans (ite_eq_right (by omega))).trans (ite_eq_right (by omega))).trans (ite_eq_right (by omega))).trans ((sl i i12 hi0).trans ((ite_eq_right i10).trans (ite_eq_left ⟨i12, hi⟩)).symm)
        · exact (((ite_eq_right i10).trans (ite_eq_right fun q => i12 q.1)).trans (ite_eq_right i11)).symm
    · refine (h.d1 hb0 ((hc.d hb0).c hb0) h5 e rfl hR5 H5).trans fun m4 ⟨M5, R5, h5, ⟨hR5, a5, b5, c5⟩, H5⟩ => ?_
      refine (h.d2 hb0 hs ((hc.d hb0).c hb0) h5 hR5 a5 b5 c5 H5).trans fun m5 ⟨M6, R6, h6, ⟨hR6, a6, b6⟩, H6⟩ => ?_
      exact h.d3 hb0 (fun _ q => q) ((hc.d hb0).c hb0) h6 hR6 a6 b6 H6
  exact ar.mono fun m5 h => .inl ⟨lt, h⟩
/-- **In the kernel**: to where the registers are taken from the frame. -/
theorem mid_b (hb : bareM = true) {L : List Ob} {S : Nat → Prop} (ho : C.Ok) (hf : C.Fin0) (hA : C.G.At C.M0) (hc : C.CodeS) (lo : 8250 ≤ C.A) (he : Ended C L S p M1) (hx : Cpx C.code C.base C.A C.G C.sp 15 M1 R) (h13 : R 13 = UInt64.ofNat p) (h10 : R 10 = UInt64.ofNat p)
    (h5 : R 5 = C.bp) (H : Pt (C.A - 4074) C.sp 15 C.z 401 M1 R [0] m) :
    Rch C.code C.base (Tl C M1 C.G.Qz (set (set (set (fun i => C.r (C.wd i)) 0 (UInt64.ofNat C.G.ts)) 1 (UInt64.ofNat C.G.lo)) 3 (C.r (C.wd 3) + 1)) (Rd C p) (C.A + 1632) 0) m := by
  have h := he.fr ho hf hA hx.stk.F
  have ne := H.noar hx.mem hb
  refine (mid_0 ho hf hA hc lo he hx h13 h10 h5 H).trans fun m2 ⟨M3, R3, h3, ⟨hR3, a3, b3⟩, H3⟩ => ?_
  refine (h.swB hb (fun y ⟨k, q⟩ => .inl ⟨k, .inl q⟩) hc.c h3 (hf.ts0 hA) hR3 a3 b3 H3).mono fun m3 t3 => ?_
  obtain ⟨M4, R4, h4, hR4, H4⟩ := t3.next (B' := C.A + 1632) (pc' := 0) (by omega)
  refine ⟨M4, R4, h4.eqv (fun y q => ?_) fun _ _ => rfl, hR4, H4⟩
  rcases q with ⟨k, q | q⟩ | q
  · exact ⟨k, q⟩
  · unfold Geo.Mk at q; rw [ne, Nat.sub_self] at q; omega
  · omega
end

/-- **From the end of the loop to the return**, or to where a heap that is too full ends the process.  In the hosted build: when no other thread has to do with memory. -/
theorem fin_ok [o : Oth] (hn : bareM = false → o = .none) (fr : ∀ y, C.bp.toNat ≤ y → y < C.bp.toNat + 104 → Oth.Free y) {L : List Ob} {S : Nat → Prop} (ho : C.Ok) (hf : C.Fin) (hA : C.G.At C.M0) (hc : C.CodeS) (lo : 8250 ≤ C.A) (he : Ended C L S p M1) (hx : Cpx C.code C.base C.A C.G C.sp 15 M1 R) (h13 : R 13 = UInt64.ofNat p) (h10 : R 10 = UInt64.ofNat p)
    (h5 : R 5 = C.bp) (H : Pt (C.A - 4074) C.sp 15 C.z 401 M1 R [0] m) : Reaches C.code C.base (fun m' => (∃ N, Ret C p M1 N m') ∨ bareM = false ∧ C.lim ≤ p ∧ Spent C.code C.base m') m := by
  have h := he.fr ho hf.toFin0 hA hx.stk.F
  cases hb : bareM with
  | true =>
    refine (mid_b hb ho hf.toFin0 hA hc lo he hx h13 h10 h5 H).reaches.trans fun m5 ⟨M7, R7, h7, hR7, H7⟩ => ?_
    exact (h.eB hb fr h.F (hf.wO 2 (nW_4 (by decide)) (.inl (by decide))) (fun _ q => q) hc.e h7 hR7 H7).reaches.mono fun m7 ⟨N, n1, n2, n3, n4, n5, n6, n7, n8⟩ =>
      .inl ⟨N, by unfold Vz; rw [ite_eq_left hb]; exact n1, n2, n3, n4, n5, n6, n7, n8, fun q => Bool.noConfusion (hb.symm.trans q)⟩
  | false =>
  cases hn hb
  refine (mid_ok hb ho hf.toFin0 hA hc lo he hx h13 h10 h5 H).reaches.trans fun m5 t5 => ?_
  rcases t5 with ⟨lt, M6, R6, h6, hR6, H6⟩ | ⟨le, _, _, H6⟩
  rotate_left
  · exact (full_ok hb (hc.x hb) h.F.le H6).mono fun _ h => .inr ⟨rfl, le, h⟩
  refine (h.d4 hb hf (fun _ q => q) ((hc.d hb).c hb) h6 hR6 H6).trans fun m6 t6 => ?_
  obtain ⟨M7, R7, h7, hR7, H7⟩ := t6.next (B' := C.A + 1632) (pc' := 0) (by omega)
  exact (h.e hb rfl (fun _ _ _ => ⟨id, id⟩) h.F (fun _ _ _ _ => ⟨id, id⟩) (fun _ q => q) hc.e h7 hR7 H7).reaches.mono fun m7 ⟨N, n1, n2, n3, n4, n5, n6, n7, n8⟩ =>
    .inl ⟨N, by unfold Vz; rw [hb]; exact n1, n2, n3, n4, n5, n6, n7, n8, fun _ => lt⟩

/-- **A collection**: from the first root to the return, or, if what can be reached is too much, to the end of the process. -/
theorem coll_ok [o : Oth] (hn : bareM = false → o = .none) (fr : ∀ y, C.bp.toNat ≤ y → y < C.bp.toNat + 104 → Oth.Free y) {s0 : UInt64} (hC : C.All s0) (hf : C.Fin) (hc : C.Code) (hc' : C.CodeS) (hx : Cpx C.code C.base C.A C.G C.sp 15 C.M0 R) (h13 : R 13 = UInt64.ofNat C.G.ts) (h5 : R 5 = C.bp) (H : Pt (C.A - 8250) C.sp 15 C.z 0 C.M0 R [] m) :
    Reaches C.code C.base (fun m' => (∃ L S p M1 N, Ended C L S p M1 ∧ Ret C p M1 N m') ∨ bareM = false ∧ C.Over ∧ Spent C.code C.base m') m :=
  (roots_ok hC hc hx h13 h5 H).reaches.trans fun _ ⟨L, S, p, M1, _, he, x1, e13, e10, e5, H1⟩ =>
    (fin_ok hn fr hC.ok hf hC.at_ hc' hc.lo he x1 e13 e10 e5 H1).mono fun _ h => h.imp (fun ⟨N, h⟩ => ⟨L, S, p, M1, N, he, h⟩) fun h => ⟨h.1, ⟨L, p, he.inv.cps, h.2.1⟩, h.2.2⟩
end
end Mvmproof.Gcp
