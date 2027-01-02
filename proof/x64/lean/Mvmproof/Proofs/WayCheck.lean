import Mvmproof.Proofs.WayAll
import Mvmproof.Proofs.AgainAll

/-!
# A check that collects among threads that run, to its end

`call_ret` goes from the call of the collector to its return.  Here the first thread goes on from there: it asks again, and either goes on after the check, with the limit moved up if only the budget was in the way, or writes that
what it asks for does not fit, and the process ends (`Again.lean`).  The others do what they like all the time, and run again already.  `CallT.n`, `CallT.r` and `CallT.v` are the three forms of a check, as `Site.n`, `Site.r` and `Site.v` are
with nobody else about.
-/
namespace Mvmproof.Thr
open Mvmproof Mvmproof.Gcp

variable [Gca] [Hosted]

/-- What the routine asks of memory with nobody else about it has among others too, if they leave the words alone. -/
theorem rgd_among {o : Oth} {C : Rcx} {M : Nat → UInt8} {m0 : X} {sp gs : UInt64} {f n : Nat} (h : (rgP M gs = 0x10000F08 ∧ rgB M gs = 0x10000040) ∧ @Rgd .none M sp gs f n) (mn : @Mn o C m0) (es : sp = C.bp + 104) (eg : gs = C.z.2.1)
    (bl : C.bp.toNat + 104 < 2 ^ 64) (gl : (gs + 16).toNat + 8 ≤ 2 ^ 64) : @Rgd o M sp gs f n := by
  obtain ⟨⟨eP, eB⟩, h⟩ := h
  have f3 := @Fit.le .none _ _ (@Rgd.fit .none _ _ _ _ _ h)
  have a : sp.toNat = C.bp.toNat + 104 := by
    have e := congrArg UInt64.toNat es
    rw [UInt64.toNat_add, show (104 : UInt64).toNat = 104 from rfl] at e
    omega
  have w : ∀ b ∈ [0x10000F08, 0x10000040, 0x10000050, 0x10000FF8, C.z.2.1 + 16], b.toNat + 8 ≤ 2 ^ 64 → ∀ i : Nat, i < 8 → ¬ @Oth.D o (b + i.toUInt64).toNat := fun b hb l i hi => @Mn.rd o _ _ mn b hb _ (Bw.of l hi)
  refine @Rgd.mk o M sp gs f n (@Fit.mk o _ _ f3 fun y hy => @Mn.fr o _ _ mn y ?_ ?_) (fun i hi => ⟨(@Rgd.gate .none _ _ _ _ _ h i hi).1, w 0x10000FF8 (by simp only [List.mem_cons, true_or, or_true]) (by decide) i (by omega)⟩)
    (fun q i hi => ⟨(@Rgd.gsw .none _ _ _ _ _ h q i hi).1, w (gs + 16) (by rw [eg]; simp only [List.mem_cons, true_or, or_true]) gl i hi⟩) (fun i hi => ⟨(@Rgd.ptr .none _ _ _ _ _ h i hi).1, ?_⟩) (fun d hd i hi => ⟨(@Rgd.blk .none _ _ _ _ _ h d hd i hi).1, ?_⟩) (@Rgd.from_ .none _ _ _ _ _ h) (@Rgd.size .none _ _ _ _ _ h) (@Rgd.lt .none _ _ _ _ _ h)
  · unfold Off at hy; omega
  · unfold Off at hy; omega
  · rw [eP]; exact w 0x10000F08 (by simp only [List.mem_cons, true_or]) (by decide) i hi
  · rw [eB]
    rcases hd with rfl | rfl
    · exact w 0x10000040 (by simp only [List.mem_cons, true_or, or_true]) (by decide) i hi
    · exact w 0x10000050 (by simp only [List.mem_cons, true_or, or_true]) (by decide) i hi

/-- **The collector is back**, called at `m0`, and the others run: `m` is the first thread's machine but for what they write, `p` the end of the copies. -/
structure BackT (Pr : Oth → Rcx → Prop) (κ : Nat → Ans) (L : Wl) (W : Om κ L) (c0 : Nat) (s : Stw.S) (m0 : X) (x : Cf) (o : Oth) (C : Rcx) (p : Nat) (m : X) : Prop where
  hp : Hp Pr κ L W c0 s m0 x o C
  ret : ∃ f L1 S M1 N, Ended C L1 S p M1 ∧ Gcp.Ret (hiR C f) p M1 N m
  rip : m.rip = m0.rip + 5
  rgd : @Rgd (L.back W o) m.mem (m.reg 4) m.gs C.G.ts (C.G.hi - C.G.lo)
  rsp : m.reg 4 = m0.reg 4
  r12 : m.reg 12 = UInt64.ofNat p
  r14 : m.reg 14 = UInt64.ofNat (C.lm p)
  r15 : m.reg 15 = m0.reg 15
  lt : p < C.lim
  l63 : C.lim < 2 ^ 61

section
variable {Pr : Oth → Rcx → Prop} {κ : Nat → Ans} {L : Wl} {W : Om κ L} {c0 : Nat} {s : Stw.S} {x : Cf} {C0 : Rcx} {cnt : UInt64} {m0 : X} {B : Nat}

theorem back_of {o : Oth} {C : Rcx} {L1 : List Ob} {S : Nat → Prop} {p : Nat} {M1 N : Nat → UInt8} {m : X} {f : Nat → UInt64} (hr : m0.rip + 5 < 2 ^ 64) (np : ∀ x k, ¬ Isp C.G C.M0 (UInt64.ofNat (m0.rip + 5)) x k)
    (h : Hp Pr κ L W c0 s m0 x o C) (he : Ended C L1 S p M1) (T : Gcp.Ret (hiR C f) p M1 N m) (h15 : m.reg 15 = m0.reg 15) (mn : @Mn (L.back W o) C m0) : BackT Pr κ L W c0 s m0 x o C p m := by
  have h' := h
  obtain ⟨y1, s1, Wa, s0, Mb, Nn, -, -, -, -, K⟩ := h'
  have hA := @hi_all _ _ o _ f _ (@Cld.all _ o _ _ _ _ _ _ _ _ _ _ K)
  have hf := fin_none o (@hi_fin _ _ o _ f (@Cld.fin _ o _ _ _ _ _ _ _ _ _ _ K))
  have ho := ok_none o (@Rcx.All.ok _ o _ _ hA)
  have hE : Ended (hiR C f) L1 S p M1 := ⟨he.inv, he.cur, he.rt, he.rest⟩
  have em := @Cld.ent _ o _ _ _ _ _ _ _ _ _ _ K
  have te := @Rcx.Fin0.te _ .none _ hf; have tm := @Rcx.Fin0.tm _ .none _ hf
  have gs : m.gs = C.z.2.1 := congrArg (·.2.1) T.sg
  have b12 : C.bp.toNat + 8 * 12 + 8 < 2 ^ 64 := (@Rcx.Ok.rt .none _ ho _ (@Rcx.Fin0.fr _ .none _ hf 12 (by decide))).2.1
  refine ⟨h, ⟨f, L1, S, M1, N, he, T⟩, ?_, rgd_among (Ret.rgd (C := hiR C f) ho hf (@Rcx.All.at_ _ o _ _ hA).gate hE T) mn T.rsp gs b12 ?_, (show m.reg 4 = C.bp + 104 from T.rsp).trans (@Mn.sp (L.back W o) _ _ mn), T.r12, T.r14, h15, (T.lt Hosted.no), ?_⟩
  · have v := (@EntR.em o _ _ em).v 12 (by decide)
    rw [ea_fp (by omega)] at v
    have v : read64 C.M0 (UInt64.ofNat (C.bp.toNat + 8 * 12)) = UInt64.ofNat (m0.rip + 5) := v
    have r := he.rt _ (@Rcx.Fin0.fr _ .none _ hf 12 (by decide))
    rw [show (hiR C f).bp = C.bp from rfl, v] at r
    rcases r with ⟨-, e⟩ | ⟨o, -, i, -⟩
    · rw [T.rip]; exact (congrArg UInt64.toNat e).trans (on hr)
    · exact absurd i (np _ _)
  · rw [gs]; exact ((@EntR.loc o _ _ em).tp 26 (by decide)).1
  · have : C.lim ≤ C.G.ts + (C.G.hi - C.G.lo) := by unfold Rcx.lim; omega
    have te : C.G.ts + (C.G.hi - C.G.lo) ≤ C.G.te := te
    have tm : C.G.te < 2 ^ 61 := tm
    omega

/-- **A call of the collector while others run**, with all that `call_ret` asks; and the heap-exhausted routine is in the code too, at `B`. -/
structure CallT (Pr : Oth → Rcx → Prop) (κ : Nat → Ans) (L : Wl) (W : Om κ L) (c0 : Nat) (s : Stw.S) (x : Cf) (C0 : Rcx) (cnt : UInt64) (m0 : X) (B : Nat) : Prop where
  ok : L.Ok
  hκ : ∀ j M, (κ j).put M = M
  one : One L W C0 cnt
  en : RtAt C0.code C0.base gcA enT
  ent : @EntA (L.run W) C0 m0
  sit : Sit L c0 s x.w (x.as .prog)
  run : (s.th 0).pc = .run
  cn : read64 x.w.mem (L.ad (.fix 3)) = cnt
  at_ : x.w.m 0 = Gcp.called m0
  hp : ∀ y s1 Wa, Fro (Stq κ L W c0 s.count) x y → Sit L c0 s1 y.w (y.as (.wt Wa)) → s1.count = s.count → (y.w.m 0).rip = Wa.A + 0x5ff → Halt L W C0 cnt m0 Wa y.w → ∃ o C' s0 Mb N, Pr o C' ∧ @Cld _ o L c0 s1 y m0 Wa C' s0 Mb N
  /-- the return address does not look like a pointer to an object -/
  np : ∀ o C, Pr o C → ∀ x k, ¬ Isp C.G C.M0 (UInt64.ofNat (m0.rip + 5)) x k
  ra : RtAt L.code L.base B raT
  nB : B ≠ gcA

/-- What the first thread comes to, `F` being what it does after the return: the collection is counted, and the thread runs; or what can be reached did not fit already. -/
inductive AskT (Pr : Oth → Rcx → Prop) (κ : Nat → Ans) (L : Wl) (W : Om κ L) (c0 : Nat) (s : Stw.S) (m0 : X) (x : Cf) (F : Rcx → Nat → X → X → Prop) (y : Cf) : Prop
  | on {o : Oth} {C : Rcx} {s' : Stw.S} {p : Nat} {m1 m2 : X} : BackT Pr κ L W c0 s m0 x o C p m1 → Sit L c0 s' y.w (y.as .prog) → (s'.th 0).pc = .run → s'.count = s.count + 1 → F C p m1 m2 → y.w.m 0 = @X.lay (L.back W o) m2 y.w.mem → AskT Pr κ L W c0 s m0 x F y
  | full {o : Oth} {C : Rcx} {s' : Stw.S} {L1 : List Ob} {S : Nat → Prop} {p : Nat} {M1 M : Nat → UInt8} {R : Nat → UInt64} {m5 : X} {f : Nat → UInt64} :
      Hp Pr κ L W c0 s m0 x o C → Sit L c0 s' y.w (y.as .co) → Ended C L1 S p M1 → C.lim ≤ p → Pt (C.A - 820) C.sp 15 (hiR C f).z 0 M R [] m5 → y.w.m 0 = @X.lay o m5 y.w.mem → AskT Pr κ L W c0 s m0 x F y

/-- **To the return and on**, as far as `F`. -/
theorem CallT.on (I : CallT Pr κ L W c0 s x C0 cnt m0 B) {F : Rcx → Nat → X → X → Prop} (K : ∀ o C p m1, BackT Pr κ L W c0 s m0 x o C p m1 → @Rch _ (L.back W o) L.code L.base (F C p m1) m1) : Wk κ L W (AskT Pr κ L W c0 s m0 x F) x := by
  refine (call_ret I.ok I.hκ I.one I.en I.ent I.sit I.run I.cn I.at_ I.hp).trans fun y r => ?_
  cases r with
  | full h A he le q e => exact .now (.full h A he le q e)
  | @ret o C s' L1 S p M1 N m5 f h A pc k he T m15 e mn =>
    have pr : Pr o C := by obtain ⟨-, -, -, -, -, -, -, -, -, pr, -⟩ := h; exact pr
    have b := back_of (@EntA.rip (L.run W) _ _ I.ent) (I.np o C pr) h he T m15 mn
    exact (@run_until _ _ _ _ _ _ _ _ _ _ (L.back W o) _ _ _ I.ok I.hκ I.one (fun _ h => .inl h) (fun a h1 h2 _ h3 => ⟨a, h1, h2, h3⟩) (fun _ h => h) (K o C p m5 b) A rfl e).mono fun z ⟨s2, m2, A2, _, pc2, k2, h2, e2⟩ =>
      .on b A2 (pc2.trans pc) (k2.trans k) h2 e2

/-- After the second question: what is asked for, ending at `e`, ends below the end of the space, and the run is after the check with a limit above that, the registers `R` else; or it does not, and the process ends with the message. -/
def After (L : Wl) (fin : Nat) (e : X → UInt64) (R : X → Nat → UInt64) (C : Rcx) (p : Nat) (m1 m' : X) : Prop :=
  Went (C.lm p) C.G.ts (C.G.hi - C.G.lo) (e m1) fin m1 (R m1) m' ∨ C.lim ≤ (e m1).toNat ∧ Unfit L.code L.base m'

section
variable {a : Nat} {g0 g rest : List UInt8}

/-- **`gc-check-n`** that collects while others run. -/
theorem CallT.n (I : CallT Pr κ L W c0 s x C0 cnt m0 B) {k : Nat} (k0 : 0 < k) (k1 : k < 2 ^ 31) (hb : L.base ≤ a) (h0 : g0.length = 5) (hd : L.code.drop (a - L.base) = gcCheckNT k g0 (some (0xE8 :: g)) ++ rest) :
    let q := (eLea 0 12 k).length + 9
    m0.rip = a + q → Calls B (a + q + 5 + q) g → a + q + 5 + q + 5 < 2 ^ 64 →
    Wk κ L W (AskT Pr κ L W c0 s m0 x (After L (a + (gcCheckNT k g0 (some (0xE8 :: g))).length) (fun m => m.reg 12 + UInt64.ofNat k) fun m => upd m.reg 0 (m.reg 12 + UInt64.ofNat k))) x := by
  intro q hm hg hx
  refine I.on fun o C p m1 h => ?_
  have lt := h.lt; have l63 := h.l63
  have e : m1.reg 12 + UInt64.ofNat k = UInt64.ofNat (p + k) := by rw [h.r12, UInt64.ofNat_add]
  refine @Rch.mono _ (L.back W o) _ _ _ _ _ (@againN_ok _ (L.back W o) _ _ _ _ _ _ _ _ _ _ _ _ _ (I.ra.c Hosted.no) I.nB k0 k1 hb h0 hd hg hx (by rw [h.rip, hm]) h.rgd h.r12 h.r14 (C.lm_le p) (by omega)) fun m2 h2 => ?_
  unfold After; dsimp only
  rw [e, Gcp.on (show p + k < 2 ^ 64 by omega)]
  exact h2

/-- **`gc-check-r`** that collects while others run, the count in a register but VR.  `he`: after the collection the count is none that wraps, and if it is in the frame no other writes it. -/
theorem CallT.r (I : CallT Pr κ L W c0 s x C0 cnt m0 B) {r kind : Nat} (h16 : r ≠ 16) (hb : L.base ≤ a) (h0 : g0.length = 5) (hd : L.code.drop (a - L.base) = gcCheckRT r kind g0 (some (0xE8 :: g)) ++ rest)
    (he : ∀ o C p m1, BackT Pr κ L W c0 s m0 x o C p m1 → (checkEnd (m1.reg 12) (vget m1 r) kind).toNat < 2 ^ 63 ∧ (phys r = none → Nin (@Oth.D (L.back W o)) (vslot m1 r, 8))) :
    let q := (checkEndT r kind).length + 9
    m0.rip = a + q → Calls B (a + q + 5 + q) g → a + q + 5 + q + 5 < 2 ^ 64 →
    Wk κ L W (AskT Pr κ L W c0 s m0 x (After L (a + (gcCheckRT r kind g0 (some (0xE8 :: g))).length) (fun m => checkEnd (m.reg 12) (vget m r) kind) fun m => upd m.reg 0 (checkEnd (m.reg 12) (vget m r) kind))) x := by
  intro q hm hg hx
  exact I.on fun o C p m1 h => @againR_ok _ (L.back W o) _ _ _ _ _ _ _ _ _ _ _ _ _ (I.ra.c Hosted.no) I.nB h16 hb h0 hd hg hx (by rw [h.rip, hm]) h.rgd h.r14 (C.lm_le p) (he o C p m1 h).1 (he o C p m1 h).2

/-- **`gc-check-r`** that collects while others run, the count in VR, which is pushed before the check and popped after it: at the call it is the word at RSP, and no other writes that. -/
theorem CallT.v (I : CallT Pr κ L W c0 s x C0 cnt m0 B) {kind : Nat} (hb : L.base ≤ a) (h0 : g0.length = 5) (hd : L.code.drop (a - L.base) = gcCheckRT 16 kind g0 (some (0xE8 :: g)) ++ rest) (hs : (m0.reg 4).toNat + 8 ≤ 2 ^ 64)
    (hw : ∀ o C, Pr o C → Nin (@Oth.D (L.back W o)) (m0.reg 4, 8)) (he : ∀ o C p m1, BackT Pr κ L W c0 s m0 x o C p m1 → (checkEnd (m1.reg 12) (read64 m1.mem (m0.reg 4)) kind).toNat < 2 ^ 63) :
    let q := (checkEndT 16 kind).length + 9
    m0.rip = a + 1 + q → Calls B (a + 1 + q + 5 + q) g → a + 1 + q + 5 + q + 5 < 2 ^ 64 →
    Wk κ L W (AskT Pr κ L W c0 s m0 x (After L (a + (gcCheckRT 16 kind g0 (some (0xE8 :: g))).length) (fun m => checkEnd (m.reg 12) (read64 m.mem (m.reg 4)) kind) fun m => upd (upd m.reg 0 (read64 m.mem (m.reg 4))) 4 (m.reg 4 + 8))) x := by
  intro q hm hg hx
  refine I.on fun o C p m1 h => ?_
  have pr : Pr o C := by obtain ⟨-, -, -, -, -, -, -, -, -, pr, -⟩ := h.hp; exact pr
  exact @againV_ok _ (L.back W o) _ _ _ _ _ _ _ _ _ _ _ _ (I.ra.c Hosted.no) I.nB hb h0 hd hg hx (by rw [h.rip, hm]) (by rw [h.rsp]; exact hs) h.rgd h.r14 (C.lm_le p) (by rw [h.rsp]; exact he o C p m1 h) (by rw [h.rsp]; exact hw o C pr)
end
end
end Mvmproof.Thr
