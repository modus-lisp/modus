import A64proof.Proofs.AmidRest
import A64proof.Proofs.SettledStop

/-!
# What the collection asks, when others write

`Rcx.Als.am`: what `Als` says of memory when nobody else is there, it says when others are, if `Rcx.Aw` holds: what they write is none of what the collector looks at.  `Rcx.am`: fewer words stay as they are, those that are the others' to write do not.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- The same collection; what the others write does not stay. -/
def Rcx.am (D : Nat → Prop) (C : Rcx) : Rcx := C.wi C.M0 (fun y => C.K y ∧ ¬ D y) C.D C.W

/-- The words that stay and that the collector looks at.  Who waits for the flag is none of them. -/
inductive Rcx.Lk (C : Rcx) (PL : Nat → List Ob) (AL : List Ob) : UInt64 → Prop
  | f0 : C.Lk PL AL (UInt64.ofNat C.sp)
  | f1 : C.Lk PL AL (UInt64.ofNat C.sp + 8)
  | f2 : C.Lk PL AL (UInt64.ofNat C.sp + 16)
  | c0 : C.Lk PL AL 0x10000DA8
  | c1 : C.Lk PL AL 0x10000FC8
  | c2 : C.Lk PL AL 0x10000FF8
  | c3 : C.Lk PL AL 0x10000F08
  | c4 : C.Lk PL AL 0x10000CC8
  | xa {j} : j < 3 → C.Lk PL AL (C.xa j)
  | ks : C.Lk PL AL (C.rb + 40)
  | kx : C.Lk PL AL (268435600 + C.z.1)
  | kd : C.Lk PL AL 268438880
  | kc : C.hb ≠ 0 → C.Lk PL AL (268435456 + C.hb + 3160)
  | kb : 0 < C.hn → C.Lk PL AL (268435456 + C.hb + 3168)
  | own : C.Lk PL AL (C.cpu <<< (6 : Nat).toUInt64 + C.tb + 376)
  | np : C.Lk PL AL (C.tb + 96)
  | bd : C.Lk PL AL (C.tb + 88)
  | r0 {k} : k < 16 → C.Lk PL AL (C.rw_ k 360)
  | r1 {k} : k < 16 → C.act k → C.Lk PL AL (C.rw_ k 368)
  | r2 {k} : k < 16 → C.act k → C.Lk PL AL (C.rw_ k 376)
  | r3 {k} : k < 16 → C.act k → C.Lk PL AL (C.rw_ k 312)
  | w1 {k} : k < 16 → C.act k → C.Lk PL AL (268435600 + C.win k)
  | w3 {k} : k < 16 → C.act k → (C.at_ (C.win k)).hb ≠ 0 → C.Lk PL AL (268435456 + (C.at_ (C.win k)).hb + 3160)
  | w4 {k} : k < 16 → C.act k → 0 < (C.at_ (C.win k)).hn → C.Lk PL AL (268435456 + (C.at_ (C.win k)).hb + 3168)
  | p0 {j} : j < C.np → C.Lk PL AL (C.pw j)
  | p1 {j} : j < C.np → C.ps j ≠ 0 → C.Lk PL AL (C.pw j + 48)
  | po {j o} : j < C.np → C.ps j ≠ 0 → o ∈ PL j → o.k = false → C.Lk PL AL (UInt64.ofNat o.q)
  | ao {o} : C.anA → o ∈ AL → o.k = false → C.Lk PL AL (UInt64.ofNat o.q)
  | ar : C.Lk PL AL (C.tb + 136)
  | a0 : C.r (C.tb + 136) = 0 → C.Lk PL AL (C.r (C.tb + 88) + 48128)
  | a1 : C.anA → C.Lk PL AL (C.r (C.tb + 88) + 48136)

/-- **What the others write, and what they need, is none of the collection's.** -/
structure Rcx.Aw (D U : Nat → Prop) (C : Rcx) (PL : Nat → List Ob) (AL : List Ob) : Prop where
  /-- the heap, the marks, the collector's stack -/
  h : ∀ y, C.G.H y ∨ C.G.In y ∨ SB C.sp y → ¬ D y ∧ ¬ U y
  k : ∀ w, C.Lk PL AL w → ∀ i : Nat, i < 8 → ¬ D (w + i.toUInt64).toNat
  ar : ∀ i : Nat, i < 16 → ¬ D (arW C.M0 + i.toUInt64).toNat
  /-- the marks of the objects in the pieces and in the arena -/
  om : ∀ o, (∃ j, j < C.np ∧ C.ps j ≠ 0 ∧ o ∈ PL j) ∨ (C.anA ∧ o ∈ AL) → ¬ D (C.G.base true + gr C.G.pb o.q / 8)
  /-- they write no root, and need none that is a pointer -/
  d : ∀ c, C.D c → ∀ i, i < 8 → ¬ D (c + i)
  r : ∀ c, C.D c → ∀ x k, Isp C.G C.M0 (read64 C.M0 (UInt64.ofNat c)) x k → ∀ i, i < 8 → ¬ U (c + i)
  w : ∀ c, C.W c → ∀ i, i < 8 → ¬ U (c + i)

section
variable {D U : Nat → Prop} {F : Prop} {C : Rcx} {PL : Nat → List Ob} {AL : List Ob} {m : A64proof.A} {t ac : UInt64} {N : Nat → UInt8}

theorem Rcx.Aw.kw (a : C.Aw D U PL AL) {w : UInt64} (h : C.Kw w) (l : C.Lk PL AL w) : (C.am D).Kw w := fun i hi => ⟨h i hi, a.k w l i hi⟩
theorem Rcx.Aw.wlk (a : C.Aw D U PL AL) {b e : Nat} {L : List Ob} (h : C.Wlk b L e) (l : ∀ o ∈ L, o.k = false → C.Lk PL AL (UInt64.ofNat o.q)) (m : ∀ o ∈ L, ¬ D (C.G.base true + gr C.G.pb o.q / 8)) :
    @Rcx.Wlk ⟨D, U, F⟩ (C.am D) b L e :=
  @Rcx.Wlk.mk ⟨D, U, F⟩ (C.am D) b L e h.lay h.al h.lt h.cv h.ob (fun o ho k => a.kw (h.hd o ho k) (l o ho k)) m

theorem Rcx.Ok.am (h : C.Ok) (a : C.Aw D U PL AL) : @Rcx.Ok ⟨D, U, F⟩ (C.am D) :=
  @Rcx.Ok.mk ⟨D, U, F⟩ (C.am D)
    (h.ok)
    (h.wf)
    (h.stk)
    (fun y hy => h.kp y hy.1)
    (fun c hc => let ⟨x, y, z⟩ := h.rt c hc; ⟨x, y, fun i hi => let ⟨p, q, r, s⟩ := z i hi; ⟨p, q, fun k => r k.1, s⟩⟩)
    (a.kw h.k1 .c0)
    (.inl (a.kw (h.k2.resolve_right fun q => q.f) .c1))
    (fun i hi => ⟨h.k3 i hi, a.ar i hi⟩)
    (h.lv)
    (fun y hy => not_or.mpr (a.h y (.inl hy)))
    (fun k y hy => not_or.mpr (a.h _ (.inr (.inl (in_byte (B := C.G.toBm) k (h.ok.cov _ hy).1 (h.ok.cov _ hy).2)))))
    (fun y hy => not_or.mpr (a.h y (.inr (.inr hy))))
    (fun y hy => hy.2)
    (a.d)
    (a.r)

theorem Rcx.Alb.am (h : C.Alb) (a : C.Aw D U PL AL) : @Rcx.Alb ⟨D, U, F⟩ (C.am D) :=
  @Rcx.Alb.mk ⟨D, U, F⟩ (C.am D)
    (h.ok.am a)
    (h.look.imp (fun h => ⟨h.gate, h.reg, h.rb⟩) fun h => ⟨h.gate, h.v0, h.v1, h.v2, h.n0⟩)
    (fun i hi => ⟨h.kg i hi, a.k _ .c2 i (by omega)⟩)
    (a.kw h.kr .c3)
    (fun q j hj => a.kw (h.kt ⟨q.gate, q.v0, q.v1, q.v2, q.n0⟩ j hj) (.xa hj))
    (a.kw h.ks .ks)
    (h.kz.imp_left fun q => a.kw q .f2)
    (a.kw h.kx .kx)
    (fun z => a.kw (h.kd z) .kd)
    (fun z => a.kw (h.kc z) (.kc z))
    (fun z => a.kw (h.ke z) (.kb z))
    (a.kw h.ko .c4)
    (h.old)
    (h.dx)

theorem Rcx.Als.am (h : C.Als PL AL) (a : C.Aw D U PL AL) : @Rcx.Als ⟨D, U, F⟩ (C.am D) PL AL :=
  @Rcx.Als.mk ⟨D, U, F⟩ (C.am D) PL AL
    (h.toAlb.am a)
    (h.lt)
    (h.ws)
    (⟨h.f0.1.imp_left fun q => a.kw q .f0, h.f0.2⟩)
    (⟨h.f1.1.imp_left fun q => a.kw q .f1, h.f1.2⟩)
    (h.f2)
    (⟨a.kw h.own.1 .own, h.own.2⟩)
    (fun k hk => a.kw (h.rs k hk) (.r0 hk))
    (fun k hk q => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.rc k hk q
    exact ⟨a.kw a1 (.r1 hk q), a.kw a2 (.r2 hk q), a.kw a3 (.r3 hk q), a.kw a4 (.w1 hk q), fun z => a.kw (a5 z) .kd, fun z => a.kw (a6 z) (.w3 hk q z), fun z => a.kw (a7 z) (.w4 hk q z)⟩)
    (⟨a.kw h.pn.1 .np, a.kw h.pn.2 .bd⟩)
    (fun j hj => ⟨a.kw (h.pk j hj).1 (.p0 hj), fun z => ⟨a.kw ((h.pk j hj).2 z).1 (.p1 hj z), a.wlk ((h.pk j hj).2 z).2 (fun o ho e => .po hj z ho e) fun o ho => a.om o (.inl ⟨j, hj, z, ho⟩)⟩⟩)
    (⟨a.kw h.ak.1 .ar, fun z => a.kw (h.ak.2.1 z) (.a0 z), fun z => ⟨a.kw (h.ak.2.2 z).1 (.a1 z), a.wlk (h.ak.2.2 z).2 (fun o ho e => .ao z ho e) fun o ho => a.om o (.inr ⟨z, ho⟩)⟩⟩)
    (h.nw)
    (h.rt)
    (a.w)

theorem am_sa (i : Nat) : (C.am D).sa ac i = C.sa ac i := rfl
theorem am_fa : (C.am D).fa ac = C.fa ac := rfl
theorem am_sK (k : Nat) : (C.am D).sK ac N k = C.sK ac N k := rfl
theorem Rcx.Oe.am (o : @Rcx.Oe ⟨D, U, F⟩ C) : @Rcx.Oe ⟨D, U, F⟩ (C.am D) := @Rcx.Oe.mk ⟨D, U, F⟩ (C.am D) (@Rcx.Oe.w ⟨D, U, F⟩ C o) (@Rcx.Oe.x ⟨D, U, F⟩ C o)
theorem Rcx.Um.am (u : @Rcx.Um ⟨D, U, F⟩ C ac) : @Rcx.Um ⟨D, U, F⟩ (C.am D) ac := @Rcx.Um.mk ⟨D, U, F⟩ (C.am D) ac (@Rcx.Um.s ⟨D, U, F⟩ C ac u) (@Rcx.Um.e ⟨D, U, F⟩ C ac u) (@Rcx.Um.f ⟨D, U, F⟩ C ac u)
theorem Rcx.Jn.am {T : Tk} {F : Sf} (J : C.Jn T F) : (C.am D).Jn T F := ⟨J.code, J.base, J.P, J.z, J.sp, J.rb, J.x18, J.fP, J.fz, J.fsp, J.fu, J.ftb⟩
theorem Rcx.Fin.am (h : C.Fin) (o : @Rcx.Oe ⟨D, U, F⟩ C) : (C.am D).Fin := ⟨⟨h.loc.tp, h.loc.ap⟩, h.off, fun i h1 h2 h3 j hj => ⟨h.kw i h1 h2 h3 j hj, @Rcx.Oe.w ⟨D, U, F⟩ C o i h2 j hj⟩, h.col, h.od, h.c88, h.c, h.sz, h.te, h.cv, h.b7⟩
theorem Rcx.Fs0.am (h : C.Fs0 ac) : (C.am D).Fs0 ac := ⟨h.lw, h.ae, h.nh, h.nd, h.first, h.tab, h.band, h.flag, h.bp, h.ar⟩
theorem Stops.am (h : Stops C m t ac N) : Stops (C.am D) m t ac N :=
  ⟨wi_entB h.toEntB, h.first, h.tab, h.band, h.ln, h.ap, h.ae, h.ea, h.still, h.mem.trans wi_sm.symm⟩
end

section
variable {L : Wl} {i c0 : Nat} {T : Tk} {F : Sf} {s : Stw.S} {w : Ws} {R : Nat → Rl} {κ : Nat → Ans}
variable {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M : Nat → UInt8} {va tp a t : UInt64} {code : List UInt32} {base : Nat} {m0 : A64proof.A}
local notation "𝐂" => rcx E G m0 M code base a t
local notation "𝐒" => rcxS E G PL AL m0 M code base a t

/-- **From what a program must have brought about when it collects for all, to a collection among the others.**  `m0` is a call as if it were made now, with nobody else about (`ReadyS`); `D` is what the others write, `U` what they need. -/
theorem Amid.ready (D U : Nat → Prop) (hc : CollAtS code base a) (h : AtGc E base a M va tp m0) (r : ReadyS E G PL AL M va tp) (ft : (𝐒).Fits)
    (aw : (𝐒).Aw D U PL AL) (oe : @Rcx.Oe ⟨D, U, True⟩ 𝐒) (os : ∀ i, i < 31 → i ≠ 5 → ∀ j : Nat, j < 8 → ¬ D ((𝐒).sa (acW M tp) i + j.toUInt64).toNat) (oF : @Ow ⟨D, U, True⟩ ((𝐒).fa (acW M tp)) 51) (u : @Rcx.Um ⟨D, U, True⟩ 𝐒 (acW M tp))
    (A : All L c0 s w R) (I : Stw.Inv 16 true s) (hi : i < 16) (hr : R i = .tk T) (hp : (s.th i).pc = .scan 0) (hD : ∀ y, D y → T.D y)
    (fl : ∀ y, Bw (L.ad (.sh 0)) y → U y) (st : ∀ y, Bw (L.ad (.st i)) y → U y) (rest : ∀ j, j < 16 → j ≠ i → AtRest L D U j (R j) (s.th j).pc)
    (J : (𝐒).Jn T F) (hm : ∀ y, ¬ D y → w.mem y = write64 ((𝐒).sK (acW M tp) (𝐂).M0 16) ((𝐒).sa (acW M tp) 5) 0 y) :
    ∃ b, Amid L c0 κ D U (@Rcx.AtEnd ⟨D, U, True⟩ ((𝐒).am D) (acW M tp) (w.lg i)) b i s w (upt R i .co) := by
  obtain ⟨c1, c2, c3, c4⟩ := hc.all ((𝐒).am D) rfl rfl rfl
  obtain ⟨c5, c6, c7⟩ := hc.stp ((𝐒).am D) rfl rfl rfl
  have HC : @Rcx.Als ⟨D, U, True⟩ ((𝐒).am D) PL AL := (als_of h r ft).am aw
  have hf : ((𝐒).am D).Fin := (fin_of h r).am oe
  have hF : ((𝐒).am D).Fs0 (acW M tp) := (fs_of h r).toFs0.am
  have hA : ((𝐒).am D).G.At ((𝐒).am D).M0 := at_of h r
  have hQ : Stops ((𝐒).am D) m0 t (acW M tp) (𝐂).M0 := (stops_of h r).am
  have hj : ((𝐒).am D).Jn T F := J.am
  have ho : @Rcx.Oe ⟨D, U, True⟩ ((𝐒).am D) := Rcx.Oe.am oe
  have hu : @Rcx.Um ⟨D, U, True⟩ ((𝐒).am D) (acW M tp) := Rcx.Um.am u
  have hm : ∀ y, ¬ D y → w.mem y = write64 (((𝐒).am D).sK (acW M tp) (𝐂).M0 16) (((𝐒).am D).sa (acW M tp) 5) 0 y := by rw [am_sK, am_sa]; exact hm
  have os : ∀ i, i < 31 → i ≠ 5 → ∀ j : Nat, j < 8 → ¬ D (((𝐒).am D).sa (acW M tp) i + j.toUInt64).toNat := fun i => by rw [am_sa]; exact os i
  have oF : @Ow ⟨D, U, True⟩ (((𝐒).am D).fa (acW M tp)) 51 := by rw [am_fa]; exact oF
  generalize (𝐒).am D = X at *
  letI : _root_.A64proof.Gcr.Oth := ⟨D, U, True⟩
  exact Amid.coll A I hi hr hp hD fl st rest hj hm hQ HC hA hf hF c1 c2 c3 c5 c6 c7 ho os oF hu
end
end A64proof.Gcr
