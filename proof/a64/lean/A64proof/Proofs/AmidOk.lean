import A64proof.Proofs.AmidRest
import A64proof.Proofs.ReadyStopAll

/-!
# What the collection asks, when others write

`Rcx.Als.am`: what `Als` says of memory when nobody else is there, it says when others are, if `Rcx.Aw` holds: what they write is none of what the collector looks at.  `Rcx.am`: fewer words stay as they are, those that are the others' to write do not.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- The same collection; what the others write does not stay. -/
def Rcx.am (O : _root_.A64proof.Gcr.Oth) (C : Rcx) : Rcx := C.wi C.M0 (fun y => C.K y ∧ ¬ O.D y) C.D C.W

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
structure Rcx.Aw (O : _root_.A64proof.Gcr.Oth) (C : Rcx) (PL : Nat → List Ob) (AL : List Ob) : Prop where
  /-- the heap, the marks, the collector's stack -/
  h : ∀ y, C.G.H y ∨ C.G.In y ∨ SB C.sp y → ¬ O.D y ∧ ¬ O.R y
  k : ∀ w, C.Lk PL AL w → ∀ i : Nat, i < 8 → ¬ O.D (w + i.toUInt64).toNat
  ar : ∀ i : Nat, i < 16 → ¬ O.D (arW C.M0 + i.toUInt64).toNat
  /-- the marks of the objects in the pieces and in the arena -/
  om : ∀ o, (∃ j, j < C.np ∧ C.ps j ≠ 0 ∧ o ∈ PL j) ∨ (C.anA ∧ o ∈ AL) → ¬ O.D (C.G.base true + gr C.G.pb o.q / 8)
  /-- they write no root, and need none that is a pointer -/
  d : ∀ c, C.D c → ∀ i, i < 8 → ¬ O.D (c + i)
  r : ∀ c, C.D c → ∀ x k, Isp C.G C.M0 (read64 C.M0 (UInt64.ofNat c)) x k → ∀ i, i < 8 → ¬ O.R (c + i)
  w : ∀ c, C.W c → ∀ i, i < 8 → ¬ O.R (c + i)

section
variable {O : _root_.A64proof.Gcr.Oth} {C : Rcx} {PL : Nat → List Ob} {AL : List Ob} {m : A64proof.A} {t ac : UInt64} {N : Nat → UInt8}

theorem Rcx.Aw.kw (a : C.Aw O PL AL) {w : UInt64} (h : C.Kw w) (l : C.Lk PL AL w) : (C.am O).Kw w := fun i hi => ⟨h i hi, a.k w l i hi⟩
theorem Rcx.Aw.wlk (a : C.Aw O PL AL) {b e : Nat} {L : List Ob} (h : C.Wlk b L e) (l : ∀ o ∈ L, o.k = false → C.Lk PL AL (UInt64.ofNat o.q)) (m : ∀ o ∈ L, ¬ O.D (C.G.base true + gr C.G.pb o.q / 8)) :
    @Rcx.Wlk O (C.am O) b L e := ⟨h.lay, h.al, h.lt, h.cv, h.ob, fun o ho k => a.kw (h.hd o ho k) (l o ho k), m⟩

theorem Rcx.Ok.am (h : C.Ok) (a : C.Aw O PL AL) : @Rcx.Ok O (C.am O) where
  ok := h.ok
  wf := h.wf
  stk := h.stk
  kp y hy := h.kp y hy.1
  rt c hc := let ⟨x, y, z⟩ := h.rt c hc; ⟨x, y, fun i hi => let ⟨p, q, r, s⟩ := z i hi; ⟨p, q, fun k => r k.1, s⟩⟩
  k1 := a.kw h.k1 .c0
  k2 := a.kw h.k2 .c1
  k3 i hi := ⟨h.k3 i hi, a.ar i hi⟩
  lv := h.lv
  oH y hy := not_or.mpr (a.h y (.inl hy))
  oI k y hy := not_or.mpr (a.h _ (.inr (.inl (in_byte (B := C.G.toBm) k (h.ok.cov _ hy).1 (h.ok.cov _ hy).2))))
  oS y hy := not_or.mpr (a.h y (.inr (.inr hy)))
  oK y hy := hy.2
  oD := a.d
  oR := a.r

theorem Rcx.Als.am (h : C.Als PL AL) (a : C.Aw O PL AL) : @Rcx.Als O (C.am O) PL AL where
  ok := h.ok.am a
  look := h.look.imp (fun h => ⟨h.gate, h.reg, h.rb⟩) fun h => ⟨h.gate, h.v0, h.v1, h.v2, h.n0⟩
  kg i hi := ⟨h.kg i hi, a.k _ .c2 i (by omega)⟩
  kr := a.kw h.kr .c3
  kt q j hj := a.kw (h.kt ⟨q.gate, q.v0, q.v1, q.v2, q.n0⟩ j hj) (.xa hj)
  ks := a.kw h.ks .ks
  kz := h.kz.imp_left fun q => a.kw q .f2
  kx := a.kw h.kx .kx
  kd z := a.kw (h.kd z) .kd
  kc z := a.kw (h.kc z) (.kc z)
  ke z := a.kw (h.ke z) (.kb z)
  ko := a.kw h.ko .c4
  old := h.old
  dx := h.dx
  lt := h.lt
  ws := h.ws
  f0 := ⟨h.f0.1.imp_left fun q => a.kw q .f0, h.f0.2⟩
  f1 := ⟨h.f1.1.imp_left fun q => a.kw q .f1, h.f1.2⟩
  f2 := h.f2
  own := ⟨a.kw h.own.1 .own, h.own.2⟩
  rs k hk := a.kw (h.rs k hk) (.r0 hk)
  rc k hk q := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.rc k hk q
    exact ⟨a.kw a1 (.r1 hk q), a.kw a2 (.r2 hk q), a.kw a3 (.r3 hk q), a.kw a4 (.w1 hk q), fun z => a.kw (a5 z) .kd, fun z => a.kw (a6 z) (.w3 hk q z), fun z => a.kw (a7 z) (.w4 hk q z)⟩
  pn := ⟨a.kw h.pn.1 .np, a.kw h.pn.2 .bd⟩
  pk j hj := ⟨a.kw (h.pk j hj).1 (.p0 hj), fun z => ⟨a.kw ((h.pk j hj).2 z).1 (.p1 hj z), a.wlk ((h.pk j hj).2 z).2 (fun o ho e => .po hj z ho e) fun o ho => a.om o (.inl ⟨j, hj, z, ho⟩)⟩⟩
  ak := ⟨a.kw h.ak.1 .ar, fun z => a.kw (h.ak.2.1 z) (.a0 z), fun z => ⟨a.kw (h.ak.2.2 z).1 (.a1 z), a.wlk (h.ak.2.2 z).2 (fun o ho e => .ao z ho e) fun o ho => a.om o (.inr ⟨z, ho⟩)⟩⟩
  nw := h.nw
  rt := h.rt
  wr := a.w

theorem Rcx.Fin.am (h : C.Fin) (o : @Rcx.Oe O C) : (C.am O).Fin := ⟨⟨h.loc.tp, h.loc.ap⟩, h.off, fun i h1 h2 h3 j hj => ⟨h.kw i h1 h2 h3 j hj, @Rcx.Oe.w O C o i h2 j hj⟩, h.col, h.od, h.c88, h.c, h.sz, h.te, h.cv, h.b7⟩
theorem Rcx.Fs0.am (h : C.Fs0 ac) : (C.am O).Fs0 ac := ⟨h.lw, h.ae, h.nh, h.nd, h.first, h.tab, h.band, h.flag, h.bp, h.ar⟩
theorem Stops.am (h : Stops C m t ac N) : Stops (C.am O) m t ac N :=
  ⟨wi_entB h.toEntB, h.first, h.tab, h.band, h.ln, h.ap, h.ae, h.ea, h.still, h.mem.trans wi_sm.symm⟩
end
end A64proof.Gcr
