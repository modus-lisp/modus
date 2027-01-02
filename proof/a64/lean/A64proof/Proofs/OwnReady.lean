import A64proof.Proofs.OwnColl
import A64proof.Proofs.BackAll

/-!
# What a program must have brought about when it collects its own heap while others run

`A` is what is known of the call: where the code is, the frame, the thread's words.  The thread wants a collection, nobody has the flag, and it is where the second piece begins, with the registers `R0` and the memory of `m`.

* `Og.Rd`: what is asked then: of the call as if it were made now (`callNow`) the heap is `Ready`, as for a program that has no other threads; and what the others write is none of it.
* `Og.flow`: then from there to the return it is the `Flow` of `OwnColl.lean`; `Og.M`: memory, as the collector would have it there, with nobody else about.
* `Og.swept`: and at the end it has done what `Swept` says.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- What the others write is none of the two words of `callM` but where they may. -/
theorem callM_off {D : Nat → Prop} {W : Nat → UInt8} (f : ∀ y, Bw 0x10000FC8 y → D y) (s : ∀ y, Shd y → D y) {y : Nat} (h : ¬ D y) : callM W y = W y := by
  unfold callM
  rw [wr_out (by decide) fun q => h (s y (.inl (by
    have e : (0x10000EE0 : UInt64).toNat = 0x10000EE0 := rfl
    unfold Bw at q; rw [e] at q; omega))), wr_out (by decide) fun q => h (f y q)]

/-- `C`, but where `C'` says what the collection is about. -/
def Rcx.ov (A C : Rcx) : Rcx := { A with G := C.G, M0 := C.M0, top := C.top, sb := C.sb, x18 := C.x18, K := C.K, D := C.D, W := C.W }
section
variable {A C : Rcx} {M : Nat → UInt8}
theorem ov_ea (e : C = A.ov C) : C.ea = A.ea := by rw [e]; rfl
theorem ov_i2 (e : C = A.ov C) : C.i2 = A.i2 := by rw [e]; rfl
theorem ov_xa (e : C = A.ov C) : C.xa = A.xa := by rw [e]; rfl
theorem ov_ent (e : C = A.ov C) (h : A.EntC) : C.EntC := by rw [e]; exact ⟨h.a, h.h, h.i, h.b, h.t, h.c, h.d⟩
theorem ov_bak (e : C = A.ov C) (h : A.BakC) : C.BakC := by rw [e]; exact ⟨h.w, h.f⟩
theorem ov_thr (e : C = A.ov C) (h : A.Thr M) : C.Thr M := by rw [e]; exact ⟨h.gate, h.v0, h.v1, h.v2, h.n0⟩
theorem ov_loc (e : C = A.ov C) (h : A.Loc) : C.Loc := by rw [e]; exact ⟨h.tp, h.ap⟩
theorem ov_mZ (e : C = A.ov C) : C.mZ M = A.mZ M := by rw [e]; rfl
end

/-- What is chosen when the collection begins: the heap; the words that the others need. -/
structure Og where
  U : Nat → Prop
  G : Geo

/-- What is known of the thread there. -/
structure Rcx.Hr (E : Env) (D : Nat → Prop) (A : Rcx) (a : UInt64) (R0 : Nat → UInt64) (m : A64proof.A) : Prop where
  thr : A.Thr m.mem
  da : read64 m.mem 0x10000DA8 = A.da
  fx : (m.tp, m.q) = A.z
  aA : A.A = a.toNat + 4
  lo : E.lo ≤ A.sp
  hi : A.sp + 304 ≤ E.hi
  hh : E.hi < 2 ^ 64
  al : (A.sp + 304) % 8 = 0
  r28 : read64 m.mem (A.ea 27) = a
  r30 : ∃ b, (read64 m.mem (A.ea 26)).toNat = A.base + 4 * b
  r18 : R0 18 = 0x10000000
  i2 : ∀ i, i < 9 → ∀ y, Bw (A.i2 i) y → ¬ D y
  ln : ∀ i, i < 9 → (A.i2 i).toNat + 8 ≤ 2 ^ 64
  od : ∀ i, i < 28 → ∀ y, Bw (A.ea i) y → ¬ D y
  sh : ∀ y, Shd y → D y
  fl : ∀ y, Bw 0x10000FC8 y → D y

section
variable (g : Og) (E : Env) (D : Nat → Prop) (A : Rcx) (a : UInt64) (R0 : Nat → UInt64) (m : A64proof.A)
/-- The call as if it were made now. -/
def Og.m0 (_ : Og) : A64proof.A := callNow a (UInt64.ofNat A.sp) R0 m
/-- And its collection, with nobody else about; and with the others. -/
def Og.C0 : Rcx := rcx E g.G (g.m0 A a R0 m) (callM m.mem) A.code A.base a 0
def Og.C : Rcx := (g.C0 E A a R0 m).am D
/-- Memory at the beginning, as if what others write were as the collector leaves it. -/
noncomputable def Og.M : Nat → UInt8 := A64proof.lay D (g.C0 E A a R0 m).M0 m.mem

/-- **What is asked when the collection begins.** -/
structure Og.Rd : Prop where
  coll : CollAt A.code A.base a
  /-- the program's side: its heap is as a collection asks, its config words are what it knows -/
  rd : Ready E g.G (callM m.mem) (R0 24) m.tp
  cfg : ∀ x : UInt64, Cfg x → callM m.mem x.toNat = E.g x.toNat
  r25 : R0 25 ≠ 0
  /-- nobody moves the lock arena -/
  hi0 : read64 m.mem (A.da + 0x13088) = 0
  /-- what the others write, and what they need, is none of the heap, the marks, and the collector's stack -/
  h : ∀ y, g.G.H y ∨ g.G.In y ∨ SB A.sp y → ¬ D y ∧ ¬ g.U y
  /-- nor do they write its words, but for the flag, and those that all who collect use -/
  k : ∀ i w, (kws (callM m.mem) m.tp)[i]? = some w → i ∉ [1, 2, 6, 7, 8, 9, 10, 22] → ∀ y, Bw w y → ¬ D y
  /-- they write no root, and need none that is a pointer -/
  d : ∀ c, (g.C0 E A a R0 m).D c → ∀ i, i < 8 → ¬ D (c + i)
  r : ∀ c, (g.C0 E A a R0 m).D c → ∀ x k, Isp g.G (g.C0 E A a R0 m).M0 (read64 (g.C0 E A a R0 m).M0 (UInt64.ofNat c)) x k → ∀ i, i < 8 → ¬ g.U (c + i)
  /-- and need none of the words that it writes -/
  un : ∀ i, i < 40 → ∀ y, Bw (A.ea i) y → ¬ g.U y
end

section
variable {g : Og} {E : Env} {D : Nat → Prop} {A : Rcx} {a : UInt64} {R0 : Nat → UInt64} {m : A64proof.A} {κ : Nat → Ans} {l : List KEv}

/-- Off what the others write memory is that of `callM`. -/
theorem Rcx.Hr.cm (h : A.Hr E D a R0 m) {y : Nat} (n : ¬ D y) : callM m.mem y = m.mem y := callM_off h.fl h.sh n
theorem Rcx.Hr.cr (h : A.Hr E D a R0 m) {x : UInt64} (l : x.toNat + 8 ≤ 2 ^ 64) (n : ∀ y, Bw x y → ¬ D y) : read64 (callM m.mem) x = read64 m.mem x := rd_bytes l fun y hy => h.cm (n y hy)
/-- The thread's block is the one that memory says. -/
theorem Rcx.Hr.use (h : A.Hr E D a R0 m) : useW (callM m.mem) m.tp = ⟨A.rb, A.cb, A.cpu, A.da⟩ := by
  have z : m.tp = A.z.1 := congrArg Prod.fst h.fx
  have r := fun i hi => h.cr (h.ln i hi) (h.i2 i hi)
  have g : readZ (callM m.mem) 0x10000FF8 4 = readZ m.mem 0x10000FF8 4 := readZ_agree fun i hi => h.cm (h.i2 3 (by decide) _ (Bw.of (h.ln 3 (by decide)) (by omega)))
  have e0 : read64 (callM m.mem) (0x1000FFE8 + m.tp) = A.cb := by rw [z]; exact (r 5 (by decide)).trans h.thr.v0
  have e1 : read64 (callM m.mem) (A.cb + 16) = A.cpu := (r 6 (by decide)).trans h.thr.v1
  have e2 : read64 (callM m.mem) (0x10000F08 + A.cpu <<< (2 : Nat).toUInt64) = A.rb := (r 7 (by decide)).trans h.thr.v2
  have e3 : read64 (callM m.mem) 0x10000DA8 = A.da := (r 4 (by decide)).trans h.da
  unfold useW
  rw [ite_eq_right (by rw [g]; exact h.thr.gate), e0, e1, e2, e3]
theorem Rcx.Hr.spn (h : A.Hr E D a R0 m) : (UInt64.ofNat A.sp + 304).toNat = A.sp + 304 := by
  have := h.hi; have := h.hh
  rw [show UInt64.ofNat A.sp + 304 = UInt64.ofNat A.sp + UInt64.ofNat 304 from rfl, upp (by rw [on (by omega)]; omega), on (by omega)]
/-- **It is the same collector, of the same thread.** -/
theorem Og.ov0 (h : A.Hr E D a R0 m) : g.C0 E A a R0 m = A.ov (g.C0 E A a R0 m) := by
  have u := h.use
  have hz := h.fx; have ha := h.aA; have hs := h.spn
  have hs : (UInt64.ofNat A.sp + 304).toNat - 304 = A.sp := by omega
  clear h
  unfold Og.C0 Og.m0 rcx rcx0 Rcx.ov
  dsimp only
  rw [show (callNow a (UInt64.ofNat A.sp) R0 m).tp = m.tp from rfl, show (callNow a (UInt64.ofNat A.sp) R0 m).q = m.q from rfl, show (callNow a (UInt64.ofNat A.sp) R0 m).sp = UInt64.ofNat A.sp + 304 from rfl, u, hz, hs, ha]
theorem Og.ov (h : A.Hr E D a R0 m) : g.C E D A a R0 m = A.ov (g.C E D A a R0 m) := by
  have e := Og.ov0 (g := g) h
  generalize h0 : g.C0 E A a R0 m = C at e
  unfold Og.C; rw [h0, e]; rfl

theorem Og.Rd.at_ (r : g.Rd E D A a R0 m) (h : A.Hr E D a R0 m) : AtGc E A.base a (callM m.mem) (R0 24) m.tp (g.m0 A a R0 m) := by
  have s := h.spn; have := h.hi; have := h.lo; have := h.hh
  exact callNow_at ((congrArg (read64 m.mem) (ea_fr (C := A) (by decide : 27 < 28)).symm).trans h.r28) h.r18 (by omega) (by omega) r.cfg (by have := h.al; omega)
    (by obtain ⟨b, e⟩ := h.r30; exact ⟨b, (congrArg (fun x => (read64 m.mem x).toNat) (ea_fr (C := A) (by decide : 26 < 28)).symm).trans e⟩) r.r25

theorem Og.Rd.fa (r : g.Rd E D A a R0 m) (h : A.Hr E D a R0 m) : (g.C0 E A a R0 m).At A.code A.base g.G (g.m0 A a R0 m) 0 := ready_at (r.at_ h) r.rd r.coll

/-! ## What the collector asks -/

/-- A word of its list that is not among those. -/
theorem Og.Rd.nd (r : g.Rd E D A a R0 m) (i : Nat) {w : UInt64} (e : (kws (callM m.mem) m.tp)[i]? = some w) (hi : i ∉ [1, 2, 6, 7, 8, 9, 10, 22]) : ∀ j : Nat, j < 8 → ¬ D (w + j.toUInt64).toNat :=
  fun _ hj => r.k i w e hi _ (Bw.of (r.rd.kap w (List.mem_of_getElem? e)).1 hj)
theorem Og.Rd.kw (r : g.Rd E D A a R0 m) (i : Nat) {w : UInt64} (e : (kws (callM m.mem) m.tp)[i]? = some w) (hi : i ∉ [1, 2, 6, 7, 8, 9, 10, 22]) (k : (g.C0 E A a R0 m).Kw w) : (g.C E D A a R0 m).Kw w :=
  fun j hj => ⟨k j hj, r.nd i e hi j hj⟩
theorem i2_xa {i : Nat} (hi : i < 4) : A.i2 (5 + i) = A.xa i := by
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals rfl
theorem Rcx.Hr.n2 (h : A.Hr E D a R0 m) {i : Nat} (hi : i < 9) : ∀ j : Nat, j < 8 → ¬ D (A.i2 i + j.toUInt64).toNat := fun _ hj => h.i2 i hi _ (Bw.of (h.ln i hi) hj)

/-- **None of the words that it uses for itself is the others'.** -/
theorem Og.Rd.nea (r : g.Rd E D A a R0 m) (h : A.Hr E D a R0 m) {i : Nat} (hi : i < 52) (c : ¬ Cmn i) : ∀ j : Nat, j < 8 → ¬ D (A.ea i + j.toUInt64).toNat := by
  have e : (g.C0 E A a R0 m).ea = A.ea := ov_ea (Og.ov0 h)
  have l := (r.fa h).fi.loc.tp i hi
  rw [e] at l
  by_cases c1 : i < 28
  · exact fun j hj => h.od i c1 _ (Bw.of l hj)
  by_cases c2 : i = 28
  · subst c2; exact h.n2 (i := 0) (by decide)
  by_cases c3 : i = 50
  · subst c3
    intro j hj q
    have b := Bw.of l hj
    have b' : 0x10000D88 ≤ (A.ea 50 + j.toUInt64).toNat ∧ (A.ea 50 + j.toUInt64).toNat < 0x10000D88 + 8 := b
    have := r.d 0x10000D88 ((r.fa h).all.dx _ (by decide)).1 ((A.ea 50 + j.toUInt64).toNat - 0x10000D88) (by omega)
    rw [show 0x10000D88 + ((A.ea 50 + j.toUInt64).toNat - 0x10000D88) = (A.ea 50 + j.toUInt64).toNat by omega] at this
    exact this q
  · have k := kw_ix (C := g.C0 E A a R0 m) (show 29 ≤ i by omega) hi c3 (hbW (callM m.mem) m.tp)
    rw [e] at k
    unfold Cmn at c
    refine r.nd _ k ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    split <;> omega

section
variable (r : g.Rd E D A a R0 m) (h : A.Hr E D a R0 m)
include r h
theorem Og.Rd.oq : @Rcx.Oq ⟨D, g.U, True⟩ (g.C E D A a R0 m) := by
  refine @Rcx.Oq.mk ⟨D, g.U, True⟩ _ (fun i hi c j hj => ?_) fun i hi j hj => ?_
  · rw [ov_ea (Og.ov h)]; exact r.nea h hi c j hj
  · rw [ov_xa (Og.ov h)]
    have := h.n2 (i := 5 + i) (by omega) j hj
    rwa [i2_xa hi] at this
theorem Og.Rd.unr : @Unr ⟨D, g.U, True⟩ (· < 40) (g.C E D A a R0 m).ea := fun i hi j hj => by
  rw [ov_ea (Og.ov h)]
  have l := (r.fa h).fi.loc.tp i (by have : i < 40 := hi; omega)
  rw [ov_ea (Og.ov0 h)] at l
  exact r.un i hi _ (Bw.of l hj)
theorem Og.Rd.fin0 : (g.C E D A a R0 m).Fin0 := by
  have f := (r.fa h).fi
  have q := r.oq h
  exact ⟨⟨f.loc.tp, f.loc.ap⟩, f.off, fun i h1 h2 h3 c j hj => ⟨f.kw i h1 h2 h3 j hj, @Rcx.Oq.w ⟨D, g.U, True⟩ _ q i h2 c j hj⟩, f.od, f.c88, f.c, f.sz, f.te, f.cv, f.b7⟩

/-- **Nobody moves the lock arena**: so the flag's word may be the others'. -/
theorem Og.Rd.fre : @Fre ⟨D, g.U, True⟩ g.G (g.C E D A a R0 m).M0 := by
  have H := r.at_ h
  refine @Fre.mk ⟨D, g.U, True⟩ _ _ trivial ?_ r.rd.la
  have u := h.use
  show read64 (g.C0 E A a R0 m).M0 (arW (g.C0 E A a R0 m).M0 + 8) = 0
  have e : arW (g.C0 E A a R0 m).M0 + 8 = A.da + 0x13088 := by
    rw [show arW (g.C0 E A a R0 m).M0 = _ from ready_ar H r.rd.toRdy, u, UInt64.add_assoc]; rfl
  have k : (kws (callM m.mem) m.tp)[24]? = some (A.da + 0x13088) := by
    show (kwL (useW (callM m.mem) m.tp) m.tp _)[24]? = _; rw [u]; rfl
  rw [e, show read64 (g.C0 E A a R0 m).M0 (A.da + 0x13088) = _ from kw_r H r.rd.toRdy (kwD 13 k) (r.rd.toRdy.nc 24 k (by decide)),
    h.cr (r.rd.kap _ (List.mem_of_getElem? k)).1 (r.k 24 _ k (by decide))]
  exact r.hi0

/-- **What it asks of its words, of the roots and of memory holds among the others.** -/
theorem Og.Rd.all : @Rcx.All ⟨D, g.U, True⟩ (g.C E D A a R0 m) := by
  have H := r.at_ h
  have L := (r.fa h).all
  have u := use_eq H r.rd.toRdy (code := A.code) (base := A.base) (t := 0)
  have hb := ready_hb H r.rd.toRdy (code := A.code) (base := A.base) (t := 0)
  have xa : ∀ j, j < 3 → ∀ i : Nat, i < 8 → ¬ D ((g.C0 E A a R0 m).xa j + i.toUInt64).toNat := fun j hj => by rw [ov_xa (Og.ov0 h), ← i2_xa (by omega)]; exact h.n2 (i := 5 + j) (by omega)
  have s0 : UInt64.ofNat (g.C0 E A a R0 m).sp + 16 = A.ea 28 := by rw [← ov_ea (Og.ov0 h)]; rfl
  have O := L.ok
  have ar := ready_arK H r.rd.toRdy (code := A.code) (t := 0)
  have arD : ∀ i : Nat, i < 16 → ¬ D (arW (g.C0 E A a R0 m).M0 + i.toUInt64).toNat := fun i hi => by
    rw [show arW (g.C0 E A a R0 m).M0 = _ from ready_ar H r.rd.toRdy]
    by_cases c : i < 8
    · exact r.nd 23 (w := (useW (callM m.mem) m.tp).da + 0x13080) rfl (by decide) i c
    · have := r.nd 24 (w := (useW (callM m.mem) m.tp).da + 0x13088) rfl (by decide) (i - 8) (by omega)
      rw [UInt64.add_assoc] at this ⊢
      rw [show (0x13080 : UInt64) + i.toUInt64 = 0x13088 + (i - 8).toUInt64 from ?_]
      · exact this
      · have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have sp : (g.C0 E A a R0 m).sp = A.sp := by rw [Og.ov0 h]; rfl
  refine @Rcx.All.mk ⟨D, g.U, True⟩ _ (@Rcx.Alb.mk ⟨D, g.U, True⟩ _ (@Rcx.Ok.mk ⟨D, g.U, True⟩ _ O.ok O.wf O.stk (fun y hy => O.kp y hy.1)
    (fun c hc => let ⟨x, y, z⟩ := O.rt c hc; ⟨x, y, fun i hi => let ⟨p, q, r, s⟩ := z i hi; ⟨p, q, fun k => r k.1, s⟩⟩)
    (r.kw 11 rfl (by decide) O.k1) (.inr (r.fre h)) (fun i hi => ⟨ar i hi, arD i hi⟩) O.lv
    (fun y hy => not_or.mpr (r.h y (.inl hy))) (fun k y hy => not_or.mpr (r.h _ (.inr (.inl (in_byte (B := g.G.toBm) k (O.ok.cov _ hy).1 (O.ok.cov _ hy).2)))))
    (fun y hy => not_or.mpr (r.h y (.inr (.inr (by rw [← sp]; exact hy))))) (fun y hy => hy.2) r.d r.r)
    (L.look.imp (fun h => ⟨h.gate, h.reg, h.rb⟩) fun h => ⟨h.gate, h.v0, h.v1, h.v2, h.n0⟩)
    (fun i hi => ⟨L.kg i hi, h.n2 (i := 3) (by decide) i (by omega)⟩) (r.kw 14 rfl (by decide) L.kr)
    (fun q j hj i hi => ⟨L.kt ⟨q.gate, q.v0, q.v1, q.v2, q.n0⟩ j hj i hi, xa j hj i hi⟩)
    (r.kw 25 rfl (by decide) L.ks) (L.kz.imp_left fun q i hi => ⟨q i hi, ?_⟩) (r.kw 26 rfl (by decide) L.kx) (fun z => r.kw 27 rfl (by decide) (L.kd z))
    (fun z => r.kw 28 ?_ (by decide) (L.kc z)) (fun z => r.kw 29 ?_ (by decide) (L.ke z)) (r.kw 30 rfl (by decide) L.ko) L.old L.dx) L.z0 L.nw L.rt
  · show ¬ D (UInt64.ofNat (g.C0 E A a R0 m).sp + 16 + i.toUInt64).toNat
    rw [s0]; exact h.n2 (i := 0) (by decide) i hi
  · show _ = some (268435456 + (g.C0 E A a R0 m).hb + 3160)
    rw [show (g.C0 E A a R0 m).hb = _ from hb]; rfl
  · show _ = some (268435456 + (g.C0 E A a R0 m).hb + 3168)
    rw [show (g.C0 E A a R0 m).hb = _ from hb]; rfl

/-! ## The beginning -/

/-- **Memory there is as the collector would have left it on its way**, but for its two words and for what others write. -/
theorem Og.Rd.mZ : (g.C E D A a R0 m).mZ (g.M E D A a R0 m) = (g.C E D A a R0 m).M0 := by
  have H := r.at_ h
  have em := ready_em H r.rd.toRdy (code := A.code) (base := A.base) (t := 0)
  have hl := (r.fa h).fi.loc
  have ee := ov_ea (Og.ov0 (g := g) h)
  show write64 (write64 (g.M E D A a R0 m) ((g.C0 E A a R0 m).ea 29) 1) ((g.C0 E A a R0 m).ea 28) 0 = (g.C0 E A a R0 m).M0
  have em : Em (g.C0 E A a R0 m) (g.m0 A a R0 m).mem ((g.C0 E A a R0 m).ev (g.m0 A a R0 m) 0) (g.C0 E A a R0 m).M0 := em
  generalize hC : g.C0 E A a R0 m = C at *
  funext y
  by_cases b8 : Bw (C.ea 28) y
  · exact word_eq (hl.tp 28 (by decide)) ((read64_write64 _ _ _).trans (em.v 28 (by decide)).symm) b8
  rw [wr_out (hl.tp 28 (by decide)) b8]
  by_cases b9 : Bw (C.ea 29) y
  · exact word_eq (hl.tp 29 (by decide)) ((read64_write64 _ _ _).trans (em.v 29 (by decide)).symm) b9
  rw [wr_out (hl.tp 29 (by decide)) b9]
  unfold Og.M; rw [hC]
  by_cases d : D y
  · exact lay_in d
  rw [lay_out d]
  by_cases e : ∃ i, i < 40 ∧ Bw (C.ea i) y
  · obtain ⟨i, hi, b⟩ := e
    refine word_eq (hl.tp i (by omega)) (.trans ?_ (em.v i (by omega)).symm) b
    unfold Rcx.ev
    by_cases c : i < 28
    · rw [ite_eq_left c]
      refine ((callNow_fr (a := a) (sp := UInt64.ofNat A.sp) (K0 := R0) (m := m) c).trans ?_).symm
      rw [ee, ea_fr c]; rfl
    have c28 : i ≠ 28 := fun q => b8 (q ▸ b)
    have c29 : i ≠ 29 := fun q => b9 (q ▸ b)
    have nS : ¬ Cmn i := fun q => d (h.sh y (by
      unfold Bw at b
      rcases q with rfl | rfl | ⟨q1, q2⟩
      · have b : 0x10000EE0 ≤ y ∧ y < 0x10000EE0 + 8 := b; unfold Shd; omega
      · have b : 0x1000FF00 ≤ y ∧ y < 0x1000FF00 + 8 := b; unfold Shd; omega
      · obtain rfl | rfl | rfl | rfl | rfl : i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 := by omega
        · have b : 0x1000FF08 ≤ y ∧ y < 0x1000FF08 + 8 := b; unfold Shd; omega
        · have b : 0x1000FF10 ≤ y ∧ y < 0x1000FF10 + 8 := b; unfold Shd; omega
        · have b : 0x1000FF18 ≤ y ∧ y < 0x1000FF18 + 8 := b; unfold Shd; omega
        · have b : 0x1000FF20 ≤ y ∧ y < 0x1000FF20 + 8 := b; unfold Shd; omega
        · have b : 0x1000FF28 ≤ y ∧ y < 0x1000FF28 + 8 := b; unfold Shd; omega))
    have n30 : i ≠ 30 := fun q => nS (.inl q)
    have n31 : i ≠ 31 := fun q => nS (.inr (.inl q))
    rw [ite_eq_right c, ite_eq_right c28, ite_eq_right c29, ite_eq_right n30, ite_eq_right n31]
    have nx := r.nea h (i := i) (by omega) nS
    rw [← ee] at nx
    exact (h.cr (hl.tp i (by omega)) (fun z hz q => by obtain ⟨j, hj, e⟩ := Bw.ex (hl.tp i (by omega)) hz; exact nx j hj (by rw [e]; exact q))).symm
  · rw [em.fr y fun i hi b => e ⟨i, hi, b⟩]
    exact (h.cm d).symm
omit r h in
theorem Og.M_off {y : Nat} (n : ¬ D y) : g.M E D A a R0 m y = m.mem y := lay_out n

/-- What is only read on the way in. -/
theorem Og.Rd.now1 : (g.C E D A a R0 m).Now1 (g.M E D A a R0 m) := by
  have u := h.use
  have R : ∀ {x : UInt64}, x.toNat + 8 ≤ 2 ^ 64 → (∀ y, Bw x y → ¬ D y) → read64 (g.M E D A a R0 m) x = read64 m.mem x := fun l n => rd_bytes l fun y hy => Og.M_off (n y hy)
  have q := fun i hi => R (h.ln i hi) (h.i2 i hi)
  have gt : readZ (callM m.mem) 0x10000FF8 4 ≠ 0 := by
    rw [show readZ (callM m.mem) 0x10000FF8 4 = readZ m.mem 0x10000FF8 4 from readZ_agree fun i hi => h.cm (h.i2 3 (by decide) _ (Bw.of (h.ln 3 (by decide)) (by omega)))]; exact h.thr.gate
  obtain ⟨-, -, -, n0, ar⟩ := r.rd.who.resolve_left fun q => gt q.1
  rw [u] at n0 ar
  have T : A.Thr (g.M E D A a R0 m) := ⟨by
    rw [show readZ (g.M E D A a R0 m) 0x10000FF8 4 = readZ m.mem 0x10000FF8 4 from readZ_agree fun i hi => Og.M_off (h.i2 3 (by decide) _ (Bw.of (h.ln 3 (by decide)) (by omega)))]; exact h.thr.gate,
    (q 5 (by decide)).trans h.thr.v0, (q 6 (by decide)).trans h.thr.v1, (q 7 (by decide)).trans h.thr.v2, h.thr.n0⟩
  have da : (g.C E D A a R0 m).da = A.da := by rw [Og.ov h]; rfl
  refine ⟨?_, ov_thr (Og.ov h) T, ?_, by rw [da]; exact n0, ?_⟩
  · rw [ov_i2 (Og.ov h)]; exact (q 2 (by decide)).trans ((h.cr (h.ln 2 (by decide)) (h.i2 2 (by decide))).symm.trans r.rd.sn)
  · rw [ov_i2 (Og.ov h), da]; exact (q 4 (by decide)).trans h.da
  · rw [ov_i2 (Og.ov h), q 8 (by decide), ← h.cr (h.ln 8 (by decide)) (h.i2 8 (by decide))]; exact ar

variable (ap : ∀ i, i < 9 → ∀ j, j < 2 → i ≠ j → Ap (A.i2 i) (A.i2 j))
include ap
theorem Og.Rd.i2 : @Rcx.I2 ⟨D, g.U, True⟩ (g.C E D A a R0 m) := by
  have e := ov_i2 (Og.ov (g := g) h)
  refine @Rcx.I2.mk ⟨D, g.U, True⟩ _ ?_ ?_ ?_ ?_ h.sh
  · rw [e]; exact h.ln
  · rw [e]; exact ap
  · rw [e]; exact fun i hi => h.n2 hi
  · rw [e]; exact fun i hi j hj => by
      have hi : i < 2 := hi
      have : A.i2 i = A.ea (28 + i) := by obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
                                          all_goals rfl
      rw [this]
      exact r.un (28 + i) (by omega) _ (Bw.of (by rw [← this]; exact h.ln i (by omega)) hj)

/-- **From the count to the return it is one `Flow`.** -/
theorem Og.Rd.flow : Flow D g.U κ A.code A.base ((g.C E D A a R0 m).PO (g.M E D A a R0 m) R0 l) ((g.C E D A a R0 m).QO l) mkO := by
  obtain ⟨c1, c2, c3, c4⟩ := r.coll.all (g.C E D A a R0 m) rfl rfl rfl
  have F := r.fa h
  have od : @Ow ⟨D, g.U, True⟩ (g.C E D A a R0 m).ea 28 := fun i hi j hj => by
    rw [ov_ea (Og.ov h)]
    have l := F.fi.loc.tp i (by omega)
    rw [ov_ea (Og.ov0 h)] at l
    exact h.od i hi _ (Bw.of l hj)
  have E1 : Ent (g.C E D A a R0 m) (g.m0 A a R0 m) 0 := ⟨wi_entB F.ent.toEntB, F.ent.own⟩
  exact @own_flow (g.C E D A a R0 m) κ (g.M E D A a R0 m) (g.m0 A a R0 m) l R0 0 ⟨D, g.U, True⟩ trivial (r.i2 h ap) c1 (r.now1 h) (r.mZ h) (callNow_k (a := a) (sp := UInt64.ofNat A.sp) (K0 := R0) (m := m) (i := 18) (by decide)).symm
    (@Rcx.O3.mk ⟨D, g.U, True⟩ _ (r.fin0 h).loc c3.f od h.sh) E1 (r.all h) F.ar (r.fin0 h) c2 c3 (r.oq h) (r.unr h)
end

/-! ## The end -/

/-- Which words stay is no part of what is said of a return. -/
theorem Ret.unam {C : Rcx} {p : Nat} {M1 : Nat → UInt8} (T : Ret (C.am D) p M1 m) : Ret C p M1 m := by
  obtain ⟨⟨V, ⟨e1, e2⟩, v⟩, a, b, c, d, e, f, g⟩ := T
  exact ⟨⟨V, ⟨e1, e2⟩, v⟩, a, b, c, d, e, f, g⟩

/-- **It has done what the collector does** that is called at `Og.m0` with nobody else about, but for the count, that is then 0. -/
theorem Og.Rd.swept (r : g.Rd E D A a R0 m) (h : A.Hr E D a R0 m) {m2 : A64proof.A} {l' : List KEv} (q : (g.C E D A a R0 m).QO l m2 l') :
    ∃ ρ q p, Swept (g.C0 E A a R0 m) (g.m0 A a R0 m) { m2 with mem := write64 m2.mem 0x10000EE0 0 } ρ q p := by
  obtain ⟨b, q⟩ := q
  have F := r.fa h
  obtain ⟨he, T⟩ := @own_ret (g.C E D A a R0 m) m2 l' (b.lg l) ⟨D, g.U, True⟩ (@Rcx.All.toAlb ⟨D, g.U, True⟩ _ (r.all h)) (r.fin0 h) b q
  exact ⟨_, _, _, he.unam.swept T.unam F.ent F.all.toAlb F.fi F.pg⟩

/-- **The thread is back, and its words have become what some `ρ` says**: the registers that the frame had, the stack above it; and what templates read is as it was. -/
theorem Og.Rd.home (r : g.Rd E D A a R0 m) (h : A.Hr E D a R0 m) {m2 : A64proof.A} {L : List KEv} (nv : ∀ y, ((A.sp + 304 ≤ y ∧ y < E.hi) ∨ ∃ x : UInt64, (Cfg x ∨ Hw E.fs x) ∧ x.toNat = y) → ¬ D y)
    (q : Done D ((g.C E D A a R0 m).QO l) (m2, L)) :
    ∃ ρ : UInt64 → UInt64, ((∀ n, n < 28 → m2.reg (frO.getD n 0) = ρ (read64 m.mem (A.ea n))) ∧ m2.reg 18 = R0 18 ∧ m2.sp = UInt64.ofNat A.sp + 304 ∧ m2.pc = ρ (read64 m.mem (A.ea 26)) ∧ (m2.tp, m2.q) = A.z) ∧
      ((∀ x : UInt64, A.sp + 304 ≤ x.toNat → (x.toNat - (A.sp + 304)) % 8 = 0 → x.toNat + 8 ≤ E.hi → read64 m2.mem x = ρ (read64 m.mem x)) ∧ ∀ x : UInt64, Cfg x ∨ Hw E.fs x → m2.mem x.toNat = m.mem x.toNat) ∧
      ∀ w : UInt64, ((E.lo ≤ w.toNat ∧ w.toNat ≤ E.hi) ∨ ∃ b, w.toNat = A.base + 4 * b) → ρ w = w := by
  obtain ⟨m', l', g1, q, -, e⟩ := q
  have e : m2 = m'.lay D g1 := e
  obtain ⟨ρ, q', p, W⟩ := r.swept h q
  have H := r.at_ h
  have R := r.rd.toRdy
  have hs := h.spn; have hh := h.hh; have hi := h.hi; have lo := h.lo; have b4 := r.coll.base4
  have sp0 : (g.C0 E A a R0 m).sp = A.sp := by rw [Og.ov0 h]; rfl
  have mp : ∀ y, ¬ D y → m2.mem y = write64 m'.mem 0x10000EE0 0 y := fun y n => by
    rw [e]; refine (lay_out n).trans (wr_out (by decide) fun b => n (h.sh y ?_)).symm
    have b : 0x10000EE0 ≤ y ∧ y < 0x10000EE0 + 8 := b; unfold Shd; omega
  have fr : ∀ n, n < 28 → (g.m0 A a R0 m).reg (frO.getD n 0) = read64 m.mem (A.ea n) := fun n hn => by
    have := callNow_fr (a := a) (sp := UInt64.ofNat A.sp) (K0 := R0) (m := m) hn
    unfold A64proof.A.rs at this; rw [ite_eq_right (fr31 n hn)] at this
    rw [ea_fr hn]; exact this
  refine ⟨ρ, ⟨fun n hn => ?_, ?_, ?_, ?_, ?_⟩, ⟨fun x h1 h2 h3 => ?_, fun x hx => ?_⟩, fun w hw => ?_⟩
  · rw [e, ← fr n hn]; exact W.reg n hn
  · rw [e]; exact W.x18.trans (callNow_k (by decide))
  · rw [e]; exact W.sp
  · rw [e, ← fr 26 (by decide)]; exact W.pc
  · rw [e, ← h.fx]; exact Prod.ext W.fx.1 W.fx.2
  · have bn : ∀ y, Bw x y → ¬ D y := fun y hy => nv y (.inl (by unfold Bw at hy; omega))
    have msp : (g.m0 A a R0 m).sp.toNat = A.sp + 304 := hs
    have pd : (g.C0 E A a R0 m).Pd x.toNat := by
      refine ⟨.inl ⟨38 + (x.toNat - (A.sp + 304)) / 8, by rw [msp]; omega, by omega⟩, fun i hi' q => ?_, id⟩
      have bw : Bw ((g.C0 E A a R0 m).ea i) x.toNat := by unfold Bw; omega
      by_cases c : i < 29
      · have := (fr_sb H R c bw).2; omega
      · exact ((R.kap _ (hbL H.tp (show 29 ≤ i by omega) (by omega) (by omega))).2 _ bw).2.2 (by unfold Env.Sb; omega)
    have rt := W.rt x.toNat pd
    rw [UInt64.ofNat_toNat] at rt
    exact (rd_bytes (by omega) fun y hy => mp y (bn y hy)).trans (rt.trans (congrArg ρ (rd_bytes (by omega) fun y hy => h.cm (bn y hy))))
  · have n := nv _ (.inr ⟨x, hx, rfl⟩)
    obtain ⟨f1, f2, f3, f4⟩ := R.fix x hx
    refine (mp _ n).trans ((W.rest _ f1 f2 (fun q => f3 (sb_out H R q)) (fun c hc q => ?_) fun i hi' b => ?_).trans (h.cm n))
    · rcases hc with ⟨i, rfl, hc⟩ | hc
      · refine f3 ?_
        have msp : (g.m0 A a R0 m).sp.toNat = A.sp + 304 := hs
        have := R.s1; have := R.s2; have := h.al
        unfold Env.Sb; omega
      · exact ((R.rt c hc).2.2 _ q.1 q.2).2.2.2.2 x rfl hx
    · by_cases c : i < 29
      · exact f3 (fr_sb H R c b).1
      · exact f4 _ (kw_mem11 (C := g.C0 E A a R0 m) (show 29 ≤ i by omega) hi' (hbW (callM m.mem) m.tp)) b
  · refine W.mv.non _ (no_ptr r.rd.ok r.rd.stk (hw.imp id fun ⟨b, e⟩ => by omega))
end
end A64proof.Gcr
