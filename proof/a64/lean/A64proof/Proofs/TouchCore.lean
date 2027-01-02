import A64proof.Proofs.CollRootsAll

/-!
# What the core of a collection touches

The roots, `scan_word`, `copy_object` and the loop over the copies, with no other thread stopped (`roots_ok`).  `Rcx.Tc` is what they touch: the spaces and the arena, the bytes with their marks, `scan_word`'s two words, the
roots and fifteen places that they read (`Rcx.kwL`).  `roots_touch`: nothing else.  `roots_among`: so others may write anywhere else meanwhile, whenever and whatever they like; the core
does the same, and none of what they wrote is lost.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- **Others at work meanwhile.**  `l` says who steps when: `none` this machine, `some g` the others, who leave `g` in their bytes.  Once it has made its `k` steps this machine has done what it
does alone, and the others' bytes are as they left them. -/
theorem Rch.among [Oth] {code : List UInt32} {base : Nat} {Q : A → Prop} {m : A} (hF : ¬ Oth.F) (h : Rch code base Q m) :
    ∃ k m', Q m' ∧ ∀ l : List (Option (Nat → UInt8)), l.countP (·.isNone) = k → runO Oth.D code base l m = some (m'.lay Oth.D (lastO m.mem l)) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨k, m', h1, h2⟩ := h.qt hF
  refine ⟨k, m', h2, fun l hl => ?_⟩
  have e := h1.among (l := l) m.mem hl
  rwa [A.lay_self] at e

/-- The bytes with the marks of the spaces and the arena.  The bitmaps are for all spaces, those of other threads too; the rest of them is not touched. -/
def Geo.Mk (G : Geo) (y : Nat) : Prop := ∃ k z, G.H z ∧ y = G.base k + gr G.pb z / 8

/-- Bytes of these places. -/
def Inl (l : List (UInt64 × Nat)) (y : Nat) : Prop := ∃ p ∈ l, ∃ i : Nat, i < p.2 ∧ y = (p.1 + i.toUInt64).toNat

namespace Rcx
/-- The places that are read, besides: address and number of bytes. -/
def kwL (C : Rcx) : List (UInt64 × Nat) :=
  [(0x10000FF8, 4), (0x10000F08, 8), (C.xa 0, 8), (C.xa 1, 8), (C.xa 2, 8),   -- which block has the space's bounds
   (C.rb + 40, 8), (UInt64.ofNat C.sp + 16, 8),                              -- where the stack's scan begins; how many threads are stopped
   (268435600 + C.z.1, 8),                                                   -- how many extra values
   (268438880, 8), (268435456 + C.hb + 3160, 8), (268435456 + C.hb + 3168, 8), -- the bindings: their window, how many, where
   (0x10000CC8, 8),                                                          -- is there an old space
   (0x10000FC8, 8), (0x10000DA8, 8), (arW C.M0, 16)]                         -- `scan_word`: the lock arena

/-- What a piece of the collector touches that reads the places `l` besides: the spaces and the arena, the bytes with their marks, `scan_word`'s two words, the roots. -/
def Tl (C : Rcx) (l : List (UInt64 × Nat)) (y : Nat) : Prop := C.G.H y ∨ C.G.Mk y ∨ SB C.sp y ∨ (∃ c, C.D c ∧ c ≤ y ∧ y < c + 8) ∨ Inl l y
/-- **What the core touches.** -/
abbrev Tc (C : Rcx) : Nat → Prop := C.Tl C.kwL

/-- The others have the rest. -/
@[reducible] def rest (C : Rcx) (l : List (UInt64 × Nat)) : Oth := { D := fun y => ¬ C.Tl l y }
instance {C : Rcx} {l : List (UInt64 × Nat)} : @Oth.Nr (C.rest l) := @Oth.Nr.mk (C.rest l) fun _ => id
/-- The same, but that no words are said to stay but those that are read. -/
def few (C : Rcx) (l : List (UInt64 × Nat)) : Rcx := { C with K := fun y => C.K y ∧ Inl l y }

variable {C : Rcx} {l : List (UInt64 × Nat)}
theorem Kw.few {a : UInt64} (h : C.Kw a) (hm : (a, 8) ∈ l) : (C.few l).Kw a := fun i hi => ⟨h i hi, _, hm, i, hi, rfl⟩

theorem kw_at {p : UInt64 × Nat} (n : Nat) (h : C.kwL[n]? = some p) : p ∈ C.kwL := List.mem_of_getElem? h

theorem Ok.few (h : C.Ok) (hl : ∀ p ∈ C.kwL, p ∈ l) : @Rcx.Ok (C.rest l) (C.few l) :=
  @Rcx.Ok.mk (C.rest l) (C.few l) h.ok h.wf h.stk (fun a q => h.kp a q.1) (fun c q => ⟨(h.rt c q).1, (h.rt c q).2.1, fun i hi => let r := (h.rt c q).2.2 i hi; ⟨r.1, r.2.1, fun k => r.2.2.1 k.1, r.2.2.2⟩⟩)
    (Kw.few h.k1 (hl _ (kw_at 13 rfl))) (.inl (Kw.few (h.k2.resolve_right fun q => q.f) (hl _ (kw_at 12 rfl)))) (fun i hi => ⟨h.k3 i hi, _, hl _ (kw_at 14 rfl), i, hi, rfl⟩) h.lv
    (fun _ q n => n.elim (fun n => n (.inl q)) id) (fun k y q n => n.elim (fun n => n (.inr (.inl ⟨k, y, q, rfl⟩))) id) (fun _ q n => n.elim (fun n => n (.inr (.inr (.inl q)))) id) (fun _ q n => n (.inr (.inr (.inr (.inr q.2)))))
    (fun c q i hi n => n (.inr (.inr (.inr (.inl ⟨c, q, by omega, by omega⟩))))) fun _ _ _ _ _ _ _ => id

theorem Alb.few (h : C.Alb) (hl : ∀ p ∈ C.kwL, p ∈ l) : @Rcx.Alb (C.rest l) (C.few l) :=
  have thr : (C.few l).Thr (C.few l).M0 → C.Thr C.M0 := fun q => ⟨q.gate, q.v0, q.v1, q.v2, q.n0⟩
  @Rcx.Alb.mk (C.rest l) (C.few l) (h.ok.few hl) (h.look.elim (fun q => .inl ⟨q.gate, q.reg, q.rb⟩) fun q => .inr ⟨q.gate, q.v0, q.v1, q.v2, q.n0⟩)
    (fun i hi => ⟨h.kg i hi, _, hl _ (kw_at 0 rfl), i, hi, rfl⟩) (Kw.few h.kr (hl _ (kw_at 1 rfl)))
    (fun q j hj => match j, hj with
      | 0, _ => Kw.few (h.kt (thr q) 0 (by decide)) (hl _ (kw_at 2 rfl))
      | 1, _ => Kw.few (h.kt (thr q) 1 (by decide)) (hl _ (kw_at 3 rfl))
      | 2, _ => Kw.few (h.kt (thr q) 2 (by decide)) (hl _ (kw_at 4 rfl))
      | _ + 3, hj => absurd hj (by omega))
    (Kw.few h.ks (hl _ (kw_at 5 rfl))) (h.kz.imp (fun q => Kw.few q (hl _ (kw_at 6 rfl))) id) (Kw.few h.kx (hl _ (kw_at 7 rfl))) (fun q => Kw.few (h.kd q) (hl _ (kw_at 8 rfl))) (fun q => Kw.few (h.kc q) (hl _ (kw_at 9 rfl)))
    (fun q => Kw.few (h.ke q) (hl _ (kw_at 10 rfl))) (Kw.few h.ko (hl _ (kw_at 11 rfl))) h.old h.dx
theorem All.few (h : C.All) (hl : ∀ p ∈ C.kwL, p ∈ l) : @Rcx.All (C.rest l) (C.few l) := @Rcx.All.mk (C.rest l) (C.few l) (Alb.few h.toAlb hl) h.z0 h.nw h.rt
end Rcx

/-- What `roots_ok` says of the end. -/
def CoreEnd (C : Rcx) (m' : A64proof.A) : Prop :=
  ∃ L S p R', Ended C L S p m'.mem ∧ Rg C.G R' ∧ (R' 31).toNat = C.sp ∧ (R' 21).toNat = p ∧ (R' 26).toNat = p ∧ R' 1 = 0 ∧ R' 18 = C.x18 ∧ Pt (C.A + 4 * 2487) C.z 100 m'.mem R' m'

section
variable {C : Rcx} {R : Nat → UInt64} {m : A64proof.A}

/-- **From the first root to the end of the loop nothing is touched but `Tc`.** -/
theorem roots_touch (hC : C.All) (hc : C.Code) (hr : Rg C.G R) (hA : C.G.At C.M0) (h21 : (R 21).toNat = C.G.ts) (h31 : (R 31).toNat = C.sp) (h23 : (R 23).toNat = C.sb) (h18 : R 18 = C.x18)
    (H : Pt (C.A + 4 * 1708) C.z 0 C.M0 R m) : @Rch (C.rest C.kwL) C.code C.base (CoreEnd C) m := by
  letI := C.rest C.kwL
  exact (roots_ok (C := C.few C.kwL) (hC.few fun _ h => h) ⟨hc.s, hc.r, hc.g, hc.l⟩ hr hA h21 h31 h23 h18 H).mono fun m' ⟨L, S, p, R', e, cx, r⟩ => ⟨L, S, p, R', ⟨e.inv, e.cur, e.rt, e.rest⟩, cx.rg, r⟩

/-- **So others may write everywhere else meanwhile**: `D` is where they do. -/
theorem roots_among (hC : C.All) (hc : C.Code) (hr : Rg C.G R) (hA : C.G.At C.M0) (h21 : (R 21).toNat = C.G.ts) (h31 : (R 31).toNat = C.sp) (h23 : (R 23).toNat = C.sb) (h18 : R 18 = C.x18)
    (H : Pt (C.A + 4 * 1708) C.z 0 C.M0 R m) {D : Nat → Prop} (hD : ∀ y, D y → ¬ C.Tc y) :
    ∃ k m', CoreEnd C m' ∧ ∀ l : List (Option (Nat → UInt8)), l.countP (·.isNone) = k → runO D C.code C.base l m = some (m'.lay D (lastO m.mem l)) := by
  obtain ⟨_, h⟩ := roots_touch hC hc hr hA h21 h31 h23 h18 H
  obtain ⟨k, m', h1, h2⟩ := h.qt id
  exact @Rch.among { D := D } _ _ _ _ id (@Rch.of_qt { D := D } _ _ _ _ _ _ (h1.sub hD fun _ => id) h2)
end
end A64proof.Gcr
