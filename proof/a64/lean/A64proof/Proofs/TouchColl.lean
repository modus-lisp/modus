import A64proof.Proofs.TouchCore
import A64proof.Proofs.CollMoved

/-!
# What a whole collection touches

By a thread that stops nobody (`Ent`): from the call of the collector's first word to the return, the two clock reads included.  Of what the core touches (`TouchCore.lean`) the entry and the end stay in the bitmaps
within the marks of the space that is left; besides they read and write the collector's words, `Rcx.ea`, and read which thread this is and whether the others want it to stop, `Rcx.xa`.
`call_touch`: nothing else is touched.  `call_among`: so others may write anywhere else at any time between the call and the return.  The collection does all that `Swept` says, and what they wrote is there in the end.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

namespace Rcx
/-- The places, besides: address and number of bytes. -/
def wL (C : Rcx) : List (UInt64 × Nat) := C.kwL ++ ((List.range 52).map (fun i => (C.ea i, 8)) ++ (List.range 5).map fun i => (C.xa i, 8))
/-- **What a collection touches.** -/
abbrev Tw (C : Rcx) : Nat → Prop := C.Tl C.wL

variable {C : Rcx} {m0 : A64proof.A} {t : UInt64} {N : Nat → UInt8} {l : List (UInt64 × Nat)}
theorem wL_k : ∀ p ∈ C.kwL, p ∈ C.wL := fun _ h => List.mem_append_left _ h
theorem wL_e {i : Nat} (hi : i < 52) : (C.ea i, 8) ∈ C.wL := List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
theorem wL_x {i : Nat} (hi : i < 5) : (C.xa i, 8) ∈ C.wL := List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
theorem Tc.w {y : Nat} (h : C.Tc y) : C.Tw y := h.imp id (.imp id (.imp id (.imp id fun ⟨p, hp, r⟩ => ⟨p, wL_k p hp, r⟩)))

theorem oe (hl : ∀ p ∈ C.wL, p ∈ l) : @Rcx.Oe (C.rest l) (C.few l) :=
  @Rcx.Oe.mk (C.rest l) (C.few l) (fun _ hi j hj n => n (.inr (.inr (.inr (.inr ⟨_, hl _ (wL_e hi), j, hj, rfl⟩))))) fun _ hi j hj n => n (.inr (.inr (.inr (.inr ⟨_, hl _ (wL_x hi), j, hj, rfl⟩))))

/-! The rest of what is asked does not speak of the words that stay. -/
theorem Loc.few (h : C.Loc) : (C.few l).Loc := ⟨h.tp, h.ap⟩
theorem _root_.A64proof.Gcr.EntB.few (E : EntB C m0 t N) : EntB (C.few l) m0 t N :=
  ⟨Loc.few E.loc, ⟨E.em.fr, E.em.v⟩, E.sp, E.lt, E.x18, E.fx, E.who.imp (fun h => ⟨⟨h.1.gate, h.1.reg, h.1.rb⟩, h.2⟩) (fun h => ⟨⟨h.1.gate, h.1.v0, h.1.v1, h.1.v2, h.1.n0⟩, h.2⟩),
    E.cnt, E.sn, E.ft, E.old, E.lo, E.ts, E.hi, E.te, E.sb, E.pb, E.b, E.c⟩
theorem _root_.A64proof.Gcr.Ent.few (E : Ent C m0 t) : Ent (C.few l) m0 t := ⟨E.toEntB.few, E.own⟩
theorem Fin.few (h : C.Fin) (hl : ∀ p ∈ C.wL, p ∈ l) : (C.few l).Fin := ⟨Loc.few h.loc, h.off, fun i h1 h2 h3 => Kw.few (h.kw i h1 h2 h3) (hl _ (wL_e h2)), h.col, h.od, h.c88, h.c, h.sz, h.te, h.cv, h.b7⟩
end Rcx

section
variable {C : Rcx} {κ : Nat → Ans} {l : List KEv} {m0 : A64proof.A}

/-- What `coll_call` says of the end. -/
def CallEnd (C : Rcx) (m0 : A64proof.A) (l : List KEv) (m : A64proof.A) (l' : List KEv) : Prop := (∃ N1 N2, l' = ⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l) ∧ ∃ ρ q p, Swept C m0 m ρ q p

/-- **From the call to the return nothing is touched but `Tw`.** -/
theorem call_touch (E : Ent C m0 (κ l.length).ret) (hC : C.All) (hA : C.G.At C.M0) (hf : C.Fin) (hg : C.Pg) (h1 : C.EntC) (h2 : C.Code) (h3 : C.FinC)
    (h4 : 4 ≤ C.A) (h5 : fetch C.code C.base (C.A - 4) = some trampW) (hp : m0.pc = UInt64.ofNat (C.A - 4)) : @RchK (C.rest C.wL) κ C.code C.base m0 l (CallEnd C m0 l) := by
  letI := C.rest C.wL
  exact (coll_callQ (C := C.few C.wL) E.few (hC.few Rcx.wL_k) hA (hf.few fun _ h => h) ⟨hg.fr, hg.al⟩ ⟨h1.a, h1.h, h1.i, h1.b, h1.t, h1.c, h1.d⟩ ⟨h2.s, h2.r, h2.g, h2.l⟩ ⟨h3.z, h3.a, h3.b, h3.c, h3.d, h3.t, h3.e, h3.f⟩ h4 h5 hp (Rcx.oe fun _ h => h)).mono
    fun _ _ ⟨a, ρ, q, p, s⟩ => ⟨a, ρ, q, p, ⟨s.mv, s.reg, s.rt, s.rest, s.x18, s.sp, s.fx, s.pc, s.x24, s.x25, s.w40, s.w48, s.wEE⟩⟩

/-- **So others may write everywhere else meanwhile**: `D` is where they do. -/
theorem call_among (E : Ent C m0 (κ l.length).ret) (hC : C.All) (hA : C.G.At C.M0) (hf : C.Fin) (hg : C.Pg) (h1 : C.EntC) (h2 : C.Code) (h3 : C.FinC)
    (h4 : 4 ≤ C.A) (h5 : fetch C.code C.base (C.A - 4) = some trampW) (hp : m0.pc = UInt64.ofNat (C.A - 4)) {D : Nat → Prop} (hD : ∀ y, D y → ¬ C.Tw y) :
    ∃ k m l', CallEnd C m0 l m l' ∧ ∀ w : List (Option (Nat → UInt8)), w.countP (·.isNone) = k → ∃ L, LogO D l' L ∧ runOK D κ C.code C.base w (m0, l) = some (m.lay D (lastO m0.mem w), L) := by
  obtain ⟨k, m, l', r1, r2⟩ := @RchK.qt _ _ _ (C.rest C.wL) _ _ _ id (call_touch E hC hA hf hg h1 h2 h3 h4 h5 hp)
  exact @RchK.among _ _ _ { D := D } _ _ _ id (@RchK.of_qt _ _ _ { D := D } _ _ _ _ _ _ (r1.sub hD fun _ => id) r2)
end
end A64proof.Gcr
