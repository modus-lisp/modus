import Mvmproof.Proofs.CollEntryAll
import Mvmproof.Proofs.CollCalled

/-!
# From the call to the return

`called_swept`: called at `m0`, the collector comes back with the machine `m0.swept a` for an answer `a` that is as asked (`Lay.Coll`).  `Called`: what is asked of the call, `Call` without what the entry does; `Ent` is about the
words the entry goes by.
-/
namespace Mvmproof.Gcp
open Mvmproof
open Mvmproof.Co (Rts PtrC PtrO boxed Live Slot Moved)
variable [Gca] [Hosted]

/-- The byte is in none of the words the entry writes, the frame's apart. -/
def Rcx.Unw (C : Rcx) (y : Nat) : Prop := ∀ i, i < 24 → 12 < i → ¬ Bw (C.ea i) y

/-- The word at `c` is no root, but it points to no object, and the collector leaves it alone. -/
abbrev Rcx.Nul (C : Rcx) (H : UInt64 → Prop) (m0 : X) (c : Nat) : Prop := C.NulU C.Unw H m0 c

/-- Stack `i` calls the collector at `m0`. -/
abbrev Called {ι : Type} (C : Rcx) (Y : _root_.Mvmproof.Lay ι) (i : ι) (H Ch : UInt64 → Prop) (m0 : X) : Prop := CalledU C.Unw C Y i H Ch m0

section
variable {ι : Type} {C : Rcx} {Y : _root_.Mvmproof.Lay ι} {i : ι} {H Ch : UInt64 → Prop} {m0 : X} {s0 : UInt64}

/-- The hosted build takes the stack's end from the thread's record. -/
theorem sE_h : C.sE = C.r (C.r (C.bp + 18446744073709551568) + 120) := ite_eq_right (by rw [Hosted.no]; exact Bool.noConfusion)

/-- The words the entry writes above the frame's are ones that stay. -/
theorem Ent.stay (E : Ent C m0) (hC : C.All s0) (hf : C.Fin) {i : Nat} (h1 : i < 24) (h2 : 12 < i) : C.Kw (C.ea i) := by
  rcases (by omega : i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hC.b Hosted.no).tb
  · exact (hC.b Hosted.no).me
  · exact hC.a.f1 Hosted.no
  · exact hC.a.f2 Hosted.no
  · exact (hf.kw 9 (nW_i Hosted.no (by decide))).1
  · exact (hf.kw 7 (nW_i Hosted.no (by decide))).1
  · exact (hf.kw 6 (nW_i Hosted.no (by decide))).1
  · exact E.k
  · exact (hf.k (C.tb + 128) (by simp [Rcx.rds, Hosted.no])).1
  · exact (hf.kw 10 (nW_i Hosted.no (by decide))).1
  · have := (hf.kw 2 (nW_i Hosted.no (by decide))).1; rwa [Rcx.wd2 Hosted.no] at this

/-- A byte in one of them stays. -/
theorem Ent.stayb (E : Ent C m0) (hC : C.All s0) (hf : C.Fin) {i y : Nat} (h1 : i < 24) (h2 : 12 < i) (h : Bw (C.ea i) y) : C.K y := by
  have k := E.stay hC hf h1 h2 (y - (C.ea i).toNat) (by unfold Bw at h; omega)
  have l := (E.loc.tp i (by omega)).1
  have e := an (a := (C.ea i).toNat) (i := y - (C.ea i).toNat) (by unfold Bw at h; omega)
  rw [UInt64.ofNat_toNat] at e
  rw [e] at k
  rwa [show (C.ea i).toNat + (y - (C.ea i).toNat) = y by unfold Bw at h; omega] at k

/-- What the entry leaves alone. -/
theorem Ent.kept (E : Ent C m0) (hf : C.Fin) (ho : C.Ok) {y : Nat} (o : Off C.sp 15 y) (f : y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y) (u : C.Unw y) : C.M0 y = m0.mem y :=
  E.em.fr y o fun i hi b => by
    by_cases c : 12 < i
    · exact u i hi c b
    · have := Ent.topb hf ho
      unfold Bw at b; rw [ea_fp (by omega), on (by omega)] at b; omega

theorem Ent.went (E : Ent C m0) (hC : C.All s0) (hf : C.Fin) : EntryDone C m0 C.Unw where
  rsp := E.rsp
  sg := E.sg
  rip := E.rip
  reg q hq := by
    have : ∀ q ∈ frR, q.2 < 12 ∧ frO.getD q.2 0 = q.1 := by decide
    obtain ⟨h1, h2⟩ := this q hq
    have v := E.em.v q.2 (by omega)
    rw [ea_fp (by omega)] at v
    refine v.trans ?_
    rw [← h2]
    rcases (by omega : q.2 = 0 ∨ q.2 = 1 ∨ q.2 = 2 ∨ q.2 = 3 ∨ q.2 = 4 ∨ q.2 = 5 ∨ q.2 = 6 ∨ q.2 = 7 ∨ q.2 = 8 ∨ q.2 = 9 ∨ q.2 = 10 ∨ q.2 = 11) with e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> rfl
  ret := E.em.v 12 (by decide)
  kept _ := E.kept hf hC.ok
  stay y h := Classical.byContradiction fun q => h fun i h1 h2 b => q (E.stayb hC hf h1 h2 b)
  fl _ y f := zero_byte (a := 0x10000FC8) E.fl (by decide) f.1 f.2
  fb hb := absurd (Hosted.no.symm.trans hb) (by decide)
  tr hb := absurd (Hosted.no.symm.trans hb) (by decide)

/-- **From the call to the return, the collector takes the step that the coroutine theorems count on**, or the process ends as the heap is too full. -/
theorem called_swept (hC : C.All s0) (hf : C.Fin) (hc : C.Code) (hc' : C.CodeS) (hT : CAt C.code C.base gcA none enT) (hG : gcA + 2017 = C.A - 8250) (htab : CAt C.code C.base C.A (some oScan) scanT) (hstk : C.G.Stk C.M0 C.sp 15)
    (E : Ent C m0) (T : Called C Y i H Ch m0) (hcol : ∀ r M b a, EvOk Y.O (Y.stk i) (Y.fs i) (Y.V i) (.gc r M b) (.gc m0) → Moved Y H (C.ob H) Ch r M a C.tn → Aft C Y.O M a → Y.col i (.gc r M b) a) :
    Reaches C.code C.base (fun m' => (∃ a, Y.Coll i m0 a ∧ m' = m0.swept a m') ∨ C.Over ∧ Spent C.code C.base m') (called m0) :=
  (entry_ok E hC hf hT hG htab hstk).trans fun _ ⟨_, hx, h13, h5, H⟩ => (coll_swept (fun _ => rfl) (fun _ _ _ => ⟨id, id⟩) hC hf hc hc' hx h13 h5 H hstk (T.call (E.went hC hf) hC hf hstk) hcol).mono fun _ h => h.imp_right fun h => ⟨h.1, h.2 Hosted.no⟩
end
end Mvmproof.Gcp
