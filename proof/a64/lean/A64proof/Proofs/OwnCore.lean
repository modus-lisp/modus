import A64proof.Proofs.OwnStat
import A64proof.Proofs.CollMoved
import A64proof.Proofs.CollRootsAll

/-!
# A thread collects its own heap while others run: the collector itself

`C.rb` is not the first block: the heap is the calling thread's CPU's own.  The thread does not take the flag, and nobody is stopped.  So the collector runs from word 1481 to word 3285 in one piece, as `CollAll.lean` has it, but with others at work:
what they write is none of its words, but for those that all who collect use, and the flag's word, where nothing depends on what it finds (`Fre`, `CollScan.lean`).

* `Rcx.Mid`: memory when that is done.  It counts itself still; the marks are cleared, the spaces have changed places.
* `own_core`: from word 1481 to the first store of the statistics (`OwnStat.lean`).
* `Mid.ret`: when it has returned, it is as if it had been alone (`Ret`), but for what others write.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

section
variable {C : Rcx} {κ : Nat → Ans} {M : Nat → UInt8} {m m0 : A64proof.A} {l l0 : List KEv} {R : Nat → UInt64} {p : Nat} {t v : UInt64}

/-- **Memory after the swap**, as if nobody else had been there. -/
structure Rcx.Mid (C : Rcx) (L : List Ob) (S : Nat → Prop) (p : Nat) (M1 M : Nat → UInt8) : Prop where
  he : Ended C L S p M1
  em : ∃ V, Em C (C.cl M1) V M ∧ (∀ i, i < 52 → i ≠ 32 → i ≠ 33 → i ≠ 34 → V i = read64 (C.cl M1) (C.ea i)) ∧ V 32 = UInt64.ofNat C.G.ts <<< (1 : Nat).toUInt64 ∧ V 33 = UInt64.ofNat C.G.lo <<< (1 : Nat).toUInt64 ∧ V 34 = read64 (C.cl M1) (C.ea 34) + 2

/-- **From word 1481 to the first store of the statistics.** -/
theorem own_core [_root_.A64proof.Gcr.Oth] (hF : _root_.A64proof.Gcr.Oth.F) (E : Ent C m0 t) (hC : C.All) (hA : C.G.At C.M0) (hf : C.Fin0) (h1 : C.EntC) (h2 : C.Code) (h3 : C.FinC) (o : C.Oq) (u : Unr (· < 40) C.ea)
    (c31 : R 31 = UInt64.ofNat C.sp) (c18 : R 18 = C.x18) (c17 : R 17 = C.rb) (c16 : R 16 = 0x10000DA8) (H : Pt (C.A + 4 * 1450) C.z 31 C.M0 R m) (v : UInt64) :
    RchK κ C.code C.base m l (fun m' l' => ∃ N L S p M1 M, C.Mid L S p M1 M ∧ C.P4 p M (⟨clkCall false, N⟩ :: l) .a v m' l') := by
  refine ((ent_c2 E h1 c31 c18 c17 c16 H o).trans fun m3 ⟨R3, a3, a', b3, _, d3⟩ => ent_d E.toEntB (fun a b => E.r a b) (E.who.lk E.loc E.em) h1 a3 a' b3 d3 o).kt.bind fun m1 l1 ⟨⟨R1, a, b, c, d, e, H⟩, e1⟩ => ?_
  subst e1
  refine (roots_ok hC h2 a hA b c d e H).kt.bind fun m2 l2 ⟨⟨L, S, p, R2, he, cx, r31, r21, r26, _, r18, H2⟩, e2⟩ => ?_
  subst e2
  have HB := hC.toAlb
  refine ((fin_clear he HB hf h3 ⟨cx.rg, of_n r31, r21, r18⟩ r26 H2 o).trans fun m1 ⟨R1, k1, H1⟩ => fin_d HB hf h3 k1 (cl_kp he HB hf) Em.start H1 o u).kt.bind fun m3 l3 ⟨⟨R3, V1, k1, e1, a1, a2, a3, a4, H1⟩, el⟩ => ?_
  subst el
  exact (stat_in hF h3 H1 k1 v).mono fun m4 l4 ⟨N, h⟩ => ⟨N, L, S, p, _, _, ⟨he, V1, e1, a1, a2, a3, a4⟩, h⟩

/-- Its own word in the frame, that no thread has been stopped, is still 0. -/
theorem Rcx.Mid.w28 [_root_.A64proof.Gcr.Oth] {L : List Ob} {S : Nat → Prop} {M1 : Nat → UInt8} (h : C.Mid L S p M1 M) (hC : C.All) (hf : C.Fin0) : read64 M (C.ea 28) = 0 := by
  obtain ⟨V, e, a, -⟩ := h.em
  exact (e.v 28 (by decide)).trans ((a 28 (by decide) (by decide) (by decide) (by decide)).trans ((cl_word hC.toAlb hf (by decide)).trans (h.he.w28 hC)))
end
end A64proof.Gcr
