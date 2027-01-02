import A64proof.Proofs.OwnCore
import A64proof.Proofs.WayOut

/-!
# A thread collects its own heap while others run: all of it

* `own_flow`: from where the thread counts itself (`WayIn.lean`) to where it is back in the program (`WayOut.lean`) it is one `Flow`: the count goes up, the clock, the region, the collector (`OwnCore.lean`), the statistics (`OwnStat.lean`), the count goes down, the registers come back.
* `own_ret`: at its end the thread is where the collector alone would have brought it: `Ended` and `Ret`, of a machine that is the same but for the count, which others write too.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

section
variable {C : Rcx} {κ : Nat → Ans} {M : Nat → UInt8} {m m0 : A64proof.A} {l l0 : List KEv} {R R0 : Nat → UInt64} {p : Nat} {t v : UInt64}

/-- A collection that is done, but for the statistics, the count and the registers: what it has found, and memory then; the clock's two answers were given in `N0` and `N`. -/
structure Rcx.Md (C : Rcx) where
  (L : List Ob) (S : Nat → Prop) (p : Nat) (M1 M N0 N : Nat → UInt8)
  mid : C.Mid L S p M1 M
/-- What has been asked. -/
def Rcx.Md.lg (a : C.Md) (l0 : List KEv) : List KEv := ⟨clkCall false, a.N⟩ :: ⟨clkCall false, a.N0⟩ :: l0
/-- And the registers when the count is to go down. -/
structure Rcx.Mr (C : Rcx) extends C.Md where
  R0 : Nat → UInt64
  kt : Kt C p R0
/-- Its own word is 0 then. -/
def Rcx.Mr.mm (b : C.Mr) : Nat → UInt8 := write64 b.M (C.ea 29) 0

/-- **The eleven places**: the count goes up, and the time is stored; the statistics; the count goes down. -/
abbrev Wn := (Wp ⊕ Wz) ⊕ Wo
def Rcx.PO (C : Rcx) (M : Nat → UInt8) (R0 : Nat → UInt64) (l0 : List KEv) : Wn → UInt64 → A64proof.A → List KEv → Prop :=
  plS (plS (C.P2 M R0 l0) fun j v m l => ∃ a : C.Md, C.P4 a.p a.M (a.lg l0) j v m l) fun j v m l => ∃ b : C.Mr, C.P3 b.mm b.R0 (b.lg l0) j v m l
/-- The end. -/
def Rcx.QO (C : Rcx) (l0 : List KEv) (m : A64proof.A) (l : List KEv) : Prop := ∃ b : C.Mr, C.Q3 b.mm b.R0 (b.lg l0) m l
/-- It has counted itself from the first STLXR to the last. -/
def mkO : Option Wn → UInt64 := mkS (mkS mk2 mk4) mk3
theorem mkO_end : mkO none = 0 := rfl

/-- **From the count that goes up to the return**, whatever the others do meanwhile, which may be the same. -/
theorem own_flow [_root_.A64proof.Gcr.Oth] (hF : _root_.A64proof.Gcr.Oth.F) (h : C.I2) (h1 : C.EntC) (n1 : C.Now1 M) (hM : C.mZ M = C.M0) (h18 : R0 18 = C.x18) (o3 : C.O3) (E : Ent C m0 t) (hC : C.All) (hA : C.G.At C.M0) (hf : C.Fin0) (h2 : C.Code) (h3 : C.FinC)
    (o : C.Oq) (u : Unr (· < 40) C.ea) : Flow _root_.A64proof.Gcr.Oth.D _root_.A64proof.Gcr.Oth.R κ C.code C.base (C.PO M R0 l0) (C.QO l0) mkO := by
  refine Flow.seq (F := _root_.A64proof.Gcr.Oth.F) (Flow.seq (F := _root_.A64proof.Gcr.Oth.F) (way_in1 h h1 n1)
    (Flow.ex fun a : C.Md => stat (l0 := a.lg l0) hF h3 hf.loc h.sh o (fun i hi => u i (by omega)) (a.mid.w28 hC hf)) .a rfl ?_)
    (Flow.ex fun b : C.Mr => way_out (M := b.mm) (R0 := b.R0) (l0 := b.lg l0) o3) .lc rfl ?_
  · intro v m l ⟨⟨N0, e⟩, R, H, h17, h31, k⟩
    have n0 : R 31 + 18446744073709551568 = C.i2 0 := by rw [h31, UInt64.add_assoc]; rfl
    refine (segQ eCs eCsT h1.c rfl rfl rfl init_ok H nofun (off_w n0 (h.od _ (by decide)) off_nil) (h.wrt (i := 0) (by decide) n0)).kt.bind fun m1 l1 ⟨H1, e1⟩ => ?_
    have H1 := H1.of (show write64 (C.mA M) (R 31 + 18446744073709551568) 0 = C.M0 by rw [n0]; exact hM)
    refine (own_core hF E hC hA hf h1 h2 h3 o u ?_ ?_ ?_ ?_ H1 v).mono fun m2 l2 ⟨N, L, S, p, M1, M', hm, h⟩ => ⟨⟨L, S, p, M1, M', N0, N, hm⟩, by rw [e1, e] at h; exact h⟩
    · show R 31 + 18446744073709551552 = _
      rw [h31, UInt64.add_assoc]; exact UInt64.add_zero _
    · exact (k 18 (by decide)).trans h18
    · exact h17
    · rfl
  · intro v m l ⟨a, ⟨R, H, k⟩, e⟩
    subst e
    exact (way_o1 (M := write64 a.M (C.ea 29) 0) (R0 := R) o3 H k.sp ⟨rfl, rfl, rfl⟩ v).mono fun m2 l2 h => ⟨⟨a, R, k⟩, h⟩

/-- **When it has returned it is as if it had been alone**, but for the count: that alone it would have brought to 0. -/
theorem own_ret [_root_.A64proof.Gcr.Oth] (hC : C.Alb) (hf : C.Fin0) (b : C.Mr) (q : C.Q3 b.mm b.R0 l0 m l) : Ended C b.L b.S b.p b.M1 ∧ Ret C b.p b.M1 { m with mem := write64 m.mem 0x10000EE0 0 } := by
  obtain ⟨⟨L, S, p, M1, M, N0, N, ⟨he, V, em, lo, v32, v33, v34⟩⟩, R0, kt⟩ := b
  have hl := hf.loc
  have cw : ∀ {i : Nat}, i < 52 → read64 (C.cl M1) (C.ea i) = read64 M1 (C.ea i) := fun hi => cl_word hC hf hi
  have e1 := em.wr hl (i := 29) (by decide) rfl 0
  have e2 := e1.wr hl (i := 30) (by decide) (a := 0x10000EE0) rfl 0
  have v1 : ∀ i, i < 52 → i ≠ 29 → set V 29 0 i = V i := fun i _ n => by unfold set; rw [ite_eq_right n]
  have v2 : ∀ i, i < 52 → i ≠ 29 → i ≠ 30 → set (set V 29 0) 30 0 i = V i := fun i hi n n' => by rw [← v1 i hi n]; exact ite_eq_right n'
  have fr : ∀ i, i < 28 → read64 (write64 M (C.ea 29) 0) (C.ea i) = read64 M1 (C.ea i) := fun i hi =>
    (e1.v i (by omega)).trans ((v1 i (by omega) (by omega)).trans ((lo i (by omega) (by omega) (by omega) (by omega)).trans (cw (by omega))))
  refine ⟨he, ⟨⟨_, by rw [show m.mem = write64 M (C.ea 29) 0 from q.mem]; exact e2, fun i hi => ?_, rfl, rfl, (v2 32 (by decide) (by decide) (by decide)).trans v32, (v2 33 (by decide) (by decide) (by decide)).trans v33, ?_, fun i h1 h2 h3 => ?_⟩,
    fun i hi => (q.reg i hi).trans (fr i hi), q.k.1.trans kt.r18, (congrArg UInt64.toNat q.k.2.1).trans kt.r24, (congrArg UInt64.toNat q.k.2.2).trans kt.r25, q.sp, q.pc.trans (fr 26 (by decide)), q.fx⟩⟩
  · exact (v2 i (by omega) (by omega) (by omega)).trans ((lo i (by omega) (by omega) (by omega) (by omega)).trans (cw (by omega)))
  · refine (v2 34 (by decide) (by decide) (by decide)).trans (v34.trans ?_)
    rw [cw (i := 34) (by decide), he.wq hC hf (i := 34) (by decide) (by decide) (by decide) (by decide)]; rfl
  · exact (v2 i h2 (by omega) (by omega)).trans ((lo i h2 (by omega) (by omega) (by omega)).trans ((cw h2).trans (he.wq hC hf (by omega) h2 h3 (by unfold Cmn; omega))))
end
end A64proof.Gcr
