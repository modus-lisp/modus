import A64proof.Proofs.OwnReady
import A64proof.Proofs.Tour

/-!
# A thread that collects its own heap while others run: where that begins

`Rcx.Beg`: the thread is through the look at the flag, or has waited in `park`, and finds no room.  `Og.Rd.begin`: if its heap is `Ready` then, it comes from there to the count (`OwnColl.lean`), and all is the same as if the words that others write were as the collector itself leaves them (`Og.M`).
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

section
variable {g : Og} {E : Env} {D : Nat → Prop} {A : Rcx} {a : UInt64} {R0 : Nat → UInt64} {m : A64proof.A} {κ : Nat → Ans} {l : List KEv}
/-- **The thread has looked at the flag, and nobody has it; and it finds no room.**  Its limit is not 0; or it is, as a poll makes it, and the block's limit says that there is no room; or it has waited, and there is none now either.  `R`, `M`: the registers and memory where the second piece begins. -/
inductive Rcx.Beg (A : Rcx) (K : Sf) (g' : Gh) (m0 m : A64proof.A) : (Nat → UInt64) → (Nat → UInt8) → Prop
  | now (h : K.F g' 716 m) (h25 : m.reg 25 ≠ 0) : A.Beg K g' m0 m m.reg m.mem
  | poll (h : K.F g' 716 m) (h25 : m.reg 25 = 0) (ge : ¬ read64 m.mem (A.ea 16) < A.lm m.mem) : A.Beg K g' m0 m (upd m.reg 25 (A.lm m.mem)) m.mem
  | wait (h : K.F g' 744 m) (ge : ¬ A.wish m.mem (m0.reg 24) (m.reg 24) < m.reg 25) : A.Beg K g' m0 m m.reg (A.wM m.mem (m0.reg 24) (m.reg 24))

section
variable {K : Sf} {g' : Gh} {m0 : A64proof.A} {M : Nat → UInt8} {D' : Nat → Prop}
/-- Memory is as it was, but for one word of the frame. -/
theorem Rcx.Beg.mem (b : A.Beg K g' m0 m R0 M) (hl : A.Loc) {y : Nat} (n : ¬ Bw (A.ea 16) y) : M y = m.mem y := by
  cases b with
  | wait h ge => exact wr_out (hl.tp 16 (by decide)) n
  | _ => rfl

/-- **From there it comes to the count**, as it would if what the others write were as the collector leaves it. -/
theorem Og.Rd.begin (b : A.Beg K g' m0 m R0 M) (r : g.Rd E D A a R0 { m with mem := M }) (h : A.Hr E D a R0 { m with mem := M }) (ec : A.EntC) (bk : A.BakC) (i2 : @Rcx.I2 ⟨D, D', True⟩ A) (i4 : @Rcx.I4 ⟨D, D', True⟩ A) (J : A.Jc K m0) (T : A.Thr m.mem) :
    ∃ m', m = m'.lay D m.mem ∧ ∀ v l, @RchK ⟨D, g.U, True⟩ κ A.code A.base m' l ((g.C E D A a R0 { m with mem := M }).P2 (g.M E D A a R0 { m with mem := M }) R0 l .lc v) := by
  have hl : A.Loc := @Rcx.I4.loc ⟨D, D', True⟩ A i4
  have ep : (g.C E D A a R0 { m with mem := M }).P2 = A.P2 := by rw [Og.ov h]; rfl
  have ho : ∀ y, ¬ D y → g.M E D A a R0 { m with mem := M } y = M y := fun y n => Og.M_off (m := { m with mem := M }) n
  rw [ep]
  have un := r.un
  generalize g.M E D A a R0 { m with mem := M } = W at ho
  letI : _root_.A64proof.Gcr.Oth := ⟨D, g.U, True⟩
  have j2 : A.I2 := by
    refine ⟨@Rcx.I2.ln ⟨D, D', True⟩ A i2, @Rcx.I2.ap ⟨D, D', True⟩ A i2, @Rcx.I2.od ⟨D, D', True⟩ A i2, fun i hi j hj => ?_, @Rcx.I2.sh ⟨D, D', True⟩ A i2⟩
    have hi : i < 2 := hi
    have e : A.i2 i = A.ea (28 + i) := by obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
                                          all_goals rfl
    rw [e]; exact un (28 + i) (by omega) _ (Bw.of (hl.tp _ (by omega)) hj)
  have j4 : A.I4 := ⟨hl, @Rcx.I4.od ⟨D, D', True⟩ A i4, fun j hj => un 16 (by decide) _ (Bw.of (hl.tp 16 (by decide)) hj), @Rcx.I4.ol ⟨D, D', True⟩ A i4, @Rcx.I4.ap ⟨D, D', True⟩ A i4⟩
  let N : Nat → UInt8 := A64proof.lay D W m.mem
  have e16 : read64 N (A.ea 16) = read64 m.mem (A.ea 16) := read64_lay (j4.od 16 (by decide))
  have elm : A.lm N = A.lm m.mem := by unfold Rcx.lm; rw [show read64 N (A.rb + 56) = _ from read64_lay j4.ol]
  have TN : A.Thr N := by
    have q : ∀ i, i < 9 → read64 N (A.i2 i) = read64 m.mem (A.i2 i) := fun i hi => read64_lay (j2.od i hi)
    exact ⟨by rw [show readZ N 0x10000FF8 4 = readZ m.mem 0x10000FF8 4 from readZ_agree fun i hi => lay_out (j2.od 3 (by decide) i (by omega))]; exact T.gate,
      (q 5 (by decide)).trans T.v0, (q 6 (by decide)).trans T.v1, (q 7 (by decide)).trans T.v2, T.n0⟩
  have same : (∀ y, ¬ D y → m.mem y = M y) → N = W := fun e => funext fun y => by
    by_cases d : D y
    · exact lay_in d
    · exact (lay_out d).trans ((e y d).trans (ho y d).symm)
  refine ⟨{ m with mem := N }, ?_, fun v l => ?_⟩
  · show m = ({ m with mem := A64proof.lay D m.mem (A64proof.lay D W m.mem) } : A64proof.A)
    rw [lay_lay, lay_self]
  cases b with
  | now F h25 =>
    obtain ⟨R1, H, rr, h31⟩ := J.pt' F
    have H' : Pt (A.A + 4 * 1374) A.z 0 N R1 { m with mem := N } := ⟨H.pc, H.reg, rfl, H.fx⟩
    rw [same fun _ _ => rfl] at H' ⊢
    exact way_b1 j2 ec H' h31 (by rw [rr 25 (by decide)]; exact h25) (fun k hk => rr k ((by decide : ∀ i ∈ [5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], i < 31) k hk)) v
  | poll F h25 ge =>
    obtain ⟨R1, H, rr, h31⟩ := J.pt' F
    have H' : Pt (A.A + 4 * 1374) A.z 0 N R1 { m with mem := N } := ⟨H.pc, H.reg, rfl, H.fx⟩
    have sN := same fun _ _ => rfl
    refine RchK.bind (way_lim j4 j2 ec bk TN H' ((rr 25 (by decide)).trans h25)).kt fun m2 l2 ⟨⟨R2, H2, b, q⟩, el⟩ => ?_
    subst el
    rw [sN] at H2
    refine way_full j4 j2 ec bk H2 ((q 31 (by decide) (by decide)).trans h31) (fun k hk => ?_) (by rw [b, ← sN, e16, elm]; exact ge) v
    by_cases e : k = 25
    · subst e; rw [b, elm]; exact (upd_eq ..).symm
    · obtain ⟨n1, n2⟩ := (by decide : ∀ i ∈ [5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], i < 31 ∧ (i ≠ 25 → i ∉ [15, 16, 25])) k hk
      unfold upd; rw [ite_eq_right e]; exact (q k (by omega) (n2 e)).trans (rr k n1)
  | wait F ge =>
    obtain ⟨R1, H, rr, -, f31, f13⟩ := J.pt (p := 26) F rfl
    have h31 : R1 31 = UInt64.ofNat A.sp + 64 := (show R1 31 = K.sp from f31).trans J.sp
    have H' : Pt (A.A + 4 * 1376) A.z 26 N R1 { m with mem := N } := ⟨H.pc, H.reg, rfl, H.fx⟩
    have ew : A.wish N (m0.reg 24) (m.reg 24) = A.wish m.mem (m0.reg 24) (m.reg 24) := by unfold Rcx.wish; rw [e16]
    have n16 := Cll.nD (hl.tp 16 (by decide)) (j4.od 16 (by decide))
    have sN : A.wM N (m0.reg 24) (m.reg 24) = W := funext fun y => by
      unfold Rcx.wM; rw [ew]
      by_cases d : D y
      · exact (wr_out (hl.tp 16 (by decide)) fun b => n16 y b d).trans (lay_in d)
      · rw [ho y d]
        by_cases b : Bw (A.ea 16) y
        · exact word_eq (hl.tp 16 (by decide)) ((read64_write64 _ _ _).trans (read64_write64 _ _ _).symm) b
        · exact (wr_out (hl.tp 16 (by decide)) b).trans ((lay_out d).trans (wr_out (hl.tp 16 (by decide)) b).symm)
    refine RchK.bind (way_wish j4 bk H' h31).kt fun m2 l2 ⟨⟨R2, H2, q⟩, el⟩ => ?_
    subst el
    have H2 := H2.of (show _ = A.wM N (m0.reg 24) (m.reg 24) by rw [show R1 13 = m0.reg 24 from f13.trans J.k13.symm, rr 24 (by decide)]; rfl)
    have f16 : read64 (A.wM N (m0.reg 24) (m.reg 24)) (A.ea 16) = A.wish m.mem (m0.reg 24) (m.reg 24) := Rcx.wM_16.trans ew
    rw [sN] at H2 f16
    refine way_full j4 j2 ec bk H2 ((q 31 (by decide) (by decide)).trans h31) (fun k hk => ?_) (by rw [f16, q 25 (by decide) (by decide), rr 25 (by decide)]; exact ge) v
    obtain ⟨n1, n2⟩ := (by decide : ∀ i ∈ [5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], i < 31 ∧ i ∉ [16]) k hk
    exact (q k (by omega) n2).trans (rr k n1)
end
end
end A64proof.Gcr
