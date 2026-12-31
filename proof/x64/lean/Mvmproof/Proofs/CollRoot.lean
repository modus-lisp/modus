import Mvmproof.Proofs.CollLoopAll

/-!
# A root, and the copies at the start
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Oth]

/-- The low words the collector's subroutines and loop read. -/
def lowOwn : List (Nat × Nat) := [(0x10000DA8, 8), (0x10000E00, 8), (0x10000E18, 8), (0x10000F08, 8), (0x10000F98, 8), (0x10000FC8, 8), (0x10000FF8, 4)]
/-- What they read that is no object's and no mark. -/
def Own (G : Geo) (M : Nat → UInt8) (a : Nat) : Prop := (∃ w ∈ lowOwn, w.1 ≤ a ∧ a < w.1 + w.2) ∨ (∃ i : Nat, i < 8 ∧ a = (rgn M + 8 + i.toUInt64).toNat) ∨ (∃ i : Nat, i < 16 ∧ a = (arW M + i.toUInt64).toNat) ∨
  ∃ i : Nat, i < 8 ∧ a = (G.gs + 16 + i.toUInt64).toNat

section
variable {code : List UInt8} {base A : Nat} {sp : UInt64} {G : Geo} {M0 M M' : Nat → UInt8} {top c p p' : Nat} {L L1 : List Ob} {S : Nat → Prop}
  {R : Nat → UInt64} {m : X} {z : Sgt} {B : Nat}

theorem At.keep (hA : G.At M) (h : ∀ a, a < 2 ^ 64 → Own G M a → M' a = M a) : rgn M' = rgn M ∧ arW M' = arW M ∧ G.At M' := by
  have lo : ∀ a : Nat, a + 8 ≤ 2 ^ 64 → (a, 8) ∈ lowOwn → read64 M' (UInt64.ofNat a) = read64 M (UInt64.ofNat a) := fun a h1 h2 =>
    rd_agree h1 fun b h3 h4 => h b (by omega) (.inl ⟨_, h2, h3, h4⟩)
  have er : rgn M' = rgn M := by
    unfold rgn; rw [show read64 M' 0x10000F08 = read64 M 0x10000F08 from lo 0x10000F08 (by decide) (by decide)]
  have ea : arW M' = arW M := congrArg (· + (77952 : UInt64)) (lo 0x10000DA8 (by decide) (by decide))
  have ra : ∀ i : Nat, i < 16 → M' (arW M + i.toUInt64).toNat = M (arW M + i.toUInt64).toNat := fun i hi => h _ (toNat_lt64 _) (.inr (.inr (.inl ⟨i, hi, rfl⟩)))
  refine ⟨er, ea, ⟨⟨(lo 0x10000E00 (by decide) (by decide)).trans hA.bm.pb, (lo 0x10000E18 (by decide) (by decide)).trans hA.bm.b, ?_⟩, ?_, hA.gsw, ?_, ?_, ?_, ?_⟩⟩
  · exact (congr (congrArg HAdd.hAdd (lo 0x10000E18 (by decide) (by decide))) (lo 0x10000F98 (by decide) (by decide))).trans hA.bm.c
  · refine hA.gate.imp (fun q => ?_) fun q => (read64_agree fun i hi => h _ (toNat_lt64 _) (.inr (.inr (.inr ⟨i, hi, rfl⟩)))).trans q
    rw [← q]
    refine readZ_agree fun i hi => ?_
    have e : ((0x10000FF8 : UInt64) + i.toUInt64).toNat = 0x10000FF8 + i := an (a := 0x10000FF8) (by omega)
    rw [e]; exact h _ (by omega) (.inl ⟨(0x10000FF8, 4), by decide, by show 0x10000FF8 ≤ _; omega, by show _ < 0x10000FF8 + 4; omega⟩)
  · rw [er, ← hA.ts]; exact read64_agree fun i hi => h _ (toNat_lt64 _) (.inr (.inl ⟨i, hi, rfl⟩))
  · rw [er]; exact hA.rgn
  · rw [show read64 M' 0x10000FC8 = read64 M 0x10000FC8 from lo 0x10000FC8 (by decide) (by decide), ea]
    have := hA.ar
    split
    · rename_i q; rwa [ite_eq_left q] at this
    · rename_i q; rw [ite_eq_right q] at this
      have e1 : read64 M' (arW M) = read64 M (arW M) := read64_agree fun i hi => ra i (by omega)
      suffices e2 : read64 M' (arW M + 8) = read64 M (arW M + 8) by rw [e1, e2]; exact this
      · refine read64_agree fun i hi => ?_
        have := ra (8 + i) (by omega)
        rw [show (8 + i).toUInt64 = UInt64.ofNat 8 + i.toUInt64 from UInt64.ofNat_add _ _, ← UInt64.add_assoc] at this
        exact this
  · rw [ea]; exact hA.arw

theorem Cpx.keep {cap : Nat} (hx : Cpx code base A G sp cap M R) (h : ∀ a, a < 2 ^ 64 → Own G M a → M' a = M a) : Cpx code base A G sp cap M' R := by
  obtain ⟨e1, e2, e3⟩ := At.keep hx.mem h
  exact ⟨hx.tab, hx.ok, e3, ⟨hx.stk.fit, hx.stk.heap, hx.stk.bm, hx.stk.low, by rw [e1]; exact hx.stk.rgn, by rw [e2]; exact hx.stk.arw, hx.stk.gsw, hx.stk.own, hx.stk.hbO, hx.stk.lowO, by rw [e1]; exact hx.stk.rgnO, by rw [e2]; exact hx.stk.arwO, hx.stk.gswO⟩, hx.r12, hx.r14, hx.lo, hx.hi⟩

/-- A word that may be a root: no object's, no mark, not the stack's, none that the collector reads for itself. -/
structure Rot (G : Geo) (M : Nat → UInt8) (sp : UInt64) (c : Nat) : Prop where
  lt : c + 8 ≤ 2 ^ 64
  heap : ∀ i, i < 8 → ¬ G.H (c + i) ∧ ¬ G.In (c + i)
  off : ∀ i, i < 8 → Ofr sp 8 (c + i)
  /-- a pointer there is written; so no other reads it -/
  fr : ∀ x k, Isp G M (read64 M (UInt64.ofNat c)) x k → ∀ i, i < 8 → ¬ Oth.R (c + i)
  own : ∀ i, i < 8 → ¬ Own G M (c + i)

/-- **A root is looked at.** -/
theorem root_ok (hx : Cpx code base A G sp 8 M R) (hw : Wf G M0 top) (hI : Inv G M0 L S p M) (hp : R 13 = UInt64.ofNat p) (hc : R 0 = UInt64.ofNat c) (hr : Rot G M sp c) (hP : ∀ x k, Isp G M0 (read64 M (UInt64.ofNat c)) x k → G.P x k) (hz : z.2.1 = G.gs) {r : UInt64} (H : Pt A sp 8 z 0 M R [r] m) :
    Rch code base (fun m' => ∃ L1 p' M' R', Inv G M0 (L ++ L1) S p' M' ∧ (∀ o ∈ L1, p ≤ o.q) ∧ Sc G M0 (L ++ L1) (read64 M (UInt64.ofNat c)) (read64 M' (UInt64.ofNat c)) ∧
      (∀ a, a < 2 ^ 64 → ¬ G.H a → ¬ G.In a → ¬ (c ≤ a ∧ a < c + 8) → M' a = M a) ∧ p ≤ p' ∧ Cpx code base A G sp 8 M' R' ∧ Kp R R' ∧ R' 13 = UInt64.ofNat p' ∧ R' 0 = R 0 ∧ R' 2 = R 2 ∧ Pt A sp 8 z 409 M' R' [r] m') m := by
  have ho := hx.ok
  have pt := hI.pte hw ho
  have hl := hr.lt
  refine (sw_ok (Lst.chk (S := S) hw ho) hx hz H hp pt hc hl hr.off hr.fr (fun x k => hI.seen hw ho) (fun x k q q' => have r := hI.fresh hw ho q (hP x k ((hI.isp hw ho).mp q)) q'; ⟨_, r.1, r.2.1⟩) (fun x q q' => hI.lst hw ho hx.mem.bm q (hP x true ((hI.isp hw ho).mp q)) q')).mono fun m2 ⟨M2, p2, R2, hSc, k2, c13, c0, c2, H2⟩ => ?_
  obtain ⟨L1, M1, v, hI1, n1, sc, rfl, ag, pp⟩ := hI.scan hw ho hx.mem.bm hl hP hSc
  have hx1 := (hx.mv ag).kp k2
  have oth : ∀ a, a < 2 ^ 64 → ¬ (c ≤ a ∧ a < c + 8) → write64 M1 (UInt64.ofNat c) v a = M1 a := fun a h1 h2 => wr_other hl h1 (by omega)
  have eo := ag.at_ ho hx.mem
  have hx2 := hx1.keep (M' := write64 M1 (UInt64.ofNat c) v) fun a h1 h2 => oth a h1 fun q => by
    have := hr.own (a - c) (by omega); rw [show c + (a - c) = a by omega] at this
    unfold Own at h2 this; rw [eo.1, eo.2.1] at h2; exact this h2
  exact ⟨L1, p2, _, R2, hI1.root hw ho hl hr.heap v, n1, by rw [read64_write64]; exact sc, fun a h1 h2 h3 h4 => (oth a h1 h4).trans (ag a h1 h2 h3), pp, hx2, k2, c13, c0, c2, H2⟩

theorem Isp.one {w : UInt64} {x y : Nat} {k j : Bool} (h : Isp G M w x k) (h' : Isp G M w y j) : x = y ∧ k = j := by
  have e : x = y := by have := congrArg UInt64.toNat (h.adr.symm.trans h'.adr); rwa [on h.lt, on h'.lt] at this
  subst e; exact ⟨rfl, h.kind.symm.trans h'.kind⟩

/-- What a pointer becomes. -/
theorem Sc.ptr {w w' : UInt64} {x : Nat} {k : Bool} (h : Sc G M0 L w w') (hi : Isp G M0 w x k) : ∃ o ∈ L, o.x = x ∧ o.k = k ∧ w' = UInt64.ofNat (o.q + tg k) := by
  rcases h with ⟨n, -⟩ | ⟨o, h1, h2, h3⟩
  · exact absurd hi (n _ _)
  · obtain ⟨e1, e2⟩ := h2.one hi
    exact ⟨o, h1, e1, e2, by rw [← e2]; exact h3⟩
/-- What any other word becomes. -/
theorem Sc.non {w w' : UInt64} (h : Sc G M0 L w w') (hi : ∀ x k, ¬ Isp G M0 w x k) : w' = w := h.elim And.right fun ⟨_, _, q, _⟩ => absurd q (hi _ _)

/-- An object has one copy. -/
theorem Inv.uni (hI : Inv G M0 L S p M) {o o' : Ob} (h : o ∈ L) (h' : o' ∈ L) (e : o.x = o'.x) : o = o' := by
  have : ∀ {l : List Ob}, (l.Pairwise fun a b => a.x ≠ b.x) → o ∈ l → o' ∈ l → o = o' := by
    intro l; induction l with
    | nil => intro _ q; cases q
    | cons a l ih =>
      intro hp q q'
      have hp := List.pairwise_cons.mp hp
      rcases List.mem_cons.mp q with c | c <;> rcases List.mem_cons.mp q' with c' | c'
      · rw [c, c']
      · subst c; exact absurd e (hp.1 _ c')
      · subst c'; exact absurd e.symm (hp.1 _ c)
      · exact ih hp.2 c c'
  exact this hI.nd h h'

/-- Before anything is copied. -/
theorem Inv.init (ho : G.Ok) : Inv G M0 [] (fun _ => False) G.ts M0 where
  lay := rfl
  src := nofun
  nd := .nil
  ins := nofun
  bit k z _ _ := by simp
  fwd := nofun
  old _ _ _ := rfl
  wd := nofun
  sc := nofun

/-- Before the loop: no word of a copy has been looked at. -/
theorem Cur.init (hI : Inv G M0 L (fun _ => False) p M) : Cur M0 L (fun _ => False) G.ts where
  ih o h i _ := ⟨False.elim, fun q => by have := (hI.lay.le.2 o h).1; omega⟩
  mid o h _ q := by have := (hI.lay.le.2 o h).1; omega

/-- **What the loop leaves**: each copy has its object's words, plain bytes as they were, the others as what they become. -/
theorem Inv.done (hI : Inv G M0 L S p M) (hC : Cur M0 L S p) {o : Ob} (h : o ∈ L) {i : Nat} (hi : 8 * i < o.n) :
    (Lf M0 o → read64 M (UInt64.ofNat (o.q + 8 * i)) = read64 M0 (UInt64.ofNat (o.x + 8 * i))) ∧ (¬ Lf M0 o → Sc G M0 L (read64 M0 (UInt64.ofNat (o.x + 8 * i))) (read64 M (UInt64.ofNat (o.q + 8 * i)))) := by
  have f := hI.lay.le.2 o h
  have n16 : o.n % 16 = 0 := by rw [(hI.src o h).2]; exact szs16 _ _ _
  exact ⟨fun q => ((hI.wd o h i hi).2 fun s => ((hC.ih o h i hi).mp s).2 q).resolve_right fun r => (by rw [q.1] at r; cases r.1), fun q => (hI.wd o h i hi).1 ((hC.ih o h i hi).mpr ⟨by omega, q⟩)⟩
end
end Mvmproof.Gcp
