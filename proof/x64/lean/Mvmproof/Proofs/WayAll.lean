import Mvmproof.Proofs.WayBack

/-!
# The whole way

`call_ret`: the first thread calls the collector while others run, and comes back with a new heap, or stops with the message that the heap is full.  They do what they like all the time (`Alt`, `Way.lean`); it always has a step to take.

What is asked: where things are (`One`, `Wl.Ok`), the machine at the call (`EntA`), and `Cld`: that whenever the others have stopped, however it came to that from the call, the heap is one that the collection takes.
-/
namespace Mvmproof.Thr
open Mvmproof Mvmproof.Gcp

/-- `y` is come to from `x` by steps of `St`. -/
inductive Fro (St : Cf → Cf → Prop) (x : Cf) : Cf → Prop
  | here : Fro St x x
  | step {y z : Cf} : Fro St x y → St y z → Fro St x z

section
variable {St : Cf → Cf → Prop} {Go Q : Cf → Prop} {x : Cf}
theorem Until.fro (h : Until St Go Q x) : Until St Go (fun y => Q y ∧ Fro (fun y z => Go y ∧ St y z) x y) x := by
  obtain ⟨I, h0, h⟩ := h
  exact ⟨fun y => I y ∧ Fro (fun y z => Go y ∧ St y z) x y, ⟨h0, .here⟩, fun y ⟨i, f⟩ => (h y i).imp (fun q => ⟨q, f⟩) fun ⟨g, k⟩ => ⟨g, fun z hz => ⟨k z hz, f.step ⟨g, hz⟩⟩⟩⟩
theorem Fro.trans {y z : Cf} (h : Fro St x y) (h' : Fro St y z) : Fro St x z := by
  induction h' with
  | here => exact h
  | step _ s ih => exact ih.step s
end

variable [Gca] [Hosted]
/-- **What can have been on the way**, from the call until the others have stopped: a step of any thread, from a state where `Mid` is. -/
abbrev Stq (κ : Nat → Ans) (L : Wl) (W : Om κ L) (c0 k : Nat) (y z : Cf) : Prop := ((∃ w', y.w.Own κ L 0 w') ∧ Mid κ L W.W c0 k y) ∧ Stp κ L W y z

/-- `C` is the heap as it was when the others had stopped, at `y1`, and the collection takes it.  `Pr`: what else is known of it. -/
def Hp (Pr : Oth → Rcx → Prop) (κ : Nat → Ans) (L : Wl) (W : Om κ L) (c0 : Nat) (s : Stw.S) (m0 : X) (x : Cf) (o : Oth) (C : Rcx) : Prop :=
  ∃ y1 s1 Wa s0 Mb N, Fro (Stq κ L W c0 s.count) x y1 ∧ s1.count = s.count ∧ (y1.w.m 0).rip = gcA + 0x5ff ∧ Pr o C ∧ @Cld _ o L c0 s1 y1 m0 Wa C s0 Mb N

/-- What is the first thread's when it is back, called at `m0`: RSP is what it was, the 13 words that the collector had its registers in are nobody else's, and no other writes the words that say where its region is and how large. -/
structure Mn [Oth] (C : Rcx) (m0 : X) : Prop where
  sp : C.bp + 104 = m0.reg 4
  fr : ∀ y, C.bp.toNat ≤ y → y < C.bp.toNat + 104 → Oth.Free y
  rd : ∀ a ∈ [0x10000F08, 0x10000040, 0x10000050, 0x10000FF8, C.z.2.1 + 16], ∀ y, Gcp.Bw a y → ¬ Oth.D y

omit [Hosted] [Gca] in
theorem mn_lo {C : Rcx} : C.ea 29 = 0x10000F08 ∧ C.ea 36 = 0x10000040 ∧ C.ea 38 = 0x10000050 ∧ C.ea 28 = 0x10000FF8 := ⟨rfl, rfl, rfl, rfl⟩
omit [Hosted] [Gca] in
/-- They are words that the entry reads. -/
theorem mn_ea {C C' : Rcx} {a : UInt64} (h : C.z.2.1 = C'.z.2.1) (ha : a ∈ [0x10000F08, 0x10000040, 0x10000050, 0x10000FF8, C'.z.2.1 + 16]) : ∃ i, i ∈ rdA ∧ i < 41 ∧ i ≠ 20 ∧ C'.ea i = a ∧ C.ea i = C'.ea i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact ⟨29, by decide, by decide, by decide, rfl, mn_lo.1.trans mn_lo.1.symm⟩
  · exact ⟨36, by decide, by decide, by decide, rfl, mn_lo.2.1.trans mn_lo.2.1.symm⟩
  · exact ⟨38, by decide, by decide, by decide, rfl, mn_lo.2.2.1.trans mn_lo.2.2.1.symm⟩
  · exact ⟨28, by decide, by decide, by decide, rfl, mn_lo.2.2.2.trans mn_lo.2.2.2.symm⟩
  · exact ⟨26, by decide, by decide, by decide, rfl, congrArg (· + 16) h⟩

/-- What the first thread comes to.  `x`: the threads at the call, `m0` its machine. -/
inductive Rtn (Pr : Oth → Rcx → Prop) (κ : Nat → Ans) (L : Wl) (W : Om κ L) (c0 : Nat) (s : Stw.S) (m0 : X) (x y : Cf) : Prop
  /-- the collector has returned: the thread runs, one collection more is counted, and its machine is what the collector leaves, but for what is others' to write -/
  | ret {o : Oth} {C : Rcx} {s' : Stw.S} {L1 : List Ob} {S : Nat → Prop} {p : Nat} {M1 N : Nat → UInt8} {m5 : X} {f : Nat → UInt64} :
      Hp Pr κ L W c0 s m0 x o C → Sit L c0 s' y.w (y.as .prog) → (s'.th 0).pc = .run → s'.count = s.count + 1 → Ended C L1 S p M1 → Gcp.Ret (hiR C f) p M1 N m5 → m5.reg 15 = m0.reg 15 → y.w.m 0 = @X.lay (L.back W o) m5 y.w.mem → @Mn (L.back W o) C m0 → Rtn Pr κ L W c0 s m0 x y
  /-- what can be reached does not fit: the message comes, and the process ends -/
  | full {o : Oth} {C : Rcx} {s' : Stw.S} {L1 : List Ob} {S : Nat → Prop} {p : Nat} {M1 M : Nat → UInt8} {R : Nat → UInt64} {m5 : X} {f : Nat → UInt64} :
      Hp Pr κ L W c0 s m0 x o C → Sit L c0 s' y.w (y.as .co) → Ended C L1 S p M1 → C.lim ≤ p → Pt (C.A - 820) C.sp 15 (hiR C f).z 0 M R [] m5 → y.w.m 0 = @X.lay o m5 y.w.mem → Rtn Pr κ L W c0 s m0 x y

/-- **A collection from its call to its return, among threads that run.** -/
theorem call_ret {Pr : Oth → Rcx → Prop} {κ : Nat → Ans} {L : Wl} {W : Om κ L} {c0 : Nat} {s : Stw.S} {x : Cf} {C : Rcx} {cnt : UInt64} {m0 : X} (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (O : One L W C cnt) (hT : RtAt C.code C.base gcA enT)
    (E : @EntA (L.run W) C m0) (A : Sit L c0 s x.w (x.as .prog)) (hp : (s.th 0).pc = .run) (hc : read64 x.w.mem (L.ad (.fix 3)) = cnt) (e : x.w.m 0 = Gcp.called m0)
    (H : ∀ y s1 Wa, Fro (Stq κ L W c0 s.count) x y → Sit L c0 s1 y.w (y.as (.wt Wa)) → s1.count = s.count → (y.w.m 0).rip = Wa.A + 0x5ff → Halt L W C cnt m0 Wa y.w → ∃ o C' s0 Mb N, Pr o C' ∧ @Cld _ o L c0 s1 y m0 Wa C' s0 Mb N) :
    Wk κ L W (Rtn Pr κ L W c0 s m0 x) x := by
  refine (to_flag ok hκ O A hc e E hT).fro.wk.trans fun y1 ⟨⟨s1, A1, p1, k1, h1⟩, f1⟩ => ?_
  refine (to_wait ok hκ O E A1 (p1.trans hp) h1).fro.wk.trans fun y2 ⟨⟨s2, R0, r5, r12, r15, A2, k2, H2, h16⟩, f2⟩ => ?_
  refine (to_halt ok hκ O E r5 r12 r15 rfl A2 H2 h16).fro.wk.trans fun y3 ⟨⟨s3, A3, rip, k3, h3⟩, f3⟩ => ?_
  have cn := k3.trans (k2.trans k1)
  rw [k1] at f2; rw [k2.trans k1] at f3
  have fr := (f1.trans f2).trans f3
  obtain ⟨o, C', s0, Mb, N, pr, K⟩ := H y3 s3 _ fr A3 cn rip h3
  have hh : Hp Pr κ L W c0 s m0 x o C' := ⟨y3, s3, _, s0, Mb, N, fr, cn, rip, pr, K⟩
  have jn := @Cld.jn _ o _ _ _ _ _ _ _ _ _ _ K
  have sg := (h3.sg : _ = (C.z.1, C.z.2.1, C.z.2.2.1))
  have sg' : ((y3.w.m 0).fs, (y3.w.m 0).gs, (y3.w.m 0).xmm) = (C'.z.1, C'.z.2.1, C'.z.2.2.1) := @Cld.sg _ o _ _ _ _ _ _ _ _ _ _ K
  let f3 : Nat → UInt64 := fun p => (y3.w.m 0).reg (p + 15)
  have z1 : C.z.1 = C'.z.1 := (congrArg (·.1) sg).symm.trans (congrArg (·.1) sg')
  have bp : C.bp = C'.bp := h3.r5.symm.trans jn.bp
  have sp : C.sp = C'.sp := by rw [← jn.sp, h3.r5, ← O.sp]; exact (UInt64.add_sub_cancel _ _).symm
  have stk := @EntA.stk (L.run W) _ _ E
  have wO := @EntA.wO (L.run W) _ _ E
  refine (@to_give _ _ _ _ _ _ _ _ _ _ o _ _ _ _ ok hκ A3 rip h3.r12 K).trans fun y4 ⟨s4, q⟩ => ?_
  cases q with
  | full B he le h e4 _ => exact .now (.full hh (@Amid.toSit _ o _ _ _ _ _ B) (hi_ended he) le h e4)
  | give B p4 _ ct he lt h e4 _ =>
    rw [Cf.upt_as] at B
    refine (to_run ok hκ O.w B p4).trans fun y5 ⟨s5, A5, p5, k5, rip5, d, rs⟩ => ?_
    have hA := @hi_all _ _ o _ f3 _ (@Cld.all _ o _ _ _ _ _ _ _ _ _ _ K)
    have hf := @hi_fin _ _ o _ f3 (@Cld.fin _ o _ _ _ _ _ _ _ _ _ _ K)
    have hk := @Rcx.All.ok _ o _ _ hA
    have fr : ∀ y, C'.bp.toNat ≤ y → y < C'.bp.toNat + 104 → @Oth.Free (L.back W o) y := fun y a b => by
      have q := stk y (.inl (by rw [bp]; omega))
      refine ⟨fun c => c.elim q.1 ?_, q.2⟩
      have : ¬ @Oth.D o (C'.bp.toNat + 8 * ((y - C'.bp.toNat) / 8) + (y - C'.bp.toNat) % 8) := @Rcx.Ok.rO o _ hk _ (@Rcx.Fin0.fr _ o _ hf ((y - C'.bp.toNat) / 8) (by omega)) ((y - C'.bp.toNat) % 8) (Nat.mod_lt _ (by decide))
      rwa [show C'.bp.toNat + 8 * ((y - C'.bp.toNat) / 8) + (y - C'.bp.toNat) % 8 = y by omega] at this
    have mn : @Mn (L.back W o) C' m0 := @Mn.mk (L.back W o) C' m0 (by rw [@EntA.rsp (L.run W) _ _ E, bp]) fr fun a ha y hy => by
      obtain ⟨i, h1, h2, h3, rfl, e⟩ := mn_ea ((congrArg (·.2.1) sg).symm.trans (congrArg (·.2.1) sg')) ha
      exact fun c => c.elim (@EntA.rO (L.run W) _ _ E i h1 y (by rw [e]; exact hy)) (@EntR.rO o _ _ (@Cld.ent _ o _ _ _ _ _ _ _ _ _ _ K) i h2 h3 y hy)
    refine (to_ret (C := hiR C' f3) ok hκ O jn.code jn.base fr (fun i hi y hy => ?_) (fun y hy => ?_) hA hf (@hi_codeS _ _ o _ f3 (@Cld.codeS _ o _ _ _ _ _ _ _ _ _ _ K)) (by have := K.A; show 699 ≤ C'.A; omega) he lt h e4 A5 rip5 d rs p5).mono fun y6 ⟨s6, A6, p6, k6, f, N, m5, f0, r, e6⟩ => ?_
    · rcases hi with rfl | rfl
      · have q := wO 18 (.inr (.inr rfl)) y hy
        have w := @Rcx.Fin0.kw _ o _ hf 7 (nW_i Hosted.no (by decide))
        exact ⟨fun c => c.elim q.1 (@Rcx.Ok.kO o _ hk y (Kw.at w.1 w.2 hy)), q.2⟩
      · have q := wO 17 (.inr (.inl rfl)) y (by show Bw (C.z.1 + _) y; rw [z1]; exact hy)
        have w := @Rcx.Fin0.kw _ o _ hf 9 (nW_i Hosted.no (by decide))
        exact ⟨fun c => c.elim q.1 (@Rcx.Ok.kO o _ hk y (Kw.at w.1 w.2 hy)), q.2⟩
    · have q := stk y (.inr (by rw [sp]; exact hy))
      exact ⟨fun c => c.elim q.1 ((@Geo.Stk.own o _ _ _ _ K.stk) y hy).1, q.2⟩
    · have m15 : m5.reg 15 = f 0 := congrArg (·.2.2.2 0) r.sg
      exact .ret hh A6 p6 (by rw [k6, k5, ct, cn]) (hi_ended he) r (m15.trans (f0.trans h3.r15)) e6 mn
end Mvmproof.Thr
