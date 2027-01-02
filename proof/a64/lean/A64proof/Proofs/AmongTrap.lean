import A64proof.Proofs.AmongRun

/-!
# One thread's own run, and the others: a trap into a safe region, or out of it

For the program such a trap is one step (`Runs.trap`), as a call of the collector is.  Here the first thread makes it word by word among the others: it goes in with the step that it makes at the first word (`Pth.goT`), is in it for as long as that takes, which on the way out may be until another thread's collection is over, and comes out at the end or never (`Pth.outT`).
`didT`: what it has done then is what the program is told: its registers are its own again but for VR, which is NIL, and VA and VL, and memory is what is there.  Asked is that what the program sees of memory besides its own (`Vis`) is none of the trap's words (`Sf.Kp`), and that others do not write it meanwhile.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

section
variable {L : Wl} {c0 : Nat} {κ : Nat → Ans} {Z : Su} {r : Nat → Ws} {k : Nat → Nat} {w w' w1 : Ws} {j n : Nat} {x y z : Tst} {m m' m0 m1 m2 : A64proof.A} {E : Env} {C : Sf} {D : Nat → Prop} {out : Bool} {l : List KEv} {gs : Nat → UInt8} {pc : Stw.Pc} {g : Gh}

/-- **It is in the trap** `C`, that it went into at `m0`; what the program sees of memory besides its own is as it was. -/
def InT (E : Env) (C : Sf) (m0 : A64proof.A) (w : Ws) (y : Tst) : Prop := y.p = .prog ∧ (∃ g, y.R 0 = .sf C g) ∧ ∀ v, Vis E C.sp.toNat v → w.mem v.toNat = m0.mem v.toNat
theorem InT.np (h : InT E C m0 w y) : ¬ y.P0 := fun ⟨_, _, e⟩ => by obtain ⟨-, ⟨g, q⟩, -⟩ := h; rw [q] at e; cases e

/-- It is in it still, or it is at the end, and in its program again. -/
theorem InT.nx (h : InT E C m0 w y) (N : Nx Z j y w x w') (kp : ∀ v, Vis E C.sp.toNat v → C.Kp v.toNat) (ot : j ≠ 0 → ∀ v, Vis E C.sp.toNat v → w'.mem v.toNat = w.mem v.toNat) :
    x.H = y.H ∧ (InT E C m0 w' x ∨ (x.P0 ∧ w' = w ∧ ∃ pc g, C.Out pc g (w.m 0))) := by
  obtain ⟨hp, ⟨g, hr⟩, b⟩ := h
  by_cases j0 : j = 0
  · subst j0
    obtain ⟨hp', k, f⟩ := (N.tr rfl hp).2 C g hr
    have hH : x.H = y.H := by
      rcases N.p with ⟨-, e⟩ | ⟨-, t⟩
      · exact e
      · rw [hp, hp'] at t
        generalize x.H = H at t; generalize y.H = H' at t
        cases t
    refine ⟨hH, ?_⟩
    have t := N.nt (.inr ⟨hp, hp'⟩)
    rw [hr] at t
    generalize hq : x.R 0 = q at t f
    cases t with
    | to t => obtain ⟨g', rfl, -⟩ := t; exact .inl ⟨hp', ⟨g', hq⟩, fun v hv => (k _ (kp v hv)).trans (b v hv)⟩
    | «fin» n => obtain ⟨e, o⟩ := f trivial; exact .inr ⟨⟨hp', _, hq⟩, e, _, _, o⟩
  · obtain ⟨e1, e2⟩ := N.p.resolve_right fun q => j0 q.1
    obtain ⟨r', e⟩ := N.R
    exact ⟨e2, .inl ⟨e1.trans hp, ⟨g, by rw [e, upt_ne (Ne.symm j0)]; exact hr⟩, fun v hv => (ot j0 v hv).trans (b v hv)⟩⟩
theorem InT.tns (h : InT E C m0 w y) (T : Tns L c0 κ Z j w w' y z) (A : Tour L c0 κ y w) (kp : ∀ v, Vis E C.sp.toNat v → C.Kp v.toNat) :
    (InT E C m0 w z ∧ z.H = y.H) ∨ ∃ x, (Tour L c0 κ x w ∧ Tns L c0 κ Z j w w' y x ∧ Tns L c0 κ Z j w w' x z) ∧ x.P0 ∧ x.H = y.H ∧ ∃ pc g, C.Out pc g (w.m 0) := by
  induction T with
  | nil => exact .inl ⟨h, rfl⟩
  | cons a N B T ih =>
    obtain ⟨e1, h1 | ⟨p, -, o⟩⟩ := h.nx N kp fun _ _ _ => rfl
    · rcases ih h1 B with ⟨h2, e2⟩ | ⟨x, ⟨q1, q2, q3⟩, p, e2, o⟩
      · exact .inl ⟨h2, e2.trans e1⟩
      · exact .inr ⟨x, ⟨q1, .cons a N B q2, q3⟩, p, e2.trans e1, o⟩
    · exact .inr ⟨_, ⟨B, .cons a N B .nil, T⟩, p, e1, o⟩

/-- **At the trap's first word**, `out` or in: its registers are the caller's. -/
structure TrAt (C : Sf) (out : Bool) (m0 : A64proof.A) : Prop where
  u : C.u = if out then 1 else 0
  st : ∃ g s, C.Start g (if out then 100 else 0) s m0
/-- There it is not at the end. -/
theorem TrAt.nout (s : TrAt C out m0) : ¬ C.Out pc g m0 := fun o => by
  obtain ⟨g', s', st⟩ := s.st
  have u := s.u
  have q := (o.regs (by rw [u]; split <;> decide)).1
  rw [st.pc, u] at q
  cases out <;> exact absurd (pc_ne q (by decide) (by decide)) (by decide)

/-- What it is about to do. -/
def goW (C : Sf) (out : Bool) : What := if out then .leave C else .enter C
/-- **It goes in.** -/
theorem goT_nx (hy : y.P0) (a : Asks L c0 Z y w 0 w1) (N : Nx Z 0 y w x w') (xp : x.p = .prog) (ha : Z.act w 0 = goW C out) : (TrAt C out (w.m 0) ∧ w' = w) ∧ InT E C (w.m 0) w x ∧ x.H = y.H := by
  obtain ⟨hp, h, hr⟩ := hy
  have hH : x.H = y.H := by
    rcases N.p with ⟨-, e⟩ | ⟨-, t⟩
    · exact e
    · rw [hp, xp] at t
      generalize x.H = H at t; generalize y.H = H' at t
      cases t
  have q := (N.tr rfl hp).1 (by rw [hr]; trivial) xp
  have t := N.nt (.inr ⟨hp, xp⟩)
  have st : TrAt C out (w.m 0) := by
    cases out with
    | false => obtain ⟨-, -, -, -, u, -, a', b', s⟩ := a.enter (fun _ => hp) h C hr ha; exact ⟨u, ⟨0, a', b'⟩, _, s 0⟩
    | true => obtain ⟨-, -, -, -, u, -, ⟨a', b', s⟩, -⟩ := a.leave (fun _ => hp) h C hr ha; exact ⟨u, _, _, s⟩
  have no : ¬ (x.R 0).Pr := fun p => by
    have := q.1 p C; rw [ha] at this
    cases out
    · exact this.1 rfl
    · exact this.2 rfl
  refine ⟨⟨st, q.2 no⟩, ⟨xp, ?_, fun _ _ => rfl⟩, hH⟩
  rw [hr, ha] at t
  generalize x.R 0 = r' at t no
  cases out <;> cases t with
  | to t => obtain rfl : r' = _ := t; exact absurd trivial no
  | «fin» n => exact absurd trivial n
  | enter e => first | (cases e; exact ⟨_, rfl⟩) | cases e
  | leave e => first | (cases e; exact ⟨_, rfl⟩) | cases e
  | look e => cases e

/-- What the registers are at the end of a trap. -/
def TrEnd (C : Sf) (m : A64proof.A) : Prop := m.pc = UInt64.ofNat (C.P + 4 * (Sf.ends C.u).headD 0) ∧ (m.tp, m.q) = C.z ∧ m.sp = C.sp ∧
  (∀ i ∈ [1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30], m.reg i = C.K0 i) ∧ m.reg 0 = C.K0 26
theorem TrAt.end_ (s : TrAt C out m1) (o : C.Out pc g m2) : TrEnd C m2 := by
  have u := s.u
  obtain ⟨o1, o2, o3, -, o5, o6, -⟩ := o.regs (by rw [u]; split <;> decide)
  rw [ite_eq_right (show C.u ≠ 2 by rw [u]; split <;> decide)] at o6
  exact ⟨o1, o2, o3, o5, o6⟩

/-- **What a trap did**, for the program: from `m`, of which the machine `m1` that is there differs in others' bytes only, to `m2`. -/
theorem didR (he : E.Ok) (s : TrAt C out m1) (hm : m1 = m.lay D gs) (o : TrEnd C m2) (at_ : ∃ b i, m.pc.toNat = b + 4 * i ∧ b + 4 * (i + (trapT out).length) < 2 ^ 64) (lo : E.lo ≤ m.sp.toNat)
    (v : ∀ x, Vis E C.sp.toNat x → ¬ D x.toNat ∧ m2.mem x.toNat = m1.mem x.toNat) : (gcT m2 id).DidT E out m l m2 (⟨clkCall false, m2.mem⟩ :: l) := by
  obtain ⟨g', s', st⟩ := s.st
  have u := s.u
  obtain ⟨o1, o2, o3, o5, o6⟩ := o
  have hr : m1.reg = m.reg := by rw [hm]; rfl
  have hs : m1.sp = m.sp := by rw [hm]; rfl
  have ht : (m1.tp, m1.q) = (m.tp, m.q) := by rw [hm]; rfl
  have hp : m1.pc = m.pc := by rw [hm]; rfl
  have sp : C.sp = m.sp := st.sp.symm.trans hs
  have tq := (o2.trans st.fx.symm).trans ht
  rw [sp] at v
  have rg : ∀ i ∈ [1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30], m2.reg i = m.reg i := fun i hi => by
    rw [o5 i hi, ← hr]
    exact (st.reg i ((by decide : ∀ i ∈ [1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30], i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30]) i hi)).symm
  have hv : ∀ x, Vis E m.sp.toNat x → m2.mem x.toNat = m.mem x.toNat := fun x h => by
    obtain ⟨a, b⟩ := v x h
    rw [b, hm]; exact lay_out a
  refine ⟨?_, ⟨congrArg Prod.fst tq, congrArg Prod.snd tq⟩, fun i i1 i2 i3 => ?_, ?_, o3.trans sp, fun x hx => ?_, _, rfl, fun _ _ => rfl⟩
  · obtain ⟨b, i, e1, e2⟩ := at_
    have p1 := congrArg UInt64.toNat (hp.symm.trans st.pc)
    have p2 := congrArg UInt64.toNat o1
    rw [UInt64.toNat_ofNat'] at p1 p2
    have l1 : (trapT false).length = 85 := by decide +kernel
    have l2 : (trapT true).length = 202 := by decide +kernel
    cases out with
    | false =>
      have u : C.u = 0 := u
      have e : (Sf.ends C.u).headD 0 = 85 := by rw [u]; rfl
      rw [e] at p2; rw [l1] at e2 ⊢
      rw [ite_eq_right (by decide)] at p1; omega
    | true =>
      have u : C.u = 1 := u
      have e : (Sf.ends C.u).headD 0 = 302 := by rw [u]; rfl
      rw [e] at p2; rw [l2] at e2 ⊢
      rw [ite_eq_left rfl] at p1; omega
  · show _ = if i = 18 ∨ i = 28 then m.reg i else if i = 24 then m2.reg 24 else if i = 25 then m2.reg 25 else m.reg i
    by_cases c2 : i = 24
    · subst c2; rfl
    by_cases c3 : i = 25
    · subst c3; rfl
    rw [ite_eq_right c2, ite_eq_right c3, ite_self]
    refine rg i ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · show _ = m.reg 26
    rw [o6, ← hr]; exact (st.reg 26 (by decide)).symm
  · have hhi := he.hi
    rcases hx with hx | hx | hx
    · rw [Gc.mach_in (by omega) hx.2]
      exact (hv x (.inl hx)).trans (stkM_id hhi).symm
    · exact (Gc.mach_O (g := gcT m2 id) hx).symm
    · rw [Gc.mach_T he (he.fixT hx)]; exact hv x (.inr hx)
theorem didT (he : E.Ok) (s : TrAt C out m1) (hm : m1 = m.lay D gs) (o : C.Out pc g m2) (at_ : ∃ b i, m.pc.toNat = b + 4 * i ∧ b + 4 * (i + (trapT out).length) < 2 ^ 64) (lo : E.lo ≤ m.sp.toNat)
    (v : ∀ x, Vis E C.sp.toNat x → ¬ D x.toNat ∧ m2.mem x.toNat = m1.mem x.toNat) : (gcT m2 id).DidT E out m l m2 (⟨clkCall false, m2.mem⟩ :: l) := didR he s hm (s.end_ o) at_ lo v

namespace Pth
variable {P : Pth L c0 κ Z r k}

/-- **With step `n` it goes into the trap.** -/
theorem goT (k0 : k n = 0) (h : P.Pos n y) (hy : y.P0) (ha : Z.act (r n) 0 = goW C out) (kp : ∀ v, Vis E C.sp.toNat v → C.Kp v.toNat) :
    TrAt C out ((r n).m 0) ∧ InT E C ((r n).m 0) (r (n + 1)) (P.X (n + 1)) ∧ ((P.X (n + 1)).H = y.H ∧ (P.Y n).H = y.H) := by
  have T := h.2.2
  rw [k0] at T
  have N := P.go n
  have a := P.aY n
  rw [k0] at N a
  suffices ∀ {z}, Tns L c0 κ Z 0 (r n) (r (n + 1)) y z → P.Y n = z → _ from this T rfl
  intro z T hz
  cases T with
  | nil =>
    rw [hz] at N a
    obtain ⟨⟨s, e⟩, I, eH⟩ := goT_nx (E := E) hy a N ((P.sp n).trans (by rw [hz]; exact hy.1)) ha
    rw [← e] at I
    exact ⟨s, by rwa [e] at I ⊢, eH, by rw [hz]⟩
  | @cons _ x _ a' N' B T =>
    have xp : x.p = .prog := by
      rcases N'.p with ⟨e, -⟩ | ⟨-, t⟩
      · exact e.trans hy.1
      · rw [hy.1] at t
        generalize x.p = p at t ⊢; generalize x.H = H at t; generalize y.H = H' at t
        cases t with | call q => rw [ha] at q; unfold goW at q; split at q <;> cases q
    obtain ⟨⟨s, -⟩, I, eH⟩ := goT_nx (E := E) hy a' N' xp ha
    rcases I.tns T B kp with ⟨I, e2⟩ | ⟨_, _, _, _, _, _, o⟩
    · rw [hz] at N
      obtain ⟨e3, I | ⟨_, _, _, _, o⟩⟩ := I.nx N kp fun q => absurd rfl q
      · exact ⟨s, I, e3.trans (e2.trans eH), by rw [hz]; exact e2.trans eH⟩
      · exact absurd o s.nout
    · exact absurd o s.nout

/-- **It comes out at the end, or never.** -/
theorem outT (kp : ∀ v, Vis E C.sp.toNat v → C.Kp v.toNat) (ot : ∀ i g, k i ≠ 0 → (P.Y i).p = .prog → (P.Y i).R 0 = .sf C g → ∀ v, Vis E C.sp.toNat v → (r (i + 1)).mem v.toNat = (r i).mem v.toNat)
    (I : InT E C m0 (r (n + 1)) (P.X (n + 1))) :
    (∃ n' x, P.Bkt n n' ∧ P.Pos n' x ∧ x.P0 ∧ x.H = (P.X (n + 1)).H ∧ (P.sc n' = P.sc (n + 1) ∧ P.tc n' = P.tc (n + 1)) ∧ (∃ pc g, C.Out pc g ((r n').m 0)) ∧ ∀ v, Vis E C.sp.toNat v → (r n').mem v.toNat = m0.mem v.toNat) ∨
      ∀ i, n < i → ¬ (P.Y i).P0 := by
  have yy : ∀ i, P.Bt i (P.Y i) := fun i => ⟨P.tn i, .nil⟩
  by_cases c : ∃ d, ∃ y, P.Bt (n + 1 + d) y ∧ y.P0
  case neg =>
    right
    intro i hi p
    obtain ⟨d, rfl⟩ : ∃ d, i = n + 1 + d := ⟨i - (n + 1), by omega⟩
    exact c ⟨d, _, yy _, p⟩
  left
  obtain ⟨d, ⟨x0, b0, p0⟩, mn⟩ := c.elim fun d h => least (p := fun d => ∃ y, P.Bt (n + 1 + d) y ∧ y.P0) h
  have walk : ∀ e, e ≤ d → (InT E C m0 (r (n + 1 + e)) (P.X (n + 1 + e)) ∨ ((P.X (n + 1 + e)).P0 ∧ (∃ pc g, C.Out pc g ((r (n + 1 + e)).m 0)) ∧ ∀ v, Vis E C.sp.toNat v → (r (n + 1 + e)).mem v.toNat = m0.mem v.toNat)) ∧
      (P.X (n + 1 + e)).H = (P.X (n + 1)).H ∧ P.sc (n + 1 + e) = P.sc (n + 1) ∧ P.tc (n + 1 + e) = P.tc (n + 1) := by
    intro e
    induction e with
    | zero => exact fun _ => ⟨.inl I, rfl, rfl, rfl⟩
    | succ e ih =>
      intro he
      obtain ⟨I | q, e1, e2, e3⟩ := ih (by omega)
      case inr => exact absurd ⟨_, (P.pos _).2, q.1⟩ (mn e (by omega))
      rcases I.tns (P.tn _) (P.tX _) kp with ⟨I, e4⟩ | ⟨x, ⟨-, t1, t2⟩, p, -⟩
      case inr => exact absurd ⟨x, ⟨t1, t2⟩, p⟩ (mn e (by omega))
      have ne : ¬ P.Ent (n + 1 + e) := fun ⟨_, y, b, p, _⟩ => mn e (by omega) ⟨y, b, p⟩
      have ns : ¬ P.Sys (n + 1 + e) := fun s => mn e (by omega) ⟨_, yy _, s.1.2⟩
      obtain ⟨g, hg⟩ := I.2.1
      obtain ⟨e5, h⟩ := I.nx (P.go _) kp fun q => ot _ g q I.1 hg
      refine ⟨?_, e5.trans (e4.trans e1), (P.sc_ne ns ne).trans e2, (P.tc_ne ne).trans e3⟩
      rcases h with h | ⟨p, w, o⟩
      · exact .inl h
      · have w : r (n + 1 + (e + 1)) = r (n + 1 + e) := w
        exact .inr ⟨p, by rw [w]; exact o, fun v hv => by rw [w]; exact I.2.2 v hv⟩
  have bk : ∀ x, P.Bt (n + 1 + d) x → x.P0 → P.Bkt n (n + 1 + d) := fun x b p => ⟨by omega, ⟨x, b, p⟩, fun i h1 h2 q => by
    obtain ⟨e, rfl⟩ : ∃ e, i = n + 1 + e := ⟨i - (n + 1), by omega⟩
    exact mn e (by omega) q⟩
  obtain ⟨I | ⟨p, o, h⟩, e1, e2⟩ := walk d (Nat.le_refl _)
  · rcases I.tns b0.1 (P.tX _) kp with ⟨I, -⟩ | ⟨x, ⟨q, t1, t2⟩, p, e4, o⟩
    · exact absurd p0 I.np
    · exact ⟨_, x, bk x ⟨t1, t2.trans b0.2⟩ p, ⟨q, t1, t2.trans b0.2⟩, p, e4.trans e1, e2, o, I.2.2⟩
  · exact ⟨_, _, bk _ (P.pos _).2 p, P.pos _, p, e1, e2, o, h⟩
end Pth
end
end A64proof.Gcr
