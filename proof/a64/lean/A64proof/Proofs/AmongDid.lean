import A64proof.Proofs.AmongLay

/-!
# One thread's own run, and the others: a call

What a call of the collector has done, that has returned among the others, is what a collection does to a program (`Gc.Did`), for the function `Ev.gc` that it says itself: a word `w` becomes `ρ w`, `ρ` being that of `SweptS`; and the program's memory is what is there when it is back, whoever has written it.
`did_none`: without a collection the words stay, and memory may have changed all the same.  `did_gc`: with one.  Either asks that what the program sees of memory besides its own, its stack from SP up and the words of `Cfg` and `Hw` (`Vis`), is neither the others' to write nor the way's (`Cll.Kp`).
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- What a program takes to be left alone by a call: the caller's stack; the words that templates read; the handler stack. -/
def Vis (E : Env) (sp : Nat) (x : UInt64) : Prop := (sp ≤ x.toNat ∧ x.toNat < E.hi) ∨ Cfg x ∨ Hw E.fs x

/-- What a call that came back at `m'` did, a word `w` having become `ρ w`.  It asks nothing: what it needs is asked of the run. -/
def gcT (m' : A64proof.A) (ρ : UInt64 → UInt64) : Gc := { gcM m' ρ m'.mem m'.mem with pre := fun _ _ _ => True, tr := True }
open Classical in
/-- The same by what the list of the calls has. -/
noncomputable def Ev.gcf : Ev → Gc
  | .none _ _ m2 => gcT m2 id
  | .gc X r g _ m1 _ m5 m2 => gcT m2 (if h : ∃ ρ q p, SweptS (g.C X r m1) (Gb.ac X m1) (Gb.m0 X r m1) m5 ρ q p then Classical.choose h else id)

section
variable {L : Wl} {E : Env} {X : Cll} {r : Nat → UInt64} {g : Gb} {m m0 m1 m2 mm m5 : A64proof.A} {D : Nat → Prop} {gs : Nat → UInt8} {l : List KEv} {p : UInt64}

theorem stkM_id {sp hi : Nat} {M : Nat → UInt8} (h4 : hi < 2 ^ 64) {x : Nat} : stkM id sp hi M x = M x := by
  unfold stkM; split
  · rename_i q
    generalize hc : sp + 8 * ((x - sp) / 8) = c at q
    have oc : (UInt64.ofNat c).toNat = c := on (by omega)
    exact (word_byte (M := M) (M' := M) (a := UInt64.ofNat c) (by omega) (by unfold Bw; rw [oc]; omega)).symm
  · rfl

/-- The log that a collection leaves. -/
def l2 (m' : A64proof.A) (l : List KEv) : List KEv := ⟨clkCall false, m'.mem⟩ :: ⟨clkCall false, m'.mem⟩ :: l

/-- **A call that comes back without a collection.** -/
theorem did_none (he : E.Ok) (lo : E.lo ≤ m.sp.toNat) (hm : m0 = ({ m with pc := p } : A64proof.A).lay D gs) (hh : X.Here m0) (ev : Ev.Ok (.none X m0 m2)) (v : ∀ x, Vis E m.sp.toNat x → ¬ D x.toNat ∧ m2.mem x.toNat = m0.mem x.toNat) :
    (Ev.gcf (.none X m0 m2)).Did E m l m2 (l2 m2 l) := by
  obtain ⟨e1, e2, e3, e4⟩ := ev
  have hr : m0.reg = m.reg := by rw [hm]; rfl
  have hs : m0.sp = m.sp := by rw [hm]; rfl
  have ht : (m0.tp, m0.q) = (m.tp, m.q) := by rw [hm]; rfl
  have hv : ∀ x, Vis E m.sp.toNat x → m2.mem x.toNat = m.mem x.toNat := fun x h => by
    obtain ⟨a, b⟩ := v x h
    rw [b, hm]; exact lay_out a
  have tq := (e4.trans hh.fx.symm).trans ht
  refine ⟨e3.trans (by rw [hr]), ⟨congrArg Prod.fst tq, congrArg Prod.snd tq⟩, ⟨fun i h1 h2 h3 h4 => ?_, e2.trans hs, fun x hx => ?_⟩, _, _, rfl, fun x _ => ⟨rfl, rfl⟩⟩
  · show _ = if i = 18 ∨ i = 28 then m.reg i else if i = 24 then m2.reg 24 else if i = 25 then m2.reg 25 else m.reg i
    by_cases c2 : i = 24
    · subst c2; rfl
    by_cases c3 : i = 25
    · subst c3; rfl
    rw [ite_eq_right c2, ite_eq_right c3, ite_self, e1 i h4 h1 c2 c3, hr]
  · have hhi := he.hi
    rcases hx with hx | hx | hx
    · have hx : m.sp.toNat ≤ x.toNat ∧ x.toNat < E.hi := hx
      rw [Gc.mach_in (by omega) hx.2]
      exact (hv x (.inl hx)).trans (stkM_id hhi).symm
    · exact (Gc.mach_O (g := gcT m2 id) hx).symm
    · rw [Gc.mach_T he (he.fixT hx)]; exact hv x (.inr hx)

/-- What is asked, and is known, of the collection of a call that has collected. -/
structure Gb.Kn (L : Wl) (X : Cll) (r : Nat → UInt64) (g : Gb) (m1 : A64proof.A) : Prop where
  rd : g.Rd L X r m1
  at_ : AtGc g.E X.C.base X.a (callM (Gb.wm X m1.mem)) (r 24) X.C.z.1 (Gb.m0 X r m1)

theorem Ev.gcf_sw (d : X.Did r g m0 m1 mm m5 m2.mem) : ∃ ρ q p, SweptS (g.C X r m1) (Gb.ac X m1) (Gb.m0 X r m1) m5 ρ q p ∧ Ev.gcf (.gc X r g m0 m1 mm m5 m2) = gcT m2 ρ := by
  have h := d.back.sw
  obtain ⟨q, p, s⟩ := Classical.choose_spec h
  exact ⟨_, q, p, s, by unfold Ev.gcf; dsimp only; rw [dite_eq_left h]⟩

/-- It leaves the stack's addresses and the code's alone. -/
theorem Ev.gcf_fix (k : g.Kn L X r m1) (d : X.Did r g m0 m1 mm m5 m2.mem) {w : UInt64} (hw : (g.E.lo ≤ w.toNat ∧ w.toNat ≤ g.E.hi) ∨ ∃ b, w.toNat = X.C.base + 4 * b) : (Ev.gcf (.gc X r g m0 m1 mm m5 m2)).ρ w = w := by
  obtain ⟨ρ, q, p, S, e⟩ := Ev.gcf_sw (m2 := m2) d
  rw [e]
  have b4 := k.rd.coll.base4
  exact S.mv.non _ (no_ptr k.rd.rs.ok k.rd.rs.stk (hw.imp id fun ⟨b, e⟩ => by omega))

/-- **A call that has collected.** -/
theorem did_gc (oX : X.Ok L) (he : g.E.Ok) (lo : g.E.lo ≤ m.sp.toNat) (hm : m0 = ({ m with pc := p } : A64proof.A).lay D gs) (hh : X.Here m0) (k : g.Kn L X r m1) (ev : Ev.Ok (.gc X r g m0 m1 mm m5 m2))
    (v : ∀ x, Vis g.E m.sp.toNat x → ¬ D x.toNat ∧ X.Kp x.toNat ∧ ¬ g.D x.toNat ∧ m1.mem x.toNat = m0.mem x.toNat) :
    (Ev.gcf (.gc X r g m0 m1 mm m5 m2)).Did g.E m l m2 (l2 m2 l) := by
  obtain ⟨d, e1, e2, e3, e4⟩ := ev
  obtain ⟨ρ, q, p, S, e⟩ := Ev.gcf_sw (m2 := m2) d
  rw [e]
  have hr : m0.reg = m.reg := by rw [hm]; rfl
  have hs : m0.sp = m.sp := by rw [hm]; rfl
  have ht : (m0.tp, m0.q) = (m.tp, m.q) := by rw [hm]; rfl
  have D5 := didS_of (N1 := m5.mem) (N2 := m5.mem) (l := l) k.at_ k.rd.rs he k.rd.coll.toCollAt S
  have sp := d.same.sp.trans hs
  -- the call's registers
  have rg : ∀ i, i < 31 → i ≠ 16 → i ≠ 24 → i ≠ 25 → (Gb.m0 X r m1).reg i = m.reg i := fun i h4 h1 c2 c3 => by
    by_cases c : i = 18
    · subst c; exact d.same.x18.trans (by rw [hr])
    obtain ⟨j, hj, n, rfl⟩ := (by decide : ∀ i, i < 31 → (i ≠ 16 ∧ i ≠ 18 ∧ i ≠ 24 ∧ i ≠ 25) → ∃ j, j < 28 ∧ (j ≠ 16 ∧ frO.getD j 0 = i)) i h4 ⟨h1, c, c2, c3⟩
    have q := d.same.fr j hj n
    unfold _root_.A64proof.A.rs at q
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hr] at q
    exact q
  -- what the way leaves alone
  have ln : ∀ i, i < 26 → ((X.f fun _ => 0).w i).toNat + 8 ≤ 2 ^ 64 := oX.fk.ln
  have shd : ∀ {y : Nat}, X.Kp y → ¬ Bw 0x10000EE0 y := fun {y} h b => h.d (oX.aps.sh y (.inl (by unfold Bw at b; have : (0x10000EE0 : UInt64).toNat = 0x10000EE0 := rfl; omega)))
  have v1 : ∀ x, Vis g.E m.sp.toNat x → (Gb.m0 X r m1).mem x.toNat = m.mem x.toNat := fun x h => by
    obtain ⟨a, b, n, c⟩ := v x h
    have f20 : ¬ Bw 0x10000FC8 x.toNat := b.f 20 (by decide) (.inr (by decide))
    show callM (Gb.wm X m1.mem) x.toNat = _
    unfold callM
    rw [wr_out (by decide) (shd b), wr_out (by decide) f20, k.rd.out n, c, hm]; exact lay_out a
  have v2 : ∀ x, Vis g.E m.sp.toNat x → m2.mem x.toNat = m5.mem x.toNat := fun x h => by
    obtain ⟨-, b, c, -⟩ := v x h
    rw [d.mem _ b.d c b.f]
    refine (d.back.gv.mem _ (fun i hi => ?_) (shd b)).symm
    have f := fun j (hj : j < 26) (w : Cll.Wk j) => b.f j hj w
    have es : (g.C X r m1).sp = X.C.sp := Gb.sp_ oX
    have ew : ∃ j, j < 26 ∧ Cll.Wk j ∧ (g.C X r m1).fa (Gb.ac X m1) i = (X.f fun _ => 0).w j := by
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
      · exact ⟨17, by decide, .inr (by decide), by show _ = X.C.rb + 48; rw [oX.rb]; rfl⟩
      · exact ⟨19, by decide, .inr (by decide), rfl⟩
      · exact ⟨14, by decide, .inr (by decide), rfl⟩
      · exact ⟨20, by decide, .inr (by decide), rfl⟩
      · exact ⟨6, by decide, .inl (by decide), by show UInt64.ofNat (g.C X r m1).sp + _ = _; rw [es]; rfl⟩
      · exact ⟨7, by decide, .inl (by decide), by show UInt64.ofNat (g.C X r m1).sp + _ = _; rw [es]; rfl⟩
      · exact ⟨4, by decide, .inl (by decide), by show UInt64.ofNat (g.C X r m1).sp + _ = _; rw [es]; rfl⟩
      · exact ⟨5, by decide, .inl (by decide), by show UInt64.ofNat (g.C X r m1).sp + _ = _; rw [es]; rfl⟩
      · exact ⟨2, by decide, .inl (by decide), by show UInt64.ofNat (g.C X r m1).sp + _ = _; rw [es]; rfl⟩
      · exact ⟨3, by decide, .inl (by decide), by show UInt64.ofNat (g.C X r m1).sp + _ = _; rw [es]; rfl⟩
    obtain ⟨j, h1, h2, h3⟩ := ew
    rw [h3]; exact f j h1 h2
  have tq : (m2.tp, m2.q) = (m.tp, m.q) := by
    rw [e4, ← ht, hh.fx]
    exact Prod.ext D5.tq.1 D5.tq.2
  refine ⟨?_, ⟨congrArg Prod.fst tq, congrArg Prod.snd tq⟩, ⟨fun i h1 h2 h3 h4 => ?_, e2.trans (D5.seen.sp.trans sp), fun x hx => ?_⟩, _, _, rfl, fun x _ => ⟨rfl, rfl⟩⟩
  · rw [e3, D5.pc]; exact rg 30 (by decide) (by decide) (by decide) (by decide)
  · have s := D5.seen.reg i h1 h2 h3 h4
    show _ = if i = 18 ∨ i = 28 then m.reg i else if i = 24 then m2.reg 24 else if i = 25 then m2.reg 25 else ρ (m.reg i)
    by_cases c2 : i = 24
    · subst c2; rfl
    by_cases c3 : i = 25
    · subst c3; rfl
    have s : m5.reg i = if i = 18 ∨ i = 28 then (Gb.m0 X r m1).reg i else if i = 24 then m5.reg 24 else if i = 25 then m5.reg 25 else ρ ((Gb.m0 X r m1).reg i) := s
    rw [ite_eq_right c2, ite_eq_right c3, rg i h4 h1 c2 c3] at s
    rw [ite_eq_right c2, ite_eq_right c3, e1 i h4, s]
  · have hhi := he.hi
    rcases hx with hx | hx | hx
    · have hx : m.sp.toNat ≤ x.toNat ∧ x.toNat < g.E.hi := hx
      have s := D5.seen.mem x (.inl (by show (Gb.m0 X r m1).sp.toNat ≤ _ ∧ _; rw [sp]; exact hx))
      rw [Gc.mach_in (by omega) hx.2] at s ⊢
      rw [v2 x (.inl hx), s, sp]
      refine stkM_congr (M := m.mem) hhi (fun y y1 y2 => ?_) hx.1 hx.2
      have ey : (UInt64.ofNat y).toNat = y := on (by omega)
      have := v1 (UInt64.ofNat y) (.inl (by rw [ey]; exact ⟨y1, y2⟩))
      rwa [ey] at this
    · exact (Gc.mach_O (g := gcT m2 ρ) hx).symm
    · have s := D5.seen.mem x (.inr (.inr hx))
      rw [Gc.mach_T he (he.fixT hx)] at s ⊢
      rw [v2 x (.inr hx), s]; exact v1 x (.inr hx)
end
end A64proof.Gcr
