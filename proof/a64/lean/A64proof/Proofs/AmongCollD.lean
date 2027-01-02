import A64proof.Proofs.AmongCollC

/-!
# A whole run that comes back from a collection, 4: where the first thread is

`J`: after how many steps it may be at which place (`Pl`), that the call is the one of `AmongEx.lean`, and that the list has nothing until it is back, and then that collection.  `J.turn`, `J.go0`, `J.go1`: so it stays.

That a place is not kept too long is seen at one step each: at a LDAXR that is none of the piece's (54, 118), at a store to a word that is none of the thread's own there (403), and at the branch to itself (`Nb + 1`).
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoCo
open DemoAm
open DemoSt (env s1 readyS1)
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] b

section
variable {D R K : Nat → Prop} {κ : Nat → Ans} {base k : Nat} {Q : A → List KEv → Prop} {x : A × List KEv} {m m' : A}

/-! ## The way to a place, and the next step -/

/-- The next step is an exclusive: then it is at the end of the way. -/
theorem under_ex (hR : ∃ y, R y) (h : Under D R κ code base Q k x) {i : I} (hi : insAt code base x.1 = some i) (e : isEx i = true) : ∃ m l, Q m l ∧ m.pc = x.1.pc := by
  obtain ⟨m, l, g, q, -, ex⟩ := h
  have pc : m.pc = x.1.pc := by rw [ex]; rfl
  have hi : insAt code base m = some i := (insAt_pc pc).trans hi
  cases q with
  | done hq => exact ⟨m, l, hq, pc⟩
  | step _ _ _ n _ => have := n.resolve_left (fun q => hR.elim q) i hi; rw [e] at this; cases this
  | clk f _ =>
    unfold insAt at hi; rw [f] at hi
    exact absurd (show decode clkW9.toNat = some i from hi) (by rw [show decode clkW9.toNat = none by decide +kernel]; nofun)
  | any _ i' _ => rw [hi] at i'; cases i'; cases e
theorem way_ex {Q : A → Prop} (h : Way D K code base Q m) {i : I} (hi : insAt code base m = some i) (e : isEx i = true) : ∃ m', Q m' ∧ m'.pc = m.pc := by
  obtain ⟨k, m', q, f⟩ := h
  cases q with
  | refl => exact ⟨_, f m.mem, rfl⟩
  | step _ n _ _ _ => have := n i hi; rw [e] at this; cases this
/-- Or it touches one of the others' bytes. -/
theorem way_off {Q : A → Prop} (h : Way D K code base Q m) (n : ¬ Off D (mtouch code base m)) : ∃ m', Q m' ∧ m'.pc = m.pc := by
  obtain ⟨k, m', q, f⟩ := h
  cases q with
  | refl => exact ⟨_, f m.mem, rfl⟩
  | step o _ _ _ _ => exact absurd o n
/-- From the branch to itself it does not come away. -/
theorem stuck1 {m1 : A} (h : m.pc = 0x400004) (e : mstep code 0x400000 m = some m1) : m1.pc = 0x400004 := by
  rw [mstep_ins (ins1 h)] at e; cases e
  show m.pc + UInt64.ofInt (4 * 0) = _
  rw [h]; decide +kernel
theorem under_st (h : Under D R κ code 0x400000 Q k x) (pc : x.1.pc = 0x400004) : ∃ m l, Q m l ∧ m.pc = 0x400004 := by
  obtain ⟨m, l, g, q, -, ex⟩ := h
  have pc : m.pc = 0x400004 := by rw [ex] at pc; exact pc
  generalize hz : (m, l) = z at q
  have pc : z.1.pc = 0x400004 := by subst hz; exact pc
  clear hz
  induction q with
  | done h => exact ⟨_, _, h, pc⟩
  | step _ e _ _ _ ih => exact ih (stuck1 pc e)
  | @clk _ m _ f _ ih =>
    have h : m.pc = 0x400004 := pc
    rw [h] at f; exact absurd f (by decide +kernel)
  | any _ i _ ih => exact ih 0 (absurd ((ins1 pc).symm.trans i) nofun)
theorem way_st {Q : A → Prop} (h : Way D K code 0x400000 Q m) (pc : m.pc = 0x400004) : ∃ m', Q m' ∧ m'.pc = 0x400004 := by
  obtain ⟨k, m', q, f⟩ := h
  have : ∀ {k : Nat} {m m' : A}, Quiet D K code 0x400000 k m m' → m.pc = 0x400004 → m'.pc = 0x400004 := by
    intro k m m' q
    induction q with
    | refl => exact id
    | step _ _ e _ _ ih => exact fun h => ih (stuck1 h e)
  have f := f m'.mem; rw [A.lay_self] at f
  exact ⟨_, f, this q pc⟩
end

/-! ## The return address -/

theorem spC : X'.C.sp = 0x4007FED0 ∧ X'.C.A = 0x400404 ∧ X'.C.base = 0x400000 := by decide +kernel
/-- **The collection comes back where the call was made from.** -/
theorem m5pc {g : Gb} {r : Nat → UInt64} {m1 m m5 : A} {M : Nat → UInt8} (k : g.Kn L X' r m1) (d : X'.Did r g (w0.m 0) m1 m m5 M) : m5.pc = 0x400000 := by
  obtain ⟨ρ, q, p, S⟩ := d.back.sw
  have e : (Gb.m0 X' r m1).reg 30 = 0x400000 := d.same.fr 26 (by decide) (by decide)
  rw [S.pc, e]
  exact S.mv.non _ (no_ptr k.rd.rs.ok k.rd.rs.stk (.inr (by decide)))

/-! ## Not there any more -/

section
variable {κ : Nat → Ans} {w : Ws} {y : Tst}
theorem pc54 : (b 54).1.1.pc = 0x401A28 ∧ (b 118).1.1.pc = 0x401B8C ∧ (b 403).1.1.pc = 0x401CCC := by
  rw [(stT 54 (by decide)).1, (stT 118 (by decide)).1, (stT 403 (by decide)).1, at_ex.1, at_ex.2.1, at_ex.2.2.2]; decide
theorem ex54 {m : A} (h : m.pc = 0x401A28 ∨ m.pc = 0x401B8C) : ∃ i, insAt code 0x400000 m = some i ∧ isEx i = true := by
  have a1 : (insAt code 0x400000 { mc with pc := 0x401A28 }).any isEx = true := by decide +kernel
  have a2 : (insAt code 0x400000 { mc with pc := 0x401B8C }).any isEx = true := by decide +kernel
  rcases h with h | h
  · rw [← insAt_pc (m := m) (m' := { mc with pc := 0x401A28 }) h] at a1; exact (Option.any_eq_true ..).mp a1
  · rw [← insAt_pc (m := m) (m' := { mc with pc := 0x401B8C }) h] at a2; exact (Option.any_eq_true ..).mp a2
theorem hE : ∃ y, X'.E y := okX'.ex
/-- Word `n` from `P` on is not where it is. -/
theorem ne_pc {P n : Nat} {p : UInt64} (h : p = UInt64.ofNat (P + 4 * n)) (l : P + 4 * n < 2 ^ 64) : p.toNat = P + 4 * n := by rw [h, UInt64.toNat_ofNat']; omega

theorem no54 (T : Tour L 0 κ y w) (I : In L env X' (w0.m 0) w y) (e : (w.m 0).pc = 0x401A28) :
    match y.p with | .p1 _ _ _ | .look _ _ | .p4 _ _ _ _ _ => False | _ => True := by
  obtain ⟨i, hi, hx⟩ := ex54 (.inl e)
  have at_ := T.at_
  have is0 := T.all.is 0 (by decide)
  unfold In at I
  generalize y.p = p at at_ I ⊢
  cases p <;> try trivial
  case p1 X m0 l =>
    obtain ⟨⟨rfl, rfl⟩, -⟩ := I
    obtain ⟨-, ⟨-, -, -, -, ⟨-, k, u⟩, -, -⟩, -⟩ := at_
    obtain ⟨m, l, ⟨⟨⟨q, -⟩, -⟩, -⟩, pc⟩ := under_ex hE u hi hx
    rw [e, q] at pc; exact absurd pc (by rw [spC.2.1]; decide)
  case look X m0 =>
    obtain ⟨⟨rfl, rfl⟩, -⟩ := I
    obtain ⟨-, ⟨g, hr⟩, -⟩ := at_
    rw [hr] at is0
    obtain ⟨-, -, o⟩ := is0
    have hP : (X'.k (w0.m 0).reg).P = 0x400404 + 4 * 658 := congrArg (· + 4 * 658) spC.2.1
    rcases o with ⟨c, -, t, -⟩ | ⟨R0, -, ⟨c, -, t, -⟩, -⟩
    · obtain ⟨m', h, pc⟩ := way_ex t hi hx
      have hc := h.cut
      obtain ⟨R, H, -⟩ := h
      have l := (by decide : ∀ c ∈ sfCuts, c < 1000 ∧ c ≠ 759) c hc
      have q := ne_pc H.pc (by rw [hP]; omega)
      rw [pc, e, hP] at q
      have : (0x401A28 : UInt64).toNat = 0x401A28 := rfl
      omega
    · obtain ⟨m', h, pc⟩ := way_ex t hi hx
      have hc := h.cut
      obtain ⟨R, H, -⟩ := h
      have l := (by decide : ∀ c ∈ Gcr.cuts, c < 120) c hc
      have hP' : ((X'.k (w0.m 0).reg).pk R0).P = 0x400404 + 4 * 658 + 2000 := congrArg (· + 2000) hP
      have q := ne_pc H.pc (by rw [hP']; omega)
      rw [pc, e, hP'] at q
      have : (0x401A28 : UInt64).toNat = 0x401A28 := rfl
      omega
  case p4 X m0 M r l =>
    obtain ⟨⟨rfl, rfl⟩, -⟩ := I
    obtain ⟨-, ⟨-, -, -, -, ⟨-, k, u⟩, -, -⟩, fr, -⟩ := at_
    obtain ⟨m, l, q, pc⟩ := under_ex hE u hi hx
    rw [q.pc, fr 26 (by decide) (by decide), e] at pc
    exact absurd (show (0x400000 : UInt64) = 0x401A28 from pc) (by decide)

theorem no118 (T : Tour L 0 κ y w) (I : In L env X' (w0.m 0) w y) (e : (w.m 0).pc = 0x401B8C) : match y.p with | .p2 _ _ _ _ _ => False | _ => True := by
  obtain ⟨i, hi, hx⟩ := ex54 (.inr e)
  have at_ := T.at_
  unfold In at I
  generalize y.p = p at at_ I ⊢
  cases p <;> try trivial
  case p2 X m0 M r l =>
    obtain ⟨⟨rfl, rfl⟩, -⟩ := I
    obtain ⟨-, ⟨⟨-, -, -, -, ⟨o, k, -, u⟩, -, -⟩, -⟩, -⟩ := at_
    obtain ⟨m, l, q, pc⟩ := under_ex hE u hi hx
    have key : ∀ {P n : Nat}, m.pc = UInt64.ofNat (P + 4 * n) → UInt64.ofNat (P + 4 * n) ≠ 0x401B8C → False := fun h n => n (h.symm.trans (pc.trans e))
    cases o with
    | none =>
      obtain ⟨-, R, H, -⟩ := q
      exact key H.pc (by rw [spC.2.1]; decide)
    | some j =>
      cases j
      · obtain ⟨⟨R, H, -⟩, -⟩ := q; exact key H.pc (by rw [spC.2.1]; decide)
      · obtain ⟨⟨R, H, -⟩, -⟩ := q; exact key H.pc (by rw [spC.2.1]; decide)
      · obtain ⟨⟨R, H, -⟩, -⟩ := q; exact key H.pc (by rw [spC.2.1]; decide)
      · obtain ⟨⟨R, H, -⟩, -⟩ := q; exact key H.pc (by rw [spC.2.1]; decide)
      · obtain ⟨⟨R, H, -⟩, -⟩ := q; exact key H.pc (by rw [spC.2.1]; decide)

/-- None of the words of the wait is at 0x23013088. -/
theorem far403 : ∀ i, i < 40 → ¬ Bw ((X'.t fun _ => 0).w i) 0x23013088 := by unfold Bw; decide +kernel
theorem no403 (T : Tour L 0 κ y w) (I : In L env X' (w0.m 0) w y) (e : (w.m 0).pc = 0x401CCC) (tc : mtouch code 0x400000 (w.m 0) = [(0x23013088, 8)]) : match y.p with | .flag _ _ _ => False | _ => True := by
  have at_ := T.at_
  have is0 := T.all.is 0 (by decide)
  unfold In at I
  generalize y.p = p at at_ I ⊢
  cases p <;> try trivial
  case flag X m0 r =>
    obtain ⟨⟨rfl, rfl⟩, -⟩ := I
    obtain ⟨-, hr, -⟩ := at_
    rw [hr] at is0
    obtain ⟨ok, -, o⟩ := is0
    have hP : (X'.t r).P = 0x400404 + 4 * 1158 := congrArg (· + 4 * 1158) spC.2.1
    have e403 : (0x401CCC : UInt64).toNat = 0x401CCC := rfl
    have no : ∀ {D : Nat → Prop}, D 0x23013088 → ¬ Off D (mtouch code 0x400000 (w.m 0)) := fun d q => by
      rw [tc] at q; exact q _ List.mem_cons_self 0 (by decide) d
    rcases o with ⟨c, j, -, t, -⟩ | ⟨R0, hc, ⟨c, -, t, -⟩, -⟩
    · obtain ⟨m', h, pc⟩ := way_off t (no fun ⟨i, hi, b⟩ => far403 i (by omega) b)
      have hc := h.cut
      obtain ⟨R, H, -⟩ := h
      have l := (by decide : ∀ c ∈ tcuts, c < 428) c hc
      have q := ne_pc H.pc (by rw [hP]; omega)
      rw [pc, e, hP] at q; omega
    · have hi := (by decide : ∀ c ∈ Gcr.cuts, c < 120 ∧ Pk.ph c ≤ 19) c t.cut
      obtain ⟨m', h, pc⟩ := way_off t (no fun ⟨i, hi', _, b⟩ => far403 _ (Tk.g_lt ok.me i) (by rw [Tk.pw hc (by omega)] at b; exact b))
      obtain ⟨R, H, -⟩ := h
      have hP' : ((X'.t r).pk R0).P = 0x400404 + 4 * 1158 := hP
      have q := ne_pc H.pc (by rw [hP']; omega)
      rw [pc, e, hP'] at q; omega

/-- **At the program's second word it is back.** -/
theorem noN (T : Tour L 0 κ y w) (I : In L env X' (w0.m 0) w y) (e : (w.m 0).pc = 0x400004) : match y.p with | .coll _ _ _ _ _ _ _ | .give _ _ _ _ _ _ _ | .p3 _ _ _ _ _ _ _ _ _ => False | _ => True := by
  have at_ := T.at_
  have is0 := T.all.is 0 (by decide)
  have e4 : (0x400004 : UInt64).toNat = 0x400004 := rfl
  unfold In at I
  generalize y.p = p at at_ I ⊢
  cases p <;> try trivial
  case coll X m0 r g m1 n l =>
    obtain ⟨⟨rfl, rfl⟩, -⟩ := I
    obtain ⟨-, -, -, -, k, M⟩ := at_
    obtain ⟨m, l, ⟨-, L1, S, p, M1, -, _, _, _, -, -, -, -, -, -, H⟩, pc⟩ := under_st M.mid e
    have q := H.pc
    rw [pc] at q
    exact absurd q (by rw [show ((g.C X' r m1).am g.D).A = X'.a.toNat + 4 from rfl, okX'.a, spC.2.1]; decide)
  case give X m0 r g m1 m m5 =>
    obtain ⟨⟨rfl, rfl⟩, -⟩ := I
    obtain ⟨-, -, ⟨h, hr, -⟩, -⟩ := at_
    rw [hr] at is0
    obtain ⟨-, -, -, ⟨c, -, t, -⟩, -⟩ := is0
    have hP : (X'.f m.reg).P = 0x400404 + 4 * 3080 := congrArg (· + 4 * 3080) spC.2.1
    obtain ⟨m', h, pc⟩ := way_st t e
    have hc := h.cut
    obtain ⟨R, H, -⟩ := h
    have l := (by decide : ∀ c ∈ sfCuts, c < 1000) c hc
    have q := ne_pc H.pc (by rw [hP]; omega)
    rw [pc, hP] at q; omega
  case p3 X m0 r g m1 m m5 M l =>
    obtain ⟨⟨rfl, rfl⟩, -, kn, -⟩ := I
    obtain ⟨o, d, ⟨⟨-, -, -, -, ⟨j, k, -, u⟩, -, -⟩, -⟩, fr⟩ := at_
    obtain ⟨m', l', q, pc⟩ := under_st u e
    have key : ∀ {P n : Nat}, m'.pc = UInt64.ofNat (P + 4 * n) → UInt64.ofNat (P + 4 * n) ≠ 0x400004 → False := fun h n => n (h.symm.trans pc)
    cases j with
    | none =>
      have q := q.pc
      rw [fr 26 (by decide), pc] at q
      have q5 := d.back.pc
      have es : (g.C X' r m1).ea 26 = X'.C.ea 26 := by
        show UInt64.ofNat (g.C X' r m1).sp + _ = UInt64.ofNat X'.C.sp + _; rw [Gb.sp_ okX']
      rw [m5pc kn d, es, ← q] at q5
      exact absurd q5 (by decide)
    | some j =>
      cases j
      · obtain ⟨⟨R, H, -⟩, -⟩ := q; exact key H.pc (by rw [spC.2.1]; decide)
      · obtain ⟨⟨R, H, -⟩, -⟩ := q; exact key H.pc (by rw [spC.2.1]; decide)
end
end DemoCo
end A64proof
