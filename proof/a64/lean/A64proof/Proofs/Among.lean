import A64proof.Proofs.AmongTrap

/-!
# One thread's own run, and the others: all of it

`Pth.among`: **the first thread makes the run that it would make alone.**  At every moment that it is in its program its machine is that of the run alone but for the others' bytes (`Run`); a call of the collector is one step, and so is a trap into a safe region or out of one, and `Pth.gc` says what they did.  It comes to where the run alone comes, or from some moment on it makes no more steps in its program: it is not given any, or a call or a trap does not come back.
`Pth.Alone`: **all that is asked for this**, besides `Asks`.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

section
variable {L : Wl} {c0 : Nat} {κ : Nat → Ans} {Z : Su} {r : Nat → Ws} {k : Nat → Nat} {w w' : Ws} {x y z : Tst} {m m' : A64proof.A} {l l' : List KEv} {W : Nat → Nat → Prop} {E : Env} {a : UInt64} {code' : List UInt32} {c : Nat}

/-- **What is asked of the first thread's program, and of the others while it runs.**  `code'` is the code that the program is said to run; `W h` are the bytes that others may write after it has let them do so `h` times (`Pth.ix`). -/
structure Pth.Alone (P : Pth L c0 κ Z r k) (code' : List UInt32) (W : Nat → Nat → Prop) (E : Env) (a : UInt64) : Prop where
  env : E.Ok
  /-- the collector is at `a` -/
  tr : fetch L.code L.base a.toNat = some trampW
  /-- its steps look at none of the others' bytes -/
  off : ∀ n, k n = 0 → (P.Y n).P0 → Off (W (P.ix n (P.Y n))) (tch L.code L.base ((r n).m 0))
  /-- and those write no others -/
  oth : ∀ n, k n ≠ 0 → (P.Y n).P0 → ∀ z, ¬ W (P.ix n (P.Y n)) z → (r (n + 1)).mem z = (r n).mem z
  /-- it has no LDAXR, STLXR or CLREX but in the traps, and makes no thread -/
  ex : ∀ n, k n = 0 → (P.Y n).P0 → ∀ i, insAt L.code L.base ((r n).m 0) = some i → isEx i = false
  clr : ∀ n, k n = 0 → (P.Y n).P0 → fetch L.code L.base ((r n).m 0).pc.toNat ≠ some wClrex
  svc : ∀ n, k n = 0 → (P.Y n).P0 → fetch L.code L.base ((r n).m 0).pc.toNat = some wSvc → nrOkA (((r n).m 0).reg 8) = true
  /-- it calls the collector at word 1278 of that, goes into a trap at the first word of one that is one step, and does neither elsewhere -/
  on : ∀ n y, k n = 0 → P.Bt n y → y.P0 → ((r n).m 0).pc = a ∨ (((r n).m 0).pc ≠ P1 a ∧ ∀ out, ¬ Tp code' L.base ((r n).m 0).pc out) → Z.act (r n) 0 = .on
  call : ∀ n y, k n = 0 → P.Bt n y → y.P0 → ((r n).m 0).pc = P1 a → ∃ X, Z.act (r n) 0 = .call X
  trap : ∀ n y out, k n = 0 → P.Bt n y → y.P0 → Tp code' L.base ((r n).m 0).pc out → ∃ C, Z.act (r n) 0 = goW C out
  /-- what it takes to be left alone by a call is left alone by the way, by the others and by the collection's others -/
  vis : ∀ n y X, k n = 0 → P.Bt n y → y.P0 → Z.act (r n) 0 = .call X → ∀ x, Vis E ((r n).m 0).sp.toNat x → X.Kp x.toNat ∧ ¬ W (P.ix n y) x.toNat
  gb : ∀ n y X m0 ρ, k n = 0 → P.Bt n y → y.p = .flag X m0 ρ → (Z.gb (r n)).E = E ∧ ∀ x, Vis E m0.sp.toNat x → ¬ (Z.gb (r n)).D x.toNat
  /-- and so by a trap, and by the others while it is in one -/
  tvis : ∀ n y C out, k n = 0 → P.Bt n y → y.P0 → Z.act (r n) 0 = goW C out → ∀ x, Vis E C.sp.toNat x → C.Kp x.toNat ∧ ¬ W (P.ix n y) x.toNat
  toth : ∀ n C g, k n ≠ 0 → (P.Y n).p = .prog → (P.Y n).R 0 = .sf C g → ∀ x, Vis E C.sp.toNat x → (r (n + 1)).mem x.toNat = (r n).mem x.toNat

theorem ftch_lay {D : Nat → Prop} {g : Nat → UInt8} (i : FA) : ftch (m.lay D g) i = ftch m i := by cases i <;> rfl
theorem tch_lay {D : Nat → Prop} {g : Nat → UInt8} {code : List UInt32} {base : Nat} : tch code base (m.lay D g) = tch code base m := by
  unfold tch
  rw [mtouch_lay]
  show _ ++ (match (fetch code base m.pc.toNat).bind fun w => decodeF w.toNat with | some i => ftch (m.lay D g) i | none => []) = _
  cases (fetch code base m.pc.toNat).bind fun w => decodeF w.toNat with
  | none => rfl
  | some i => dsimp only; rw [ftch_lay]
theorem sp_lay {D : Nat → Prop} {g : Nat → UInt8} (m : A64proof.A) (p : UInt64) : (({ m with pc := p } : A64proof.A).lay D g).sp = m.sp := rfl

namespace Pth
variable {P : Pth L c0 κ Z r k} {n : Nat}
theorem Pos.le (h : P.Pos n y) : (P.X n).H.length ≤ y.H.length := by
  obtain ⟨H, e⟩ := h.2.1.hist; rw [e, List.length_append]; exact Nat.le_add_right _ _

theorem ix_eq (h : y.H = z.H) : P.ix n y = P.ix n z := by unfold ix; rw [h]
/-- It goes into no trap where it is about to do something else. -/
theorem no_ent {w : What} (h : Z.act (r n) 0 = w) (c : ∀ C, w ≠ .enter C ∧ w ≠ .leave C) : ¬ P.Ent n := fun ⟨_, _, _, _, C, q⟩ => by
  rw [h] at q; exact q.elim (c C).1 (c C).2

/-- **While the others make steps** it stays as it was. -/
theorem wait (A : P.Alone code' W E a) (h : P.Pos n y) (R : Run (W (P.ix n y)) m (r n) y) : ∀ d, (∀ i, i < d → k (n + i) ≠ 0) → ∃ y', P.Pos (n + d) y' ∧ Run (W (P.ix (n + d) y')) m (r (n + d)) y' ∧ y'.H = y.H ∧ P.sc (n + d) = P.sc n
  | 0, _ => ⟨y, h, R, rfl, rfl⟩
  | d + 1, hk => by
    obtain ⟨y', ⟨-, -, T⟩, R', e, es⟩ := wait A h R d fun i hi => hk i (by omega)
    have k0 := hk d (Nat.lt_succ_self d)
    obtain ⟨Ry, ey⟩ := R'.tns T fun q => absurd q k0
    have e1 := P.ix_eq (n := n + d) ey
    have hm : ∃ g, (r (n + d + 1)).m 0 = m.lay (W (P.ix (n + d) y')) g := by
      obtain ⟨-, g, hg⟩ := Ry.2
      refine ⟨(r (n + d + 1)).mem, ?_⟩
      rw [((P.o (n + d)).ne (Ne.symm k0)).1, hg]
      unfold A64proof.A.lay; dsimp only
      congr 1; funext z
      by_cases c : W (P.ix (n + d) y') z
      · rw [lay_in c]
      · rw [lay_out c, A.oth _ k0 ⟨Ry.1, Ry.2.1⟩ z (by rw [e1]; exact c)]
        have := congrArg (fun m : A64proof.A => m.mem z) hg
        exact this.trans (lay_out c)
    obtain ⟨Rx, ex⟩ := Ry.nx (P.go (n + d)) (fun q => absurd q k0) hm
    have e2 : P.ix (n + d + 1) (P.X (n + d + 1)) = P.ix (n + d) y' := by unfold ix; rw [ex, ey, P.tc_ne fun s => k0 s.1]
    exact ⟨P.X (n + d + 1), P.pos _, by show Run (W (P.ix (n + d + 1) _)) _ _ _; rw [e2]; exact Rx, ex.trans (ey.trans e), (P.sc_ne (fun s => k0 s.1.1) fun s => k0 s.1).trans es⟩
/-- Its next step, if it makes one. -/
theorem next (A : P.Alone code' W E a) (h : P.Pos n y) (R : Run (W (P.ix n y)) m (r n) y) : (∃ n' y', k n' = 0 ∧ P.Pos n' y' ∧ Run (W (P.ix n' y')) m (r n') y' ∧ y'.H = y.H ∧ P.sc n' = P.sc n) ∨ ∀ i, n ≤ i → k i ≠ 0 := by
  by_cases c : ∃ d, k (n + d) = 0
  · obtain ⟨d, q, mn⟩ := c.elim fun d h => least (p := fun d => k (n + d) = 0) h
    obtain ⟨y', h1, h2, h3, h4⟩ := wait A h R d mn
    exact .inl ⟨_, y', q, h1, h2, h3, h4⟩
  · exact .inr fun i hi e => c ⟨i - n, by rw [Nat.add_sub_cancel' hi]; exact e⟩

/-- **It makes the step of the run alone.** -/
theorem step (A : P.Alone code' W E a) (hκ : ∀ j M, (κ j).put M = M) (hc : Cut L.code code' L.base a) (e : stepK (P.ans c) code' L.base (m, l) = some (m', l')) (k0 : k n = 0) (h : P.Pos n y) (R : Run (W (P.ix n y)) m (r n) y) (hl : l.length = P.gl c n y) :
    Run (W (P.ix (n + 1) (P.X (n + 1)))) m' (r (n + 1)) (P.X (n + 1)) ∧ l'.length = P.gl c (n + 1) (P.X (n + 1)) := by
  obtain ⟨-, bt⟩ := h
  have T := bt.2
  rw [k0] at T
  have np : m.pc ≠ P1 a := fun q => by rw [hc.no (.inr q)] at e; cases e
  have pc : ((r n).m 0).pc = m.pc := by obtain ⟨-, -, g, hg⟩ := R; rw [hg]; rfl
  have on := A.on n y k0 bt ⟨R.1, R.2.1⟩ (.inr ⟨by rw [pc]; exact np, fun out q => by rw [pc] at q; rw [q.no] at e; cases e⟩)
  have ne := no_ent (P := P) on fun _ => ⟨nofun, nofun⟩
  obtain ⟨Ry, ey⟩ := R.tns T fun _ => on
  have hY : (P.Y n).P0 := ⟨Ry.1, Ry.2.1⟩
  have ei := P.ix_eq (n := n) ey
  obtain ⟨-, g, hg⟩ := Ry.2
  obtain ⟨s, so, sw⟩ := P.o n
  rw [k0] at so sw
  have st := OwnX.stepK so (A.ex n k0 hY) (A.clr n k0 hY)
  have sm : (r (n + 1)).m 0 = s.1.1 := by rw [sw]; exact Ws.put_eq.1
  have sl : (r (n + 1)).lg 0 = s.1.2 := by rw [sw]; exact Ws.put_eq.2.1
  have st : stepK κ L.code L.base (m.lay (W (P.ix n (P.Y n))) g, (r n).lg 0) = some s.1 := by rw [ei, ← hg]; exact st
  have sy : s.1.2 ≠ (r n).lg 0 → P.Sys n := fun ne => ⟨⟨k0, hY⟩, by
    rw [sl]
    rcases stepK_tp st with q | q
    · exact absurd q.2 ne
    · rw [q.1]; exact Nat.succ_ne_self _⟩
  have hl' : l.length = P.gl c n (P.Y n) := by rw [hl]; unfold gl; rw [ey]
  obtain ⟨L1, e1, q⟩ := stepK_lay (g := g) (lg := (r n).lg 0) hκ (hc.same e) (by have := A.off n k0 hY; rwa [hg, tch_lay] at this) (fun q => by have := A.svc n k0 hY; rw [hg] at this; exact this q)
    fun z hz ne => by
      rw [st] at hz; cases hz
      rw [hl']; exact P.ans_at (sy ne)
  obtain ⟨⟨s1, sL⟩, s2⟩ := s
  rw [st] at e1; cases Option.some.inj e1
  have N := P.go n; rw [k0] at N
  obtain ⟨Rx, ex⟩ := Ry.nx N (fun _ => on) ⟨g, by rw [← ei]; exact sm⟩
  refine ⟨by rw [show P.ix (n + 1) (P.X (n + 1)) = P.ix n y by unfold ix; rw [ex, ey, P.tc_ne ne]]; exact Rx, ?_⟩
  unfold gl at hl' ⊢
  rw [ex]
  rcases q with ⟨q1, q2⟩ | ⟨u, v, q1, q2⟩
  · rw [q1, P.sc_ne (fun h => h.2 (by rw [sl]; exact congrArg _ q2)) ne]; exact hl'
  · rw [q1, P.sc_eq (.inl (sy fun q => by rw [q2] at q; exact absurd (congrArg List.length q) (by simp))), List.length_cons]; omega

/-- **A call comes back**, or the thread is in it from then on. -/
theorem ret (A : P.Alone code' W E a) {X : Cll} {m0 : A64proof.A} (h : P.Pos n y) (ne : ¬ P.Ent n) (I : In L E X m0 (r n) y) :
    (∃ n' x v, P.Pos n' x ∧ x.P0 ∧ x.H = y.H ++ [v] ∧ Bk L E X m0 (r n') v ∧ P.sc n' = P.sc n ∧ P.Rt n' y.H.length v) ∨ ∀ i, n ≤ i → ¬ (P.Y i).P0 := by
  by_cases c : ∃ n' x v, P.Pos n' x ∧ x.P0 ∧ x.H = y.H ++ [v] ∧ Bk L E X m0 (r n') v ∧ P.sc n' = P.sc n ∧ P.Rt n' y.H.length v
  · exact .inl c
  right
  have one : ∀ d y' z, P.Pos (n + d) y' → In L E X m0 (r (n + d)) y' → y'.H = y.H → P.sc (n + d) = P.sc n → (P.X (n + d)).H.length ≤ y.H.length →
      Tns L c0 κ Z (k (n + d)) (r (n + d)) (r (n + d + 1)) y' z → Tns L c0 κ Z (k (n + d)) (r (n + d)) (r (n + d + 1)) z (P.Y (n + d)) → In L E X m0 (r (n + d)) z ∧ z.H = y.H := fun d y' z h' I' e es le t t' => by
    rcases I'.tns h'.1 t (fun k0 x X' m0' ρ T1 T2 => A.gb (n + d) x X' m0' ρ k0 ⟨h'.2.1.trans T1, T2.trans t'⟩) with ⟨q, q'⟩ | ⟨x, v, ⟨T0, T1, T2⟩, p, e', b⟩
    · exact ⟨q, q'.trans e⟩
    · refine absurd ⟨n + d, x, v, ⟨T0, h'.2.1.trans T1, T2.trans t'⟩, p, by rw [e', e], b, es, le, ?_⟩ c
      · obtain ⟨H, eH⟩ := (T2.trans t').hist
        rw [eH, e', e, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have all : ∀ d, ∃ y', P.Pos (n + d) y' ∧ In L E X m0 (r (n + d)) y' ∧ y'.H = y.H ∧ P.sc (n + d) = P.sc n ∧ (P.X (n + d)).H.length ≤ y.H.length ∧ ¬ P.Ent (n + d) := fun d => by
    induction d with
    | zero => exact ⟨y, h, I, rfl, rfl, h.le, ne⟩
    | succ d ih =>
      obtain ⟨y', h1, h2, h3, h4, h5, h6⟩ := ih
      obtain ⟨I1, e1⟩ := one d y' _ h1 h2 h3 h4 h5 h1.2.2 .nil
      have e2 : (P.X (n + d + 1)).H = y.H := (P.sH _).trans e1
      have I2 := I1.go (P.go _) (P.sp _)
      have e3 : P.sc (n + (d + 1)) = P.sc n := (P.sc_ne (fun s => I1.np s.1.2.1) h6).trans h4
      have e4 : (P.X (n + (d + 1))).H.length ≤ y.H.length := by show (P.X (n + d + 1)).H.length ≤ _; rw [e2]; exact Nat.le_refl _
      exact ⟨_, P.pos _, I2, e2, e3, e4, fun ⟨_, z, b, p, _⟩ => (one (d + 1) _ z (P.pos _) I2 e2 e3 e4 b.1 b.2).1.np p.1⟩
  intro i hi
  obtain ⟨d, rfl⟩ : ∃ d, i = n + d := ⟨i - n, by omega⟩
  obtain ⟨y', h1, h2, h3, h4, h5, -⟩ := all d
  exact fun p => (one d y' _ h1 h2 h3 h4 h5 h1.2.2 .nil).1.np p.1

/-- **At the collector's first word** it goes to word 1278. -/
theorem tramp (A : P.Alone code' W E a) (k0 : k n = 0) (h : P.Pos n y) (R : Run (W (P.ix n y)) m (r n) y) (pc : m.pc = a) : Run (W (P.ix (n + 1) (P.X (n + 1)))) { m with pc := P1 a } (r (n + 1)) (P.X (n + 1)) ∧ (P.X (n + 1)).H = y.H ∧ P.sc (n + 1) = P.sc n := by
  obtain ⟨-, bt⟩ := h
  have T := bt.2
  rw [k0] at T
  have pc' : ((r n).m 0).pc = a := by obtain ⟨-, -, g, hg⟩ := R; rw [hg]; exact pc
  have on := A.on n y k0 bt ⟨R.1, R.2.1⟩ (.inl pc')
  have ne := no_ent (P := P) on fun _ => ⟨nofun, nofun⟩
  obtain ⟨Ry, ey⟩ := R.tns T fun _ => on
  have hY : (P.Y n).P0 := ⟨Ry.1, Ry.2.1⟩
  have ei := P.ix_eq (n := n) ey
  obtain ⟨-, g, hg⟩ := Ry.2
  obtain ⟨s, so, sw⟩ := P.o n
  rw [k0] at so sw
  have st := OwnX.stepK so (A.ex n k0 hY) (A.clr n k0 hY)
  have i1 : insAt L.code L.base ((r n).m 0) = some (.b 1279) := by unfold insAt; rw [pc', A.tr]; exact tramp_dec
  have st : stepK κ L.code L.base ((r n).m 0, (r n).lg 0) = some s.1 := st
  rw [stepK_m (mstep_ins i1)] at st
  have e1 : s.1.1 = exec (.b 1279) ((r n).m 0) := by rw [← Option.some.inj st]
  have e2 : s.1.2 = (r n).lg 0 := by rw [← Option.some.inj st]
  have sm : (r (n + 1)).m 0 = ({ m with pc := P1 a } : A64proof.A).lay (W (P.ix n y)) g := by
    rw [sw]; refine Ws.put_eq.1.trans (e1.trans ?_)
    show ({ (r n).m 0 with pc := ((r n).m 0).pc + UInt64.ofInt (4 * 1279) } : A64proof.A) = _
    rw [pc', show a + UInt64.ofInt (4 * 1279) = P1 a from ?_, hg]
    · rfl
    · apply UInt64.toNat_inj.mp
      unfold P1; rw [UInt64.toNat_add, UInt64.toNat_ofNat']
      have : (UInt64.ofInt (4 * 1279)).toNat = 5116 := by decide
      rw [this]
  have sl : (r (n + 1)).lg 0 = (r n).lg 0 := by rw [sw]; exact Ws.put_eq.2.1.trans e2
  have N := P.go n; rw [k0] at N
  obtain ⟨Rx, ex⟩ := Ry.nx N (fun _ => on) ⟨g, sm⟩
  exact ⟨by rw [show P.ix (n + 1) (P.X (n + 1)) = P.ix n y by unfold ix; rw [ex, ey, P.tc_ne ne]]; exact Rx, ex.trans ey, P.sc_ne (fun q => q.2 (congrArg _ sl)) ne⟩

/-- **The first thread makes the run that it would make alone**, whatever the others do: from any moment at which it is in its program, as that run is, it comes to where that run comes; or from some moment on it makes no more steps in its program. -/
theorem among (A : P.Alone code' W E a) (hκ : ∀ j M, (κ j).put M = M) (hc : Cut L.code code' L.base a) {Q : A64proof.A → List KEv → Prop} (G : GoesG (P.gc c) E (P.ans c) code' L.base a Q m l) :
    ∀ {n : Nat} {y : Tst}, P.Pos n y → Run (W (P.ix n y)) m (r n) y → l.length = P.gl c n y →
      (∃ n' y' m' l', Q m' l' ∧ P.Pos n' y' ∧ Run (W (P.ix n' y')) m' (r n') y' ∧ l'.length = P.gl c n' y') ∨ ∃ n', ∀ i, n' ≤ i → k i = 0 → ¬ (P.Y i).P0 := by
  induction G with
  | here q => exact fun h R hl => .inl ⟨_, _, _, _, q, h, R, hl⟩
  | step e _ ih =>
    intro n y h R hl
    rcases next A h R with ⟨n', y', k0, h', R', e1, e2⟩ | nk
    · obtain ⟨R1, l1⟩ := step A hκ hc e k0 h' R' (by rw [hl]; unfold gl; rw [e1, e2])
      exact ih (P.pos _) R1 l1
    · exact .inr ⟨n, fun i hi q => absurd q (nk i hi)⟩
  | @coll m l M va tp at_ _ _ ih =>
    intro n y h R hl
    rcases next A h R with ⟨n1, y1, k1, h1, R1, e1, s1⟩ | nk
    case inr => exact .inr ⟨n, fun i hi q => absurd q (nk i hi)⟩
    obtain ⟨R2, e2, s2⟩ := tramp A k1 h1 R1 at_.pc
    rcases next A (P.pos _) R2 with ⟨n3, y3, k3, h3, R3, e3, s3⟩ | nk
    case inr => exact .inr ⟨n1 + 1, fun i hi q => absurd q (nk i hi)⟩
    have e3 : y3.H = y.H := e3.trans (e2.trans e1)
    have s3 : P.sc n3 = P.sc n := s3.trans (s2.trans s1)
    obtain ⟨g, hg⟩ := R3.2.2
    have T3 := h3.2.2
    rw [k3] at T3
    obtain ⟨X, ha⟩ := A.call n3 y3 k3 h3.2 ⟨R3.1, R3.2.1⟩ (by rw [hg]; rfl)
    have V := A.vis n3 y3 X k3 h3.2 ⟨R3.1, R3.2.1⟩ ha
    rcases R3.call T3 ha with q | ⟨x, ⟨T, Ty, Tx⟩, xp, xH, oX, hX⟩
    · have N := P.go n3
      rw [k3, q] at N
      exact absurd ha (N.act rfl R3.1 ((P.sp n3).trans (by rw [q]; exact R3.1)) R3.2.1 X)
    have hp : P.Pos n3 x := ⟨T, h3.2.1.trans (by rw [k3]; exact Ty), by rw [k3]; exact Tx⟩
    have I : In L E X ((r n3).m 0) (r n3) x := by unfold In; rw [xp]; exact ⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩
    rcases ret A hp (no_ent ha fun _ => ⟨nofun, nofun⟩) I with ⟨n', x', v, p', ⟨pp, pR⟩, eH, B, s', rt⟩ | nv
    case inr => exact .inr ⟨n3, fun i hi _ => nv i hi⟩
    have eH : x'.H = y.H ++ [v] := by rw [eH, xH, e3]
    have ev : v.Ok := p'.1.hist v (by rw [eH]; simp)
    have sp : ((r n3).m 0).sp = m.sp := (congrArg (·.sp) hg).trans (sp_lay m _)
    have D : (P.gc c l.length).Did E m l ((r n').m 0) (l2 ((r n').m 0) l) := by
      have gl' : l.length = c + 2 * x.H.length + P.sc n' := by rw [hl, xH, e3, s', s3]; rfl
      rw [gl', P.gc_at (.inl ⟨_, _, _, rt, rfl, rfl⟩)]
      rw [sp] at V
      rcases B with ⟨rfl, b⟩ | ⟨ρ, g', m1, mm, m5, rfl, b, K, gE, gD⟩
      · exact did_none A.env at_.low hg hX ev fun x hx => ⟨(V x hx).2, b _ (V x hx).1⟩
      · subst gE
        rw [sp] at gD
        exact did_gc oX A.env at_.low hg hX K ev fun x hx => ⟨(V x hx).2, (V x hx).1, gD x hx, b _ (V x hx).1⟩
    refine ih _ _ D p' ⟨pp, pR, ((r n').m 0).mem, (A64proof.A.lay_self _).symm⟩ ?_
    show l.length + 2 = _
    rw [hl]; unfold gl; rw [eH, s', s3, List.length_append, List.length_singleton]; omega
  | @trap m l out at_ _ _ ih =>
    intro n y h R hl
    rcases next A h R with ⟨n1, y1, k1, h1, R1, e1, s1⟩ | nk
    case inr => exact .inr ⟨n, fun i hi q => absurd q (nk i hi)⟩
    have p1 : y1.P0 := ⟨R1.1, R1.2.1⟩
    obtain ⟨g, hg⟩ := R1.2.2
    obtain ⟨i, ep, t, lt⟩ := at_.at_
    obtain ⟨C, ha⟩ := A.trap n1 y1 out k1 h1.2 p1 ⟨i, by rw [hg]; exact ep, t⟩
    have V := A.tvis n1 y1 C out k1 h1.2 p1 ha
    have en : P.Ent n1 := ⟨k1, y1, h1.2, p1, C, by unfold goW at ha; cases out <;> first | exact .inl ha | exact .inr ha⟩
    obtain ⟨st, I, eH, eY⟩ := P.goT (E := E) k1 h1 p1 ha fun v hv => (V v hv).1
    rcases P.outT (fun v hv => (V v hv).1) (fun i g q p q' => A.toth i C g q p q') I with ⟨n', x, bk, p', px, xH, ⟨es, -⟩, ⟨pc, g', o⟩, kp⟩ | nv
    case inr => exact .inr ⟨n1 + 1, fun i hi _ => nv i hi⟩
    have eH : x.H = y.H := xH.trans (eH.trans e1)
    have es : P.sc n' = P.sc n + 1 := by rw [es, P.sc_eq (.inr en), s1]
    have D : (P.gc c l.length).DidT E out m l ((r n').m 0) (⟨clkCall false, ((r n').m 0).mem⟩ :: l) := by
      have gl' : l.length = P.gl c n1 (P.Y n1) := by rw [hl]; unfold gl; rw [eY, e1, s1]
      rw [gl', P.gc_at (.inr ⟨n1, n', en, bk, rfl, rfl⟩)]
      exact didT A.env st hg o ⟨_, i, ep, lt⟩ at_.low fun v hv => ⟨(V v hv).2, kp v hv⟩
    refine ih _ _ D p' ⟨px.1, px.2, ((r n').m 0).mem, (A64proof.A.lay_self _).symm⟩ ?_
    show l.length + 1 = _
    rw [hl]; unfold gl; rw [eH, es]; omega
  | wake _ y _ _ => exact absurd y (P.gc_first _ _).2.2
  | wait _ y _ _ => exact absurd y (P.gc_first _ _).2.1
  | look _ y _ _ => rw [(P.gc_first _ _).1] at y; cases y
end Pth
end
end A64proof.Gcr
