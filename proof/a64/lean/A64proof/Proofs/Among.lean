import A64proof.Proofs.AmongRun

/-!
# One thread's own run, and the others: all of it

`Pth.among`: **the first thread makes the run that it would make alone.**  At every moment that it is in its program its machine is that of the run alone but for the others' bytes (`Run`); a call of the collector is one step, and `Pth.gc` says what it did.  It comes to where the run alone comes, or from some moment on it makes no more steps in its program: it is not given any, or a call does not come back.
`Pth.Alone`: **all that is asked for this**, besides `Asks`.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

section
variable {L : Wl} {c0 : Nat} {κ : Nat → Ans} {Z : Su} {r : Nat → Ws} {k : Nat → Nat} {w w' : Ws} {x y z : Tst} {m m' : A64proof.A} {l l' : List KEv} {W : Nat → Nat → Prop} {E : Env} {a : UInt64} {code' : List UInt32} {c : Nat}

/-- `y` is on the way from `X n` to `Y n`. -/
def Pth.Bt (P : Pth L c0 κ Z r k) (n : Nat) (y : Tst) : Prop := Tns L c0 κ Z (k n) (r n) (r (n + 1)) (P.X n) y ∧ Tns L c0 κ Z (k n) (r n) (r (n + 1)) y (P.Y n)
/-- **What is asked of the first thread's program, and of the others while it runs.**  `W h` are the bytes that others may write after `h` calls have returned. -/
structure Pth.Alone (P : Pth L c0 κ Z r k) (W : Nat → Nat → Prop) (E : Env) (a : UInt64) : Prop where
  env : E.Ok
  /-- the collector is at `a` -/
  tr : fetch L.code L.base a.toNat = some trampW
  /-- its steps look at none of the others' bytes -/
  off : ∀ n, k n = 0 → (P.Y n).p = .prog → Off (W (P.Y n).H.length) (tch L.code L.base ((r n).m 0))
  /-- and those write no others -/
  oth : ∀ n, k n ≠ 0 → (P.Y n).p = .prog → ∀ z, ¬ W (P.Y n).H.length z → (r (n + 1)).mem z = (r n).mem z
  /-- it has no LDAXR, STLXR or CLREX, and makes no thread -/
  ex : ∀ n, k n = 0 → (P.Y n).p = .prog → ∀ i, insAt L.code L.base ((r n).m 0) = some i → isEx i = false
  clr : ∀ n, k n = 0 → (P.Y n).p = .prog → fetch L.code L.base ((r n).m 0).pc.toNat ≠ some wClrex
  svc : ∀ n, k n = 0 → (P.Y n).p = .prog → fetch L.code L.base ((r n).m 0).pc.toNat = some wSvc → nrOkA (((r n).m 0).reg 8) = true
  /-- it calls the collector at word 1278 of that, and nowhere else; it goes into no safe region -/
  on : ∀ n y, k n = 0 → P.Bt n y → y.p = .prog → (∃ h, y.R 0 = .prog h) → ((r n).m 0).pc ≠ P1 a → Z.act (r n) 0 = .on
  call : ∀ n y, k n = 0 → P.Bt n y → y.p = .prog → (∃ h, y.R 0 = .prog h) → ((r n).m 0).pc = P1 a → ∃ X, Z.act (r n) 0 = .call X
  /-- what it takes to be left alone by a call is left alone by the way, by the others and by the collection's others -/
  vis : ∀ n y X, k n = 0 → P.Bt n y → y.p = .prog → Z.act (r n) 0 = .call X → ∀ x, Vis E ((r n).m 0).sp.toNat x → X.Kp x.toNat ∧ ¬ W y.H.length x.toNat
  gb : ∀ n y X m0 ρ, k n = 0 → P.Bt n y → y.p = .flag X m0 ρ → (Z.gb (r n)).E = E ∧ ∀ x, Vis E m0.sp.toNat x → ¬ (Z.gb (r n)).D x.toNat

theorem ftch_lay {D : Nat → Prop} {g : Nat → UInt8} (i : FA) : ftch (m.lay D g) i = ftch m i := by cases i <;> rfl
theorem tch_lay {D : Nat → Prop} {g : Nat → UInt8} {code : List UInt32} {base : Nat} : tch code base (m.lay D g) = tch code base m := by
  unfold tch
  rw [mtouch_lay]
  show _ ++ (match (fetch code base m.pc.toNat).bind fun w => decodeF w.toNat with | some i => ftch (m.lay D g) i | none => []) = _
  cases (fetch code base m.pc.toNat).bind fun w => decodeF w.toNat with
  | none => rfl
  | some i => dsimp only; rw [ftch_lay]
theorem least {p : Nat → Prop} {d : Nat} (h : p d) : ∃ d, p d ∧ ∀ i, i < d → ¬ p i := by
  induction d using Nat.strongRecOn with
  | _ d ih =>
    by_cases c : ∃ i, i < d ∧ p i
    · obtain ⟨i, h1, h2⟩ := c; exact ih i h1 h2
    · exact ⟨d, h, fun i h1 h2 => c ⟨i, h1, h2⟩⟩
theorem P1_ne (a : UInt64) : a ≠ P1 a := fun e => by
  have q := congrArg UInt64.toNat e
  unfold P1 at q; rw [UInt64.toNat_ofNat'] at q
  have := a.toNat_lt; omega

theorem sp_lay {D : Nat → Prop} {g : Nat → UInt8} (m : A64proof.A) (p : UInt64) : (({ m with pc := p } : A64proof.A).lay D g).sp = m.sp := rfl

namespace Pth
/-- How things stand at `y`, before step `n`, on the way from `X n` to `Y n`. -/
def Pos (P : Pth L c0 κ Z r k) (n : Nat) (y : Tst) : Prop := Tour L c0 κ y (r n) ∧ P.Bt n y
theorem pos (P : Pth L c0 κ Z r k) (n : Nat) : P.Pos n (P.X n) := ⟨P.tX n, .nil, P.tn n⟩

variable {P : Pth L c0 κ Z r k} {n : Nat}
theorem Pos.le (h : P.Pos n y) : (P.X n).H.length ≤ y.H.length := by
  obtain ⟨H, e⟩ := h.2.1.hist; rw [e, List.length_append]; exact Nat.le_add_right _ _

theorem sc_ne (h : ¬ P.Sys n) : P.sc (n + 1) = P.sc n := by
  show P.sc n + _ = _; rw [ite_eq_right h]; rfl
open Classical in
theorem sc_eq (h : P.Sys n) : P.sc (n + 1) = P.sc n + 1 := by
  show P.sc n + (if P.Sys n then 1 else 0) = _; rw [ite_eq_left h]

/-- **While the others make steps** it stays as it was. -/
theorem wait (A : P.Alone W E a) (h : P.Pos n y) (R : Run W m (r n) y) : ∀ d, (∀ i, i < d → k (n + i) ≠ 0) → ∃ y', P.Pos (n + d) y' ∧ Run W m (r (n + d)) y' ∧ y'.H = y.H ∧ P.sc (n + d) = P.sc n
  | 0, _ => ⟨y, h, R, rfl, rfl⟩
  | d + 1, hk => by
    obtain ⟨y', ⟨-, -, T⟩, R', e, es⟩ := wait A h R d fun i hi => hk i (by omega)
    have k0 := hk d (Nat.lt_succ_self d)
    obtain ⟨Ry, ey⟩ := R'.tns T fun q => absurd q k0
    have hm : ∃ g, (r (n + d + 1)).m 0 = m.lay (W (P.Y (n + d)).H.length) g := by
      obtain ⟨-, g, hg⟩ := Ry.2
      refine ⟨(r (n + d + 1)).mem, ?_⟩
      rw [((P.o (n + d)).ne (Ne.symm k0)).1, hg]
      unfold A64proof.A.lay; dsimp only
      congr 1; funext z
      by_cases c : W (P.Y (n + d)).H.length z
      · rw [lay_in c]
      · rw [lay_out c, A.oth _ k0 Ry.1 z c]
        have := congrArg (fun m : A64proof.A => m.mem z) hg
        exact this.trans (lay_out c)
    obtain ⟨Rx, ex⟩ := Ry.nx (P.go (n + d)) (fun q => absurd q k0) hm
    exact ⟨P.X (n + d + 1), P.pos _, Rx, ex.trans (ey.trans e), (sc_ne fun s => k0 s.1.1).trans es⟩
/-- Its next step, if it makes one. -/
theorem next (A : P.Alone W E a) (h : P.Pos n y) (R : Run W m (r n) y) : (∃ n' y', k n' = 0 ∧ P.Pos n' y' ∧ Run W m (r n') y' ∧ y'.H = y.H ∧ P.sc n' = P.sc n) ∨ ∀ i, n ≤ i → k i ≠ 0 := by
  by_cases c : ∃ d, k (n + d) = 0
  · obtain ⟨d, q, mn⟩ := c.elim fun d h => least (p := fun d => k (n + d) = 0) h
    obtain ⟨y', h1, h2, h3, h4⟩ := wait A h R d mn
    exact .inl ⟨_, y', q, h1, h2, h3, h4⟩
  · exact .inr fun i hi e => c ⟨i - n, by rw [Nat.add_sub_cancel' hi]; exact e⟩

/-- **It makes the step of the run alone.** -/
theorem step (A : P.Alone W E a) (hκ : ∀ j M, (κ j).put M = M) (hc : Cut L.code code' L.base a) (e : stepK (P.ans c) code' L.base (m, l) = some (m', l')) (k0 : k n = 0) (h : P.Pos n y) (R : Run W m (r n) y) (hl : l.length = P.gl c n y) :
    Run W m' (r (n + 1)) (P.X (n + 1)) ∧ l'.length = P.gl c (n + 1) (P.X (n + 1)) := by
  obtain ⟨-, bt⟩ := h
  have T := bt.2
  rw [k0] at T
  have np : m.pc ≠ P1 a := fun q => by rw [hc.no (.inr q)] at e; cases e
  have pc : ((r n).m 0).pc = m.pc := by obtain ⟨-, -, g, hg⟩ := R; rw [hg]; rfl
  have on := A.on n y k0 bt R.1 R.2.1 (by rw [pc]; exact np)
  obtain ⟨Ry, ey⟩ := R.tns T fun _ => on
  have hY := Ry.1
  obtain ⟨-, g, hg⟩ := Ry.2
  obtain ⟨s, so, sw⟩ := P.o n
  rw [k0] at so sw
  have st := OwnX.stepK so (A.ex n k0 hY) (A.clr n k0 hY)
  have sm : (r (n + 1)).m 0 = s.1.1 := by rw [sw]; exact Ws.put_eq.1
  have sl : (r (n + 1)).lg 0 = s.1.2 := by rw [sw]; exact Ws.put_eq.2.1
  have st : stepK κ L.code L.base (m.lay (W (P.Y n).H.length) g, (r n).lg 0) = some s.1 := by rw [← hg]; exact st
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
  obtain ⟨Rx, ex⟩ := Run.nx (m := m) ⟨hY, Ry.2.1, g, hg⟩ N (fun _ => on) ⟨g, sm⟩
  refine ⟨Rx, ?_⟩
  unfold gl at hl' ⊢
  rw [ex]
  rcases q with ⟨q1, q2⟩ | ⟨u, v, q1, q2⟩
  · rw [q1, sc_ne fun h => h.2 (by rw [sl]; exact congrArg _ q2)]; exact hl'
  · rw [q1, sc_eq (sy fun q => by rw [q2] at q; exact absurd (congrArg List.length q) (by simp)), List.length_cons]; omega

/-- **A call comes back**, or the thread is in it from then on. -/
theorem ret (A : P.Alone W E a) {X : Cll} {m0 : A64proof.A} (h : P.Pos n y) (I : In L E X m0 (r n) y) :
    (∃ n' x v, P.Pos n' x ∧ (x.p = .prog ∧ ∃ h, x.R 0 = .prog h) ∧ x.H = y.H ++ [v] ∧ Bk L E X m0 (r n') v ∧ P.sc n' = P.sc n ∧ P.Rt n' y.H.length v) ∨ ∀ i, n ≤ i → (P.Y i).p ≠ .prog := by
  by_cases c : ∃ n' x v, P.Pos n' x ∧ (x.p = .prog ∧ ∃ h, x.R 0 = .prog h) ∧ x.H = y.H ++ [v] ∧ Bk L E X m0 (r n') v ∧ P.sc n' = P.sc n ∧ P.Rt n' y.H.length v
  · exact .inl c
  right
  have one : ∀ d y', P.Pos (n + d) y' → In L E X m0 (r (n + d)) y' → y'.H = y.H → P.sc (n + d) = P.sc n → (P.X (n + d)).H.length ≤ y.H.length → In L E X m0 (r (n + d)) (P.Y (n + d)) ∧ (P.Y (n + d)).H = y.H := fun d y' h' I' e es le => by
    rcases I'.tns h'.1 h'.2.2 (fun k0 x X' m0' ρ T1 T2 => A.gb (n + d) x X' m0' ρ k0 ⟨h'.2.1.trans T1, T2⟩) with ⟨q, q'⟩ | ⟨x, v, ⟨T0, T1, T2⟩, p, e', b⟩
    · exact ⟨q, q'.trans e⟩
    · refine absurd ⟨n + d, x, v, ⟨T0, h'.2.1.trans T1, T2⟩, p, by rw [e', e], b, es, le, ?_⟩ c
      · obtain ⟨H, eH⟩ := T2.hist
        rw [eH, e', e, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have all : ∀ d, ∃ y', P.Pos (n + d) y' ∧ In L E X m0 (r (n + d)) y' ∧ y'.H = y.H ∧ P.sc (n + d) = P.sc n ∧ (P.X (n + d)).H.length ≤ y.H.length := fun d => by
    induction d with
    | zero => exact ⟨y, h, I, rfl, rfl, h.le⟩
    | succ d ih =>
      obtain ⟨y', h1, h2, h3, h4, h5⟩ := ih
      obtain ⟨I1, e1⟩ := one d y' h1 h2 h3 h4 h5
      have e2 : (P.X (n + d + 1)).H = y.H := (P.sH _).trans e1
      exact ⟨_, P.pos _, I1.go (P.go _) (P.sp _), e2, (sc_ne fun s => I1.np s.1.2).trans h4, by show (P.X (n + d + 1)).H.length ≤ _; rw [e2]; exact Nat.le_refl _⟩
  intro i hi
  obtain ⟨d, rfl⟩ : ∃ d, i = n + d := ⟨i - n, by omega⟩
  obtain ⟨y', h1, h2, h3, h4, h5⟩ := all d
  exact (one d y' h1 h2 h3 h4 h5).1.np

/-- **At the collector's first word** it goes to word 1278. -/
theorem tramp (A : P.Alone W E a) (k0 : k n = 0) (h : P.Pos n y) (R : Run W m (r n) y) (pc : m.pc = a) : Run W { m with pc := P1 a } (r (n + 1)) (P.X (n + 1)) ∧ (P.X (n + 1)).H = y.H ∧ P.sc (n + 1) = P.sc n := by
  obtain ⟨-, bt⟩ := h
  have T := bt.2
  rw [k0] at T
  have pc' : ((r n).m 0).pc = a := by obtain ⟨-, -, g, hg⟩ := R; rw [hg]; exact pc
  have on := A.on n y k0 bt R.1 R.2.1 (by rw [pc']; exact P1_ne a)
  obtain ⟨Ry, ey⟩ := R.tns T fun _ => on
  have hY := Ry.1
  obtain ⟨-, g, hg⟩ := Ry.2
  obtain ⟨s, so, sw⟩ := P.o n
  rw [k0] at so sw
  have st := OwnX.stepK so (A.ex n k0 hY) (A.clr n k0 hY)
  have i1 : insAt L.code L.base ((r n).m 0) = some (.b 1279) := by unfold insAt; rw [pc', A.tr]; exact tramp_dec
  have st : stepK κ L.code L.base ((r n).m 0, (r n).lg 0) = some s.1 := st
  rw [stepK_m (mstep_ins i1)] at st
  have e1 : s.1.1 = exec (.b 1279) ((r n).m 0) := by rw [← Option.some.inj st]
  have e2 : s.1.2 = (r n).lg 0 := by rw [← Option.some.inj st]
  have sm : (r (n + 1)).m 0 = ({ m with pc := P1 a } : A64proof.A).lay (W (P.Y n).H.length) g := by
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
  exact ⟨Rx, ex.trans ey, sc_ne fun q => q.2 (congrArg _ sl)⟩

/-- **The first thread makes the run that it would make alone**, whatever the others do: from any moment at which it is in its program, as that run is, it comes to where that run comes; or from some moment on it makes no more steps in its program. -/
theorem among (A : P.Alone W E a) (hκ : ∀ j M, (κ j).put M = M) (hc : Cut L.code code' L.base a) {Q : A64proof.A → List KEv → Prop} (G : GoesG (P.gc c) E (P.ans c) code' L.base a Q m l) :
    ∀ {n : Nat} {y : Tst}, P.Pos n y → Run W m (r n) y → l.length = P.gl c n y →
      (∃ n' y' m' l', Q m' l' ∧ P.Pos n' y' ∧ Run W m' (r n') y' ∧ l'.length = P.gl c n' y') ∨ ∃ n', ∀ i, n' ≤ i → k i = 0 → (P.Y i).p ≠ .prog := by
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
    obtain ⟨X, ha⟩ := A.call n3 y3 k3 h3.2 R3.1 R3.2.1 (by rw [hg]; rfl)
    have V := A.vis n3 y3 X k3 h3.2 R3.1 ha
    rcases R3.call T3 ha with q | ⟨x, ⟨T, Ty, Tx⟩, xp, xH, oX, hX⟩
    · have N := P.go n3
      rw [k3, q] at N
      exact absurd ha (N.act rfl R3.1 ((P.sp n3).trans (by rw [q]; exact R3.1)) R3.2.1 X)
    have hp : P.Pos n3 x := ⟨T, h3.2.1.trans (by rw [k3]; exact Ty), by rw [k3]; exact Tx⟩
    have I : In L E X ((r n3).m 0) (r n3) x := by unfold In; rw [xp]; exact ⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩
    rcases ret A hp I with ⟨n', x', v, p', ⟨pp, pR⟩, eH, B, s', rt⟩ | nv
    case inr => exact .inr ⟨n3, fun i hi _ => nv i hi⟩
    have eH : x'.H = y.H ++ [v] := by rw [eH, xH, e3]
    have ev : v.Ok := p'.1.hist v (by rw [eH]; simp)
    have sp : ((r n3).m 0).sp = m.sp := (congrArg (·.sp) hg).trans (sp_lay m _)
    have D : (P.gc c l.length).Did E m l ((r n').m 0) (l2 ((r n').m 0) l) := by
      have gl' : l.length = c + 2 * x.H.length + P.sc n' := by rw [hl, xH, e3, s', s3]; rfl
      rw [gl', P.gc_at rt]
      rw [sp] at V
      rcases B with ⟨rfl, b⟩ | ⟨ρ, g', m1, mm, m5, rfl, b, K, gE, gD⟩
      · exact did_none A.env at_.low hg hX ev fun x hx => ⟨(V x hx).2, b _ (V x hx).1⟩
      · subst gE
        rw [sp] at gD
        exact did_gc oX A.env at_.low hg hX K ev fun x hx => ⟨(V x hx).2, (V x hx).1, gD x hx, b _ (V x hx).1⟩
    refine ih _ _ D p' ⟨pp, pR, ((r n').m 0).mem, (A64proof.A.lay_self _).symm⟩ ?_
    show l.length + 2 = _
    rw [hl]; unfold gl; rw [eH, s', s3, List.length_append, List.length_singleton]; omega
end Pth
end
end A64proof.Gcr
