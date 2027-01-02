import A64proof.Proofs.TourOth

/-!
# A whole run: the steps of the first thread

`Tour.put0`: it has done something.  Then place by place (`Pl`): it makes a step and is where it was, or it is at the end of that and at the next: `sP1` (the call), `sLook`, `sP2`, `sFlag`, `sColl`, `sGive`, `sP3`, `sP4`; and `sProg`, `sPiece` in the program.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc
section
variable {L : Wl} {c0 : Nat} {κ : Nat → Ans} {x : Tst} {w w' : Ws} {s s' : Stw.S} {R : Nat → Rl} {e u : UInt64} {μ : Nat → UInt64} {r : Rl} {Z : Su} {X : Cll} {m0 m1 m m5 : A64proof.A} {H H' : List Ev} {p p' : Pl} {l : List KEv} {ρ : Nat → UInt64} {M : Nat → UInt8} {g : Gb} {n : Nat}

/-- **The first thread has done something**, a step or none. -/
theorem Tour.put0 (A : Tour L c0 κ ⟨p, s, R, μ, H⟩ w) (h : Stw.Reach Stw.old 16 true s') (B : All L c0 s' w' (upt R 0 r)) (pc : ∀ j, j ≠ 0 → (s'.th j).pc = (s.th j).pc) (at' : p'.Is L c0 κ u s' w' (upt R 0 r))
    (c : p.Fr → Cnt (μ 0) w.mem u w'.mem) (tal : ¬ p.Fr → p'.Fr → Tally (upm μ 0 u) w'.mem) (hist : ∀ e ∈ H', e.Ok)
    (np : (p' = p ∧ H' = H) ∨ p.Tu Z w H p' H') (nt : p = .prog → p' = .prog → (R 0).Nt (Z.act w 0) r)
    (kp : ∀ z, p.Kp z → w'.mem z = w.mem z := by first | exact fun _ _ => rfl | exact fun _ q => q.elim) (ac : p = .prog → p' = .prog → (∃ h, R 0 = .prog h) → ∀ X, Z.act w 0 ≠ .call X := by exact nofun)
    (rp : p ≠ .prog → p' = .prog → ∃ h, r = .prog h := by first | exact nofun | exact fun q => absurd rfl q)
    (tp : p = .prog → TrapStep (Z.act w 0) w w' (R 0) r (s.th 0).pc p' := by exact nofun)
    (ko : ∀ z, p.Ko z → w'.mem z = w.mem z := by first | exact fun _ _ => rfl | exact fun _ q => q.elim) : Tour L c0 κ ⟨p', s', upt R 0 r, upm μ 0 u, H'⟩ w' ∧ Nx Z 0 ⟨p, s, R, μ, H⟩ w ⟨p', s', upt R 0 r, upm μ 0 u, H'⟩ w' :=
  ⟨⟨h, B, by show Pl.Is _ _ _ (upm μ 0 u 0) _ _ _ _; rw [upm_eq]; exact at', A.rest.upd pc fun n => absurd rfl n, fun q => by
      by_cases f : p.Fr
      · exact (A.tal f).step (by decide) (c f)
      · exact tal f q, hist⟩,
    ⟨np.imp id fun t => ⟨rfl, t⟩, ⟨_, rfl⟩, fun q => by
      obtain ⟨a, b⟩ := q.resolve_left fun n => n rfl
      show Rl.Nt _ _ (upt R 0 r 0); rw [upt_eq]; exact nt a b, ⟨u, rfl, fun q => c (q.resolve_right fun n => n rfl)⟩, pc, kp, fun _ => ko, fun _ => ac, fun _ a b => by obtain ⟨h, e⟩ := rp a b; exact ⟨h, by show upt R 0 r 0 = _; rw [upt_eq]; exact e⟩, fun _ a => by
      show TrapStep _ _ _ _ (upt R 0 r 0) _ _; rw [upt_eq]; exact tp a, fun q => absurd rfl q⟩⟩
/-- What it is at stays. -/
theorem Tour.put1 (A : Tour L c0 κ ⟨p, s, R, μ, H⟩ w) (B : All L c0 s w' R) (at' : p'.Is L c0 κ u s w' R) (c : p.Fr → Cnt (μ 0) w.mem u w'.mem) (fr : p'.Fr → p.Fr) (hist : ∀ e ∈ H', e.Ok)
    (np : (p' = p ∧ H' = H) ∨ p.Tu Z w H p' H') (kp : ∀ z, p.Kp z → w'.mem z = w.mem z := by first | exact fun _ _ => rfl | exact fun _ q => q.elim) (ac : p = .prog → p' = .prog → (∃ h, R 0 = .prog h) → ∀ X, Z.act w 0 ≠ .call X := by exact nofun)
    (rp : p ≠ .prog → p' = .prog → ∃ h, R 0 = .prog h := by first | exact nofun | exact fun q => absurd rfl q)
    (tp : p = .prog → TrapStep (Z.act w 0) w w' (R 0) (R 0) (s.th 0).pc p' := by exact nofun)
    (ko : ∀ z, p.Ko z → w'.mem z = w.mem z := by first | exact fun _ _ => rfl | exact fun _ q => q.elim) :
    ∃ x', (Tour L c0 κ x' w' ∧ Nx Z 0 ⟨p, s, R, μ, H⟩ w x' w') ∧ x'.p = p' ∧ x'.R = R ∧ x'.s = s ∧ x'.H = H' := by
  have B' := B; have a' := at'
  rw [← upt_self R 0] at B' a'
  exact ⟨_, A.put0 A.reach B' (fun _ _ => rfl) a' c (fun f q => absurd (fr q) f) hist np (fun _ _ => .to (by cases R 0 with
    | prog g => rfl
    | sf C g => exact ⟨g, rfl, fun _ => ⟨rfl, rfl⟩⟩
    | cm C g => exact ⟨g, rfl⟩
    | tk C => rfl
    | co => rfl)) kp ac rp tp ko, rfl, upt_self R 0, rfl, rfl⟩

/-- It has made a step, and is where it was. -/
def St (L : Wl) (c0 : Nat) (κ : Nat → Ans) (Z : Su) (x : Tst) (w w' : Ws) : Prop := ∃ x', (Tour L c0 κ x' w' ∧ Nx Z 0 x w x' w') ∧ x'.p = x.p ∧ x'.H = x.H
/-- It is at `p'` now. -/
def Gon (L : Wl) (c0 : Nat) (κ : Nat → Ans) (Z : Su) (x : Tst) (w : Ws) (P : Pl → Prop) : Prop := ∃ x', (Tour L c0 κ x' w ∧ Nx Z 0 x w x' w) ∧ P x'.p

theorem r0' (ok : L.Ok) : L.rb 0 = 0x10000040 := (ok.rb 0 (by decide)).mp rfl

/-- What a step in a piece of its own leaves alone. -/
theorem Cll.Ok.kpS (o : X.Ok L) (hz : ∀ z, X.D z ∨ X.E z → ¬ Shd z → w'.mem z = w.mem z) : ∀ z, X.Kp z → w'.mem z = w.mem z := fun z h => hz z (.inr h.e) fun q => h.d (o.aps.sh z q)
theorem Cll.koS (hz : ∀ z, X.D z ∨ X.E z → ¬ Shd z → w'.mem z = w.mem z) : ∀ z, X.Ko z → w'.mem z = w.mem z := fun z h => hz z h.e h.s
theorem Rl.Nt.nc {a : What} {g : Gh} {r : Rl} (h : (Rl.prog g).Nt a r) (np : ¬ r.Pr) (X : Cll) : a ≠ .call X := by
  rintro rfl
  cases h with
  | to t => obtain rfl : r = _ := t; exact np trivial
  | «fin» n => exact n trivial
  | enter e | leave e | look e => cases e
/-- What no one writes stays when the thread makes a step in a piece of its own. -/
theorem Cll.Ok.fixS {D E : Nat → Prop} (ok : L.Ok) (o : X.Ok L) (f : (X.k ρ).Fix M) {M' : Nat → UInt8} (hs : ∀ a, a.ok → a ≠ .sk 0 → ∀ y, L.has a y → (D y ∨ E y) ∧ ¬ Shd y) (hz : ∀ z, D z ∨ E z → ¬ Shd z → M' z = M z) : (X.k ρ).Fix M' :=
  o.fixM f fun i h1 h2 y hy => by
    have b := (o.kof (r0' ok) ρ).has (r0' ok) (k := i) (by omega) hy
    have q := hs _ (Sf.lc_ok (by split <;> decide) (by decide) i) (by
      have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact nofun) y b
    exact hz y q.1 q.2

/-! ## The call -/
/-- **The first piece**, words 1278 to 1305. -/
theorem Tour.sP1 (ok : L.Ok) (A : Tour L c0 κ ⟨.p1 X m0 l, s, R, μ, H⟩ w) (o : w.Own κ L 0 w') : St L c0 κ Z ⟨.p1 X m0 l, s, R, μ, H⟩ w w' ∨ ((w.m 0).pc = UInt64.ofNat (X.C.A + 4 * 1306) ∧ Gon L c0 κ Z ⟨.p1 X m0 l, s, R, μ, H⟩ w fun p => p = .look X m0) := by
  obtain ⟨⟨e, oX, hh⟩, S, f⟩ := A.at_
  rcases S.own ok (Aps.o1 oX) A.inv o with ⟨d, -⟩ | ⟨u, S', c, hz⟩
  · right
    refine ⟨by obtain ⟨_, _, _, q, -, e⟩ := d; exact (congrArg _root_.A64proof.A.pc e).trans q.1.1.1, ?_⟩
    obtain ⟨⟨g', B⟩, fr⟩ := S.come d oX.i1 Cll.jc (oX.kok _) (oX.kof (r0' ok) _) f
    have sn : read64 w.mem 0x10000EF0 = 0 := by
      obtain ⟨m', l', g1, ⟨⟨-, em⟩, -⟩, -, e⟩ := d
      rw [show w.mem = lay X.D g1 m'.mem from congrArg _root_.A64proof.A.mem e]
      exact (read64_lay (@Rcx.I2.od ⟨X.D, X.E, True⟩ X.C oX.i2 2 (by decide))).trans ((em.v 41 (by decide)).trans hh.sn)
    exact ⟨_, A.put0 (p' := .look X m0) (u := μ 0) A.reach B (fun _ _ => rfl) ⟨⟨e, oX, hh⟩, ⟨g', upt_eq⟩, fr, sn⟩ (fun _ => .same fun _ _ => rfl) (fun f => absurd trivial f) A.hist (.inr .look) nofun, rfl⟩
  · obtain ⟨x', h, e1, -, -, e2⟩ := A.put1 (Z := Z) (p' := .p1 X m0 l) S'.all ⟨⟨by
      have := S'.mid.1; exact this, oX, hh⟩, S', oX.fixS ok f S.hs hz⟩ (fun _ => c) id A.hist (.inl ⟨rfl, rfl⟩) (oX.kpS hz) (ko := Cll.koS hz)
    exact .inl ⟨x', h, e1, e2⟩

/-- **The program calls the collector.** -/
theorem Tour.sCall (A : Tour L c0 κ ⟨.prog, s, R, μ, H⟩ w) {h : Gh} (hr : R 0 = .prog h) (hp : (s.th 0).pc = .run) (ha : Z.act w 0 = .call X) (oX : X.Ok L) (hh : X.Here (w.m 0)) : Gon L c0 κ Z ⟨.prog, s, R, μ, H⟩ w fun p => p = .p1 X (w.m 0) (w.lg 0) := by
  have f : (X.k (w.m 0).reg).Fix w.mem := Cll.fixr hh.fix
  obtain ⟨x', h, e, -⟩ := A.put1 (Z := Z) (p' := .p1 X (w.m 0) (w.lg 0)) A.all ⟨⟨A.at_.1, oX, hh⟩, by
    show Solo _ _ _ _ _ (μ 0) _ _ _ _; rw [show μ 0 = 0 from A.at_.1]
    exact Solo.start A.all (by decide) hr hp oX.aps oX.code oX.base oX.ent oX.i1 oX.i2 hh.pc hh.sp hh.fx f.tab oX.kk.ok.da0 f.arm, f⟩ (fun _ => .same fun _ _ => rfl) id A.hist (.inr (.call ha)) (tp := fun _ => ⟨fun _ => nofun, fun C g q => by rw [show R 0 = _ from hr] at q; cases q⟩)
  exact ⟨x', h, e⟩

/-! ## The look at the flag -/
/-- Where it is there nobody writes what is only read. -/
theorem Cll.lookFix (oX : X.Ok L) {g : Gh} {q : Stw.Pc} {v : UInt64} (h : (Rl.cm (X.k ρ) g).Is L 0 q m v) : (X.k ρ).Fix m.mem := by
  obtain ⟨-, -, ⟨_, -, -, f, -⟩ | ⟨_, -, -, f, -⟩⟩ := h
  · exact f.resolve_left (by show ¬ (3 = 2); decide)
  · exact f
/-- What the thread does while it looks or waits leaves a byte that is none of those that the piece writes. -/
theorem Sf.mayP_wk {p : Stw.Pc} {k : Nat} (h : k ∈ mayP p) : Cll.Wk k := by
  unfold mayP Sf.may at h; unfold Cll.Wk; split at h
  all_goals first
    | (simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega)
    | (split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;> omega)
theorem All.keepC {K : Sf} {g : Gh} (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) {i : Nat} (hi : i < 16) (hr : R i = .cm K g) (nf : ¬ K.End (s.th i).pc g (w.m i)) (o : w.Own κ L i w') {y : Nat} (ax : ∀ k, k < 26 → Cll.Wk k → k ≠ 16 → ¬ Bw (K.w k) y) : w'.mem y = w.mem y := by
  obtain ⟨z, o, rfl⟩ := o
  have q := A.is i hi; rw [hr] at q
  obtain ⟨k, f, q⟩ := q
  rw [← f.code, ← f.base] at o
  exact (Sf.did_on k hκ q nf o.own).kept y fun n hn => ax n (Sf.mayP_wr (q.fp (i := i) k) hn).1 (Sf.mayP_wk hn) (Sf.mayP16 hn)
theorem Tour.sLook (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (ns : ∀ a, a.ok → ∀ y, L.has a y → ¬ Shd y) (A : Tour L c0 κ ⟨.look X m0, s, R, μ, H⟩ w) (o : w.Own κ L 0 w') (calm : ∀ a, Stw.Calm s 0 a) :
    St L c0 κ Z ⟨.look X m0, s, R, μ, H⟩ w w' ∨ Gon L c0 κ Z ⟨.look X m0, s, R, μ, H⟩ w fun p => (∃ M r, p = .p2 X m0 M r (w.lg 0)) ∨ ∃ M r, p = .p4 X m0 M r (w.lg 0) := by
  obtain ⟨⟨e, oX, hh⟩, ⟨g, hr⟩, fr, sn⟩ := A.at_
  have e : μ 0 = 0 := e
  have hr : R 0 = .cm (X.k m0.reg) g := hr
  have h0 := A.all.is 0 (by decide)
  rw [show (Tst.R ⟨.look X m0, s, R, μ, H⟩) 0 = _ from hr] at h0
  have fx := Cll.lookFix oX h0
  by_cases fi : (X.k m0.reg).End (s.th 0).pc g (w.m 0)
  · right
    obtain ⟨hp, B⟩ := A.all.came (by decide) hr fi
    have n2 := oX.now2 fx sn
    have fr' : X.Fr m0 w.mem := fun n hn _ => fr n hn
    have T : ∀ {p' : Pl}, p'.Is L c0 κ 0 s w (upt R 0 (.prog g)) → p'.Fr → Pl.Tu Z w (.look X m0) H p' H → ∃ x', (Tour L c0 κ x' w ∧ Nx Z 0 ⟨.look X m0, s, R, μ, H⟩ w x' w) ∧ x'.p = p' := fun a f t =>
      ⟨_, A.put0 (u := 0) A.reach B (fun _ _ => rfl) a (fun _ => by show Cnt (μ 0) _ _ _; rw [e]; exact .same fun _ _ => rfl) (fun f => absurd trivial f) A.hist (.inr t) nofun (rp := fun _ q => by subst q; cases t), rfl⟩
    have P2 : ∀ {M r}, r 18 = m0.reg 18 → X.Fr m0 M → (Solo L c0 X.D X.E (UndF X.D X.E κ L.code L.base (X.C.P2 M r (w.lg 0)) (X.C.Q2 M r (w.lg 0)) mk2) 0 0 s w (upt R 0 (.prog g)) ∧ Flow X.D X.E κ L.code L.base (X.C.P2 M r (w.lg 0)) (X.C.Q2 M r (w.lg 0)) mk2) →
        Gon L c0 κ Z ⟨.look X m0, s, R, μ, H⟩ w fun p => (∃ M r, p = .p2 X m0 M r (w.lg 0)) ∨ ∃ M r, p = .p4 X m0 M r (w.lg 0) := fun a b c => by
      obtain ⟨x', h, e⟩ := T (p' := .p2 X m0 _ _ (w.lg 0)) ⟨⟨oX, hh⟩, c, fx, b, a⟩ trivial .wants
      exact ⟨x', h, .inl ⟨_, _, e⟩⟩
    have P4 : ∀ {M r}, r 18 = m0.reg 18 → X.Fr m0 M → Solo L c0 X.D X.E (Und1 X.D X.E κ L.code L.base (X.C.Q3 M r (w.lg 0)) 0) 0 0 s w (upt R 0 (.prog g)) →
        Gon L c0 κ Z ⟨.look X m0, s, R, μ, H⟩ w fun p => (∃ M r, p = .p2 X m0 M r (w.lg 0)) ∨ ∃ M r, p = .p4 X m0 M r (w.lg 0) := fun a b c => by
      obtain ⟨x', h, e⟩ := T (p' := .p4 X m0 _ _ (w.lg 0)) ⟨⟨rfl, oX, hh⟩, c, b, a⟩ trivial .back
      exact ⟨x', h, .inr ⟨_, _, e⟩⟩
    have u18 : ∀ {v : UInt64}, upd (w.m 0).reg 25 v 18 = (w.m 0).reg 18 := ite_eq_right (by decide)
    rcases fi.2 with F | F
    · have r18 := Cll.jc.r18 rfl F
      by_cases h25 : (w.m 0).reg 25 = 0
      · by_cases lt : read64 w.mem (X.C.ea 16) < X.C.lm w.mem
        · exact P4 (u18.trans r18) fr' (B.room (by decide) upt_eq hp F oX.aps oX.code oX.base oX.ent oX.bak oX.i2 oX.i4 Cll.jc n2.thr h25 lt)
        · exact P2 (u18.trans r18) fr' (B.full (by decide) upt_eq hp F oX.aps oX.code oX.base oX.ent oX.bak oX.i2 oX.i4 Cll.jc n2 h25 lt rfl)
      · exact P2 r18 fr' (B.second (by decide) upt_eq hp F oX.aps oX.code oX.base oX.ent oX.i2 Cll.jc n2 h25)
    · have r18 := Cll.jc.r18 rfl F
      have fw : X.Fr m0 (X.C.wM w.mem (m0.reg 24) ((w.m 0).reg 24)) := fun n hn n' => (Rcx.wM_fr oX.i1.loc hn n').trans (fr n hn)
      by_cases lt : X.C.wish w.mem (m0.reg 24) ((w.m 0).reg 24) < (w.m 0).reg 25
      · exact P4 r18 fw (B.room' (by decide) upt_eq hp F oX.aps oX.code oX.base oX.bak oX.i4 Cll.jc lt)
      · exact P2 r18 fw (B.full' (by decide) upt_eq hp F oX.aps oX.code oX.base oX.ent oX.bak oX.i2 oX.i4 Cll.jc n2 lt rfl)
  · left
    have nf : ¬ (R 0).Fin (s.th 0).pc (w.m 0) := by rw [hr]; exact fi
    obtain ⟨r, s', -, t, h, B, pc⟩ := A.all.go ok hκ A.reach (by decide) nf o calm
    have t : (R 0).To r := t
    rw [hr] at t
    obtain ⟨g', rfl⟩ := t
    exact ⟨_, A.put0 (p' := .look X m0) (u := μ 0) h B pc ⟨⟨e, oX, hh⟩, ⟨g', upt_eq⟩, fun n hn => (A.all.keep hκ (by decide) hr fi o (oX.i1.loc.tp n (by omega)) (oX.apk n (by omega) (by omega))).trans (fr n hn),
      (A.all.keep hκ (by decide) hr fi o (by decide) fun i h _ => oX.aps' i h).trans sn⟩ (fun _ => A.all.steady ok hκ (by decide) nf o ns) (fun f => absurd trivial f) A.hist (.inl ⟨rfl, rfl⟩) nofun (fun z h => A.all.keepC hκ (by decide) hr fi o h.k) (ko := fun z h => A.all.keepC hκ (by decide) hr fi o h.k), rfl, rfl⟩
end
end A64proof.Gcr
