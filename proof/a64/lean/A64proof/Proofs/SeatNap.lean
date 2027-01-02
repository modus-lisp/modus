import A64proof.Proofs.SeatWay

/-!
# Another thread that sleeps

A thread `c`, not the first one, makes a blocking call: trap 0x542 publishes its SP, `S`, and says SAFE; then it asks the kernel for something, and stores what that says; then trap 0x543 waits until no one has the flag.  Meanwhile the first thread collects, once or several times, and may be in the middle of a collection when the one trap is over.  Here: what has become of the words of its stack.

* `Nm`: each word from `S` up is what `ρ` makes of the one that the program knows, `ρ` being all the collections so far together; while one is on that is said of memory as it was before.
* `gaveN`: what a collection does to that.  `Nm.turn`, `Nm.go`: and what anything else does that any thread may do.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- On its way into a safe region, and its SP not yet to be relied on. -/
def Ing (p : Stw.Pc) : Prop := p = .sSnap ∨ p = .sPub ∨ p = .sSt
instance (p : Stw.Pc) : Decidable (Ing p) := by unfold Ing; infer_instance

section
variable {L : Wl} {c : Nat} {C : Sf} {m : A64proof.A} {g : Gh} {p : Stw.Pc}

/-- Where a thread can be in the two traps. -/
theorem Sf.At.pcs (h : C.At p g m) : (C.u = 0 → p = .asleep ∨ Ing p) ∧ (C.u = 1 → ¬ Ing p ∧ p ≠ .asleep) ∧ (C.u < 2 → p.quiet true = true → p.st = 2) := by
  obtain ⟨k, rfl, ⟨n, m', h1, h2⟩, -⟩ := h
  have hc := (h2 m'.mem).cut
  have hu := (h2 m'.mem).pc
  rw [← hu]
  exact (by decide : ∀ k ∈ sfCuts, (knd k = 0 → Sf.pl k = .asleep ∨ Ing (Sf.pl k)) ∧ (knd k = 1 → ¬ Ing (Sf.pl k) ∧ Sf.pl k ≠ .asleep) ∧ (knd k < 2 → (Sf.pl k).quiet true = true → (Sf.pl k).st = 2)) k hc
end

/-- **What is asked of a collection by the first thread, for thread `c` that sleeps** and has published `S`; `Rw` are the words that a blocking call may leave in its stack: arguments, and what the kernel said. -/
structure Gb.SeesN (S : UInt64) (c : Nat) (E : Env) (Rw : UInt64 → Prop) (L : Wl) (X0 : Cll) (r : Nat → UInt64) (m1 : A64proof.A) (g : Gb) : Prop where
  /-- its stack is in no space, among no marks, and not among the first words -/
  hs : ∀ y, E.lo ≤ y + 352 → y ≤ E.hi → ¬ g.G.H y ∧ ¬ g.G.In y ∧ ¬ Low y
  /-- its record says that its stack goes on to there, or beyond -/
  top : E.hi ≤ (read64 m1.mem (L.da + 0x13100 + UInt64.ofNat (128 * c) + 120)).toNat
  /-- its stack, and the word with its SP, are not what others may write meanwhile, nor any of the words that are written with the flag -/
  nd : ∀ y, ((S.toNat ≤ y ∧ y < E.hi) ∨ Bw (L.ad (.mi c 1)) y) → ¬ g.D y ∧ (∀ i, i < 10 → ¬ Bw ((g.C X0 r m1).fa (Gb.ac X0 m1) i) y) ∧ ¬ Bw 0x10000EE0 y
  /-- the collector does not write that word either -/
  un : ∀ y, Bw (L.ad (.mi c 1)) y → ∀ m5 ρ q p, SweptS (g.C X0 r m1) (Gb.ac X0 m1) (Gb.m0 X0 r m1) m5 ρ q p → m5.mem y = m1.mem y
  /-- and takes none of those words for an address -/
  raw : ∀ u, Rw u → ∀ N x k, ¬ Isp g.G N u x k

section
variable {L : Wl} {X0 : Cll} {c : Nat} {m0 m1 m5 : A64proof.A} {S : UInt64} {E : Env} {Rw : UInt64 → Prop} {r : Nat → UInt64} {g : Gb} {ρ : UInt64 → UInt64} {q : Nat → Nat} {pp : Nat}

/-- **The words of a stack whose thread has stopped are among the roots**, from the SP that it has published on. -/
theorem nap_oth {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {E' : Env} {va tp : UInt64} {M1 : Nat → UInt8} (R : ReadyS E' G PL AL (callM M1) va tp) (c0 : c ≠ 0) (c16 : c < 16) (da : (useW (callM M1) tp).da = L.da)
    (st : read64 M1 (L.ad (.st c)) ≠ 0 ∧ read64 M1 (L.ad (.st c)) ≠ 3) (sp : read64 M1 (L.ad (.mi c 1)) = S) {top x : Nat} (ht : top ≤ (read64 M1 (L.da + 0x13100 + UInt64.ofNat (128 * c) + 120)).toNat)
    (h1 : S.toNat ≤ x) (h2 : (x - S.toNat) % 8 = 0) (h3 : x + 8 ≤ top) : (othAt G (callM M1) tp).Oth PL AL x := by
  have cm := fun {w} h => kp_rd R (w := w) h
  have cp : (othAt G (callM M1) tp).cpu = 0 := R.cpu
  have Oda : (othAt G (callM M1) tp).da = L.da := da
  clear R
  generalize othAt G (callM M1) tp = O at *
  have w0 : O.rw_ c 360 = L.ad (.st c) := rw_eq Oda c 360 104 (by decide)
  have w1 : O.rw_ c 368 = L.ad (.mi c 1) := rw_eq Oda c 368 112 (by decide)
  have w2 : O.rw_ c 376 = L.da + 0x13100 + UInt64.ofNat (128 * c) + 120 := rw_eq Oda c 376 120 (by decide)
  have r0 : O.r (O.rw_ c 360) = read64 M1 (L.ad (.st c)) := by rw [cm (.r0 c16), w0]
  have act : O.act c := by
    refine ⟨?_, by rw [r0]; exact st.1, by rw [r0]; exact st.2⟩
    unfold Rcx.tok; rw [cp]
    have : ∀ c, c < 16 → c ≠ 0 → (UInt64.ofNat c + 1) <<< (1 : Nat).toUInt64 ≠ 0 + 2 := by decide
    exact this c c16 c0
  refine .inl ⟨c, c16, act, .inl ⟨(x - S.toNat) / 8, ?_, ?_⟩⟩
  · rw [cm (.r1 c16 act), w1, sp]; omega
  · rw [cm (.r2 c16 act), w2]; omega

attribute [local irreducible] Gb.wm
/-- **So each is afterwards what became of it.** -/
theorem nap_word (c0 : c ≠ 0) (c16 : c < 16) (k : g.Kn L X0 r m1) (da : (useW (callM (Gb.wm X0 m1.mem)) X0.C.z.1).da = L.da) (od : X0.C.da = L.da) (st : read64 m1.mem (L.ad (.st c)) ≠ 0 ∧ read64 m1.mem (L.ad (.st c)) ≠ 3) (sp : read64 m1.mem (L.ad (.mi c 1)) = S)
    (s : g.SeesN S c E Rw L X0 r m1) (S' : SweptS (g.C X0 r m1) (Gb.ac X0 m1) (Gb.m0 X0 r m1) m5 ρ q pp) {x : UInt64} (h1 : S.toNat ≤ x.toNat) (h2 : (x.toNat - S.toNat) % 8 = 0) (h3 : x.toNat + 8 ≤ E.hi) (lo : E.lo ≤ S.toNat) (hh : E.hi < 2 ^ 64) :
    read64 m5.mem x = ρ (read64 m1.mem x) := by
  have O := nap_oth k.rd.rs c0 c16 da (by rw [wm_st od c16]; exact st) ((wm_sp od c16).trans sp) (by rw [wm_top od c16]; exact s.top) h1 h2 h3
  have T := s_oth (code := X0.C.code) (base := X0.C.base) (a := X0.a) (t := Gb.tm m1) k.at_ k.rd.rs O
  have e := S'.rt x.toNat T
  rw [UInt64.ofNat_toNat] at e
  refine e.trans (congrArg ρ (rd_bytes (by omega) fun y hy => ?_))
  show callM (Gb.wm X0 m1.mem) y = _
  unfold Bw at hy
  have nl := (s.hs y (by omega) (by omega)).2.2
  have no : ∀ {a : UInt64}, 0x10000000 ≤ a.toNat → a.toNat + 8 ≤ 0x10001000 → ¬ Bw a y := fun h1 h2 b => nl (by unfold Low; unfold Bw at b; omega)
  unfold callM
  rw [wr_out (by decide) (no (by decide) (by decide)), wr_out (by decide) (no (by decide) (by decide)), k.rd.out (s.nd y (.inl ⟨by omega, by omega⟩)).1]
end

/-- **Each word of the stack from `S` on is what `ρ` makes of it.** -/
def Wds (E : Env) (S : UInt64) (ρ : UInt64 → UInt64) (V M : Nat → UInt8) : Prop := ∀ a : UInt64, S.toNat ≤ a.toNat → (a.toNat - S.toNat) % 8 = 0 → a.toNat + 8 ≤ E.hi → read64 M a = ρ (read64 V a)
/-- `ρ` leaves addresses of the stack and of the code alone, and the words of a blocking call. -/
def Fxn (E : Env) (base : Nat) (Rw : UInt64 → Prop) (ρ : UInt64 → UInt64) : Prop := Fxs E base ρ ∧ ∀ u, Rw u → ρ u = u

/-- **Where the words of a sleeping thread's stack are**, `V` being memory as its program knows it. -/
structure Nm (L : Wl) (c : Nat) (E : Env) (Rw : UInt64 → Prop) (S : UInt64) (V : Nat → UInt8) (ρ : UInt64 → UInt64) (x : Tst) (w : Ws) : Prop where
  wd : Wds E S ρ V (bm x.p w.mem)
  /-- it has published its SP -/
  pb : ¬ Ing (x.s.th c).pc → read64 (bm x.p w.mem) (L.ad (.mi c 1)) = S
  /-- and had stopped, when the collection began that is on -/
  co : ∀ X0 m0 r g m1 n l, x.p = .coll X0 m0 r g m1 n l → read64 m1.mem (L.ad (.st c)) ≠ 0 ∧ read64 m1.mem (L.ad (.st c)) ≠ 3
  fx : Fxn E L.base Rw ρ
/-- It is in one of the two traps, or between them. -/
def Nps (c : Nat) (x : Tst) : Prop := (∃ C g, x.R c = .sf C g) ∨ ((∃ g, x.R c = .prog g) ∧ (x.s.th c).pc = .asleep)

section
variable {L : Wl} {c0 : Nat} {κ : Nat → Ans} {c : Nat} {E : Env} {m0 : A64proof.A} {ρ : UInt64 → UInt64} {x y : Tst} {w w' : Ws} {Z : Su} {k : Nat} {S : UInt64} {V V' : Nat → UInt8} {Rw : UInt64 → Prop}

theorem Fxn.id {base : Nat} : Fxn E base Rw id := ⟨.id, fun _ _ => rfl⟩
/-- A thread that the first one has waited for does not run. -/
theorem coll_q (T : Tour L c0 κ y w) (cn : c ≠ 0) {X0 : Cll} {m0' : A64proof.A} {r : Nat → UInt64} {g : Gb} {m1 : A64proof.A} {n : Nat} {l : List KEv} (e : y.p = .coll X0 m0' r g m1 n l) : (y.s.th c).pc.quiet true = true := by
  obtain ⟨p, s, R, μ, H⟩ := y
  have e : p = _ := e
  subst e
  obtain ⟨-, -, -, ⟨hp, -⟩, -⟩ := T.at_
  have hp : (s.th 0).pc = .front := hp
  have fl : s.flag = some 0 := (T.inv.hold 0).1 (by show (s.th 0).pc.holds = true; rw [hp]; rfl)
  exact (T.inv.own c).past (by
    have e : s.ph = .front := by unfold Stw.S.ph; rw [fl]; exact hp
    show s.q c = true
    unfold Stw.S.q; rw [e, fl]; simp [Stw.Pc.passed, Ne.symm cn])
/-- It has the flag. -/
theorem flag_coll (T : Tour L c0 κ y w) (cn : c ≠ 0) {X0 : Cll} {m0' : A64proof.A} {r : Nat → UInt64} {g : Gb} {m1 : A64proof.A} {n : Nat} {l : List KEv} (e : y.p = .coll X0 m0' r g m1 n l) : ¬ (y.s.flag = none ∨ y.s.flag = some c) := by
  obtain ⟨p, s, R, μ, H⟩ := y
  have e : p = _ := e
  subst e
  obtain ⟨-, -, -, ⟨hp, -⟩, -⟩ := T.at_
  have hp : (s.th 0).pc = .front := hp
  have fl : s.flag = some 0 := (T.inv.hold 0).1 (by show (s.th 0).pc.holds = true; rw [hp]; rfl)
  show ¬ (s.flag = none ∨ s.flag = some c)
  rw [fl]; rintro (h | h)
  · cases h
  · exact cn (Option.some.inj h).symm
/-- And its record says so. -/
theorem Nps.st2 (T : Tour L c0 κ x w) (cn : c ≠ 0) (c16 : c < 16) (h : Nps c x) (q : (x.s.th c).pc.quiet true = true) : read64 w.mem (L.ad (.st c)) = 2 := by
  have i := T.all.is c c16
  have ot := T.rest.ot c c16 cn
  have e : (x.s.th c).pc.st = 2 := by
    rcases h with ⟨C, g, hr⟩ | ⟨-, e⟩
    · rw [hr] at i ot
      exact (Sf.At.pcs i.2.2.2.1).2.2 (show C.u < 2 from ot) q
    · rw [e]; rfl
  exact (i.st c16).trans (by rw [e]; rfl)

/-- **What a collection by the first thread has made of a sleeping thread's words** when it gives the flag back. -/
theorem gaveN (cn : c ≠ 0) (c16 : c < 16) (ok : L.Ok) (lo : E.lo ≤ S.toNat) (hh : E.hi < 2 ^ 64) {X0 : Cll} (ob : X0.C.base = L.base) {r : Nat → UInt64} {g : Gb} {m1 m m5 : A64proof.A} (kn : g.Kn L X0 r m1) (da : (useW (callM (Gb.wm X0 m1.mem)) X0.C.z.1).da = L.da) (od : X0.C.da = L.da)
    (s : g.SeesN S c E Rw L X0 r m1) (d : (g.C X0 r m1).Back (Gb.ac X0 m1) (Gb.m0 X0 r m1) m m5) {M : Nat → UInt8} (hM : ∀ y, ¬ g.D y → M y = m.mem y) (st : read64 m1.mem (L.ad (.st c)) ≠ 0 ∧ read64 m1.mem (L.ad (.st c)) ≠ 3)
    (sp : read64 m1.mem (L.ad (.mi c 1)) = S) (wd : Wds E S ρ V m1.mem) (fx : Fxn E L.base Rw ρ) : ∃ ρ', (Wds E S ρ' V M ∧ read64 M (L.ad (.mi c 1)) = S) ∧ Fxn E L.base Rw ρ' := by
  obtain ⟨ρ2, q, p, S'⟩ := d.sw
  have bk : ∀ y, ((S.toNat ≤ y ∧ y < E.hi) ∨ Bw (L.ad (.mi c 1)) y) → M y = m5.mem y := fun y h => by
    obtain ⟨n, a, b⟩ := s.nd y h
    exact (hM y n).trans (d.gv.mem y a b).symm
  have f2 : ∀ u, ((E.lo ≤ u.toNat ∧ u.toNat ≤ E.hi) ∨ ∃ b, u.toNat = L.base + 4 * b) → ρ2 u = u := fun u hu => by
    refine S'.mv.non _ (no_ptr kn.rd.rs.ok s.hs (hu.imp id fun ⟨b, e⟩ => ?_))
    have b4 := kn.rd.coll.base4
    have e1 := ob
    omega
  refine ⟨ρ2 ∘ ρ, ⟨fun a h1 h2 h3 => ?_, ?_⟩, fx.1.comp f2, fun u hu => ?_⟩
  · refine (rd_bytes (by omega) fun y hy => bk y (.inl (by unfold Bw at hy; omega))).trans ((nap_word cn c16 kn da od st sp s S' h1 h2 h3 lo hh).trans ?_)
    rw [wd a h1 h2 h3]; rfl
  · rw [← sp]
    exact rd_bytes (ok.ln (.mi c 1) (show c < 16 ∧ 1 < 2 from ⟨c16, by decide⟩)) fun y hy => (bk y (.inr hy)).trans (s.un y hy _ _ _ _ S')
  · show ρ2 (ρ u) = u
    rw [fx.2 u hu]; exact S'.mv.non _ (s.raw u hu _)

/-- **The same memory, another view of it**: `y` is how things stand after `x`, thread `k` having gone from one thing to the next, without a step. -/
theorem Nm.turn (ok : L.Ok) (cn : c ≠ 0) (c16 : c < 16) (lo : E.lo ≤ S.toNat) (hh : E.hi < 2 ^ 64) (A : Nm L c E Rw S V ρ x w) (hr : Nps c x) (Tx : Tour L c0 κ x w) (Ty : Tour L c0 κ y w) (n : Nx Z k x w y w)
    (s : ∀ X0 m0 r g m1 n l, x.p = .coll X0 m0 r g m1 n l → g.SeesN S c E Rw L X0 r m1) : ∃ ρ', Nm L c E Rw S V ρ' y w := by
  by_cases hk : k = c
  · subst hk
    have ep : y.p = x.p := n.p.elim And.left fun h => absurd h.1 cn
    suffices key : Ing (x.s.th k).pc → Ing (y.s.th k).pc from ⟨ρ, by rw [ep]; exact A.wd, fun h => by rw [ep]; exact A.pb fun h' => h (key h'), by rw [ep]; exact A.co, A.fx⟩
    intro h'
    -- its record says the same
    have i := Tx.all.is k c16
    have j := Ty.all.is k c16
    have e : UInt64.ofNat (y.s.th k).pc.st = UInt64.ofNat (x.s.th k).pc.st := (j.st c16).symm.trans (i.st c16)
    have ex : (x.s.th k).pc.st = 3 := by rcases h' with h | h | h <;> rw [h] <;> rfl
    rw [ex] at e
    have ny : (y.s.th k).pc ≠ .asleep := fun q => by rw [q] at e; exact absurd e (by decide)
    have nt := n.nt (.inl cn)
    have ot := n.ot cn
    rcases hr with ⟨C, g, hr⟩ | ⟨-, q⟩
    · rw [hr] at i nt ot
      have u0 : C.u = 0 := by
        have : C.u < 2 := by have := Tx.rest.ot k c16 cn; rw [hr] at this; exact this
        have := (Sf.At.pcs i.2.2.2.1).2.1
        by_cases u : C.u = 1
        · exact absurd h' (this u).1
        · omega
      generalize hq : y.R k = ry at nt j ot
      cases nt with
      | to t =>
        obtain ⟨g', rfl, -⟩ := t
        exact ((Sf.At.pcs j.2.2.2.1).1 u0).resolve_left ny
      | «fin» _ => rw [((ot.2 id).1 trivial).2.2]; exact h'
    · rw [q] at h'; exact absurd h' (by decide)
  · have pc := n.pc c (Ne.symm hk)
    rcases n.p with ⟨ep, -⟩ | ⟨k0, tu⟩
    · exact ⟨ρ, by rw [ep]; exact A.wd, by rw [ep, pc]; exact A.pb, by rw [ep]; exact A.co, A.fx⟩
    have hR : y.R c = x.R c := by obtain ⟨r, e⟩ := n.R; rw [e]; exact upt_ne (Ne.symm hk)
    have hr' : Nps c y := by unfold Nps; rw [hR, pc]; exact hr
    have pl : x.p.Fr → y.p.Fr → ∃ ρ', Nm L c E Rw S V ρ' y w := fun h1 h2 => by
      have a := A.wd; have b := A.pb
      rw [bm_fr h1] at a b
      exact ⟨ρ, by rw [bm_fr h2]; exact a, by rw [bm_fr h2, pc]; exact b, fun _ _ _ _ _ _ _ e => by rw [e] at h2; exact h2.elim, A.fx⟩
    obtain ⟨px, sx, Rx, μx, Hx⟩ := x
    obtain ⟨py, sy, Ry, μy, Hy⟩ := y
    have tu : px.Tu Z w Hx py Hy := tu
    cases tu with
    | @coll X0 m0' r n H =>
      refine ⟨ρ, A.wd, by show ¬ Ing (sy.th c).pc → _; rw [show (sy.th c).pc = (sx.th c).pc from pc]; exact A.pb, fun _ _ _ _ _ _ _ e => ?_, A.fx⟩
      have q := hr'.st2 Ty cn c16 (coll_q Ty cn e)
      cases e
      have q : read64 (w.m 0).mem (L.ad (.st c)) = 2 := q
      rw [q]; decide
    | @give X0 m0' r g1 m1 n l m m5 H h =>
      have st := A.co _ _ _ _ _ _ _ rfl
      have ne : ¬ Ing (sx.th c).pc := fun e => by
        have := coll_q Tx cn rfl
        rw [show (Tst.s ⟨_, sx, Rx, μx, Hx⟩ : Stw.S) = sx from rfl] at this
        rcases e with e | e | e <;> rw [e] at this <;> cases this
      have sp := A.pb ne
      obtain ⟨⟨-, oX, -⟩, ⟨rd, at_, jn⟩, -⟩ := Tx.at_
      obtain ⟨-, d, -⟩ := Ty.at_
      have da : (useW (callM (Gb.wm X0 m1.mem)) X0.C.z.1).da = L.da := (Gb.jn_da jn).trans oX.da
      obtain ⟨ρ', ⟨a, b⟩, f⟩ := gaveN cn c16 ok lo hh oX.base ⟨rd, at_⟩ da oX.da (s _ _ _ _ _ _ _ rfl) d.back h st sp A.wd A.fx
      exact ⟨ρ', a, fun _ => b, nofun, f⟩
    | _ => exact pl trivial trivial

/-- But where it publishes its SP a trap leaves the word with it alone. -/
theorem All.keep15 {c0 : Nat} {s : Stw.S} {R : Nat → Rl} (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (c16 : c < 16) {C : Sf} {g : Gh} (hr : R c = .sf C g) (nf : ¬ C.Out (s.th c).pc g (w.m c)) (o : w.Own κ L c w') (e : (s.th c).pc ≠ .sPub) :
    read64 w'.mem (L.ad (.mi c 1)) = read64 w.mem (L.ad (.mi c 1)) := by
  obtain ⟨z, o, rfl⟩ := o
  have q := A.is c c16; rw [hr] at q
  obtain ⟨-, k, f, q, -⟩ := q
  rw [← f.code, ← f.base] at o
  have d := Sf.did_own k hκ q nf o.own
  rw [← f.w_sp]
  exact d.kept.rd k (by decide) fun l hl => by
    have := (Sf.may_wr (q.fp (i := c)) hl).1
    exact ⟨this, by rintro rfl; exact e (Sf.may15 hl)⟩
/-- **When its state becomes SAFE, its SP is in its record.** -/
theorem sleeps (hκ : ∀ j M, (κ j).put M = M) (Tx : Tour L c0 κ x w) (c16 : c < 16) {C : Sf} {g : Gh} (hr : x.R c = .sf C g) (nf : ¬ C.Out (x.s.th c).pc g (w.m c)) (o : w.Own κ L c w') (h : Ing (x.s.th c).pc)
    (st : read64 w'.mem (L.ad (.st c)) = 2) : read64 w'.mem (L.ad (.mi c 1)) = C.sp := by
  obtain ⟨z, o, rfl⟩ := o
  have q := Tx.all.is c c16; rw [hr] at q
  obtain ⟨-, k, f, q, -⟩ := q
  rw [← f.code, ← f.base] at o
  have d := Sf.did_own k hκ q nf o.own
  have st : read64 z.1.1.mem (C.w 25) = 2 := by rw [f.w_st]; exact st
  show read64 z.1.1.mem _ = _
  rw [← f.w_sp]
  have n15 : (x.s.th c).pc ≠ .sPub → read64 z.1.1.mem (C.w 15) = read64 w.mem (C.w 15) := fun e => d.kept.rd k (by decide) fun l hl => by
    have := (Sf.may_wr (q.fp (i := c)) hl).1
    exact ⟨this, by rintro rfl; exact e (Sf.may15 hl)⟩
  generalize (x.s.th c).pc = p at *
  rcases d.to with ⟨b, -, a, -⟩ | ⟨p', g', mv, a, -⟩
  · have := a.st.symm.trans st
    rcases h with h | h | h <;> subst h <;> exact absurd this (by decide)
  · have := a.st.symm.trans st
    rcases h with h | h | h <;> subst h <;> cases mv <;> first
      | exact absurd this (by decide)
      | (rename_i h; exact (n15 nofun).trans h.1)

/-- **A step**, of thread `k`, whichever; `V` becomes `V'`. -/
theorem Nm.go (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (cn : c ≠ 0) (c16 : c < 16) (lo : E.lo ≤ S.toNat) (hh : E.hi < 2 ^ 64) (A : Nm L c E Rw S V ρ x w) (hr : Nps c x) (Tx : Tour L c0 κ x w) (Ty : Tour L c0 κ y w') (n : Nx Z k x w y w') (ep : y.p = x.p) (ow : w.Own κ L k w')
    (aq : Asks L c0 Z x w k w') (s : ∀ X0 m0 r g m1 n l, x.p = .coll X0 m0 r g m1 n l → g.SeesN S c E Rw L X0 r m1)
    -- in a trap it writes no word of its stack from there up, and the program's view stays
    (tr : ∀ C g, x.R c = .sf C g → C.sp = S ∧ ∀ z, S.toNat ≤ z → z < E.hi → C.Kp z) (vt : (k ≠ c ∨ ∃ C g, x.R c = .sf C g) → V' = V)
    -- between them it may store words of the blocking call, while no collection is on
    (sl : k = c → (∃ g, x.R c = .prog g) → ∀ a : UInt64, S.toNat ≤ a.toNat → (a.toNat - S.toNat) % 8 = 0 → a.toNat + 8 ≤ E.hi →
      (∀ z, Bw a z → w'.mem z = w.mem z ∧ V' z = V z) ∨ (x.p.Fr ∧ read64 w'.mem a = read64 V' a ∧ Rw (read64 V' a)))
    -- and the others write neither those words nor the one with its SP, but for the collector
    (oth : k ≠ c → x.p.Fr → ∀ z, ((S.toNat ≤ z ∧ z < E.hi) ∨ Bw (L.ad (.mi c 1)) z) → w'.mem z = w.mem z) : ∃ ρ', Nm L c E Rw S V' ρ' y w' := by
  have lm := ok.ln (.mi c 1) (show c < 16 ∧ 1 < 2 from ⟨c16, by decide⟩)
  have nb : ¬ x.p.Fr → ∀ M M', bm x.p M = bm x.p M' := fun hf M M' => by
    generalize x.p = px at hf
    cases px <;> first | rfl | exact absurd trivial hf
  by_cases hk : k = c
  · subst hk
    rcases hr with ⟨C, g, hr⟩ | ⟨⟨g, hr⟩, hp⟩
    · -- in a trap
      obtain rfl := vt (.inr ⟨C, g, hr⟩)
      obtain ⟨es, kp⟩ := tr C g hr
      have nt := n.nt (.inl cn)
      have ot := n.ot cn
      rw [hr] at nt ot
      by_cases hp : (y.R k).Pr
      · have e := ((ot.2 id).1 hp).1
        subst e
        exact A.turn ok cn c16 lo hh (.inl ⟨C, g, hr⟩) Tx Ty n s
      have nf := (ot.2 id).2 hp
      have kb : ∀ z, S.toNat ≤ z → z < E.hi → w'.mem z = w.mem z := fun z h1 h2 => Tx.all.keepSf hκ c16 hr nf ow (kp z h1 h2)
      refine ⟨ρ, ?_, fun h => ?_, by rw [ep]; exact A.co, A.fx⟩
      · rw [ep]
        by_cases hf : x.p.Fr
        · have a := A.wd
          rw [bm_fr hf] at a ⊢
          exact fun u h1 h2 h3 => (rd_bytes (by omega) fun z hz => kb z (by unfold Bw at hz; omega) (by unfold Bw at hz; omega)).trans (a u h1 h2 h3)
        · rw [nb hf w'.mem w.mem]; exact A.wd
      · rw [ep]
        by_cases hx : Ing (x.s.th k).pc
        · -- it has just said SAFE
          have hf : x.p.Fr := by
            generalize hq : x.p = px
            cases px <;> first | trivial | skip
            have := coll_q Tx cn hq
            rcases hx with e | e | e <;> rw [e] at this <;> cases this
          rw [bm_fr hf, ← es]
          refine sleeps hκ Tx c16 hr nf ow hx ?_
          have j := Ty.all.is k c16
          refine (j.st c16).trans ?_
          obtain ⟨g', hq⟩ : ∃ g', y.R k = .sf C g' := by
            generalize y.R k = ry at nt hp
            cases nt with
            | to t => obtain ⟨g', e, -⟩ := t; exact ⟨g', e⟩
            | «fin» _ => exact absurd trivial hp
          rw [hq] at j
          have i := Tx.all.is k c16; rw [hr] at i
          have u0 : C.u = 0 := by
            have : C.u < 2 := by have := Tx.rest.ot k c16 cn; rw [hr] at this; exact this
            by_cases u : C.u = 1
            · exact absurd hx ((Sf.At.pcs i.2.2.2.1).2.1 u).1
            · omega
          rw [((Sf.At.pcs j.2.2.2.1).1 u0).resolve_right h]; rfl
        · have b := A.pb hx
          by_cases hf : x.p.Fr
          · rw [bm_fr hf] at b ⊢
            exact (Tx.all.keep15 hκ c16 hr nf ow fun e => hx (.inr (.inl e))).trans b
          · rw [nb hf w'.mem w.mem]; exact b
    · -- between them
      have nt := n.nt (.inl cn)
      have ot := n.ot cn
      rw [hr] at nt ot
      by_cases hp' : (y.R k).Pr
      case neg =>
        have e := (ot.1 trivial).2 hp'
        subst e
        have hv : ∀ a : UInt64, S.toNat ≤ a.toNat → (a.toNat - S.toNat) % 8 = 0 → a.toNat + 8 ≤ E.hi → read64 V' a = read64 V a ∨ (x.p.Fr ∧ read64 w'.mem a = read64 V' a ∧ Rw (read64 V' a)) := fun a h1 h2 h3 =>
          (sl rfl ⟨g, hr⟩ a h1 h2 h3).imp (fun q => rd_bytes (by omega) fun z hz => (q z hz).2) id
        have A' : Nm L k E Rw S V' ρ x w' := ⟨fun a h1 h2 h3 => by
          rcases hv a h1 h2 h3 with q | ⟨hf, q1, q2⟩
          · rw [q]; exact A.wd a h1 h2 h3
          · rw [bm_fr hf, q1, A.fx.2 _ q2], A.pb, A.co, A.fx⟩
        exact A'.turn ok cn c16 lo hh (.inr ⟨⟨g, hr⟩, hp⟩) Tx Ty n s
      obtain ⟨ha, pc⟩ := (ot.1 trivial).1 hp'
      obtain ⟨P, -, -⟩ := aq.on (fun h => absurd h cn) g hr ha
      refine ⟨ρ, fun a h1 h2 h3 => ?_, fun h => ?_, by rw [ep]; exact A.co, A.fx⟩
      · rw [ep]
        rcases sl rfl ⟨g, hr⟩ a h1 h2 h3 with q | ⟨hf, q1, q2⟩
        · rw [show read64 V' a = read64 V a from rd_bytes (by omega) fun z hz => (q z hz).2]
          by_cases hf : x.p.Fr
          · have b := A.wd a h1 h2 h3
            rw [bm_fr hf] at b ⊢
            exact (rd_bytes (by omega) fun z hz => (q z hz).1).trans b
          · rw [nb hf w'.mem w.mem]; exact A.wd a h1 h2 h3
        · rw [bm_fr hf, q1, A.fx.2 _ q2]
      · have b := A.pb (by rw [← pc]; exact h)
        rw [ep]
        by_cases hf : x.p.Fr
        · rw [bm_fr hf] at b ⊢
          exact (P.rd (a := .mi k 1) ok (show k < 16 ∧ 1 < 2 from ⟨c16, by decide⟩) nofun).trans b
        · rw [nb hf w'.mem w.mem]; exact b
  · obtain rfl := vt (.inl hk)
    have pc := n.pc c (Ne.symm hk)
    refine ⟨ρ, ?_, ?_, by rw [ep]; exact A.co, A.fx⟩
    · rw [ep]
      by_cases hf : x.p.Fr
      · have a := A.wd
        rw [bm_fr hf] at a ⊢
        exact fun u h1 h2 h3 => (rd_bytes (by omega) fun z hz => oth hk hf z (.inl (by unfold Bw at hz; omega))).trans (a u h1 h2 h3)
      · rw [nb hf w'.mem w.mem]; exact A.wd
    · rw [ep, pc]
      intro h
      have b := A.pb h
      by_cases hf : x.p.Fr
      · rw [bm_fr hf] at b ⊢
        exact (rd_bytes lm fun z hz => oth hk hf z (.inr hz)).trans b
      · rw [nb hf w'.mem w.mem]; exact b

theorem Wds.congrV (h : Wds E S ρ V m) (e : ∀ z, S.toNat ≤ z → z < E.hi → V' z = V z) (hh : E.hi < 2 ^ 64) : Wds E S ρ V' m := fun a h1 h2 h3 => by
  rw [h a h1 h2 h3]; exact congrArg ρ (rd_bytes (by omega) fun z hz => e z (by unfold Bw at hz; omega) (by unfold Bw at hz; omega)).symm
end

/-! ## The words that templates read -/

/-- The bytes of memory that templates read, and the handlers'. -/
def Vsb (E : Env) (z : Nat) : Prop := ∃ x : UInt64, (Cfg x ∨ Hw E.fs x) ∧ x.toNat = z
/-- **What is asked of a collection for those**: that the collector does not write them, nor others meanwhile, and that they are none of the words that are written with the flag. -/
structure Gb.SeesV (E : Env) (L : Wl) (X0 : Cll) (r : Nat → UInt64) (m1 : A64proof.A) (g : Gb) : Prop where
  nd : ∀ y, Vsb E y → ¬ g.D y ∧ (∀ i, i < 10 → ¬ Bw ((g.C X0 r m1).fa (Gb.ac X0 m1) i) y) ∧ ¬ Bw 0x10000EE0 y
  un : ∀ y, Vsb E y → ∀ m5 ρ q p, SweptS (g.C X0 r m1) (Gb.ac X0 m1) (Gb.m0 X0 r m1) m5 ρ q p → m5.mem y = m1.mem y
/-- They are as `M0` has them; while a collection is on that is said of memory as it was before. -/
def Nvb (E : Env) (M0 : Nat → UInt8) (x : Tst) (w : Ws) : Prop := ∀ z, Vsb E z → bm x.p w.mem z = M0 z

section
variable {L : Wl} {c0 : Nat} {κ : Nat → Ans} {c : Nat} {E : Env} {x y : Tst} {w w' : Ws} {Z : Su} {k : Nat} {M0 : Nat → UInt8} {C : Sf} {g : Gh}
theorem Nvb.turn (A : Nvb E M0 x w) (Ty : Tour L c0 κ y w) (n : Nx Z k x w y w) (s : ∀ X0 m0 r g m1 n l, x.p = .coll X0 m0 r g m1 n l → g.SeesV E L X0 r m1) : Nvb E M0 y w := by
  rcases n.p with ⟨ep, -⟩ | ⟨-, tu⟩
  · intro z hz; rw [ep]; exact A z hz
  have pl : x.p.Fr → y.p.Fr → Nvb E M0 y w := fun h1 h2 z hz => by
    have := A z hz
    rw [bm_fr h1] at this; rw [bm_fr h2]; exact this
  obtain ⟨px, sx, Rx, μx, Hx⟩ := x
  obtain ⟨py, sy, Ry, μy, Hy⟩ := y
  have tu : px.Tu Z w Hx py Hy := tu
  cases tu with
  | coll => exact A
  | @give X0 m0' r g1 m1 n l m m5 H h =>
    intro z hz
    have q := s _ _ _ _ _ _ _ rfl
    obtain ⟨a, b, c'⟩ := q.nd z hz
    obtain ⟨-, d, -⟩ := Ty.at_
    obtain ⟨ρ2, q2, p, S'⟩ := d.back.sw
    exact (h z a).trans ((d.back.gv.mem z b c').symm.trans ((q.un z hz _ _ _ _ S').trans (A z hz)))
  | _ => exact pl trivial trivial
/-- In a trap it writes none of them. -/
theorem Nvb.go (hκ : ∀ j M, (κ j).put M = M) (cn : c ≠ 0) (c16 : c < 16) (A : Nvb E M0 x w) (Tx : Tour L c0 κ x w) (n : Nx Z k x w y w') (ep : y.p = x.p) (ow : w.Own κ L k w') (hr : x.R c = .sf C g) (kp : ∀ z, Vsb E z → C.Kp z)
    (oth : k ≠ c → x.p.Fr → ∀ z, Vsb E z → w'.mem z = w.mem z) : Nvb E M0 y w' := by
  intro z hz
  have a := A z hz
  rw [ep]
  by_cases hf : x.p.Fr
  · rw [bm_fr hf] at a ⊢
    refine Eq.trans ?_ a
    by_cases hk : k = c
    · subst hk
      have ot := n.ot cn
      rw [hr] at ot
      by_cases hp : (y.R k).Pr
      · rw [((ot.2 id).1 hp).1]
      · exact Tx.all.keepSf hκ c16 hr ((ot.2 id).2 hp) ow (kp z hz)
    · exact oth hk hf z hz
  · refine Eq.trans ?_ a
    generalize x.p = px at hf
    cases px <;> first | rfl | exact absurd trivial hf
end

/-! ## In a trap, and at its end -/

/-- **Thread `c` is in the trap `C`**, `V` being memory as its program knew it when it went in, and `M0` memory as it was. -/
structure Ntr (L : Wl) (c : Nat) (E : Env) (Rw : UInt64 → Prop) (C : Sf) (V M0 : Nat → UInt8) (x : Tst) (w : Ws) : Prop where
  r : ∃ g, x.R c = .sf C g
  nm : ∃ ρ, Nm L c E Rw C.sp V ρ x w
  vb : C.u = 1 → Nvb E M0 x w
/-- **It is at its end**, and in its program again. -/
structure Nhm (L : Wl) (c : Nat) (E : Env) (Rw : UInt64 → Prop) (C : Sf) (V M0 : Nat → UInt8) (x : Tst) (w : Ws) : Prop where
  r : ∃ g, x.R c = .prog g
  pc : (x.s.th c).pc = if C.u = 0 then .asleep else .run
  te : TrEnd C (w.m c)
  nm : ∃ ρ, Nm L c E Rw C.sp V ρ x w
  vb : C.u = 1 → Nvb E M0 x w
theorem Sf.Out.trEnd {C : Sf} {p : Stw.Pc} {g : Gh} {m : A64proof.A} (o : C.Out p g m) (u : C.u < 2) : TrEnd C m := by
  obtain ⟨o1, o2, o3, -, o5, o6, -⟩ := o.regs (by omega)
  rw [ite_eq_right (show C.u ≠ 2 by omega)] at o6
  exact ⟨o1, o2, o3, o5, o6⟩
theorem TrAt.nend {C : Sf} {out : Bool} {m : A64proof.A} (s : TrAt C out m) : ¬ TrEnd C m := fun o => by
  obtain ⟨g', s', st⟩ := s.st
  have u := s.u
  have q := o.1
  rw [st.pc, u] at q
  cases out <;> exact absurd (pc_ne q (by decide) (by decide)) (by decide)

section
variable {L : Wl} {c0 : Nat} {κ : Nat → Ans} {c : Nat} {E : Env} {x y : Tst} {w w' : Ws} {Z : Su} {k : Nat} {V M0 : Nat → UInt8} {C : Sf} {g : Gh} {Rw : UInt64 → Prop}
/-- From a trap it goes on in it, or to its end. -/
theorem Nx.sfR (cn : c ≠ 0) (c16 : c < 16) (Tx : Tour L c0 κ x w) (n : Nx Z k x w y w') (hr : x.R c = .sf C g) :
    (∃ g, y.R c = .sf C g) ∨ ((∃ g, y.R c = .prog g) ∧ (y.s.th c).pc = (if C.u = 0 then .asleep else .run) ∧ TrEnd C (w'.m c)) := by
  by_cases hk : k = c
  · subst hk
    have u2 : C.u < 2 := by have := Tx.rest.ot k c16 cn; rw [hr] at this; exact this
    have nt := n.nt (.inl cn)
    have ot := n.ot cn
    rw [hr] at nt ot
    generalize y.R k = ry at nt ot
    cases nt with
    | to t => obtain ⟨g', rfl, -⟩ := t; exact .inl ⟨g', rfl⟩
    | «fin» _ =>
      obtain ⟨e, o, p⟩ := (ot.2 id).1 trivial
      have o : C.Out _ g _ := o
      exact .inr ⟨⟨_, rfl⟩, p.trans (o.at_ (by omega)), by rw [e]; exact o.trEnd u2⟩
  · obtain ⟨r, e⟩ := n.R
    exact .inl ⟨g, by rw [e, upt_ne (Ne.symm hk)]; exact hr⟩
/-- **Without a step.** -/
theorem Ntr.turn (ok : L.Ok) (cn : c ≠ 0) (c16 : c < 16) (lo : E.lo ≤ C.sp.toNat) (hh : E.hi < 2 ^ 64) (A : Ntr L c E Rw C V M0 x w) (Tx : Tour L c0 κ x w) (Ty : Tour L c0 κ y w) (n : Nx Z k x w y w)
    (s : ∀ X0 m0 r g m1 n l, x.p = .coll X0 m0 r g m1 n l → g.SeesN C.sp c E Rw L X0 r m1 ∧ (C.u = 1 → g.SeesV E L X0 r m1)) : Ntr L c E Rw C V M0 y w ∨ Nhm L c E Rw C V M0 y w := by
  obtain ⟨⟨g, hr⟩, ⟨ρ, nm⟩, vb⟩ := A
  have nm' := nm.turn ok cn c16 lo hh (.inl ⟨C, g, hr⟩) Tx Ty n fun _ _ _ _ _ _ _ e => (s _ _ _ _ _ _ _ e).1
  have vb' := fun u => (vb u).turn Ty n fun _ _ _ _ _ _ _ e => (s _ _ _ _ _ _ _ e).2 u
  exact (n.sfR cn c16 Tx hr).imp (fun r => ⟨r, nm', vb'⟩) fun ⟨r, pc, te⟩ => ⟨r, pc, te, nm', vb'⟩
/-- **With one**, of whichever thread. -/
theorem Ntr.go (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (cn : c ≠ 0) (c16 : c < 16) (lo : E.lo ≤ C.sp.toNat) (hh : E.hi < 2 ^ 64) (A : Ntr L c E Rw C V M0 x w) (Tx : Tour L c0 κ x w) (Ty : Tour L c0 κ y w') (n : Nx Z k x w y w') (ep : y.p = x.p) (ow : w.Own κ L k w') (aq : Asks L c0 Z x w k w')
    (s : ∀ X0 m0 r g m1 n l, x.p = .coll X0 m0 r g m1 n l → g.SeesN C.sp c E Rw L X0 r m1) (kp : ∀ z, ((C.sp.toNat ≤ z ∧ z < E.hi) ∨ Vsb E z) → C.Kp z)
    (oth : k ≠ c → x.p.Fr → ∀ z, ((C.sp.toNat ≤ z ∧ z < E.hi) ∨ Bw (L.ad (.mi c 1)) z ∨ (C.u = 1 ∧ Vsb E z)) → w'.mem z = w.mem z) : Ntr L c E Rw C V M0 y w' ∨ Nhm L c E Rw C V M0 y w' := by
  obtain ⟨⟨g, hr⟩, ⟨ρ, nm⟩, vb⟩ := A
  have nm' := nm.go (V' := V) ok hκ cn c16 lo hh (.inl ⟨C, g, hr⟩) Tx Ty n ep ow aq s (fun C' g' e => by rw [hr] at e; cases e; exact ⟨rfl, fun z h1 h2 => kp z (.inl ⟨h1, h2⟩)⟩) (fun _ => rfl)
    (fun _ ⟨g', e⟩ => by rw [hr] at e; cases e) fun h f z hz => oth h f z (hz.imp id .inl)
  have vb' := fun u => (vb u).go hκ cn c16 Tx n ep ow hr (fun z hz => kp z (.inr hz)) fun h f z hz => oth h f z (.inr (.inr ⟨u, hz⟩))
  exact (n.sfR cn c16 Tx hr).imp (fun r => ⟨r, nm', vb'⟩) fun ⟨r, pc, te⟩ => ⟨r, pc, te, nm', vb'⟩
/-- **It goes in**, and makes no step at that. -/
theorem Ntr.enter {out : Bool} {S : UInt64} {h : Gh} {w1 : Ws} (ok : L.Ok) (cn : c ≠ 0) (c16 : c < 16) (lo : E.lo ≤ C.sp.toNat) (hh : E.hi < 2 ^ 64) (hr : y.R c = .prog h) (ha : Z.act w c = goW C out) (aq : Asks L c0 Z y w c w1) (Ty : Tour L c0 κ y w) (Tx : Tour L c0 κ x w') (n : Nx Z c y w x w')
    (nm : (y.s.th c).pc = .asleep → ∃ ρ, Nm L c E Rw S V ρ y w) (sm : out = true → C.sp = S) (ag : out = false → ∀ z, C.sp.toNat ≤ z → z < E.hi → w.mem z = V z) : w' = w ∧ Ntr L c E Rw C V w.mem x w := by
  have nt := n.nt (.inl cn)
  have ot := n.ot cn
  rw [hr, ha] at nt ot
  have np : ¬ (x.R c).Pr := fun p => by have := ((ot.1 trivial).1 p).1; cases out <;> cases this
  have e : w' = w := (ot.1 trivial).2 np
  subst e
  have R : ∃ g, x.R c = .sf C g := by
    generalize x.R c = r' at nt np
    cases out <;> cases nt with
    | to t => obtain rfl : r' = _ := t; exact absurd trivial np
    | «fin» n => exact absurd trivial n
    | enter e => first | (cases e; exact ⟨_, rfl⟩) | cases e
    | leave e => first | (cases e; exact ⟨_, rfl⟩) | cases e
    | look e => cases e
  have ep : x.p = y.p := n.p.elim And.left fun h => absurd h.1 cn
  refine ⟨rfl, R, ?_, fun u => ?_⟩
  · cases out with
    | false =>
      obtain ⟨run, -, -, -, u, -⟩ := aq.enter (fun q => absurd q cn) h C hr ha
      have fr := run_fr Ty cn run
      have fx : x.p.Fr := by rw [ep]; exact fr
      have i := Ty.all.is c c16
      have j := Tx.all.is c c16
      have e : UInt64.ofNat (x.s.th c).pc.st = UInt64.ofNat (y.s.th c).pc.st := (j.st c16).symm.trans (i.st c16)
      obtain ⟨g, hq⟩ := R
      rw [hq] at j
      have ng : Ing (x.s.th c).pc := ((Sf.At.pcs j.2.2.2.1).1 u).resolve_left fun q => by rw [q, run] at e; exact absurd e (by decide)
      refine ⟨id, ?_, fun q => absurd ng q, fun _ _ _ _ _ _ _ e => by rw [e] at fx; exact fx.elim, .id⟩
      rw [bm_fr fx]
      exact fun a h1 h2 h3 => rd_bytes (by omega) fun z hz => ag rfl z (by unfold Bw at hz; omega) (by unfold Bw at hz; omega)
    | true =>
      obtain ⟨sl, fl, -, -, u, -⟩ := aq.leave (fun q => absurd q cn) h C hr ha
      obtain ⟨ρ, nm⟩ := nm sl
      rw [← sm rfl] at nm
      refine nm.turn ok cn c16 lo hh (.inr ⟨⟨h, hr⟩, sl⟩) Ty Tx n fun _ _ _ _ _ _ _ e => ?_
      exact absurd fl (flag_coll Ty cn e)
  · cases out with
    | false => obtain ⟨-, -, -, -, u', -⟩ := aq.enter (fun q => absurd q cn) h C hr ha; omega
    | true =>
      obtain ⟨-, fl, -⟩ := aq.leave (fun q => absurd q cn) h C hr ha
      have fx : x.p.Fr := by
        rw [ep]
        generalize hq : y.p = py
        cases py <;> first | trivial | exact absurd fl (flag_coll Ty cn hq)
      intro z _; rw [bm_fr fx]
end

section
variable {E : Env} {C : Sf} {m m1 m2 : A64proof.A} {D : Nat → Prop} {gs : Nat → UInt8} {l : List KEv} {ρ : UInt64 → UInt64}
/-- **What trap 0x543 did** when the words have moved: from `m`, of which the machine `m1` that is there differs in memory only, to `m2`. -/
theorem didM (he : E.Ok) (s : TrAt C true m1) (hm : m1 = m.lay D gs) (o : TrEnd C m2) (at_ : ∃ b i, m.pc.toNat = b + 4 * i ∧ b + 4 * (i + (trapT true).length) < 2 ^ 64) (lo : E.lo ≤ m.sp.toNat) (al : (E.hi - m.sp.toNat) % 8 = 0)
    (wd : Wds E m.sp ρ m.mem m2.mem) (f26 : ρ (m.reg 26) = m.reg 26) (f29 : ρ (m.reg 29) = m.reg 29) (v : ∀ x, Cfg x ∨ Hw E.fs x → m2.mem x.toNat = m.mem x.toNat) :
    ({ gcT m2 ρ with tr := False, tm := True } : Gc).DidM E m l m2 (⟨clkCall false, m2.mem⟩ :: l) := by
  obtain ⟨g', s', st⟩ := s.st
  have u : C.u = 1 := s.u
  obtain ⟨o1, o2, o3, o5, o6⟩ := o
  have hr : m1.reg = m.reg := by rw [hm]; rfl
  have hs : m1.sp = m.sp := by rw [hm]; rfl
  have ht : (m1.tp, m1.q) = (m.tp, m.q) := by rw [hm]; rfl
  have hp : m1.pc = m.pc := by rw [hm]; rfl
  have sp : C.sp = m.sp := st.sp.symm.trans hs
  have tq := (o2.trans st.fx.symm).trans ht
  have hhi := he.hi
  have rg : ∀ i ∈ [18, 26, 28, 29], m2.reg i = m.reg i := fun i hi => by
    have q := (by decide : ∀ i ∈ [18, 26, 28, 29], i ∈ [1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30] ∧ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30]) i hi
    rw [o5 i q.1, ← hr]; exact (st.reg i q.2).symm
  refine ⟨?_, ⟨congrArg Prod.fst tq, congrArg Prod.snd tq⟩, fun i hi => ?_, ?_, o3.trans sp, fun x hx => ?_, _, rfl, fun _ _ => rfl⟩
  · obtain ⟨b, i, e1, e2⟩ := at_
    have p1 := congrArg UInt64.toNat (hp.symm.trans st.pc)
    have p2 := congrArg UInt64.toNat o1
    rw [UInt64.toNat_ofNat'] at p1 p2
    have l2 : (trapT true).length = 202 := by decide +kernel
    have e : (Sf.ends C.u).headD 0 = 302 := by rw [u]; rfl
    rw [e] at p2; rw [l2] at e2 ⊢
    rw [ite_eq_left rfl] at p1; omega
  · show _ = if i = 18 ∨ i = 28 then m.reg i else if i = 24 then m2.reg 24 else if i = 25 then m2.reg 25 else ρ (m.reg i)
    rcases hi with rfl | ⟨h1, h2⟩ | rfl | rfl
    · rw [ite_eq_left (.inl rfl)]; exact rg 18 (by decide)
    · rw [ite_eq_right (by omega)]
      by_cases c2 : i = 24
      · subst c2; rfl
      by_cases c3 : i = 25
      · subst c3; rfl
      obtain rfl : i = 26 := by omega
      rw [ite_eq_right c2, ite_eq_right c3, f26]; exact rg 26 (by decide)
    · rw [ite_eq_left (.inr rfl)]; exact rg 28 (by decide)
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), f29]; exact rg 29 (by decide)
  · show _ = ρ (m.reg 26)
    rw [o6, f26, ← hr]; exact (st.reg 26 (by decide)).symm
  · rcases hx with hx | hx | hx
    · have hx : m.sp.toNat ≤ x.toNat ∧ x.toNat < E.hi := hx
      rw [Gc.mach_in (by omega) hx.2]
      show m2.mem x.toNat = stkM ρ m.sp.toNat E.hi m.mem x.toNat
      unfold stkM
      generalize hc : m.sp.toNat + 8 * ((x.toNat - m.sp.toNat) / 8) = a
      have oc : (UInt64.ofNat a).toNat = a := on (by omega)
      rw [ite_eq_left ⟨hx.1, by omega⟩]
      have b2 : ((UInt64.ofNat a).toNat - m.sp.toNat) % 8 = 0 := by rw [oc, ← hc, Nat.add_sub_cancel_left]; exact Nat.mul_mod_right 8 _
      have b8 : (UInt64.ofNat a).toNat + 8 ≤ 2 ^ 64 := by omega
      have b4 : Bw (UInt64.ofNat a) x.toNat := by unfold Bw; omega
      rw [← wd (UInt64.ofNat a) (by omega) b2 (by omega)]
      exact word_byte (a := UInt64.ofNat a) b8 b4
    · exact (Gc.mach_O (g := { gcT m2 ρ with tr := False, tm := True }) hx).symm
    · rw [Gc.mach_T he (he.fixT hx)]
      exact v x hx
end
end A64proof.Gcr
