import A64proof.Proofs.TourOwn

/-!
# A whole run: the flag, the collection, and the way back

The first thread's steps from the second piece on: `sP2`, `sFlag`, `sColl`, `sGive`, `sP3`, `sP4`; and in the program, `sProg` and `sPiece`.
* `Amid.nowz`: `Amid.now` for a call with the TPIDR_EL0 and the vector registers of the call that was made.
* `Gb.jn`: what `Rcx.Jn` asks of the collection as if called now follows from where the thread is.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc
section
variable {L : Wl} {c0 : Nat} {κ : Nat → Ans} {x : Tst} {w w' : Ws} {s s' : Stw.S} {R : Nat → Rl} {e u : UInt64} {μ : Nat → UInt64} {r : Rl} {Z : Su} {X : Cll} {m0 m1 m m5 : A64proof.A} {H H' : List Ev} {p p' : Pl} {l : List KEv} {ρ : Nat → UInt64} {M : Nat → UInt8} {g : Gb} {n : Nat}

/-! ## The second piece -/
/-- **The second piece**, at whose end it has counted itself and is to take the flag. -/
theorem Tour.sP2 (ok : L.Ok) (A : Tour L c0 κ ⟨.p2 X m0 M ρ l, s, R, μ, H⟩ w) (o : w.Own κ L 0 w') (calm : ∀ a, Stw.Calm s 0 a) :
    St L c0 κ Z ⟨.p2 X m0 M ρ l, s, R, μ, H⟩ w w' ∨ Gon L c0 κ Z ⟨.p2 X m0 M ρ l, s, R, μ, H⟩ w fun p => p = .flag X m0 ρ := by
  obtain ⟨⟨oX, hh⟩, ⟨S, W⟩, f, fr, r18⟩ := A.at_
  rcases S.own ok (Aps.oF oX W) A.inv o with ⟨d, e⟩ | ⟨u, S', c, hz⟩
  · right
    have e : μ 0 = 1 := e
    obtain ⟨⟨s', e1, B⟩, me, k⟩ := S.take (T := X.t ρ) d oX.i2 Cll.jt (oX.tok ρ) (oX.tof (r0' ok) ρ) (Cll.fixt f)
    refine ⟨_, A.put0 (p' := .flag X m0 ρ) (u := μ 0) (A.reach.step 0 .collect (fun _ => calm _) e1) B (fun j hj => next_ne e1 hj) ⟨⟨e, oX, hh⟩, upt_eq, fun n hn n' => ?_, me, r18⟩ (fun _ => .same fun _ _ => rfl) (fun f => absurd trivial f) A.hist (.inr .flag) nofun, rfl⟩
    refine (k _ (oX.i1.loc.tp n (by omega)) (fun i hi => ?_) (oX.eD (by omega) (by omega))).trans (fr n hn n')
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact oX.i1.loc.apn (i := n) (j := 28) (by omega) (by decide) (by omega)
    · exact oX.i1.loc.apn (i := n) (j := 29) (by omega) (by decide) (by omega)
  · obtain ⟨x', h, e1, -, -, e2⟩ := A.put1 (Z := Z) (p' := .p2 X m0 M ρ l) S'.all ⟨⟨oX, hh⟩, ⟨S', W⟩, oX.fixS ok f S.hs hz, fr, r18⟩ (fun _ => c) id A.hist (.inl ⟨rfl, rfl⟩) (oX.kpS hz) (ko := Cll.koS hz)
    exact .inl ⟨x', h, e1, e2⟩

/-! ## The flag -/
/-- What the thread does while it takes the flag and waits leaves a word that is none of the piece's. -/
theorem All.keepT {T : Tk} (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (hi : i < 16) (hr : R i = .tk T) (np : (s.th i).pc ≠ .scan 0) (o : w.Own κ L i w') {x : UInt64} (lx : x.toNat + 8 ≤ 2 ^ 64) (ax : ∀ k, k < 40 → Ap x (T.w k)) :
    read64 w'.mem x = read64 w.mem x := by
  obtain ⟨y, o, rfl⟩ := o
  have q := A.is i hi; rw [hr] at q
  obtain ⟨k, f, q⟩ := q
  rw [← f.code, ← f.base] at o
  have K := (Tk.did_own k hκ q np o).kept
  exact rd_bytes lx fun y hy => K y fun k hk b => (ax k (Tk.may_wr f.me hi hk).1).not hy b
theorem Tk.may_wk {T : Tk} {p : Stw.Pc} {k : Nat} (h : k ∈ T.may p) : k < 10 ∨ 15 ≤ k := by
  unfold may at h; split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    have q : j ≠ 4 ∧ j ≠ 10 ∧ j ≠ 11 ∧ j ≠ 12 ∧ j ≠ 13 := by
      unfold Pk.may at hj; split at hj <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hj <;> omega
    unfold Tk.g; split <;> omega
/-- The same of a byte. -/
theorem All.keepF {T : Tk} (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (hi : i < 16) (hr : R i = .tk T) (np : (s.th i).pc ≠ .scan 0) (o : w.Own κ L i w') {y : Nat} (ax : ∀ k, k < 40 → (k < 10 ∨ 15 ≤ k) → ¬ Bw (T.w k) y) : w'.mem y = w.mem y := by
  obtain ⟨z, o, rfl⟩ := o
  have q := A.is i hi; rw [hr] at q
  obtain ⟨k, f, q⟩ := q
  rw [← f.code, ← f.base] at o
  exact (Tk.did_own k hκ q np o).kept y fun k hk => ax k (Tk.may_wr f.me hi hk).1 (Tk.may_wk hk)
/-- And it writes no other thread's state. -/
theorem Tk.may_me {T : Tk} {p : Stw.Pc} {k : Nat} (h : k ∈ T.may p) : k < 24 ∨ k = 24 + T.me := by
  unfold may at h; split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    unfold Tk.g; split <;> omega
theorem All.keepFm {T : Tk} (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (hi : i < 16) (hr : R i = .tk T) (np : (s.th i).pc ≠ .scan 0) (o : w.Own κ L i w') {y : Nat} (ax : ∀ k, (k < 24 ∨ k = 24 + T.me) → (k < 10 ∨ 15 ≤ k) → ¬ Bw (T.w k) y) : w'.mem y = w.mem y := by
  obtain ⟨z, o, rfl⟩ := o
  have q := A.is i hi; rw [hr] at q
  obtain ⟨k, f, q⟩ := q
  rw [← f.code, ← f.base] at o
  exact (Tk.did_own k hκ q np o).kept y fun k hk => ax k (Tk.may_me hk) (Tk.may_wk hk)
theorem Sf.may_wk {p : Stw.Pc} {k : Nat} (h : k ∈ Sf.may p) : Cll.Wk k := by
  unfold Sf.may at h; unfold Cll.Wk; split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;> omega
/-- And while it gives it back, a byte. -/
theorem All.keepB {K : Sf} {g : Gh} (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (hi : i < 16) (hr : R i = .sf K g) (nf : ¬ K.Out (s.th i).pc g (w.m i)) (o : w.Own κ L i w') {y : Nat} (ax : ∀ k, k < 26 → Cll.Wk k → ¬ Bw (K.w k) y) : w'.mem y = w.mem y := by
  obtain ⟨z, o, rfl⟩ := o
  have q := A.is i hi; rw [hr] at q
  obtain ⟨-, k, f, q, -⟩ := q
  rw [← f.code, ← f.base] at o
  exact (Sf.did_own k hκ q nf o.own).kept y fun n hn => ax n (Sf.may_wr (q.fp (i := i)) hn).1 (Sf.may_wk hn)
theorem Sf.may16 {p : Stw.Pc} {k : Nat} (h : k ∈ may p) : k ≠ 16 := by rintro rfl; unfold may at h; revert h; split <;> decide
/-- And in a trap. -/
theorem All.keepSf {K : Sf} {g : Gh} (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (hi : i < 16) (hr : R i = .sf K g) (nf : ¬ K.Out (s.th i).pc g (w.m i)) (o : w.Own κ L i w') {y : Nat} (ax : K.Kp y) : w'.mem y = w.mem y := by
  obtain ⟨z, o, rfl⟩ := o
  have q := A.is i hi; rw [hr] at q
  obtain ⟨-, k, f, q, -⟩ := q
  rw [← f.code, ← f.base] at o
  exact (Sf.did_own k hκ q nf o.own).kept y fun n hn => ax n (Sf.may_wr (q.fp (i := i)) hn).1 (Sf.may_wk hn) (Sf.may16 hn)
/-- Where it has waited for all, the words that no one writes are what the piece takes them for. -/
theorem Tk.At.fix0 {T : Tk} {v : UInt64} (h : T.At (.scan 0) v m) : T.Fix m.mem := by
  rcases h with ⟨c, j, e, t, -, f, -⟩ | q
  · exact f
  · have := q.places; simp at this

section
variable {i : Nat} {T : Tk} {F : Sf}
variable {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {a t : UInt64} {code : List UInt32} {base : Nat} {z : Fx}
/-- **The collection begins** (`Amid.now`), TPIDR_EL0 and the vector registers being `z`; the call finds memory as it is, but for what others may write. -/
theorem Amid.nowz (D U : Nat → Prop) (em : ∀ y, ¬ D y → m.mem y = w.mem y) (hc : CollAtS code base a) (h : AtGc E base a (callM m.mem) (T.K0 24) m.tp (callNow a T.sp T.K0 m)) (r : ReadyS E G PL AL (callM m.mem) (T.K0 24) m.tp)
    (ft : (nowC E G PL AL t T code base a m).Fits) (aw : (nowC E G PL AL t T code base a m).Aw D U PL AL) (oe : @Rcx.Oe ⟨D, U, True⟩ (nowC E G PL AL t T code base a m))
    (os : ∀ k, k < 31 → k ≠ 5 → ∀ j : Nat, j < 8 → ¬ D ((nowC E G PL AL t T code base a m).sa (acW (callM m.mem) m.tp) k + j.toUInt64).toNat)
    (o5 : ∀ y, Bw ((nowC E G PL AL t T code base a m).sa (acW (callM m.mem) m.tp) 5) y → D y)
    (oF : @Ow ⟨D, U, True⟩ ((nowC E G PL AL t T code base a m).fa (acW (callM m.mem) m.tp)) 51) (u : @Rcx.Um ⟨D, U, True⟩ (nowC E G PL AL t T code base a m) (acW (callM m.mem) m.tp))
    (A : All L c0 s w R) (I : Stw.Inv 16 true s) (hi : i < 16) (hr : R i = .tk T) (hp : (s.th i).pc = .scan 0) (hD : ∀ y, D y → T.D y)
    (fl : ∀ y, Bw (L.ad (.sh 0)) y → U y) (st : ∀ y, Bw (L.ad (.st i)) y → U y) (rest : ∀ j, j < 16 → j ≠ i → AtRest L D U j (R j) (s.th j).pc)
    (J : (nowC E G PL AL t T code base a m).Jn T F) (S : (nowC E G PL AL t T code base a m).Since t w.mem) :
    ∃ b, Amid L c0 κ D U (@Rcx.AtEnd ⟨D, U, True⟩ ((nowC E G PL AL t T code base a m).am D) (acW (callM m.mem) m.tp) (w.lg i)) b i s w (upt R i .co) := by
  have Q := stops_of h r (code := code) (t := t)
  refine Amid.ready D U hc h r ft aw oe os oF u A I hi hr hp hD fl st rest J ?_
  refine All.now em A I hi hr hp J Q rfl (fun k hk => ?_) S o5 (@Rcx.Oe.w ⟨D, U, True⟩ _ oe) os
  rw [callNow_fr hk]
  congr 1
  refine Eq.trans ?_ (ea_fr hk).symm
  rw [show UInt64.ofNat (rcxS E G PL AL (callNow a T.sp T.K0 m) (callM m.mem) code base a t).sp = T.sp from J.sp.symm]; rfl
end

theorem tm_eq (h : Tmw M) : read64 M 0x1000FF00 = (read64 M 0x1000FF00 >>> (1 : Nat).toUInt64) <<< (1 : Nat).toUInt64 := by
  obtain ⟨t, e⟩ := h
  rw [e]
  apply UInt64.toNat.inj
  have o : ((1 : Nat).toUInt64).toNat % 64 = 1 := rfl
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, o, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- The frame of the collection as if called now is the frame that is there. -/
theorem Gb.sp_ (o : X.Ok L) : (g.C X ρ m).sp = X.C.sp := by
  show (UInt64.ofNat X.C.sp + 304).toNat - 304 = _
  have := o.hi; have := o.top
  rw [show UInt64.ofNat X.C.sp + 304 = UInt64.ofNat X.C.sp + UInt64.ofNat 304 from rfl, upp (by rw [o.spn]; omega), o.spn]; omega
theorem Gb.z_ : (g.C X ρ m).z = X.C.z := rfl
theorem Gb.ea_ (o : X.Ok L) {n : Nat} (h : n < 30) : (g.C X ρ m).ea n = X.C.ea n := by
  by_cases c : n < 28
  · rw [ea_fr c, ea_fr c, Gb.sp_ o]
  · obtain rfl | rfl : n = 28 ∨ n = 29 := by omega
    · show UInt64.ofNat (g.C X ρ m).sp + 16 = UInt64.ofNat X.C.sp + 16; rw [Gb.sp_ o]
    · rfl
/-- **The pieces and the collection speak of the same.** -/
theorem Gb.jn (o : X.Ok L) (f : (X.t ρ).Fix m.mem) (e : read64 (Gb.wm X m.mem) 0x10000DA8 = read64 m.mem 0x10000DA8) (Q : Stops (g.C X ρ m) (Gb.m0 X ρ m) (Gb.tm m) (Gb.ac X m) M) : (g.C X ρ m).Jn (X.t ρ) (X.f ρ) := by
  have da : read64 (callM (Gb.wm X m.mem)) 0x10000DA8 = (g.C X ρ m).da := by
    rcases Q.who with ⟨-, z⟩ | ⟨-, b, -⟩
    · exact absurd z Q.tab
    · exact b
  have da : X.C.da = (g.C X ρ m).da := (f.tab.symm.trans ((callM_rd (x := 0x10000DA8) (by decide) (by unfold Ap; decide) (by unfold Ap; decide)).trans e).symm).trans da
  have eA : Rcx.A (g.C X ρ m) = X.C.A := o.a
  refine ⟨rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_⟩
  · show X.C.A + 4 * 1158 = _; rw [eA]
  · show UInt64.ofNat X.C.sp = _; rw [Gb.sp_ o]
  · show X.C.rb = _; rw [Q.first]; exact o.rb
  · show (X.t ρ).K0 18 = (Gb.m0 X ρ m).reg 18; exact (callNow_k (by decide)).symm
  · show X.C.A + 4 * 3080 = _; rw [eA]
  · show UInt64.ofNat X.C.sp = _; rw [Gb.sp_ o]
  · show X.C.da + 0x13000 = (g.C X ρ m).da + 0x13000; rw [da]

/-- Region 0's count is what it was at the call. -/
theorem Stops.r60 {C : Rcx} {mv : A64proof.A} {t ac : UInt64} {N : Nat → UInt8} (Q : Stops C mv t ac N) : C.r 0x10000060 = read64 mv.mem 0x10000060 := by
  have r0 : C.ea 34 = 0x10000060 := by show C.rb + 32 = _; rw [Q.first]; rfl
  have q := (Q.kM.rd (Q.loc.tp 34 (by decide)) fun j hj => Q.ea 34 (by decide) (by decide) j hj).trans (Q.em.v 34 (by decide))
  have e : C.ev mv t 34 = read64 mv.mem (C.ea 34) := rfl
  rw [e, r0] at q; exact q

/-- **The flag and the waits**; and when it has waited for all, the collection begins. -/
theorem Tour.sFlag (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (ns : ∀ a, a.ok → ∀ y, L.has a y → ¬ Shd y) (A : Tour L c0 κ ⟨.flag X m0 ρ, s, R, μ, H⟩ w) (o : w.Own κ L 0 w') (f : Asks L c0 Z ⟨.flag X m0 ρ, s, R, μ, H⟩ w 0 w') :
    St L c0 κ Z ⟨.flag X m0 ρ, s, R, μ, H⟩ w w' ∨ Gon L c0 κ Z ⟨.flag X m0 ρ, s, R, μ, H⟩ w fun p => ∃ n, p = .coll X m0 ρ (Z.gb w) (w.m 0) n (w.lg 0) := by
  obtain ⟨⟨e, oX, hh⟩, hr, fr, me, r18⟩ := A.at_
  have e : μ 0 = 1 := e
  have hr : R 0 = .tk (X.t ρ) := hr
  by_cases hp : (s.th 0).pc = .scan 0
  · right
    obtain ⟨rd, rest, bd⟩ := f.gb X m0 ρ rfl rfl hp
    have h0 := A.all.is 0 (by decide)
    rw [show (Tst.R ⟨.flag X m0 ρ, s, R, μ, H⟩) 0 = _ from hr, show ((Tst.s ⟨.flag X m0 ρ, s, R, μ, H⟩).th 0).pc = _ from hp] at h0
    have fx : (X.t ρ).Fix (w.m 0).mem := h0.2.2.fix0
    have oe := @Rcx.Oe.w ⟨(Z.gb w).D, (Z.gb w).U, True⟩ _ rd.oe
    have fa : ∀ n, n < 28 → read64 (Gb.wm X w.mem) (frA (UInt64.ofNat X.C.sp) n) = read64 w.mem (X.C.ea n) := fun n hn => by
      have q := rd.rd8 (M := w.mem) (oe n (by omega))
      rw [Gb.ea_ oX (by omega)] at q
      rw [← q, ea_fr hn]; rfl
    have rf : ∀ n, n < 28 → n ≠ 16 → (Gb.m0 X ρ (w.m 0)).rs (frO.getD n 0) = m0.rs (frO.getD n 0) := fun n hn n' => by
      exact (callNow_fr hn).trans ((fa n hn).trans (fr n hn n'))
    have rg : ∀ {n k}, n < 28 → n ≠ 16 → frO.getD n 0 = k → k ≠ 31 → read64 (Gb.wm X w.mem) (frA (UInt64.ofNat X.C.sp) n) = m0.reg k := fun {n k} hn n' q hk => by
      have := fr n hn n'
      rw [q] at this
      refine ((fa n hn).trans this).trans ?_
      unfold _root_.A64proof.A.rs; rw [ite_eq_right hk]
    have h : AtGc (Z.gb w).E X.C.base X.a (callM (Gb.wm X (w.m 0).mem)) (ρ 24) X.C.z.1 (Gb.m0 X ρ (w.m 0)) :=
      callNow_at (m := Gb.mz X (w.m 0)) (K0 := (X.t ρ).K0) ((rg (by decide) (by decide) rfl (by decide)).trans hh.r28) (r18.trans hh.r18) rd.low rd.top rd.cfg rd.al (by
        obtain ⟨b, q⟩ := hh.r30
        exact ⟨b, (congrArg UInt64.toNat (rg (n := 26) (by decide) (by decide) rfl (by decide))).trans q⟩) rd.r25
    have Q : Stops ((Z.gb w).C X ρ (w.m 0)) (Gb.m0 X ρ (w.m 0)) (Gb.tm (w.m 0)) (Gb.ac X (w.m 0)) _ := stops_of h rd.rs (code := X.C.code) (t := Gb.tm (w.m 0))
    have J : ((Z.gb w).C X ρ (w.m 0)).Jn (X.t ρ) (X.f ρ) := Gb.jn oX fx (rd.rd8 (oe 40 (by decide))) Q
    have T : Tally μ w.mem := A.tal trivial
    have S : ((Z.gb w).C X ρ (w.m 0)).Since (Gb.tm (w.m 0)) w.mem := ⟨by rw [Gb.ea_ oX (by decide)]; exact me, All.lone A.inv (by decide) hp T e fun j hj n q => A.rest.z j hj n (.inr q), tm_eq T.t⟩
    obtain ⟨b, Am⟩ := Amid.nowz (κ := κ) (Z.gb w).D (Z.gb w).U (m := Gb.mz X (w.m 0)) (fun _ n => rd.out n) rd.coll h rd.rs rd.ft rd.aw rd.oe rd.os rd.o5 rd.oF rd.um A.all A.inv (by decide) hr hp rd.hD rd.fl rd.st rest J S
    obtain ⟨s', h', Am', a1, a2, a3⟩ := Amid.front 16 0 A.reach Am bd hp rfl
    have cn : read64 w.mem 0x10000060 = UInt64.ofNat (2 * (c0 + s.count)) := A.all.cnt fun i hi q => by
      by_cases n : i = 0
      · subst n; rw [show (Tst.R ⟨.flag X m0 ρ, s, R, μ, H⟩) 0 = _ from hr] at q; cases q
      · have := A.rest.ot i hi n; rw [q] at this; exact this
    have hn : ((Z.gb w).C X ρ (w.m 0)).r 0x10000060 = UInt64.ofNat (2 * (c0 + s.count)) := Q.r60.trans ((callM_rd (by decide) (by unfold Ap; decide) (by unfold Ap; decide)).trans ((rd.rd8 fun j hj => by
      have q := oe 34 (by decide) j hj
      rwa [show ((Z.gb w).C X ρ (w.m 0)).ea 34 = 0x10000060 by show Rcx.rb _ + 32 = _; rw [Q.first]; rfl] at q).trans cn))
    exact ⟨_, A.put0 (p' := .coll X m0 ρ (Z.gb w) (w.m 0) s.count (w.lg 0)) (u := μ 0) h' Am'.all a3 ⟨⟨e, oX, ⟨hh.sp.symm, (callNow_k (by decide)).trans r18, rf⟩⟩, ⟨rd, h, J⟩, hn, ⟨a1, a2⟩, b, Am'⟩ (fun _ => .same fun _ _ => rfl) (fun _ => False.elim) A.hist (.inr (.coll h0.2.2)) nofun, _, rfl⟩
  · left
    have nf : ¬ (R 0).Fin (s.th 0).pc (w.m 0) := by rw [hr]; exact hp
    obtain ⟨r, s', -, t, h, B, pc⟩ := A.all.go ok hκ A.reach (by decide) nf o f.calm
    have t : (R 0).To r := t
    rw [hr] at t
    obtain rfl : r = _ := t
    have kp : ∀ n, n < 30 → n ≠ 28 → read64 w'.mem (X.C.ea n) = read64 w.mem (X.C.ea n) := fun n hn n' => A.all.keepT hκ (by decide) hr hp o (oX.i1.loc.tp n (by omega)) (oX.apt n hn n')
    exact ⟨_, A.put0 (p' := .flag X m0 ρ) (u := μ 0) h B pc ⟨⟨e, oX, hh⟩, upt_eq, fun n hn n' => (kp n (by omega) (by omega)).trans (fr n hn n'), (kp 29 (by decide) (by decide)).trans me, r18⟩
      (fun _ => A.all.steady ok hκ (by decide) nf o ns) (fun f => absurd trivial f) A.hist (.inl ⟨rfl, rfl⟩) nofun (fun z h => A.all.keepF hκ (by decide) hr hp o h.t) (ko := fun z h => A.all.keepFm hκ (by decide) hr hp o fun k hk => h.t k (by have hk : k < 24 ∨ k = 24 + 0 := hk; omega)), rfl, rfl⟩

/-! ## The collection -/
/-- **The collection**; at its end the flag is to be given back. -/
theorem Tour.sColl (ok : L.Ok) (A : Tour L c0 κ ⟨.coll X m0 ρ g m1 n l, s, R, μ, H⟩ w) (o : w.Own κ L 0 w') :
    St L c0 κ Z ⟨.coll X m0 ρ g m1 n l, s, R, μ, H⟩ w w' ∨ Gon L c0 κ Z ⟨.coll X m0 ρ g m1 n l, s, R, μ, H⟩ w fun p => ∃ m m5, p = .give X m0 ρ g m1 m m5 := by
  obtain ⟨⟨e, oX, sm⟩, ⟨rd, h, J⟩, hn, ⟨hp, hs⟩, b, Am⟩ := A.at_
  have e : μ 0 = 1 := e
  have hp : (s.th 0).pc = .front := hp
  rcases Am.own ok o with d | ⟨b', -, Am'⟩
  · right
    obtain ⟨⟨one, tm⟩, m, m5, bk, x, rg, h, B⟩ := Amid.back g.D g.U ok rd.coll h rd.rs rd.ft rd.oe rd.oF Am hp d J (oX.fok ρ) (oX.fof ρ) hn hs
    have T : Tally μ w.mem := ⟨by rw [one, msum_one 16 fun j hj n => A.rest.z j hj n (.inr (quiet A.inv hp n))]; exact e.symm, tm⟩
    refine ⟨_, A.put0 (p' := .give X m0 ρ g m1 m m5) (u := μ 0) A.reach B (fun _ _ => rfl) ⟨⟨e, oX⟩, ⟨sm, bk, fun y _ n _ => x y n⟩, ⟨_, upt_eq, rfl, rfl⟩, fun n hn => ?_⟩ (fun f => f.elim) (fun _ _ => by rw [upm_self]; exact T) A.hist (.inr (.give x)) nofun, _, _, rfl⟩
    have ln := oX.i1.loc.tp n (by omega)
    refine rd_bytes ln fun y hy => x y (Cll.nD ln (fun j hj => ?_) y hy)
    have := @Rcx.Oe.w ⟨g.D, g.U, True⟩ _ rd.oe n (by omega) j hj
    rwa [Gb.ea_ oX (by omega)] at this
  · obtain ⟨x', h, e1, -, -, e2⟩ := A.put1 (Z := Z) (p' := .coll X m0 ρ g m1 n l) (u := μ 0) Am'.all ⟨⟨e, oX, sm⟩, ⟨rd, h, J⟩, hn, ⟨hp, hs⟩, b', Am'⟩ (fun f => f.elim) id A.hist (.inl ⟨rfl, rfl⟩)
    exact .inl ⟨x', h, e1, e2⟩

/-! ## The way back -/
/-- Any `Tk` will do. -/
def Cll.tt (X : Cll) : Tk := ⟨X.C.code, X.C.base, X.C.A + 4 * 1158, X.C.z, X.C.da, X.C.rb, X.C.cb, UInt64.ofNat X.C.sp, 0, fun i => if i = 17 then X.C.rb else X.C.x18⟩
theorem Cll.jf : X.C.Jn X.tt (X.f ρ) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- **It gives the flag back.** -/
theorem Tour.sGive (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (ns : ∀ a, a.ok → ∀ y, L.has a y → ¬ Shd y) (A : Tour L c0 κ ⟨.give X m0 ρ g m1 m m5, s, R, μ, H⟩ w) (o : w.Own κ L 0 w') (calm : ∀ a, Stw.Calm s 0 a) :
    St L c0 κ Z ⟨.give X m0 ρ g m1 m m5, s, R, μ, H⟩ w w' ∨ Gon L c0 κ Z ⟨.give X m0 ρ g m1 m m5, s, R, μ, H⟩ w fun p => p = .p3 X m0 ρ g m1 m m5 w.mem (w.lg 0) := by
  obtain ⟨⟨e, oX⟩, d, ⟨h, hr, ha, hb⟩, fr⟩ := A.at_
  have e : μ 0 = 1 := e
  have hr : R 0 = .sf (X.f m.reg) h := hr
  by_cases fi : (X.f m.reg).Out (s.th 0).pc h (w.m 0)
  · right
    obtain ⟨S, W⟩ := A.all.home (κ := κ) (F := X.f ρ) (by decide) hr fi Cll.jf oX.aps oX.code oX.base oX.o3 ⟨ha, hb⟩
    exact ⟨_, A.put0 (p' := .p3 X m0 ρ g m1 m m5 w.mem (w.lg 0)) (u := 1) A.reach S.all (fun _ _ => rfl) ⟨oX, d, ⟨S, W⟩, fr⟩ (fun _ => by show Cnt (μ 0) _ _ _; rw [e]; exact .same fun _ _ => rfl) (fun f => absurd trivial f) A.hist (.inr .out) nofun, rfl⟩
  · left
    have nf : ¬ (R 0).Fin (s.th 0).pc (w.m 0) := by rw [hr]; exact fi
    obtain ⟨r, s', -, t, h', B, pc⟩ := A.all.go ok hκ A.reach (by decide) nf o calm
    have t : (R 0).To r := t
    rw [hr] at t
    obtain ⟨g', rfl, q⟩ := t
    obtain ⟨q1, q2⟩ := q rfl
    exact ⟨_, A.put0 (p' := .give X m0 ρ g m1 m m5) (u := μ 0) h' B pc ⟨⟨e, oX⟩, ⟨d.same, d.back, fun y n1 n2 n3 => (A.all.keepB hκ (by decide) hr fi o n3).trans (d.mem y n1 n2 n3)⟩, ⟨g', upt_eq, q1.trans ha, q2.trans hb⟩,
      fun n hn => (A.all.keepS hκ (by decide) hr fi o (oX.i1.loc.tp n (by omega)) (oX.apf n (by omega) (by omega))).trans (fr n hn)⟩
      (fun _ => A.all.steady ok hκ (by decide) nf o ns) (fun f => absurd trivial f) A.hist (.inl ⟨rfl, rfl⟩) nofun (fun z h => A.all.keepB hκ (by decide) hr fi o h.f) (ko := fun z h => A.all.keepB hκ (by decide) hr fi o h.f), rfl, rfl⟩

/-- **The last piece**; and it is back in the program. -/
theorem Tour.sP3 (ok : L.Ok) (A : Tour L c0 κ ⟨.p3 X m0 ρ g m1 m m5 M l, s, R, μ, H⟩ w) (o : w.Own κ L 0 w') :
    St L c0 κ Z ⟨.p3 X m0 ρ g m1 m m5 M l, s, R, μ, H⟩ w w' ∨ ∃ x', (Tour L c0 κ x' w ∧ Nx Z 0 ⟨.p3 X m0 ρ g m1 m m5 M l, s, R, μ, H⟩ w x' w) ∧ x'.p = .prog ∧ x'.R = R := by
  obtain ⟨oX, d, ⟨S, W⟩, fr⟩ := A.at_
  rcases S.own ok (Aps.oF oX W) A.inv o with ⟨dn, e⟩ | ⟨u, S', c, hz⟩
  · right
    have e : μ 0 = 0 := e
    have dn' : Done X.D ((g.C X ρ m1).Q3 M m.reg l) (w.m 0, w.lg 0) := by
      obtain ⟨m', l', g1, q, a, b⟩ := dn
      refine ⟨m', l', g1, ⟨q.log, q.mem, fun i hi => ?_, q.k, ?_, ?_, q.fx⟩, a, b⟩
      · rw [Gb.ea_ oX (by omega)]; exact q.reg i hi
      · rw [Gb.sp_ oX]; exact q.sp
      · rw [Gb.ea_ oX (by decide)]; exact q.pc
    obtain ⟨-, h1, h2, h3, h4⟩ := S.home dn' d.back fun n hn => by rw [Gb.ea_ oX (by omega)]; exact fr n hn
    have mm : ∀ y, ¬ X.D y → w.mem y = M y := fun y hy => by
      obtain ⟨m', l', g1, q, -, b⟩ := dn
      rw [show w.mem = lay X.D g1 m'.mem from congrArg _root_.A64proof.A.mem b, lay_out hy, q.mem]
    obtain ⟨x', h, a, b, -⟩ := A.put1 (Z := Z) (p' := .prog) (u := μ 0) (H' := H ++ [.gc X ρ g m0 m1 m m5 (w.m 0)]) A.all ⟨e, .inl S.pr⟩ (fun _ => .same fun _ _ => rfl) (fun _ => trivial) (fun v hv => by
      rcases List.mem_append.mp hv with hv | hv
      · exact A.hist v hv
      · obtain rfl := List.mem_singleton.mp hv
        exact ⟨⟨d.same, d.back, fun y n1 n2 n3 => (mm y n1).trans (d.mem y n1 n2 n3)⟩, h1, h2, h3, h4⟩) (.inr .home) (fun _ _ => rfl) nofun fun _ _ => S.pr
    exact ⟨x', h, a, b⟩
  · obtain ⟨x', h, e1, -, -, e2⟩ := A.put1 (Z := Z) (p' := .p3 X m0 ρ g m1 m m5 M l) S'.all ⟨oX, d, ⟨S', W⟩, fr⟩ (fun _ => c) id A.hist (.inl ⟨rfl, rfl⟩) (oX.kpS hz) (ko := Cll.koS hz)
    exact .inl ⟨x', h, e1, e2⟩

/-- **The way back without a collection.** -/
theorem Tour.sP4 (ok : L.Ok) (A : Tour L c0 κ ⟨.p4 X m0 M ρ l, s, R, μ, H⟩ w) (o : w.Own κ L 0 w') :
    St L c0 κ Z ⟨.p4 X m0 M ρ l, s, R, μ, H⟩ w w' ∨ ∃ x', (Tour L c0 κ x' w ∧ Nx Z 0 ⟨.p4 X m0 M ρ l, s, R, μ, H⟩ w x' w) ∧ x'.p = .prog ∧ x'.R = R := by
  obtain ⟨⟨e, oX, hh⟩, S, fr, r18⟩ := A.at_
  rcases S.own ok (Aps.o1 oX) A.inv o with ⟨d, -⟩ | ⟨u, S', c, hz⟩
  · right
    obtain ⟨-, h1, -, h2, h3, h4, -⟩ := S.none d hh.sp r18 fr
    obtain ⟨x', h, a, b, -⟩ := A.put1 (Z := Z) (p' := .prog) (u := μ 0) (H' := H ++ [.none X m0 (w.m 0)]) A.all ⟨e, .inl S.pr⟩ (fun _ => .same fun _ _ => rfl) (fun _ => trivial) (fun v hv => by
      rcases List.mem_append.mp hv with hv | hv
      · exact A.hist v hv
      · obtain rfl := List.mem_singleton.mp hv
        exact ⟨h1, h2, h3, h4⟩) (.inr .none) (fun _ _ => rfl) nofun fun _ _ => S.pr
    exact ⟨x', h, a, b⟩
  · obtain ⟨x', h, e1, -, -, e2⟩ := A.put1 (Z := Z) (p' := .p4 X m0 M ρ l) S'.all ⟨⟨by have := S'.mid.1; exact this, oX, hh⟩, S', fr, r18⟩ (fun _ => c) id A.hist (.inl ⟨rfl, rfl⟩) (oX.kpS hz) (ko := Cll.koS hz)
    exact .inl ⟨x', h, e1, e2⟩

/-! ## The program -/
/-- **The first thread in a safe region's piece**: a step, or it is back in the program. -/
theorem Tour.sPiece (ok : L.Ok) (hκ : ∀ j M, (κ j).put M = M) (ns : ∀ a, a.ok → ∀ y, L.has a y → ¬ Shd y) (A : Tour L c0 κ ⟨.prog, s, R, μ, H⟩ w) (np : ¬ (R 0).Pr) (o : w.Own κ L 0 w') (calm : ∀ a, Stw.Calm s 0 a) :
    (¬ (R 0).Fin (s.th 0).pc (w.m 0) ∧ St L c0 κ Z ⟨.prog, s, R, μ, H⟩ w w') ∨ ((R 0).Fin (s.th 0).pc (w.m 0) ∧ ∃ x' h, (Tour L c0 κ x' w ∧ Nx Z 0 ⟨.prog, s, R, μ, H⟩ w x' w) ∧ x'.p = .prog ∧ x'.R 0 = .prog h) := by
  obtain ⟨e, ⟨g, hr⟩ | ⟨C, g, hr, hu⟩⟩ := A.at_
  · rw [show R 0 = _ from hr] at np; exact absurd trivial np
  · have e : μ 0 = 0 := e
    have hr : R 0 = .sf C g := hr
    by_cases fi : (R 0).Fin (s.th 0).pc (w.m 0)
    · right
      obtain ⟨h, B, -⟩ := A.all.fin (by decide) (by show (R 0).Ot; rw [hr]; exact hu) np fi
      exact ⟨fi, _, h, A.put0 (p' := .prog) (u := μ 0) A.reach B (fun _ _ => rfl) ⟨e, .inl ⟨h, upt_eq⟩⟩ (fun _ => .same fun _ _ => rfl) (fun f => absurd trivial f) A.hist (.inl ⟨rfl, rfl⟩) (fun _ _ => .fin np) (fun _ _ => rfl) (fun _ _ ⟨_, q⟩ => by rw [hr] at q; cases q)
        (tp := fun _ => ⟨fun q => absurd q np, fun C' g' q => ⟨rfl, fun _ _ => rfl, fun _ => ⟨rfl, by have q : R 0 = _ := q; rw [q] at fi; exact fi⟩⟩⟩), rfl, show upt R 0 (Rl.prog h) 0 = _ from upt_eq⟩
    · left
      obtain ⟨r, s', -, t, h, B, pc⟩ := A.all.go ok hκ A.reach (by decide) fi o calm
      have t : (R 0).To r := t
      have t' := t
      rw [hr] at t
      obtain ⟨g', rfl, -⟩ := t
      exact ⟨fi, _, A.put0 (p' := .prog) (u := μ 0) h B pc ⟨e, .inr ⟨C, g', upt_eq, hu⟩⟩ (fun _ => A.all.steady ok hκ (by decide) fi o ns) (fun f => absurd trivial f) A.hist (.inl ⟨rfl, rfl⟩) (fun _ _ => .to t') (fun _ q => q.elim) (fun _ _ ⟨_, q⟩ => by rw [hr] at q; cases q)
        (tp := fun _ => ⟨fun q => absurd q np, fun C' g'' q => ⟨rfl, fun z h => A.all.keepSf hκ (by decide) q (fun o' => fi (by rw [show R 0 = _ from q]; exact o')) o h, fun q => absurd q id⟩⟩), rfl, rfl⟩

/-- A step that is the program's own. -/
theorem TrapStep.on {pc : Stw.Pc} {h : Gh} {p' : Pl} (hr : R 0 = .prog h) (ha : Z.act w 0 = .on) : TrapStep (Z.act w 0) w w' (R 0) (.prog h) pc p' := by
  rw [ha, hr]; exact ⟨fun _ _ => ⟨fun _ _ => ⟨nofun, nofun⟩, fun q => absurd trivial q⟩, nofun⟩
/-- **Its program makes a step of its own**, that may allocate. -/
theorem Tour.sOn (ok : L.Ok) (A : Tour L c0 κ ⟨.prog, s, R, μ, H⟩ w) {h : Gh} (hr : R 0 = .prog h) (o : w.Own κ L 0 w') (ha : Z.act w 0 = .on) (f : Asks L c0 Z ⟨.prog, s, R, μ, H⟩ w 0 w') : St L c0 κ Z ⟨.prog, s, R, μ, H⟩ w w' := by
  obtain ⟨P, ⟨u, c, z⟩, -⟩ := f.on (fun _ => rfl) h hr ha
  obtain rfl := z (.inl rfl)
  have B : All L c0 s w' R := by obtain ⟨y, -, rfl⟩ := o; exact A.all.prog ok A.inv (by decide) hr P
  have e : (R 0).Nt (Z.act w 0) (.prog h) := by rw [hr]; exact .to rfl
  by_cases hp : (s.th 0).pc = .run
  · obtain ⟨s', n, B'⟩ := B.alloc (by decide) hp
    rw [← upt_self R 0, hr] at B'
    exact ⟨_, A.put0 (p' := .prog) (A.reach.step 0 .alloc (fun _ => f.calm _) n) B' (fun j hj => next_ne n hj) ⟨rfl, .inl ⟨h, upt_eq⟩⟩ (fun _ => c) (fun f => absurd trivial f) A.hist (.inl ⟨rfl, rfl⟩) (fun _ _ => e) (fun _ q => q.elim) (fun _ _ _ X q => by rw [ha] at q; cases q) (tp := fun _ => .on hr ha), rfl, rfl⟩
  · rw [← upt_self R 0, hr] at B
    exact ⟨_, A.put0 (p' := .prog) A.reach B (fun _ _ => rfl) ⟨rfl, .inl ⟨h, upt_eq⟩⟩ (fun _ => c) (fun f => absurd trivial f) A.hist (.inl ⟨rfl, rfl⟩) (fun _ _ => e) (fun _ q => q.elim) (fun _ _ _ X q => by rw [ha] at q; cases q) (tp := fun _ => .on hr ha), rfl, rfl⟩
end
end A64proof.Gcr
