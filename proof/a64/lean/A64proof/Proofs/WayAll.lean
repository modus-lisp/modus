import A64proof.Proofs.CallNow

/-!
# From the call to the collection, joined

A thread of the program calls the collector, while others run, or wait, or collect.

1. `Solo.start`: it is in the first piece of its own, that ends at the look at the flag.
2. `Solo.come`: there it goes on to the handshake's piece that ends when nobody has the flag (`ComeAll.lean`); the frame has its registers.
3. `All.second`: when it is out of that it is in the second piece of its own, with the count that goes up, whoever else collects (`Flow`).
4. `Solo.take`: that ends where the thread is to take the flag (`TakeAll.lean`), and it has said that it collects; that the count is 1 when it has waited for all is `All.lone` (`CallNow.lean`).
5. `Amid.now` (`CallNow.lean`): when it has it and has waited for all, the collection begins.

In 1 and 3 it is `Solo`: `Solo.own`, `Solo.piece` and `Solo.prog` say what a step does, its own or another's.  In 2 and 4 `All.piece` and `All.prog` do; `All.since` and `since_oth` say that `Rcx.Since` stays.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc
section
variable {L : Wl} {i j c0 : Nat} {T : Tk} {K : Sf} {g : Gh} {s : Stw.S} {w : Ws} {R : Nat → Rl} {κ : Nat → Ans} {D E : Nat → Prop} {Q X : A64proof.A → List KEv → Prop} {Y : UInt64 → A64proof.A → List KEv → Prop} {C : Rcx} {m0 : A64proof.A} {l : List KEv}
variable {U : UInt64 → A64proof.A × List KEv → UInt64 → Prop} {μ : UInt64} {ι : Type} {P : ι → UInt64 → A64proof.A → List KEv → Prop} {mk : Option ι → UInt64}

/-- What the thread writes in a piece of its own is none of the handshake's; what others write there is in `D`, and so are the words that all who collect use. -/
structure Aps (L : Wl) (D E : Nat → Prop) (i : Nat) : Prop where
  s : ∀ a, a.ok → a ≠ .sk i → ∀ y, L.has a y → (D y ∨ E y) ∧ ¬ Shd y
  d : ∀ j, j < 16 → j ≠ i → ∀ p a, p ≠ .clear → a.ok → a.wr j p → ∀ y, L.has a y → D y
  sh : ∀ y, Shd y → D y
/-- What `Own1` asks of `D`; and `E` has something in it. -/
theorem Aps.own1 {Q : A64proof.A → List KEv → Prop} (a : Aps L D E i) (hE : ∃ y, E y) : Own1 D E κ L.code L.base (Und1 D E κ L.code L.base Q μ) (Done D Q) μ := own1_under hE a.sh
theorem Aps.ownF {Q : A64proof.A → List KEv → Prop} (a : Aps L D E i) (hE : ∃ y, E y) (W : Flow D E κ L.code L.base P Q mk) : Own1 D E κ L.code L.base (UndF D E κ L.code L.base P Q mk) (Done D Q) (mk none) := W.own1 hE a.sh

theorem Solo.of (h : @RchK ⟨D, E, True⟩ κ L.code L.base (w.m i) (w.lg i) Q) (A : All L c0 s w R) (hi : i < 16) (hr : R i = .prog g) (hp : (s.th i).pc = .run) (a : Aps L D E i) : Solo L c0 D E (Und1 D E κ L.code L.base Q μ) μ i s w R :=
  ⟨A, hi, ⟨g, hr⟩, hp, ⟨rfl, by have := rchk_under h (.refl _) w.mem; rwa [show (w.m i).lay D w.mem = w.m i from _root_.A64proof.A.lay_self (w.m i)] at this⟩, a.s, a.d⟩
/-- At a place of a `Flow`, or on the way to one. -/
theorem Solo.ofF {o : Option ι} (h : @RchK ⟨D, E, True⟩ κ L.code L.base (w.m i) (w.lg i) (pl P Q o (w.v i))) (A : All L c0 s w R) (hi : i < 16) (hr : R i = .prog g) (hp : (s.th i).pc = .run) (a : Aps L D E i) (e : mk o = μ) : Solo L c0 D E (UndF D E κ L.code L.base P Q mk) μ i s w R :=
  ⟨A, hi, ⟨g, hr⟩, hp, by have ⟨k, this⟩ := rchk_under h (.refl _) w.mem; rw [show (w.m i).lay D w.mem = w.m i from _root_.A64proof.A.lay_self (w.m i)] at this; exact ⟨o, k, e, this⟩, a.s, a.d⟩

/-- The least `D` and `E` for that: what others write of the handshake's, anywhere; and all of it, but for the thread's own stack. -/
def Wl.wD (L : Wl) (i : Nat) (y : Nat) : Prop := ∃ j p a, j < 16 ∧ j ≠ i ∧ p ≠ .clear ∧ Lc.ok a ∧ a.wr j p ∧ L.has a y
def Wl.wE (L : Wl) (i : Nat) (y : Nat) : Prop := ∃ a, Lc.ok a ∧ a ≠ .sk i ∧ L.has a y
/-- With the words that all who collect use. -/
def Wl.wS (L : Wl) (i : Nat) (y : Nat) : Prop := L.wD i y ∨ Shd y
theorem aps_least (h : ∀ y, L.wE i y → ¬ Shd y) : Aps L (L.wS i) (L.wE i) i := ⟨fun a ha n y q => ⟨.inr ⟨a, ha, n, q⟩, h y ⟨a, ha, n, q⟩⟩, fun j hj n p a np ha h _ q => .inl ⟨j, p, a, hj, n, np, ha, h, q⟩, fun _ => .inr⟩

/-! ## The first piece -/

/-- What the first piece is about: the frame, that is none of the others'. -/
structure Rcx.I1 (D E : Nat → Prop) (C : Rcx) : Prop where
  loc : C.Loc
  od : @Ow ⟨D, E, True⟩ C.ea 28
  un : @Unr ⟨D, E, True⟩ (· < 28) C.ea
  ap : ∀ k, k < 28 → Ap (C.i2 8) (C.ea k)
/-- Its end, called at `m0`. -/
def Rcx.Q1 (C : Rcx) (m0 : A64proof.A) (l0 : List KEv) (m : A64proof.A) (l : List KEv) : Prop :=
  ((m.pc = UInt64.ofNat (C.A + 4 * 1306) ∧ (m.tp, m.q) = C.z ∧ m.sp = UInt64.ofNat C.sp + 64 ∧ m.reg 9 = C.da + 0x13000 ∧ ∀ k, k < 31 → k ≠ 9 → k ≠ 16 → m.reg k = m0.reg k) ∧
    Em C m0.mem (fun k => if k < 28 then m0.rs (frO.getD k 0) else read64 m0.mem (C.ea k)) m.mem) ∧ l = l0

/-- **The call**: the thread is at the collector's entry. -/
theorem Solo.start (A : All L c0 s w R) (hi : i < 16) (hr : R i = .prog g) (hp : (s.th i).pc = .run) (a : Aps L D E i) (e1 : C.code = L.code) (e2 : C.base = L.base) (hc : C.EntC) (h1 : C.I1 D E) (h2 : @Rcx.I2 ⟨D, E, True⟩ C)
    (pc : (w.m i).pc = UInt64.ofNat (C.A + 4 * 1278)) (sp : (w.m i).sp = UInt64.ofNat C.sp + 304) (fx : ((w.m i).tp, (w.m i).q) = C.z) (da : read64 w.mem 0x10000DA8 = C.da) (n0 : C.da ≠ 0) (ar : read64 w.mem (C.i2 8) ≠ 0) :
    Solo L c0 D E (Und1 D E κ L.code L.base (C.Q1 (w.m i) (w.lg i)) 0) 0 i s w R := by
  refine Solo.of ?_ A hi hr hp a
  rw [← e1, ← e2]
  letI : _root_.A64proof.Gcr.Oth := ⟨D, E, True⟩
  exact (way_a (C := C) h1.loc hc pc sp fx da n0 ar (h2.ln 8 (by decide)) h1.ap h1.od (h2.od 4 (by decide)) (h2.od 8 (by decide)) h1.un).kt

/-- The handshake's piece at the entry is of the same thread, with the registers that it had at the call. -/
structure Rcx.Jc (C : Rcx) (K : Sf) (m0 : A64proof.A) : Prop where
  P : K.P = C.A + 4 * 658
  z : K.z = C.z
  sp : K.sp = UInt64.ofNat C.sp + 64
  da : K.da = C.da
  k : ∀ k ∈ Sf.krs 3, m0.reg k = K.K0 k
  k13 : m0.reg 24 = K.K0 13

/-- **It looks whether another has the flag.**  The frame has the registers of the call. -/
theorem Solo.come (S : Solo L c0 D E U μ i s w R) (d : Done D (C.Q1 m0 l) (w.m i, w.lg i)) (h1 : C.I1 D E) (J : C.Jc K m0) (k : K.Cok) (f : K.Of L i) (x : K.Fix w.mem) :
    (∃ g', All L c0 s w (upt R i (.cm K g'))) ∧ ∀ n, n < 28 → read64 w.mem (C.ea n) = m0.rs (frO.getD n 0) := by
  obtain ⟨m', l', g1, ⟨⟨⟨pc, fx, sp, h9, hk⟩, em⟩, -⟩, -, e⟩ := d
  have e : w.m i = m'.lay D g1 := e
  obtain ⟨g0, hr⟩ := S.pr
  have q := S.all.is i S.hi; rw [hr, S.run] at q
  refine ⟨S.all.come S.hi hr S.run k f (a := m0.reg 24) (b := m0.reg 25) fun n => ?_, fun n hn => ?_⟩
  · have r : ∀ {k : Nat}, k < 31 → k ≠ 9 → k ≠ 16 → (w.m i).reg k = m0.reg k := fun a b c => by rw [e]; exact hk _ a b c
    have q3 : ∀ i ∈ Sf.krs 3, i < 31 ∧ i ≠ 9 ∧ i ≠ 16 := by decide
    refine Sf.come k.ok k.u x ?_ ?_ ?_ (fun j hj => (r (q3 j hj).1 (q3 j hj).2.1 (q3 j hj).2.2).trans (J.k j hj)) ⟨r (by decide) (by decide) (by decide), r (by decide) (by decide) (by decide)⟩ ?_ J.k13 (by rw [f.w_st]; exact q.2.1)
    · rw [e]; show m'.pc = _; rw [pc, J.P]
    · rw [e, J.z]; exact fx
    · rw [e, J.sp]; exact sp
    · rw [e]; show m'.reg 9 = K.da + 0x13000; rw [h9, J.da]
  · rw [show w.mem = lay D g1 m'.mem from congrArg _root_.A64proof.A.mem e]
    exact (read64_lay (h1.od n hn)).trans ((em.v n (by omega)).trans (ite_eq_left hn))

/-! ## The second -/

/-- **Nobody has the flag, and it wants a collection**: the second piece, at whose end it has counted itself.  `Now2`: what is in memory; nothing is said of who else collects. -/
theorem All.second (A : All L c0 s w R) (hi : i < 16) (hr : R i = .prog g) (hp : (s.th i).pc = .run) {g' : Gh} (h : K.F g' 716 (w.m i)) (a : Aps L D E i) (e1 : C.code = L.code) (e2 : C.base = L.base) (hc : C.EntC) (h2 : @Rcx.I2 ⟨D, E, True⟩ C)
    (J : C.Jc K m0) (n2 : C.Now2 w.mem) (h25 : (w.m i).reg 25 ≠ 0) :
    Solo L c0 D E (UndF D E κ L.code L.base (C.P2 w.mem (w.m i).reg (w.lg i)) (C.Q2 w.mem (w.m i).reg (w.lg i)) mk2) 0 i s w R ∧
      Flow D E κ L.code L.base (C.P2 w.mem (w.m i).reg (w.lg i)) (C.Q2 w.mem (w.m i).reg (w.lg i)) mk2 := by
  obtain ⟨R1, H, -, k, x, h31⟩ := h
  have h31 : R1 31 = K.sp := h31
  have rr : ∀ {k : Nat}, k < 31 → R1 k = (w.m i).reg k := fun q => (H.reg _ (by omega)).symm.trans (by unfold _root_.A64proof.A.rs; rw [ite_eq_right (by omega)])
  rw [← e1, ← e2]
  refine ⟨?_, by letI : _root_.A64proof.Gcr.Oth := ⟨D, E, True⟩; exact way_in h2 hc n2⟩
  rw [e1, e2]
  refine Solo.ofF (o := some .lc) ?_ A hi hr hp a rfl
  rw [← e1, ← e2]
  letI : _root_.A64proof.Gcr.Oth := ⟨D, E, True⟩
  refine way_b1 (R := R1) h2 hc ?_ (h31.trans J.sp) (by rw [rr (by decide)]; exact h25) (fun k hk => rr ((by decide : ∀ i ∈ [5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], i < 31) k hk)) (w.v i)
  have H' : Pt K.P K.z 716 w.mem R1 (w.m i) := H
  rw [J.z] at H'
  exact H'.next (by rw [J.P])

/-- The flag's piece is of the same thread too, with the registers that it has now. -/
structure Rcx.Jt (C : Rcx) (T : Tk) (K0 : Nat → UInt64) : Prop where
  P : T.P = C.A + 4 * 1158
  z : T.z = C.z
  sp : T.sp = UInt64.ofNat C.sp
  da : T.da = C.da
  rb : T.K0 17 = C.rb
  k : ∀ k ∈ [5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], K0 k = T.K0 k

/-- **It is to take the flag.**  Its word says that it collects; memory is as it was but for that word, one in its frame, and what is in `D`. -/
theorem Solo.take {M : Nat → UInt8} {K0 : Nat → UInt64} (S : Solo L c0 D E U μ i s w R) (d : Done D (C.Q2 M K0 l) (w.m i, w.lg i)) (h2 : @Rcx.I2 ⟨D, E, True⟩ C) (J : C.Jt T K0) (k : T.Ok) (f : T.Of L i) (x : T.Fix w.mem) :
    (∃ s', Stw.next Stw.old 16 s i .collect = some s' ∧ All L c0 s' w (upt R i (.tk T))) ∧ read64 w.mem (C.ea 29) = 1 ∧
      ∀ x : UInt64, x.toNat + 8 ≤ 2 ^ 64 → (∀ n, n < 2 → Ap x (C.i2 n)) → (∀ y, Bw x y → ¬ D y) → read64 w.mem x = read64 M x := by
  obtain ⟨m', l', g1, ⟨-, R1, H, h9, h17, h31, hk⟩, -, e⟩ := d
  have e : w.m i = m'.lay D g1 := e
  obtain ⟨g0, hr⟩ := S.pr
  have q := S.all.is i S.hi; rw [hr, S.run] at q
  have em : w.mem = lay D g1 (C.mZ M) := by rw [show w.mem = lay D g1 m'.mem from congrArg _root_.A64proof.A.mem e, H.mem]
  letI : _root_.A64proof.Gcr.Oth := ⟨D, E, True⟩
  refine ⟨S.all.take S.hi hr S.run k f ⟨⟨R1, ?_, fun j hj => ?_, h31.trans J.sp.symm, ?_⟩, x, by rw [f.me, f.w_st S.hi]; exact q.2.1⟩, ?_, fun x lx ax dx => ?_⟩
  · rw [e, J.z]
    have := H.next (A' := T.P) (pc' := 334) (by rw [J.P])
    exact ⟨this.pc, this.reg, rfl, this.fx⟩
  · by_cases c : j = 17
    · subst c; exact h17.trans J.rb.symm
    · have hj : j ∈ [5, 6, 7, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] := hj
      have : j ∈ [5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega
      exact (hk j this).trans (J.k j this)
  · show R1 9 = T.da + 0x13000; rw [h9, J.da]
  · rw [em]
    exact (read64_lay (h2.od 1 (by decide))).trans ((h2.rd (i := 1) (j := 0) (by decide) (by decide) (by decide) _).trans (read64_write64 _ _ _))
  · refine rd_bytes lx fun y hy => ?_
    rw [em, lay_out (dx y hy)]
    exact (wr_out (h2.ln 0 (by decide)) ((ax 0 (by decide)).not hy)).trans (wr_out (h2.ln 1 (by decide)) ((ax 1 (by decide)).not hy))

/-- The word at SP is only read. -/
theorem Sf.mayP16 {p : Stw.Pc} {k : Nat} (h : k ∈ mayP p) : k ≠ 16 := by rintro rfl; unfold mayP Sf.may at h; revert h; split <;> first | decide | (split <;> decide)
/-- What the thread does while it looks whether another has the flag, or waits for it, leaves a word that is none of those that the piece writes: so the frame keeps where the program goes on. -/
theorem All.keep (hκ : ∀ j M, (κ j).put M = M) (A : All L c0 s w R) (hi : i < 16) (hr : R i = .cm K g) (nf : ¬ K.End (s.th i).pc g (w.m i)) {w' : Ws} (o : w.Own κ L i w') {x : UInt64} (lx : x.toNat + 8 ≤ 2 ^ 64) (ax : ∀ k, k < 26 → k ≠ 16 → Ap x (K.w k)) :
    read64 w'.mem x = read64 w.mem x := by
  obtain ⟨y, o, rfl⟩ := o
  have q := A.is i hi; rw [hr] at q
  obtain ⟨k, f, q⟩ := q
  rw [← f.code, ← f.base] at o
  have Kp := (Sf.did_on k hκ q nf o.own).kept
  exact rd_bytes lx fun y hy => Kp y fun n hn b => (ax n (Sf.mayP_wr (q.fp (i := i) k) hn).1 (Sf.mayP16 hn)).not hy b
end
end A64proof.Gcr
