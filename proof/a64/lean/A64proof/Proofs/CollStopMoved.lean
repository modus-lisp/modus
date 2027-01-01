import A64proof.Proofs.CollStopFin

/-!
# A collection of the first thread's space, the other threads stopped

`coll_stopped`: from the call to the return.  `SweptS`: what it does to the program, as `Swept`; what the program can get at is now also what the other threads can: `Rcx.PdS` are its words, their stacks, windows and bindings among
them (`Rcx.Oth`).  `call_stopped`: from the collector's first word, as `coll_call`.
Assumed: that the others are stopped, and write nothing until the flag is cleared.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

section
variable {C : Rcx} {m0 : A64proof.A} {t ac : UInt64} {N : Nat → UInt8}
theorem Stops.nx (Q : Stops C m0 t ac N) {X : Nat → UInt8} {v : UInt64} {i j : Nat} (hi : i < 8) (hj : j < 8) (n : i ≠ j) : read64 (write64 X (C.sa ac j) v) (C.sa ac i) = read64 X (C.sa ac i) :=
  rd_apart (Q.ln j (by omega)) (Q.ln i (by omega)) (Q.ap i (by omega) j hj n)
/-- What the call has in low memory. -/
theorem Stops.low (Q : Stops C m0 t ac N) : C.r 0x10000D88 = read64 m0.mem 0x10000D88 ∧ C.r 0x10000E00 = read64 m0.mem 0x10000E00 ∧ C.r 0x10000E18 = read64 m0.mem 0x10000E18 ∧ C.r 0x10000E40 = read64 m0.mem 0x10000E40 :=
  ⟨Q.er (i := 50) (by decide) (by decide), Q.er (i := 47) (by decide) (by decide), Q.er (i := 48) (by decide) (by decide), Q.er (i := 49) (by decide) (by decide)⟩
theorem Stops.low1 (Q : Stops C m0 t ac N) (d : ∀ j, j < 8 → Ap (C.ea 30) (C.sa ac j)) : C.r 0x10000EE0 = 1 := (Q.kM.rd (Q.loc.tp 30 (by decide)) d).trans (Q.em.v 30 (by decide))
/-- What is in the words that are written to stop the others. -/
theorem Stops.vals (Q : Stops C m0 t ac N) : C.r (C.sa ac 0) = C.da + 0x13000 ∧ C.r (C.sa ac 1) = C.tok ∧ C.r (C.sa ac 2) = C.tok ∧ C.r (C.sa ac 3) = 1 ∧
    (Rcx.arU ac m0.mem → C.r (C.sa ac 7) = read64 m0.mem (ac + 0xBC00) ∧ C.r (C.sa ac 6) = read64 m0.mem (ac + 0xBC08)) ∧ (¬ Rcx.arU ac m0.mem → C.r (C.sa ac 6) = 0) := by
  have c0 : read64 (C.sC ac N) (C.sa ac 0) = C.da + 0x13000 := by
    unfold Rcx.sC Rcx.sK Rcx.sB Rcx.sA
    rw [Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide)]
    exact read64_write64 _ _ _
  have c1 : read64 (C.sC ac N) (C.sa ac 1) = C.tok := by
    unfold Rcx.sC Rcx.sK Rcx.sB Rcx.sA
    rw [Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide)]
    exact read64_write64 _ _ _
  have c2 : read64 (C.sC ac N) (C.sa ac 2) = C.tok := by
    unfold Rcx.sC Rcx.sK Rcx.sB Rcx.sA
    rw [Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide)]
    exact read64_write64 _ _ _
  have c3 : read64 (C.sC ac N) (C.sa ac 3) = 1 := by
    unfold Rcx.sC Rcx.sK Rcx.sB
    rw [Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide)]
    exact read64_write64 _ _ _
  unfold Rcx.r; rw [Q.mem]; unfold Rcx.sm
  by_cases c : Rcx.arU ac m0.mem
  · rw [ite_eq_left c]
    have k : ∀ i, i < 6 → read64 (write64 (write64 (C.sC ac N) (C.sa ac 7) (read64 m0.mem (ac + 0xBC00))) (C.sa ac 6) (read64 m0.mem (ac + 0xBC08))) (C.sa ac i) = read64 (C.sC ac N) (C.sa ac i) := fun i hi => by
      rw [Q.nx (by omega) (by decide) (by omega), Q.nx (by omega) (by decide) (by omega)]
    exact ⟨(k 0 (by decide)).trans c0, (k 1 (by decide)).trans c1, (k 2 (by decide)).trans c2, (k 3 (by decide)).trans c3,
      fun _ => ⟨(Q.nx (by decide) (by decide) (by decide)).trans (read64_write64 _ _ _), read64_write64 _ _ _⟩, fun q => absurd c q⟩
  · rw [ite_eq_right c]
    exact ⟨c0, c1, c2, c3, fun q => absurd q c, fun _ => read64_write64 _ _ _⟩
end

/-- The words that the entry writes to stop the others are not in the heap, nor among the marks, nor in the frame's part with the registers; and a root is one of them or apart from it. -/
structure Rcx.So (C : Rcx) (ac : UInt64) : Prop where
  nh : ∀ j, j < 8 → ∀ y, Bw (C.sa ac j) y → ¬ C.G.H y ∧ ¬ C.G.In y
  fr : ∀ i, i < 28 → ∀ j, j < 8 → Ap (C.ea i) (C.sa ac j)
  rt : ∀ j, j < 8 → ∀ c, C.D c → c = (C.sa ac j).toNat ∨ c + 8 ≤ (C.sa ac j).toNat ∨ (C.sa ac j).toNat + 8 ≤ c

/-- A root that is not one of the collector's own words. -/
def Rcx.PdS (C : Rcx) (ac : UInt64) (c : Nat) : Prop := C.Pd c ∧ ∀ j, j < 8 → c ≠ (C.sa ac j).toNat
/-- The words that the threads know: the caller's 28 registers, and the roots of all. -/
def Rcx.KnS (C : Rcx) (ac : UInt64) (m0 : A64proof.A) (w : UInt64) : Prop := (∃ i, i < 28 ∧ w = m0.reg (frO.getD i 0)) ∨ ∃ c, C.PdS ac c ∧ w = read64 m0.mem (UInt64.ofNat c)

/-- **What such a call of the collector does to the program.** -/
structure SweptS (C : Rcx) (ac : UInt64) (m0 m : A64proof.A) (ρ : UInt64 → UInt64) (q : Nat → Nat) (p : Nat) : Prop where
  mv : Moved C.G m0.mem m.mem (C.KnS ac m0) ρ q p
  /-- the next collection can start, and the lock arena is empty -/
  kept : Kept C.G.em m.mem p
  reg : ∀ i, i < 28 → m.reg (frO.getD i 0) = ρ (m0.reg (frO.getD i 0))
  rt : ∀ c, C.PdS ac c → read64 m.mem (UInt64.ofNat c) = ρ (read64 m0.mem (UInt64.ofNat c))
  /-- the rest of memory is as it was -/
  rest : ∀ a, ¬ C.G.H a → ¬ C.G.In a → ¬ SB C.sp a → (∀ c, C.D c → ¬ (c ≤ a ∧ a < c + 8)) → (∀ i, i < 40 → ¬ Bw (C.ea i) a) → (∀ i, i < 44 → ¬ Bw (C.fa ac i) a) → (∀ j, j < 8 → ¬ Bw (C.sa ac j) a) → m.mem a = m0.mem a
  x18 : m.reg 18 = m0.reg 18
  sp : m.sp = m0.sp
  fx : m.tp = m0.tp ∧ m.q = m0.q
  pc : m.pc = ρ (m0.reg 30)
  x24 : (m.reg 24).toNat = p
  x25 : (m.reg 25).toNat = C.G.te - rsv (C.G.hi - C.G.lo)
  w40 : read64 m.mem C.rb = UInt64.ofNat C.G.ts <<< (1 : Nat).toUInt64
  w48 : read64 m.mem (C.rb + 8) = UInt64.ofNat C.G.lo <<< (1 : Nat).toUInt64
  wEE : read64 m.mem 0x10000EE0 = 0
  /-- where the next objects of the first thread's space go, and their limit, are in its block, too -/
  blk : read64 m.mem 0x10000070 = m.reg 24 <<< (1 : Nat).toUInt64 ∧ read64 m.mem 0x10000078 = m.reg 25 <<< (1 : Nat).toUInt64
  /-- the arena's bytes are 0 -/
  ar : ∀ y, C.G.la ≤ y → y < C.G.lb → m.mem y = 0
  /-- the others may go on -/
  flag : read64 m.mem 0x10000FC8 = 0
  /-- outside the heap the marks are as they were -/
  bits : ∀ k z, C.G.pb ≤ z → z < C.G.pe → ¬ C.G.H z → bitAt m.mem (C.G.base k) C.G.pb z = bitAt m0.mem (C.G.base k) C.G.pb z
  /-- the arena, if it was in use, ends where it begins -/
  ae : read64 m.mem (ac + 48136) = if Rcx.arU ac m0.mem then UInt64.ofNat C.G.la else read64 m0.mem (ac + 48136)

section
variable {C : Rcx} {L : List Ob} {S : Nat → Prop} {p : Nat} {M1 N : Nat → UInt8} {m m0 : A64proof.A} {t ac x : UInt64} {PL : Nat → List Ob} {AL : List Ob} {ρ : UInt64 → UInt64} {q : Nat → Nat}

/-- **A collection**, the other threads stopped. -/
theorem coll_stopped [Oth] [Oth.Nr] {κ : Nat → Ans} {l : List KEv} (Q : Stops C m0 (κ l.length).ret ac N) (HC : C.Als PL AL) (hA : C.G.At C.M0) (hf : C.Fin) (hg : C.Pg) (hF : C.Fs ac) (h1 : C.EntC) (h2 : C.Code) (h3 : C.FinC)
    (h4 : C.StpC) (h5 : C.StrC) (h6 : C.RelC) (hp : m0.pc = UInt64.ofNat (C.A + 4 * 1278)) (o : C.Oe := by exact .none) (os : Ow (C.sa ac) 31 := by exact .none)
    (oF : Ow (C.fa ac) 52 := by exact .none) :
    RchK κ C.code C.base m0 l (fun m' l' => (∃ N1 N2, l' = ⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l) ∧ ∃ L S p M1, Ended C L S p M1 ∧ RetS C ac p M1 m') := by
  refine (stop_ok Q h1 h4 hp o os).bind fun m1 l1 ⟨⟨N1, e1⟩, R1, a, b, c, d, e, H⟩ => ?_
  subst e1
  refine (roots_stopped HC h2 h5 a hA b c e H).kt.bind fun m2 l2 ⟨⟨L, S, p, R2, he, cx, r31, r21, r26, _, r18, H2⟩, e2⟩ => ?_
  subst e2
  exact (fin_stopped he HC hA hf hg hF h3 h6 ⟨cx.rg, of_n r31, r21, r18⟩ r26 H2 o oF).mono fun m3 l3 ⟨⟨N2, e3⟩, r⟩ => ⟨⟨N1, N2, e3⟩, L, S, p, _, he, r⟩

theorem Ended.sweptS [Oth] (he : Ended C L S p M1) (T : RetS C ac p M1 m) (Q : Stops C m0 t ac N) (hC : C.Alb) (hf : C.Fin) (hg : C.Pg) (hF : C.Fs ac) (hs : C.So ac) : SweptS C ac m0 m (mvL C.G C.M0 L) (qL L) p := by
  have ho := hC.ok.ok
  have out : ∀ a, (∀ i, i < 40 → ¬ Bw (C.ea i) a) → (∀ j, j < 8 → ¬ Bw (C.sa ac j) a) → C.M0 a = m0.mem a := fun a h1 h2 => (Q.kM a h2).trans (Q.em.fr a h1)
  have hP : Hp C.G m0.mem C.M0 := fun a h => (out a (fun i hi q => h.elim (ea_nh hC hf hg hi q) (hf.off i (by omega) a q)) fun j hj q => h.elim (hs.nh j hj a q).1 (hs.nh j hj a q).2).symm
  have fr : ∀ i, i < 28 → C.r (C.ea i) = m0.reg (frO.getD i 0) := fun i hi => by
    refine (Q.kM.rd (hf.loc.tp i (by omega)) fun j hj => hs.fr i hi j hj).trans ((Q.em.v i (by omega)).trans ?_)
    unfold Rcx.ev; rw [ite_eq_left hi]; unfold A64proof.A.rs; rw [ite_eq_right (fr31 i hi)]
  have sp : ∀ {c}, C.PdS ac c → ∀ {b}, c ≤ b → b < c + 8 → ∀ j, j < 8 → ¬ Bw (C.sa ac j) b := fun {c} h {b} h1 h2 j hj q => by
    have := hs.rt j hj _ h.1.1; have := h.2 j hj; unfold Bw at q; omega
  have pd : ∀ c, C.PdS ac c → C.r (UInt64.ofNat c) = read64 m0.mem (UInt64.ofNat c) := fun c h =>
    rd_agree (Nat.le_of_lt (hC.ok.rt c h.1.1).2.1) fun b h1 h2 => out b (fun i hi => Pd.apart hC hf hg h.1 hi h1 h2) (sp h h1 h2)
  have rg : ∀ i, i < 28 → m.reg (frO.getD i 0) = mvL C.G C.M0 L (m0.reg (frO.getD i 0)) := fun i hi => by
    have r := (he.rt _ (hg.fr i hi).1 (hg.fr i hi).2).mv he.inv
    rw [UInt64.ofNat_toNat] at r
    rw [T.reg i hi, r, fr i hi]
  have fx := T.fx.trans Q.fx.symm
  have nl : ∀ {y}, ¬ C.G.H y → ¬ (C.G.la ≤ y ∧ y < C.G.lb) := fun h q => h (.inr (.inr q))
  refine ⟨he.moved T.rh hC hf hP fun w h => ?_, he.kept T.rh hC hf, rg, fun c h => ?_, fun a h1 h2 h3 h4 h5 h6 h7 => ?_, T.x18.trans Q.x18.symm, T.sp.trans Q.sp.symm, ⟨congrArg Prod.fst fx, congrArg Prod.snd fx⟩, ?_, T.x24, T.x25,
    T.w.2.2.1, T.w.2.2.2.1, T.w.2.1, ⟨T.blk.1, T.blk.2.1⟩, fun y h1 h2 => (T.ar y h1 h2).1, T.flag, fun k z h1 h2 h3 => ?_, ?_⟩
  · rcases h with ⟨i, hi, rfl⟩ | ⟨c, h1, rfl⟩
    · exact ⟨_, hg.fr i hi, by rw [UInt64.ofNat_toNat]; exact fr i hi⟩
    · exact ⟨c, ⟨h1.1.1, h1.1.2.2⟩, pd c h1⟩
  · have r := hC.ok.rt c h.1.1
    rw [← pd c h, ← (he.rt c h.1.1 h.1.2.2).mv he.inv]
    refine rd_agree (Nat.le_of_lt r.2.1) fun b h1 h2 => ?_
    have := r.2.2 (b - c) (by omega); rw [show c + (b - c) = b by omega] at this
    exact T.off b this.2.1 (nl this.1) (fun i hi => Pd.apart hC hf hg h.1 hi h1 h2) fun i hi q => by have := hF.nd i hi c h.1.1; unfold Bw at q; omega
  · rw [T.off a h2 (nl h1) h5 h6, he.rest a h1 h2 h3 h4, out a h5 h7]
  · exact (T.pc.trans (T.reg 26 (by decide)).symm).trans (rg 26 (by decide))
  · have ft := he.inv.facts ho; have al := ho.al
    have pe := he.inv.pte hC.ok.wf ho
    have sz : ∀ o ∈ L, 16 ≤ o.n := fun o h => by rw [(he.inv.src o h).2]; exact hC.ok.wf.big (he.inv.src o h).1
    rw [T.rh.b2 k z h1 h2 (fun q => h3 (.inl q)) (fun q => h3 (.inr (.inr q))), he.inv.bit k z h1 h2, hP.bit k h1 h2, show (L.any fun o => (!k || o.k) && decide (gr C.G.pb o.q = gr C.G.pb z)) = false from ?_, Bool.or_false]
    rw [List.any_eq_false]
    intro o h r
    have r : gr C.G.pb o.q = gr C.G.pb z := by
      have := Bool.and_eq_true_iff.mp r; exact of_decide_eq_true this.2
    have f := ft.2.1 o h; have s := sz o h
    have c := ho.cov o.q (.inr (.inl ⟨f.2.2.1, by omega⟩))
    refine h3 (.inr (.inl ?_))
    unfold gr at r; omega
  · obtain ⟨-, -, -, -, v4, v5⟩ := Q.vals
    have e6 : C.tb + 136 = C.sa ac 6 := by unfold Rcx.tb; show C.da + 0x13000 + 136 = C.da + 0x13088; rw [UInt64.add_assoc]; rfl
    split
    · rename_i u
      refine (T.sl.2 fun z => ?_).1
      rw [e6, (v4 u).2] at z
      have := u.2.2.2; rw [z] at this; exact absurd this (Nat.not_lt_zero _)
    · rename_i u
      refine (T.sl0 (by rw [e6]; exact v5 u)).trans (rd_bytes (hF.lw.tp 11 (by decide)) fun y hy => ?_)
      have l := fun i (hi : i < 44) (n : (11 : Nat) ≠ i) => (hF.lw.ap 11 (by decide) i hi n).not hy
      refine (he.rest y (hF.nh 11 (by decide) y hy).1 (hF.nh 11 (by decide) y hy).2 (fun q => ?_) fun c hc q => ?_).trans (out y (fun i hi => (hF.ae 11 (by decide) i (by omega) (.inl (by decide))).not hy) fun j hj => (Q.ap 14 (by decide) j hj (by omega)).not hy)
      · have := hC.ok.stk.fit; have lt := hC.ok.stk.lt
        have q1 := l 4 (by decide) (by decide); have q2 := l 5 (by decide) (by decide)
        have e1 : (C.fa ac 4).toNat = C.sp - 16 := by show (UInt64.ofNat C.sp + 18446744073709551600).toNat = _; rw [UInt64.toNat_add, on lt]; show (C.sp + 18446744073709551600) % 2 ^ 64 = _; omega
        have e2 : (C.fa ac 5).toNat = C.sp - 8 := by show (UInt64.ofNat C.sp + 18446744073709551608).toNat = _; rw [UInt64.toNat_add, on lt]; show (C.sp + 18446744073709551608) % 2 ^ 64 = _; omega
        unfold Bw at q1 q2; unfold SB at q; omega
      · have := hF.nd 11 (by decide) c hc; rw [show C.fa ac 11 = ac + 48136 from rfl] at this; unfold Bw at hy; omega

theorem Stops.at_ (Q : Stops C m0 t ac N) (x : UInt64) : Stops C { m0 with pc := x } t ac N :=
  ⟨⟨Q.loc, Q.em, Q.sp, Q.lt, Q.x18, Q.fx, Q.who, Q.cnt, Q.sn, Q.ft, Q.old, Q.lo, Q.ts, Q.hi, Q.te, Q.sb, Q.pb, Q.b, Q.c⟩, Q.first, Q.tab, Q.band, Q.ln, Q.ap, Q.ae, Q.ea, Q.still, Q.mem⟩
theorem SweptS.at_ (s : SweptS C ac { m0 with pc := x } m ρ q p) : SweptS C ac m0 m ρ q p :=
  ⟨s.mv, s.kept, s.reg, s.rt, s.rest, s.x18, s.sp, s.fx, s.pc, s.x24, s.x25, s.w40, s.w48, s.wEE, s.blk, s.ar, s.flag, s.bits, s.ae⟩

/-- **`blr x28`, the other threads stopped**: a collection does what is asked of one, to all of them.  The outside world is asked the time twice. -/
theorem call_stoppedQ [Oth] [Oth.Nr] {κ : Nat → Ans} {l : List KEv} (Q : Stops C m0 (κ l.length).ret ac N) (HC : C.Als PL AL) (hA : C.G.At C.M0) (hf : C.Fin) (hg : C.Pg) (hF : C.Fs ac) (hs : C.So ac) (h1 : C.EntC) (h2 : C.Code) (h3 : C.FinC)
    (h4 : C.StpC) (h5 : C.StrC) (h6 : C.RelC) (h7 : 4 ≤ C.A) (h8 : fetch C.code C.base (C.A - 4) = some trampW) (hp : m0.pc = UInt64.ofNat (C.A - 4)) (o : C.Oe) (os : Ow (C.sa ac) 31) (oF : Ow (C.fa ac) 52) :
    RchK κ C.code C.base m0 l (fun m l' => (∃ N1 N2, l' = ⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l) ∧ ∃ ρ q p, SweptS C ac m0 m ρ q p) := by
  have lt : C.A < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h2.s.top
  have pc0 : m0.pc.toNat = C.A - 4 := by rw [hp]; exact on (by omega)
  have st : mstep C.code C.base m0 = some { m0 with pc := m0.pc + UInt64.ofInt (4 * 1279) } := by
    have e : exec (.b 1279) m0 = { m0 with pc := m0.pc + UInt64.ofInt (4 * 1279) } := rfl
    unfold mstep; rw [pc0, h8]; simp only [tramp_dec]; rw [e]
  have go : Rch C.code C.base (fun m => m = { m0 with pc := m0.pc + UInt64.ofInt (4 * 1279) }) m0 := .one st (by
    have e : mtouch C.code C.base m0 = [] := by unfold mtouch; rw [pc0, h8]; simp only [Option.bind_some, tramp_dec]; rfl
    rw [e]; intro _ h; cases h) rfl (.inl Oth.Nr.r)
  refine go.kt.bind fun m1 l1 ⟨e, el⟩ => ?_
  subst e; subst el
  refine (coll_stopped (Q.at_ (m0.pc + UInt64.ofInt (4 * 1279))) HC hA hf hg hF h1 h2 h3 h4 h5 h6 ?_ o os oF).mono fun m l' ⟨a, _, _, _, _, he, T⟩ => ⟨a, _, _, _, (he.sweptS T (Q.at_ (m0.pc + UInt64.ofInt (4 * 1279))) HC.toAlb hf hg hF hs).at_⟩
  show m0.pc + UInt64.ofInt (4 * 1279) = _
  rw [hp, show (4 * 1279 : Int) = ((5116 : Nat) : Int) by rfl, ofInt_nat, ← UInt64.ofNat_add]; congr 1; omega
/-- The same, no others being spoken of. -/
theorem call_stopped {κ : Nat → Ans} {l : List KEv} (Q : Stops C m0 (κ l.length).ret ac N) (HC : C.Als PL AL) (hA : C.G.At C.M0) (hf : C.Fin) (hg : C.Pg) (hF : C.Fs ac) (hs : C.So ac) (h1 : C.EntC) (h2 : C.Code) (h3 : C.FinC)
    (h4 : C.StpC) (h5 : C.StrC) (h6 : C.RelC) (h7 : 4 ≤ C.A) (h8 : fetch C.code C.base (C.A - 4) = some trampW) (hp : m0.pc = UInt64.ofNat (C.A - 4)) :
    GoesK κ C.code C.base m0 l (fun m l' => (∃ N1 N2, l' = ⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l) ∧ ∃ ρ q p, SweptS C ac m0 m ρ q p) := (call_stoppedQ Q HC hA hf hg hF hs h1 h2 h3 h4 h5 h6 h7 h8 hp .none .none .none).go
end
end A64proof.Gcr
