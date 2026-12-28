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

section
variable {C : Rcx} {L : List Ob} {S : Nat → Prop} {p : Nat} {M1 N : Nat → UInt8} {m m0 : A64proof.A} {t ac x : UInt64} {PL : Nat → List Ob} {AL : List Ob} {ρ : UInt64 → UInt64} {q : Nat → Nat}

/-- **A collection**, the other threads stopped. -/
theorem coll_stopped {κ : Nat → Ans} {l : List KEv} (Q : Stops C m0 (κ l.length).ret ac N) (HC : C.Als PL AL) (hA : C.G.At C.M0) (hf : C.Fin) (hg : C.Pg) (hF : C.Fs ac) (h1 : C.EntC) (h2 : C.Code) (h3 : C.FinC)
    (h4 : C.StpC) (h5 : C.StrC) (h6 : C.RelC) (hp : m0.pc = UInt64.ofNat (C.A + 4 * 1278)) :
    GoesK κ C.code C.base m0 l (fun m' l' => (∃ N1 N2, l' = ⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l) ∧ ∃ L S p M1, Ended C L S p M1 ∧ RetS C ac p M1 m') := by
  refine (stop_ok Q h1 h4 hp).bind fun m1 l1 ⟨⟨N1, e1⟩, R1, a, b, c, d, e, H⟩ => ?_
  subst e1
  refine (roots_stopped HC h2 h5 a hA b c e H).k.bind fun m2 l2 ⟨⟨L, S, p, R2, he, cx, r31, r21, r26, _, r18, H2⟩, e2⟩ => ?_
  subst e2
  exact (fin_stopped he HC hA hf hg hF h3 h6 ⟨cx.rg, of_n r31, r21, r18⟩ r26 H2).mono fun m3 l3 ⟨⟨N2, e3⟩, r⟩ => ⟨⟨N1, N2, e3⟩, L, S, p, _, he, r⟩

theorem Ended.sweptS (he : Ended C L S p M1) (T : RetS C ac p M1 m) (Q : Stops C m0 t ac N) (hC : C.Alb) (hf : C.Fin) (hg : C.Pg) (hF : C.Fs ac) (hs : C.So ac) : SweptS C ac m0 m (mvL C.G C.M0 L) (qL L) p := by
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
    T.w.2.2.1, T.w.2.2.2.1, T.w.2.1, ⟨T.blk.1, T.blk.2.1⟩, fun y h1 h2 => (T.ar y h1 h2).1, T.flag⟩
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

theorem Stops.at_ (Q : Stops C m0 t ac N) (x : UInt64) : Stops C { m0 with pc := x } t ac N :=
  ⟨⟨Q.loc, Q.em, Q.sp, Q.lt, Q.x18, Q.fx, Q.who, Q.cnt, Q.sn, Q.ft, Q.old, Q.lo, Q.ts, Q.hi, Q.te, Q.sb, Q.pb, Q.b, Q.c⟩, Q.first, Q.tab, Q.band, Q.ln, Q.ap, Q.ae, Q.ea, Q.still, Q.mem⟩
theorem SweptS.at_ (s : SweptS C ac { m0 with pc := x } m ρ q p) : SweptS C ac m0 m ρ q p :=
  ⟨s.mv, s.kept, s.reg, s.rt, s.rest, s.x18, s.sp, s.fx, s.pc, s.x24, s.x25, s.w40, s.w48, s.wEE, s.blk, s.ar, s.flag⟩

/-- **`blr x28`, the other threads stopped**: a collection does what is asked of one, to all of them.  The outside world is asked the time twice. -/
theorem call_stopped {κ : Nat → Ans} {l : List KEv} (Q : Stops C m0 (κ l.length).ret ac N) (HC : C.Als PL AL) (hA : C.G.At C.M0) (hf : C.Fin) (hg : C.Pg) (hF : C.Fs ac) (hs : C.So ac) (h1 : C.EntC) (h2 : C.Code) (h3 : C.FinC)
    (h4 : C.StpC) (h5 : C.StrC) (h6 : C.RelC) (h7 : 4 ≤ C.A) (h8 : fetch C.code C.base (C.A - 4) = some trampW) (hp : m0.pc = UInt64.ofNat (C.A - 4)) :
    GoesK κ C.code C.base m0 l (fun m l' => (∃ N1 N2, l' = ⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l) ∧ ∃ ρ q p, SweptS C ac m0 m ρ q p) := by
  have lt : C.A < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h2.s.top
  have pc0 : m0.pc.toNat = C.A - 4 := by rw [hp]; exact on (by omega)
  have st : mstep C.code C.base m0 = some { m0 with pc := m0.pc + UInt64.ofInt (4 * 1279) } := by
    have e : exec (.b 1279) m0 = { m0 with pc := m0.pc + UInt64.ofInt (4 * 1279) } := rfl
    unfold mstep; rw [pc0, h8]; simp only [tramp_dec]; rw [e]
  have go : Rch C.code C.base (fun m => m = { m0 with pc := m0.pc + UInt64.ofInt (4 * 1279) }) m0 := ⟨_, .one st, rfl⟩
  refine go.k.bind fun m1 l1 ⟨e, el⟩ => ?_
  subst e; subst el
  refine (coll_stopped (Q.at_ (m0.pc + UInt64.ofInt (4 * 1279))) HC hA hf hg hF h1 h2 h3 h4 h5 h6 ?_).mono fun m l' ⟨a, _, _, _, _, he, T⟩ => ⟨a, _, _, _, (he.sweptS T (Q.at_ (m0.pc + UInt64.ofInt (4 * 1279))) HC.toAlb hf hg hF hs).at_⟩
  show m0.pc + UInt64.ofInt (4 * 1279) = _
  rw [hp, show (4 * 1279 : Int) = ((5116 : Nat) : Int) by rfl, ofInt_nat, ← UInt64.ofNat_add]; congr 1; omega
end
end A64proof.Gcr
