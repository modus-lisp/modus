import A64proof.Proofs.Ready
import A64proof.Proofs.Once

/-!
# Runs through collections, with nothing asked of the collector

`function_returns` takes what each collection does from `Env.gc`, and asks (`Env.Gcs`) that the collector does that.  Here `Env.gc` is what the collector is proved to do: `Env.st`, for a run
of the machine from a given state.  `Settled`: what must be so of the process and of the image for that.  `settled_returns`: a run of the program from there is one of the machine.
`settled_gc`: when the run comes to the collector with `n` entries in the log, `Env.gc n` is what `Swept` says of that call.
-/
namespace A64proof.Gcr
open Mvmproof A64proof

/-- The environment with the collections `g`. -/
abbrev wi (E : Env) (g : Nat → Gc) : Env := { E with gc := g }

section
variable {E : Env} {g : Nat → Gc} {G : Geo} {base : Nat} {a va tp : UInt64} {M : Nat → UInt8} {m m' : A64proof.A} {l l' : List KEv} {c : Gc}
theorem _root_.A64proof.AtGc.wi (h : AtGc E base a M va tp m) : AtGc (wi E g) base a M va tp m :=
  ⟨h.pc, h.r28, h.r18, h.low, h.top, h.r24, h.heap, h.cfg, h.al, h.tp, h.r30, h.r25⟩
theorem _root_.A64proof.AtGc.un (h : AtGc (Gcr.wi E g) base a M va tp m) : AtGc E base a M va tp m :=
  ⟨h.pc, h.r28, h.r18, h.low, h.top, h.r24, h.heap, h.cfg, h.al, h.tp, h.r30, h.r25⟩
theorem Ready.un (h : Ready (Gcr.wi E g) G M va tp) : Ready E G M va tp :=
  ⟨h.ok, h.kept, h.mine, h.pb, h.b, h.c, h.lo, h.ts, h.hi, h.te, h.who, h.cnt, h.sn, h.ft, h.od, h.old, h.fc, h.c88, h.la, h.sz, h.pos, h.te64, h.cv, h.b7, h.al, h.tsp, h.sb, h.s0, h.s1, h.s2, h.s3, h.stk, h.own,
    h.kap, h.ap, h.rt, h.d88, h.fix⟩
theorem _root_.A64proof.Env.Ok.un (h : (Gcr.wi E g).Ok) : E.Ok := ⟨h.hi, h.cfg, h.apart, h.tab, h.bitsT, h.hT, h.bits⟩
theorem _root_.A64proof.Env.Ok.wi (h : E.Ok) : (Gcr.wi E g).Ok := ⟨h.hi, h.cfg, h.apart, h.tab, h.bitsT, h.hT, h.bits⟩
theorem did_wi (h : c.Did E m l m' l') : c.Did (Gcr.wi E g) m l m' l' := ⟨h.pc, h.tq, ⟨h.seen.reg, h.seen.sp, h.seen.mem⟩, h.log⟩
end

/-- One collection: `x` is what the machine is after it, and its log, and what it did.  `H` says which spaces a heap may have, and where the thread's window may be. -/
def Cl (E : Env) (H : Geo → UInt64 → Prop) (code : List UInt32) (base : Nat) (a : UInt64) (m : A64proof.A) (l : List KEv) (x : A64proof.A × List KEv × Gc) : Prop :=
  ∃ n M va tp G t ρ q p N1 N2, runK E.kern code base n (m, l) = some (x.1, x.2.1) ∧ AtGc E base a M va tp m ∧ H G tp ∧ Ready E G M va tp ∧ Swept (rcx E G m M code base a t) m x.1 ρ q p ∧
    x.2.1 = ⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l ∧ x.2.2 = gcM x.1 ρ N1 N2

/-- What a program must have brought about. -/
def Pre (E : Env) (H : Geo → UInt64 → Prop) (M : Nat → UInt8) (va tp : UInt64) : Prop := ∃ G, H G tp ∧ Ready E G M va tp

/-- What `gc n` says if there is no collection of that number: that nothing is changed since `m0`. -/
def same (m0 : A64proof.A) : Gc := { mem := m0.mem, va := m0.reg 24, vl := m0.reg 25 }

/-- `E` with the collections of the machine's run from `m0`, the kernel having been asked `l0`. -/
noncomputable def _root_.A64proof.Env.st (E : Env) (H : Geo → UInt64 → Prop) (code : List UInt32) (base k : Nat) (a : UInt64) (m0 : A64proof.A) (l0 : List KEv) : Env :=
  wi E (gcOf E.kern (blank code k) base a (Cl E H code base a) (Pre E H) (same m0) (m0, l0))

/-- The image has the collector, whose first word is its word `k`, at `a`. -/
structure Settled (E : Env) (code : List UInt32) (base k : Nat) (a : UInt64) : Prop where
  env : E.Ok
  coll : CollAt code base a
  lt : k < code.length
  at_ : a.toNat = base + 4 * k

section
variable {E : Env} {H : Geo → UInt64 → Prop} {code : List UInt32} {base k : Nat} {a : UInt64} {m0 m : A64proof.A} {l0 l : List KEv} {Q : A64proof.A → List KEv → Prop} {M : Nat → UInt8} {va tp : UInt64}
  {x : A64proof.A × List KEv × Gc}

/-- **The collector runs** when it is called with a heap that is ready. -/
theorem cl_of (hs : Settled E code base k a) (h : AtGc E base a M va tp m) (r : Pre E H M va tp) : ∃ x, Cl E H code base a m l x := by
  obtain ⟨G, hg, r⟩ := r
  have c := ready_at (t := (E.kern l.length).ret) h r hs.coll
  obtain ⟨n, m', l', h1, ⟨N1, N2, h2⟩, ρ, q, p, h3⟩ := coll_call (κ := E.kern) (l := l) c.ent c.all c.ar c.fi c.pg c.entC c.cod c.finC c.a4 c.tr c.pc
  exact ⟨(m', l', gcM m' ρ N1 N2), n, M, va, tp, G, _, ρ, q, p, N1, N2, h1, h, hg, r, h3, h2, rfl⟩

theorem cl_did (hs : Settled E code base k a) (h : Cl E H code base a m l x) : x.2.2.Did E m l x.1 x.2.1 := by
  obtain ⟨m', l', g⟩ := x
  obtain ⟨n, M, va, tp, G, t, ρ, q, p, N1, N2, -, h2, -, h4, h5, h6, h7⟩ := h
  dsimp only at h5 h6 h7 ⊢
  subst h6 h7; exact did_of h2 h4 hs.env hs.coll h5

theorem cl_len : ∀ m l x, Cl E H code base a m l x → l.length < x.2.1.length := fun m l x h => by
  obtain ⟨n, M, va, tp, G, t, ρ, q, p, N1, N2, -, -, -, -, -, h6, -⟩ := h
  rw [h6]; simp only [List.length_cons]; omega

theorem cl_fix (hs : Settled E code base k a) (h : Cl E H code base a m l x) {w : UInt64} (hw : (E.lo ≤ w.toNat ∧ w.toNat ≤ E.hi) ∨ ∃ b, w.toNat = base + 4 * b) : x.2.2.ρ w = w := by
  obtain ⟨n, M, va, tp, G, t, ρ, q, p, N1, N2, -, -, -, h4, h5, -, h7⟩ := h
  rw [h7]
  have b4 := hs.coll.base4
  exact h5.mv.non _ (no_ptr h4.ok h4.stk (hw.imp id fun ⟨b, e⟩ => by omega))

/-- It leaves addresses alone, whichever collection it is. -/
theorem st_ok (hs : Settled E code base k a) : (E.st H code base k a m0 l0).GcOk base := by
  have key : ∀ n (w : UInt64), ((E.lo ≤ w.toNat ∧ w.toNat ≤ E.hi) ∨ ∃ b, w.toNat = base + 4 * b) → ((E.st H code base k a m0 l0).gc n).ρ w = w := fun n w hw => by
    show (gcOf _ _ _ _ _ _ _ _ n).ρ w = w
    unfold gcOf; split
    · rename_i h; exact cl_fix hs (Classical.choose_spec (Classical.choose_spec h).choose_spec.2.2.2.2) hw
    · rfl
  exact ⟨fun n w h1 h2 => key n w (.inl ⟨h1, h2⟩), fun n w b h => key n w (.inr ⟨b, h⟩)⟩

theorem tr17 (hs : Settled E code base k a) : code[k]? = some trampW := by
  obtain ⟨-, -, -, c4⟩ := hs.coll.all ⟨code, base, a.toNat + 4, { pb := 0, pe := 0, b := 0, c := 0, lo := 0, hi := 0, ts := 0, te := 0, la := 0, lb := 0 }, fun _ => 0, 0, 0, (0, fun _ => ⟨0, 0⟩), 0, 0, fun _ => False, fun _ => False, 0x10000040, 0, 0, 0, fun _ => False⟩ rfl rfl rfl
  have : fetch code base (a.toNat + 4 - 4) = some trampW := c4
  rw [Nat.add_sub_cancel, hs.at_] at this
  unfold fetch at this
  rwa [ite_eq_left ⟨by omega, by omega⟩, show (base + 4 * k - base) / 4 = k by omega] at this
theorem ne17 (hs : Settled E code base k a) : code[k]? ≠ some wLit17 := by rw [tr17 hs]; exact fun q => absurd (Option.some.inj q) (by unfold trampW wLit17; decide)

local notation "𝐄" => E.st H code base k a m0 l0
local notation "𝐦" => mac E.kern (blank code k) base a (Cl E H code base a) (m0, l0)

/-- The machine's own run goes there too. -/
theorem mac_run (hs : Settled E code base k a) : ∀ i {s}, 𝐦 i = some s → ∃ n, runK E.kern code base n (m0, l0) = some s
  | 0, _, h => ⟨0, h⟩
  | i + 1, s, h => by
    obtain ⟨s1, e, q⟩ := Option.bind_eq_some_iff.mp (show (𝐦 i).bind _ = some s from h)
    obtain ⟨n, r⟩ := mac_run hs i e
    suffices ∃ n, runK E.kern code base n s1 = some s from this.elim fun n2 r2 => ⟨n + n2, by rw [runK_add, r]; exact r2⟩
    unfold nxt at q; split at q
    · rename_i s2 e2; cases q
      have ne : s1.1.pc.toNat ≠ base + 4 * k := fun c => by rw [step_blank0 (m := s1.1) (l := s1.2) hs.lt c] at e2; cases e2
      rw [step_blank (m := s1.1) (l := s1.2) hs.lt (ne17 hs) ne] at e2
      exact ⟨1, by simp only [runK]; rw [show (s1.1, s1.2) = s1 from rfl] at e2; rw [e2]; rfl⟩
    · split at q
      · rename_i c; cases q
        obtain ⟨n, _, _, _, _, _, _, _, _, _, _, r2, _⟩ := Classical.choose_spec c.2
        exact ⟨n, r2⟩
      · cases q

/-- **At a call the program has made ready**, `E.st` says what is about to happen. -/
theorem st_at (hs : Settled E code base k a) {i : Nat} (hi : 𝐦 i = some (m, l)) (h : AtGc E base a M va tp m) (r : Pre E H M va tp) :
    ∃ x, Cl E H code base a m l x ∧ 𝐦 (i + 1) = some (x.1, x.2.1) ∧ (𝐄).gc l.length = { x.2.2 with pre := Pre E H } := by
  have b0 := step_blank0 (κ := E.kern) (l := l) hs.lt (show m.pc.toNat = base + 4 * k by rw [h.pc, hs.at_])
  obtain ⟨x, h1, h2, h3⟩ := gcOf_at (Pre := Pre E H) cl_len ⟨i, hi, b0, h.pc, rfl, cl_of hs h r⟩
  exact ⟨x, h1, by show (𝐦 i).bind _ = _; rw [hi]; exact h2, h3⟩

theorem gcOf_pre {κ : Nat → Ans} {code' : List UInt32} {C : A64proof.A → List KEv → A64proof.A × List KEv × Gc → Prop} {P : (Nat → UInt8) → UInt64 → UInt64 → Prop} {s0 : A64proof.A × List KEv} {d : Gc} {n : Nat} :
    (gcOf κ code' base a C P d s0 n).pre = P := by unfold gcOf; split <;> rfl

/-- **A run in which the collector is one step** is a run of the machine. -/
theorem goes_mac (hs : Settled E code base k a) (h : GoesG (𝐄).gc 𝐄 E.kern (blank code k) base a Q m l) {i : Nat} (hi : 𝐦 i = some (m, l)) : ∃ i m' l', 𝐦 i = some (m', l') ∧ Q m' l' := by
  induction h generalizing i with
  | here q => exact ⟨i, _, _, hi, q⟩
  | step s _ ih => exact ih (i := i + 1) (by show (𝐦 i).bind _ = _; rw [hi, Option.bind_some]; unfold nxt; rw [s])
  | @coll m l M va tp x y _ ih =>
    have y : Pre E H M va tp := by have := y; unfold A64proof.Env.st at this; dsimp only at this; rwa [gcOf_pre] at this
    obtain ⟨x, h1, h2, h3⟩ := st_at hs hi x.un y
    refine ih x.1 x.2.1 ?_ h2
    rw [h3]
    have d := cl_did hs h1
    exact did_wi ⟨d.pc, d.tq, ⟨d.seen.reg, d.seen.sp, d.seen.mem⟩, d.log⟩
theorem goes_run (hs : Settled E code base k a) (h : GoesG (𝐄).gc 𝐄 E.kern (blank code k) base a Q m0 l0) : GoesK E.kern code base m0 l0 Q := by
  obtain ⟨i, m', l', h1, h2⟩ := goes_mac hs h (i := 0) rfl
  obtain ⟨n, r⟩ := mac_run hs i h1
  exact ⟨n, m', l', r, h2⟩

/-- **What a collection of the run is**: if the run comes, with `n` entries in the log, to the collector as `X` says, and that is as it asks, then `Env.gc n` is what the collector then did to the
program's words (`Swept`). -/
theorem gc_is (hs : Settled E code base k a) {n : Nat} {X : A64proof.A → Prop} (h : GoesG (𝐄).gc 𝐄 E.kern (blank code k) base a (fun m l => X m ∧ l.length = n) m0 l0)
    (hx : ∀ m, X m → AtGc E base a M va tp m) (r : Pre E H M va tp) :
    ∃ m1 m2 M1 va1 tp1 G t ρ q p N1 N2, X m1 ∧ AtGc E base a M1 va1 tp1 m1 ∧ H G tp1 ∧ Ready E G M1 va1 tp1 ∧ Swept (rcx E G m1 M1 code base a t) m1 m2 ρ q p ∧
      (𝐄).gc n = { gcM m2 ρ N1 N2 with pre := Pre E H } := by
  obtain ⟨i, m1, l1, h1, h2, rfl⟩ := goes_mac hs h (i := 0) rfl
  obtain ⟨⟨m2, l2, g2⟩, ⟨n, M1, va1, tp1, G, t, ρ, q, p, N1, N2, -, c2, c3, c4, c5, -, c7⟩, -, e⟩ := st_at hs h1 (hx _ h2) r
  dsimp only at c7 c5
  exact ⟨m1, m2, M1, va1, tp1, G, t, ρ, q, p, N1, N2, h2, c2, c3, c4, c5, by rw [e, c7]⟩

/-! ## The words that the program holds -/

theorem rt_fr : ∀ p ∈ rtR, frO.idxOf p < 28 ∧ frO.getD (frO.idxOf p) 0 = p := by decide

/-- **What a run's activations hold the collector knows**, wherever they have it. -/
theorem known_of {E : Env} {G : Geo} {M : Nat → UInt8} {va tp a t : UInt64} {code : List UInt32} {base : Nat} {m : A64proof.A} (h : AtGc E base a M va tp m) (r : Ready E G M va tp) {x : UInt64} (hx : Rooted E.hi m x) :
    (rcx E G m M code base a t).Kn m x := by
  rcases hx with ⟨p, hp, e⟩ | ⟨c, c1, c2, c3, e⟩
  · obtain ⟨q1, q2⟩ := rt_fr p hp
    exact .inl ⟨_, q1, by rw [q2]; exact e.symm⟩
  · have e0 := at_sp h (G := G) (M := M) (code := code) (t := t) r.s1
    have l0 := h.low; have l1 := r.s1; have l2 := r.s2
    refine .inr ⟨c, ⟨.inl ⟨38 + (c - m.sp.toNat) / 8, by omega, by omega⟩, fun i hi q => ?_, id⟩, e.symm⟩
    have b : Bw ((rcx E G m M code base a t).ea i) c := by unfold Bw; omega
    by_cases d : i < 29
    · have := (fr_sb h r d b).2; omega
    · exact ((r.kap _ (hbL h.tp (show 29 ≤ i by omega) (by omega) (by omega))).2 _ b).2.2 (by unfold Env.Sb; omega)

/-! ## The program's runs -/

variable {P : Prog} {ent obj : Nat → Nat} {adr : Nat → Nat → Nat} {cch : Nat → Nat → Cache} {f z hd : Nat} {F : Fn} {s t r : S} {up : List (Option UInt64)} {ce : Option UInt64} {L : List Hfr} {w w' : List Ev}
  {K Kt Kr : Nat → Bool} {R : End} {gs : List Nat}

theorem entry_wi {i : Loc} {g : Nat → Gc} (h : Entry E K s up ce m) : Entry (wi E g) K s up ce m :=
  ⟨h.env.wi, h.regs, h.spill, h.r18, h.room, h.top, h.heap, h.cfg, h.args, h.cenv⟩

/-- **A function's run from `m0`, its collections being those of the machine.**  The program is where the code is shown to have it without the collector's first word (`blank`), so that
nothing of it is taken for a call. -/
theorem settled_goes (hs : Settled E code base k a) (hP : Placed P (blank code k) base ent obj adr cch) (hf : P.fn f = some F) (h : Runs 𝐄 P f 0 z (start s up ce hd hd w) K R)
    (hp : P.pad f = none ∧ m0.pc.toNat = base + 4 * ent f ∨ m0.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m0) (hz : m0.sp.toNat = E.lo + z) (htp : m0.tp = tpOf E w) (hW : Win E.fs L m0.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l0)
    (h28 : m0.reg 28 = a) :
    GoesG (𝐄).gc 𝐄 E.kern (blank code k) base a (fun m' l' => @Fin (Loc.of F.n (hP.size f F hf)) 𝐄 m0 L hd R m' ∧ Asked (blank code k) base E.O R m' l') m0 l0 := by
  have := enter_ok hP hf (runs_ok (st_ok hs) hP h) (entry_wi hE) hz htp hW hL (Nat.le_refl _) .none hp hlog
  rwa [h28] at this

/-- **It returns**, with nothing taken for granted of the collector. -/
theorem settled_returns (hs : Settled E code base k a) (hP : Placed P (blank code k) base ent obj adr cch) (hf : P.fn f = some F)
    (h : Runs 𝐄 P f 0 z (start s up ce hd hd w) K (.ret r Kr w' gs))
    (hp : P.pad f = none ∧ m0.pc.toNat = base + 4 * ent f ∨ m0.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m0) (hz : m0.sp.toNat = E.lo + z) (htp : m0.tp = tpOf E w) (hW : Win E.fs L m0.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l0)
    (h28 : m0.reg 28 = a) : GoesK E.kern code base m0 l0 (Back 𝐄 gs L r Kr w' m0) :=
  goes_run hs ((settled_goes hs hP hf h hp hE hz htp hW hL hlog h28).mono fun _ _ ⟨F, o⟩ => F.back hL o.1)

/-- **What a collection was**: if the run comes to a GC check that finds no room, the heap being ready there, then the collection there, of number `w'.length`, is what `Swept` says, and every word
that the run's activations hold there (`W`) is one that it reached. -/
theorem settled_gc {W : Bool → UInt64 → Prop} (hs : Settled E code base k a) (hP : Placed P (blank code k) base ent obj adr cch) (hf : P.fn f = some F)
    (h : Runs 𝐄 P f 0 z (start s up ce hd hd w) K (.coll t Kt w' gs W)) (h17 : Kt 17 = false) (h18 : Kt 18 = false) (hv0 : t.reg 18 ≠ 0) (r : Pre E H t.mem (t.reg 17) (tpOf E w'))
    (hp : P.pad f = none ∧ m0.pc.toNat = base + 4 * ent f ∨ m0.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m0) (hz : m0.sp.toNat = E.lo + z) (htp : m0.tp = tpOf E w) (hW : Win E.fs L m0.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l0)
    (h28 : m0.reg 28 = a) (h8 : m0.sp.toNat % 8 = 0) :
    ∃ m1 m2 M1 va1 tp1 G t' ρ q p N1 N2, AtColl 𝐄 m0 t Kt w' gs W m1 ∧ AtGc E base a M1 va1 tp1 m1 ∧ H G tp1 ∧ Ready E G M1 va1 tp1 ∧ Swept (rcx E G m1 M1 code base a t') m1 m2 ρ q p ∧
      (∀ h x, W h x → Reach G m1.mem ((rcx E G m1 M1 code base a t').Kn m1) x) ∧ (𝐄).gc w'.length = { gcM m2 ρ N1 N2 with pre := Pre E H } := by
  have top := @Entry.top (Loc.of F.n (hP.size f F hf)) _ _ _ _ _ _ hE
  obtain ⟨m1, m2, M1, va1, tp1, G, t', ρ, q, p, N1, N2, ⟨X, -⟩, y1, y2, y3, y4, y5⟩ := gc_is (n := w'.length) (X := fun m => AtColl 𝐄 m0 t Kt w' gs W m ∧ ∃ b, (m.reg 30).toNat = base + 4 * b) hs
    ((settled_goes hs hP hf h hp hE hz htp hW hL hlog h28).mono fun _ _ ⟨F, o⟩ => ⟨⟨F, o.2.2 trivial⟩, o.1.length⟩)
    (fun m ⟨T, b⟩ => ⟨T.pc.trans h28, T.r28.trans h28, T.r18, T.low, by have := T.top; omega, T.regs 17 24 rfl h17, T.heap, T.cfg, by obtain ⟨k, e⟩ := T.al; omega, T.tp, b, by rw [T.regs 18 25 rfl h18]; exact hv0⟩) r
  exact ⟨m1, m2, M1, va1, tp1, G, t', ρ, q, p, N1, N2, X, y1, y2, y3, y4, fun h x hx => .kn (known_of y1 y3 (X.held h x hx)), y5⟩
end
end A64proof.Gcr
