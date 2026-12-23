import A64proof.Program
import A64proof.Proofs.Cold

/-!
# Slice 6: a function returns

`runs_ok`: when the program is in memory (`Placed`) and the spec has a run of function `f` to its
`:ret` (`Runs`), the machine, started where the spec is, comes back to the address that was in x30
when `f` was entered, with SP, x29, x30, x27 and V4-V13 as they were, the spec's result in the registers
and the heap, and every byte of the caller's stack as it was.  By induction on the run: a call uses
the theorem for the callee's run.
-/

namespace A64proof
open Mvmproof

/-! ## The callee, from the caller's side -/

section
variable [Loc] {c : Ctx} {K K1 : Nat → Bool} {B : Act} {m m1 m2 : A}

theorem saved_reg {v p : Nat} (hp : phys v = some p) (h : 4 ≤ v ∧ v ≤ 15) : ∃ o, (o, p) ∈ saves ∧ p ≠ 30 := by
  rcases phys_cases hp with ⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|
    ⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩
  all_goals first
    | omega
    | exact ⟨16, by decide, by decide⟩
    | exact ⟨24, by decide, by decide⟩
    | exact ⟨32, by decide, by decide⟩
    | exact ⟨40, by decide, by decide⟩
    | exact ⟨48, by decide, by decide⟩
    | exact ⟨64, by decide, by decide⟩
    | exact ⟨72, by decide, by decide⟩
    | exact ⟨80, by decide, by decide⟩
    | exact ⟨88, by decide, by decide⟩
    | exact ⟨96, by decide, by decide⟩

/-- `m1` is the caller's machine at the callee's entry; `m2` the one the callee returned. -/
theorem ARep.back (h : ARep c K B m) (hr : ∀ r, r ≠ 30 → r ≠ 16 → r ≠ 17 → m1.reg r = m.reg r) (hsp : m1.sp = m.sp) (hm : m1.mem = m.mem)
    {s1 : S} (R : Ret ⟨c.toEnv, m1⟩ s1 K1 m2) : ARep c (kBack K K1) (backA B s1) m2 := by
  have f1 := h.fp; have f2 := h.top; have f3 := h.geo; have f4 := h.env.hi; have f5 := Loc.lo; have f6 := h.low
  have r29 : m2.reg 29 = m.reg 29 := (R.saved (0, 29) (by decide)).trans (hr 29 (by decide) (by decide) (by decide))
  have rsp : m2.sp = m.sp := R.sp.trans hsp
  have up : ∀ x : Nat, m.sp.toNat ≤ x → x < c.hi → m2.mem x = m.mem x := fun x h1 h2 => by
    rw [← hm]; exact R.up x (by show m1.sp.toNat ≤ x; rw [hsp]; exact h1) h2
  have rd : ∀ a : UInt64, m.sp.toNat ≤ a.toNat → a.toNat + 8 ≤ c.hi → read64 m2.mem a = read64 m.mem a := fun a h1 h2 =>
    rd_congr (by omega) fun x x1 x2 => up x (by omega) (by omega)
  refine ⟨h.env, fun v hv hk => ?_, flagsOk_none _ rfl rfl, R.r18, R.r28.trans ((hr 28 (by decide) (by decide) (by decide)).trans h.r28), by rw [r29]; exact f1,
    by rw [r29, rsp]; exact f3, by rw [rsp]; exact f6, f2, R.heap, R.cfg, fun j w hj a e => ?_, fun i w hi hw a e => ?_,
    fun p hp a e => ?_, fun x x1 x2 => ?_, h.args, fun _ hw => nomatch hw⟩
  · show vget m2 v = if 4 ≤ v ∧ v ≤ 15 then B.s.reg v else s1.reg v
    unfold kBack at hk
    by_cases h4 : 4 ≤ v ∧ v ≤ 15
    · rw [if_pos h4] at hk ⊢
      rw [← h.regs v hv hk]
      unfold vget
      cases hp : phys v with
      | some p =>
        obtain ⟨o, ho, h30⟩ := saved_reg hp h4
        exact (R.saved _ ho).trans (hr p h30 (phys_ok hp).2.1 (phys_ok hp).2.2.1)
      | none =>
        have hv' := phys_none hv hp
        have := vslot_nat h.big hv'
        simp only
        rw [vslot_eq r29, rd _ (by omega) (by omega)]
    · rw [if_neg h4] at hk ⊢
      split at hk
      · rename_i h16
        unfold vget
        cases hp : phys v with
        | some p => exact R.regs v p hp h16 hk
        | none => have := phys_none hv hp; omega
      · cases hk
  · have hj' : j < B.stack.length := (List.getElem?_eq_some_iff.mp hj).1
    rw [rsp] at e
    rw [rd a (by omega) (by omega)]; exact h.stk j w hj a e
  · rw [r29] at e
    have : 8 * i + 80 < Loc.L := by unfold nslots at hi; omega
    rw [rd a (by omega) (by omega)]; exact h.slots i w hi hw a e
  · rw [r29] at e
    have := saves_le p hp
    rw [rd a (by omega) (by omega)]; exact h.save p hp a e
  · rw [up x (by omega) x2]; exact h.up x x1 x2

/-- `call-ind`: to the address, untagged, with the next instruction's in x30. -/
theorem callInd_ok {q : Nat} (hq : okReg q) {code : List UInt32} {base i j : Nat} (hI : HasAt code i (callIndT q) j)
    (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) (hw : (vget m q).toNat % 16 = 3) :
    ∀ t, (vget m q - 3).toNat = base + 4 * t → Reach code base t m (fun m' => (∀ r, r ≠ 30 → r ≠ 16 → r ≠ 17 → m'.reg r = m.reg r) ∧
      m'.sp = m.sp ∧ m'.mem = m.mem ∧ (m'.reg 30).toNat = base + 4 * j) := by
  intro t ht
  obtain ⟨rfl, hI⟩ := hI
  have pq := ens_lt q (Or.inl rfl)
  have hl : (callIndT q).length = (ensureSrc q 16).1.length + 8 := by simp [callIndT]
  rw [hl] at hb ⊢
  unfold callIndT at hI
  refine ((seg_ensure hq (Or.inl rfl)).reach hp (by omega) ((List.prefix_append _ _).trans hI)).trans fun m1 hp1 ⟨a1, a2, a3, a4, _⟩ => ?_
  have h1 := prefix_right hI
  have q17 : (ensureSrc q 16).2 ≠ 17 := (ensure_ne17 q).1
  have s1 := (seg_cons (dec_movz (d := 17) (i := 15) (hw := 0) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_andReg (d := 17) (n := (ensureSrc q 16).2) (m := 17) (by decide) (by omega) (by decide)) <|
    seg_w (dec_subsImm (d := 31) (n := 17) (i := 3) (by decide) (by decide) (by decide))).reach hp1
      (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append [_, _, _] [_, _, _, _, _]).trans h1)
  refine s1.trans fun m2 hp2 e2 => ?_
  change _ = base + 4 * (i + (ensureSrc q 16).1.length + 3) at hp2
  rw [ex_movz (by decide), ex_andR (by decide), ex_cmpI (by decide)] at e2
  have fl : m2.fl = subF (vget m q &&& 15) 3 := by
    rw [e2]; simp only [A.put, A.next, A.setNZCV, A.fl, upd, A.rz, if_true, if_neg (show ¬ (17 : Nat) = 31 by decide),
      if_neg (show ¬ (ensureSrc q 16).2 = 31 by omega), if_neg q17, a1]; rfl
  have r2 : ∀ r, r ≠ 17 → m2.reg r = m1.reg r := fun r hr => by rw [e2]; simp [A.put, A.next, A.setNZCV, upd, hr]
  have mm2 : m2.mem = m1.mem := by rw [e2]; rfl
  have ms2 : m2.sp = m1.sp := by rw [e2]; rfl
  have e15 : vget m q &&& 15 = 3 := u64_eq (by
    rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact hw)
  have h2 := prefix_right (t := [eMovz 17 15 0, eAndReg 17 (ensureSrc q 16).2 17, eSubsImm 31 17 3]) h1
  refine (reach_bcond (j := i + (ensureSrc q 16).1.length + 3 + 1) (cc := 1) (off := 3) (dec_bcondTo (k := 3) (by decide) (by decide)) hp2 h2
    (by
      have : m2.cond 1 = false := by
        have h0 := cond_0 fl
        rw [e15] at h0
        have : m2.cond 1 = !m2.cond 0 := by simp [A.cond]
        rw [this, h0]; rfl
      rw [this]; simp) (by omega)).trans fun m3 hp3 e3 => ?_
  have h3 := prefix_right (t := [eBcondTo 1 3]) h2
  refine (reach_1 (j := i + (ensureSrc q 16).1.length + 3 + 1 + 1) (dec_subImm (d := 16) (n := (ensureSrc q 16).2) (i := 3) (by decide) (by omega) (by decide)) hp3 h3
    (by rw [ex_subI (by decide) pq]; exact pc_next hp3 (by omega))).trans fun m4 hp4 e4 => ?_
  rw [ex_subI (by decide) pq] at e4
  have h4 := prefix_right (t := [eSubImm 16 (ensureSrc q 16).2 3]) h3
  have h5 := reach_b (k := 2) (by decide) rfl hp4 (by omega) h4
  refine h5.trans fun m5 hp5 e5 => ?_
  have h6 := prefix_right (t := [eBTo 2, eSvc 0x511]) h4
  have r4 : m4.reg = upd m2.reg 16 (vget m q - 3) := by
    rw [e4, e3]; show upd m2.reg 16 (m2.reg _ - _) = _; rw [r2 _ q17, a1]; rfl
  have r5 : m5.reg = m4.reg := by rw [e5]
  refine (reach_1 (j := t) (dec_blr (by decide)) hp5 h6 (by
    show (m5.rz 16).toNat = _; rw [← ht]; show (m5.reg 16).toNat = _; rw [r5, r4]; simp [upd])).mono fun m6 e6 => ?_
  refine ⟨fun r h30 h16 h17 => ?_, ?_, ?_, ?_⟩
  · rw [e6]; show upd m5.reg 30 _ r = _; rw [r5, r4]; simp [upd, h16, h30, r2 r h17, a2 r h16]
  · rw [e6]; show m5.sp = _; rw [e5, e4, e3]; exact ms2.trans a4
  · rw [e6]; show m5.mem = _; rw [e5, e4, e3]; exact mm2.trans a3
  · rw [e6]; show (upd m5.reg 30 (m5.pc + 4) 30).toNat = _
    have := pc_next hp5 (by omega)
    simp only [upd, if_true]; rw [this]; omega

end

/-! ## Into a function and back out of it -/

section
variable {code : List UInt32} {base : Nat} {E : Env} {P : Prog} {ent obj : Nat → Nat} {adr : Nat → Nat → Nat} {cch : Nat → Nat → Cache}

theorem nslots_of {n : Nat} (h : n ≤ 256) : @nslots (Loc.of n h) = n := by
  show (localsOf n - 80) / 8 = n; unfold localsOf; omega

theorem Reach.tp {j : Nat} {m : A} {Q : A → Prop} (h : Reach code base j m Q) : Reach code base j m (fun m' => Q m' ∧ m'.tp = m.tp) := by
  obtain ⟨n, m', hr, hp, hq⟩ := h
  exact ⟨n, m', hr, hp, hq, run_tp hr⟩

theorem Goes.tp {m : A} {Q : A → Prop} (h : Goes code base m Q) : Goes code base m (fun m' => Q m' ∧ m'.tp = m.tp) := by
  obtain ⟨n, m', hr, hq⟩ := h
  exact ⟨n, m', hr, hq, run_tp hr⟩

/-- Instructions that write no known vreg but Vd keep the cache but for Vd. -/
theorem CInv.x {C : Cache} {B : Act} {K : Nat → Bool} {o : XOp} (h : CInv C B K) (ho : o.ok) (fs : UInt64) :
    CInv (match o.dst with | some d => C.kill d | none => C) { B with s := stepX fs B.s o } (kX o K) := by
  have reg : ∀ v, (∀ d, o.dst = some d → v ≠ d) → (stepX fs B.s o).reg v = B.s.reg v := by
    intro v hv
    cases o with
    | tls o => cases o <;> first | exact ho.elim | rfl | (simp only [stepX, stepT, S.set, S.clobber, upd]; rw [if_neg (hv _ rfl)])
    | skip _ | poll _ | u8set _ _ _ => rfl
    | lic _ _ _ | logi _ _ _ _ | chk _ _ _ _ _ | u8ref _ _ _ | arith _ _ _ _ | mulc _ _ _ _ | addi _ _ _ => simp only [stepX, S.set, S.clobber, upd]; rw [if_neg (hv _ rfl)]
  cases hd : o.dst with
  | none =>
    intro e he x hx
    obtain ⟨h1, h2⟩ := h e he x hx
    exact ⟨by unfold kX; rw [hd]; exact h1, (reg _ (by rw [hd]; intro d h; cases h)).trans h2⟩
  | some d =>
    intro e he x hx
    obtain ⟨h1, h2, h3⟩ := Cache.mem_kill.mp he
    obtain ⟨h4, h5⟩ := h e h1 x hx
    exact ⟨by unfold kX; rw [hd]; exact kill_keep h4 h2 h3, (reg _ (by rw [hd]; intro d' h; cases h; exact h2)).trans h5⟩

theorem CInv.movU {C : Cache} {B : Act} {K : Nat → Bool} {d : Nat} (h : CInv C B K) (s : Nat) :
    CInv (C.op (.mov d s)) B (kU K d) := fun e he x hx => by
  obtain ⟨h1, h2, h3⟩ := Cache.mem_kill.mp (show e ∈ C.kill d from he)
  obtain ⟨h4, h5⟩ := h e h1 x hx
  exact ⟨by simp [kU, h2, h3, h4], h5⟩

/-- The machine is at a point of `f`'s run. -/
structure Here (E : Env) (n : Nat) (h : n ≤ 256) (z : Nat) (c : Ctx) (K : Nat → Bool) (B : Act) (m : A) : Prop where
  rep : @ARep (Loc.of n h) c K B m
  env : c.toEnv = E
  pos : c.e.sp.toNat = E.lo + z
  tp : m.tp = E.fs

/-- The theorem for one run. -/
def Good (code : List UInt32) (base : Nat) (E : Env) (P : Prog) (adr : Nat → Nat → Nat) (cch : Nat → Nat → Cache)
    (f pc z : Nat) (B : Act) (K : Nat → Bool) (r : S) (Kr : Nat → Bool) : Prop :=
  ∀ F (hn : F.n ≤ 256) c m, P.fn f = some F → Here E F.n hn z c K B m → CInv (cch f pc) B K → m.pc.toNat = base + 4 * adr f pc →
    Goes code base m (Ret c r Kr)

theorem Here.room {n z : Nat} {hn : n ≤ 256} {c : Ctx} {K : Nat → Bool} {B : Act} {m : A} (h : Here E n hn z c K B m)
    (hf : Fits n B.stack.length z) : c.lo + 16 ≤ m.sp.toNat := by
  have hp := h.pos
  have f1 := @ARep.fp (Loc.of n hn) _ _ _ _ h.rep; have f3 := @ARep.geo (Loc.of n hn) _ _ _ _ h.rep
  have f1 : (m.reg 29).toNat + localsOf n + 112 = c.e.sp.toNat := f1
  have e : c.lo = E.lo := by rw [← h.env]
  unfold Fits at hf; omega

/-- x17 is nobody's: the call pad does nothing. -/
theorem pad_ok [Loc] {i j : Nat} {n : Option Nat} (hn : ∀ k, n = some k → k < 256) (h : HasAt code i (padT n) j) {m : A}
    (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    Reach code base j m (fun m' => (∀ r, r ≠ 17 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem) := by
  obtain ⟨rfl, hI⟩ := h
  let T : A → A → Prop := fun m m' => (∀ r, r ≠ 17 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem
  have tr : ∀ {a b}, Seg a T → Seg b T → Seg (a ++ b) T := fun h1 h2 => (h1.seq h2).mono fun m m' ⟨m1, x, y⟩ =>
    ⟨fun r hr => (y.1 r hr).trans (x.1 r hr), y.2.1.trans x.2.1, y.2.2.trans x.2.2⟩
  have h1 : Seg [eMovReg 17 17] T := (seg_w (dec_orrReg (d := 17) (n := 31) (m := 17) (by decide) (by decide) (by decide))).mono fun m m' e => by
    rw [ex_mov (by decide) (by decide)] at e; subst e
    exact ⟨fun r hr => by simp [A.put, upd, hr], rfl, rfl⟩
  have h2 : Seg [match (motive := Option Nat → UInt32) n with | some k => eMovz 17 (0x5200 + k) 0 | none => eMovReg 17 17] T := by
    clear hI hb
    cases n with
    | none => exact h1
    | some k =>
      have := hn k rfl
      exact (seg_w (dec_movz (d := 17) (i := 0x5200 + k) (hw := 0) (by decide) (by omega) (by decide))).mono fun m m' e => by
        rw [ex_movz (by decide)] at e; subst e
        exact ⟨fun r hr => by simp [A.put, upd, hr], rfl, rfl⟩
  have h4 : Seg (padT n) T := tr h1 (tr h1 (tr h1 h2))
  exact h4.reach hp hb hI

theorem Entry.pc17 [Loc] {K : Nat → Bool} {s : S} {up : List (Option UInt64)} {ce : Option UInt64} {m m' : A} (h : Entry E K s up ce m)
    (hr : ∀ r, r ≠ 17 → m'.reg r = m.reg r) (hs : m'.sp = m.sp) (hm : m'.mem = m.mem) : Entry E K s up ce m' :=
  ⟨h.env, fun v p hp hk => (hr p (phys_ok hp).2.2.1).trans (h.regs v p hp hk), h.spill, (hr 18 (by decide)).trans h.r18,
    by rw [hs]; exact h.room, by rw [hs]; exact h.top, by rw [hm]; exact h.heap, by rw [hm]; exact h.cfg, by rw [hs, hm]; exact h.args, fun w hw => (hr 27 (by decide)).trans (h.cenv w hw)⟩

theorem Ret.pc17 {e e' : A} {r : S} {Kr : Nat → Bool} {m : A} (h : Ret ⟨E, e'⟩ r Kr m) (hr : ∀ r, r ≠ 17 → e'.reg r = e.reg r)
    (hs : e'.sp = e.sp) (hm : e'.mem = e.mem) : Ret ⟨E, e⟩ r Kr m :=
  ⟨h.pc.trans (hr 30 (by decide)), h.sp.trans hs, fun p hp => (h.saved p hp).trans (hr p.2 (by
      have : ∀ p ∈ saves, p.2 ≠ 17 := by decide
      exact this p hp)), h.r18, h.r28.trans (hr 28 (by decide)), h.regs, h.heap, h.cfg, fun x h1 h2 => by
      have := h.up x (by show e'.sp.toNat ≤ x; rw [hs]; exact h1) h2
      rw [this]; show e'.mem x = e.mem x; rw [hm]⟩

theorem Placed.ent_low (hP : Placed P code base ent obj adr cch) {g : Nat} {G : Fn} (hG : P.fn g = some G) :
    base + 4 * ent g < 2 ^ 64 := by
  have h1 := (hP.pro g G hG).1; have h2 := hP.low g 0
  rcases hP.pad g G hG with h | ⟨_, _, h, _⟩ <;> omega

/-- Into a function and back out of it. -/
theorem enter_ok (hP : Placed P code base ent obj adr cch) {g : Nat} {G : Fn} (hG : P.fn g = some G) {s : S}
    {up : List (Option UInt64)} {K K1 : Nat → Bool} {s1 : S} {z : Nat}
    {ce : Option UInt64} {hd hd0 : Nat} {w : List Ev} {fp : Nat → Option UInt64} (ih : Good code base E P adr cch g 0 z (start s up ce hd hd0 w fp) K s1 K1) {m1 : A}
    (hE : @Entry (Loc.of G.n (hP.size g G hG)) E K s up ce m1) (hz : m1.sp.toNat = E.lo + z) (htp : m1.tp = E.fs)
    (hp : m1.pc.toNat = base + 4 * ent g ∨ m1.pc.toNat = base + 4 * obj g) : Goes code base m1 (Ret ⟨E, m1⟩ s1 K1) := by
  letI := Loc.of G.n (hP.size g G hG)
  obtain ⟨hl, hc⟩ := hP.pro g G hG
  have hlow := hP.low g 0
  -- from the prologue on
  have key : ∀ {m1 : A}, Entry E K s up ce m1 → m1.sp.toNat = E.lo + z → m1.tp = E.fs → m1.pc.toNat = base + 4 * obj g →
      Goes code base m1 (Ret ⟨E, m1⟩ s1 K1) := fun {m1} hE hz htp hp =>
    (prologue_ok.reach hp (by rw [hl] at hlow; exact hlow) hc).tp.goes fun m2 hp2 ⟨h, ht⟩ =>
      ih G _ _ m2 hG ⟨h E K s up ce hd hd0 w fp hE, rfl, hz, ht.trans htp⟩ (by rw [hP.cch0]; exact .nil) (by rw [hl]; exact hp2)
  rcases hp with hp | hp
  · rcases hP.pad g G hG with he | ⟨n, hn, hpad⟩
    · exact key hE hz htp (by rw [hp, he])
    · refine (pad_ok hn hpad (by omega) hp).tp.goes fun m2 hp2 ⟨⟨a1, a2, a3⟩, ht⟩ => ?_
      exact (key (hE.pc17 a1 a2 a3) (by rw [a2]; exact hz) (ht.trans htp) hp2).mono fun m3 R => R.pc17 a1 a2 a3
  · exact key hE hz htp hp

/-- A call, from the state just after its branch-and-link. -/
theorem call_ok (hP : Placed P code base ent obj adr cch) {g : Nat} {G : Fn} (hG : P.fn g = some G)
    {n z : Nat} {hn : n ≤ 256} {c : Ctx} {K K1 : Nat → Bool} {B : Act} {s1 : S} {m m1 : A} {b : Nat}
    (h : Here E n hn z c K B m) (hf : Fits n B.stack.length z) (hfG : Fits G.n 0 (down n B.stack.length z))
    {up : List (Option UInt64)} (hu : up.length = B.stack.length ∧ ∀ (j : Nat) (w : UInt64), up[j]? = some (some w) → B.stack[j]? = some (some w))
    (ih : Good code base E P adr cch g 0 (down n B.stack.length z) (B.enter up) (kIn K) s1 K1)
    (hr : ∀ r, r ≠ 30 → r ≠ 16 → r ≠ 17 → m1.reg r = m.reg r) (hsp : m1.sp = m.sp) (hm : m1.mem = m.mem) (htp : m1.tp = m.tp) (h30 : (m1.reg 30).toNat = base + 4 * b)
    (hp : m1.pc.toNat = base + 4 * ent g ∨ m1.pc.toNat = base + 4 * obj g) :
    Reach code base b m1 (Here E n hn z c (kBack K K1) (backA B s1)) := by
  obtain ⟨hA, rfl, hpos, ht⟩ := h
  have f1 : (m.reg 29).toNat + localsOf n + 112 = c.e.sp.toNat := @ARep.fp (Loc.of n hn) _ _ _ _ hA
  have f3 := @ARep.geo (Loc.of n hn) _ _ _ _ hA
  have f2 := @ARep.top (Loc.of n hn) _ _ _ _ hA
  have env := @ARep.env (Loc.of n hn) _ _ _ _ hA
  have hz : m1.sp.toNat = c.lo + down n B.stack.length z := by rw [hsp]; unfold down Fits at *; omega
  have hE : @Entry (Loc.of G.n (hP.size g G hG)) c.toEnv (kIn K) B.s up B.cenv m1 := by
    letI := Loc.of G.n (hP.size g G hG)
    refine ⟨env, fun v p hq hk => ?_, ⟨by simp [kIn], by simp [kIn]⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun w hw =>
      (hr 27 (by decide) (by decide) (by decide)).trans (@ARep.cenv (Loc.of n hn) _ _ _ _ hA w hw)⟩
    · simp only [kIn, Bool.or_eq_false_iff] at hk
      have hv : okReg v := by unfold okReg; have := phys_cases hq; omega
      have := @ARep.regs (Loc.of n hn) _ _ _ _ hA v hv hk.1.1
      rw [hr p (by have := (phys_ok hq).1; omega) (phys_ok hq).2.1 (phys_ok hq).2.2.1, ← this]
      unfold vget; rw [hq]
    · rw [hr 18 (by decide) (by decide) (by decide)]; exact @ARep.r18 (Loc.of n hn) _ _ _ _ hA
    · show c.lo + 112 + localsOf G.n ≤ _; rw [hz]; unfold Fits at hfG; omega
    · rw [hsp, hu.1]; omega
    · rw [hm]; exact @ARep.heap (Loc.of n hn) _ _ _ _ hA
    · rw [hm]; exact @ARep.cfg (Loc.of n hn) _ _ _ _ hA
    · rw [hm, hsp]; exact fun j w hj => @ARep.stk (Loc.of n hn) _ _ _ _ hA j w (hu.2 j w hj)
  letI := Loc.of n hn
  refine (enter_ok hP hG ih hE hz (htp.trans ht) hp).tp.reach fun m2 ⟨R, ht2⟩ => ⟨by rw [R.pc]; exact h30, ?_, rfl, hpos, ht2.trans (htp.trans ht)⟩
  exact @ARep.back (Loc.of n hn) c K K1 B m m1 m2 hA hr hsp hm s1 R

/-! ## The theorem -/

/-- Past the NOPs after an instruction. -/
theorem Here.on {n z : Nat} {hn : n ≤ 256} {c : Ctx} {K : Nat → Bool} {B : Act} {m : A} {i j k : Nat} {Q : A → Prop}
    (h : Reach code base i m (Here E n hn z c K B)) (hI : HasAt code i (List.replicate k eNop) j) (hb : base + 4 * j < 2 ^ 64)
    (hg : ∀ m', m'.pc.toNat = base + 4 * j → Here E n hn z c K B m' → Goes code base m' Q) : Goes code base m Q := by
  letI := Loc.of n hn
  obtain ⟨rfl, hI⟩ := hI
  refine h.goes fun m1 hp1 ⟨h1, h2, h3, h4⟩ => ((seg_nops k).reach hp1 hb hI).goes fun m2 hp2 e => hg m2 hp2 ⟨?_, h2, h3, ?_⟩
  · rw [e]; exact ARep.pc h1 _
  · rw [e]; exact h4

theorem Placed.end_low (hP : Placed P code base ent obj adr cch) {f pc j k : Nat}
    (h : HasAt code j (List.replicate k eNop) (adr f (pc + 1))) : base + 4 * j < 2 ^ 64 := by
  have := hP.low f (pc + 1); have := h.1; omega

theorem runs_ok (hP : Placed P code base ent obj adr cch) {f pc z : Nat} {B : Act} {K : Nat → Bool} {r : S} {Kr : Nat → Bool}
    (h : Runs E P f pc z B K r Kr) : Good code base E P adr cch f pc z B K r Kr := by
  induction h with
  | op hf hfit hi hc hst _ ih =>
    intro F' hn c m hf' H hC hm
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    obtain ⟨hA, rfl, hp, ht0⟩ := H
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi hc.cov
    exact Here.on ((op_ok (hI) (hP.end_low hN) hA hc hst hm).tp.mono fun m' ⟨hA', h1⟩ => ⟨hA', rfl, hp, h1.trans ht0⟩) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c m' hf h ((hC.op (.inl hst)).outS.sub (hP.cchN _ _ _ _ hf hi hc.cov)) hm'
  | @movU f pc z B K r Kr F d s hf hfit hi h1 h2 hk _ ih =>
    intro F' hn c m hf' H hC hm
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    obtain ⟨hA, rfl, hp, ht0⟩ := H
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    exact Here.on ((op_ok (hI) (hP.end_low hN) (hA.guess s) (can_mov h1 h2 (by simp [know])) rfl hm).tp.mono
        fun m' ⟨hA', h1⟩ => ⟨ARep.unmov hk hA', rfl, hp, h1.trans ht0⟩) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c m' hf h (CInv.sub (hC.movU s) (hP.cchN _ _ _ _ hf hi rfl)) hm'
  | brNext hf hfit hi hbr ho hu hst _ ih =>
    intro F' hn c m hf' H hC hm
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    obtain ⟨hA, rfl, hp, ht0⟩ := H
    obtain ⟨j, k, ⟨off, o1, o2, ht, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    exact Here.on (((br_ok hI ht o1 o2 hbr ho (hP.end_low hN) (hP.low _ _) hA hu hm).1 _ hst).tp.mono fun m' ⟨hA', h1⟩ => ⟨hA', rfl, hp, h1.trans ht0⟩) hN
      (hP.low _ _) fun m' hm' h => ih _ hn c m' hf h ((hC.op (.inl hst)).sub (hP.cchN _ _ _ _ hf hi rfl)) hm'
  | brJump hf hfit hi hbr ho hu hst _ ih =>
    intro F' hn c m hf' H hC hm
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    obtain ⟨hA, rfl, hp, ht0⟩ := H
    obtain ⟨j, k, ⟨off, o1, o2, ht, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    exact ((br_ok hI ht o1 o2 hbr ho (hP.end_low hN) (hP.low _ _) hA hu hm).2 _ hst).tp.goes
      fun m' hm' ⟨hA', h1⟩ => ih _ hn c m' hf ⟨hA', rfl, hp, h1.trans ht0⟩ (by rw [hP.cchB _ _ _ _ _ hf hi (.inl ⟨_, rfl⟩)]; exact .nil) hm'
  | bchkOn hf hfit hi hx hxd hkx hc hst hoob _ ih =>
    intro F' hn c m hf' H hC hm
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    obtain ⟨hA, rfl, hp, ht0⟩ := H
    obtain ⟨j, k, ⟨off, o1, o2, ht, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    have := bchk_ok hI ht o1 o2 (hP.end_low hN) (hP.low _ _) hA hx hxd hkx hc hst hm
    rw [hoob, if_neg (by decide)] at this
    exact Here.on (this.tp.mono fun m' ⟨hA', h1⟩ => ⟨hA', rfl, hp, h1.trans ht0⟩) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c m' hf h ((hC.op (.inl hst)).sub (hP.cchN _ _ _ _ hf hi rfl)) hm'
  | bchkBad hf hfit hi hx hxd hkx hc hst hoob _ ih =>
    intro F' hn c m hf' H hC hm
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    obtain ⟨hA, rfl, hp, ht0⟩ := H
    obtain ⟨j, k, ⟨off, o1, o2, ht, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    have := bchk_ok hI ht o1 o2 (hP.end_low hN) (hP.low _ _) hA hx hxd hkx hc hst hm
    rw [hoob, if_pos rfl] at this
    exact this.tp.goes fun m' hm' ⟨hA', h1⟩ => ih _ hn c m' hf ⟨hA', rfl, hp, h1.trans ht0⟩
      (by rw [hP.cchB _ _ _ _ _ hf hi (.inr (.inl ⟨_, _, _, rfl⟩))]; exact .nil) hm'
  | @fr f pc z B K r Kr F o B' hf hfit hi ho hu hst _ ih =>
    intro F' hn c m hf' H hC hm
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    letI := Loc.of _ hn
    obtain ⟨hA, rfl, hp, ht0⟩ := H
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    have hst' : stepF nslots K B o = some B' := by rw [nslots_of]; exact hst
    have hb := hP.end_low hN
    have plain : HasAt code (adr f pc) (emitF o) j → Reach code base j m (Here c.toEnv F.n hn z c (kF K B o) B') := fun ⟨hl, hI'⟩ => by
      subst hl
      exact ((emitF_impl ho hst').reach hm hb hI').tp.mono fun m' ⟨h, h1⟩ => ⟨h c _ _ _ hA hz hst' hu, rfl, hp, h1.trans ht0⟩
    have R : Reach code base j m (Here c.toEnv F.n hn z c (kF K B o) B') := by
      cases o with
      | slotRef d s =>
        rcases hI with hI | ⟨v, he, hv, pv, pd, hl, hI'⟩
        · exact plain hI
        · subst hl
          exact ((slotC_ok hC he hv ho pv pd).reach hm hb hI').tp.mono fun m' ⟨h, h1⟩ => ⟨h hA hst', rfl, hp, h1.trans ht0⟩
      | push _ | pop _ | slotSet _ _ | slotAref _ _ | enter _ => exact plain hI
    exact Here.on R hN (hP.low _ _) fun m' hm' h => ih _ hn c m' hf h ((hC.fr hst).sub (hP.cchN _ _ _ _ hf hi rfl)) hm'
  | @call f pc z B K r Kr F g s1 K1 hf hfit hi hrun _ ih1 ih2 =>
    intro F' hn c m hf' H hC hm
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, ⟨off, o1, o2, ht, hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    have hb := hP.end_low hN
    have he := hP.ent_low hG
    simp only [List.length_singleton] at hl
    refine Here.on ((reach_1 (j := ent g) (dec_bl o1 o2) hm hI (pc_off hm ht (by omega))).trans fun m1 hp1 e1 => ?_) hN (hP.low _ _)
      fun m2 hm2 h2 => ih2 _ hn c m2 hf h2 (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm2
    refine call_ok hP hG H hfit hfG ⟨rfl, fun _ _ h => h⟩ ih1 (fun r h _ _ => ?_) (by rw [e1]; rfl) (by rw [e1]; rfl) (by rw [e1]; rfl) ?_ (.inl hp1)
    · rw [e1]; show upd m.reg 30 _ r = _; simp [upd, h]
    · rw [e1]; show (upd m.reg 30 (m.pc + 4) 30).toNat = _
      simp only [upd, if_true]; rw [pc_next hm (by omega), hl]
  | @callInd f pc z B K r Kr F q g s1 K1 hf hfit hi hq hkq hptr hrun _ ih1 ih2 =>
    intro F' hn c m hf' H hC hm
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    obtain ⟨w1, w2⟩ := hP.ptr _ _ hptr
    have hv := H.rep.regs q hq hkq
    rw [← hv] at w1
    refine Here.on ((callInd_ok hq hI (hP.end_low hN) hm (by omega) (obj g) (by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, w1]; simp), w1]; simp)).tp.trans fun m1 hp1 ⟨⟨a1, a2, a3, a4⟩, a5⟩ => ?_)
      hN (hP.low _ _) fun m2 hm2 h2 => ih2 _ hn c m2 hf h2 (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm2
    exact call_ok hP hG H hfit hfG ⟨rfl, fun _ _ h => h⟩ ih1 a1 a2 a3 a5 a4 (.inr hp1)
  | x hf hfit hi ho hu hO hpre _ ih =>
    intro F' hn c m hf' H hC hm
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    obtain ⟨hA, rfl, hp, ht0⟩ := H
    have hs : (Ins.x _).spec = true := decide_eq_true ho
    obtain ⟨j, k, ⟨hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have hb := hP.end_low hN
    subst hl
    exact Here.on ((emitX_ok ho ⟨hA, ht0, ho, hu, hO, hpre⟩ hm hb hI).tp.mono fun m' ⟨hA', h1⟩ => ⟨hA', rfl, hp, h1.trans ht0⟩) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c m' hf h ((hC.x ho _).sub (hP.cchN _ _ _ _ hf hi hs)) hm'
  | @cold f pc z B K r Kr F pre g post t D B1 K1 s1 K2 B2 K3 hf hfit hi hfit2 hl1 hrun hl2 hnil _ ih1 ih2 =>
    intro F' hn c m hf' H hC hm
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨hA, rfl, hpos, ht0⟩ := H
    obtain ⟨j, k, ⟨off, so, kk, s, o1, o2, o3, e1, e2, e3, hS, hsb, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    have hz : c.lo + 16 * (D + (1 + B.stack.length) + 1) + localsOf F.n + 112 ≤ c.e.sp.toNat := by unfold Fits at hfit2; omega
    have hlen : (stubT pre post kk).length = 1 + (lineT pre).length + 1 + (lineT post).length + 2 := by
      simp only [stubT, List.length_cons, List.length_append, List.length_nil]; omega
    rw [hlen] at hsb
    have p0 : [eStr15] ++ (lineT pre ++ ([eBl kk] ++ (lineT post ++ ([eLdr15] ++ [eBr 15])))) <+: code.drop s := by
      simpa [stubT] using hS
    have p1 := prefix_right p0
    have p2 := prefix_right p1
    have p3 := prefix_right p2
    have p4 := prefix_right p3
    have p5 := prefix_right p4
    simp only [List.length_singleton] at p1 p2 p3 p4 p5
    have hstk : ∀ x : Option UInt64, (x :: B.stack).length = 1 + B.stack.length := fun x => by simp only [List.length_cons]; omega
    have hB1 := hl1.le (Nat.zero_le _)
    -- to the stub
    refine (site_ok o1 o2 e1 e2 hI (hP.end_low hN) (hP.low _ _) (by omega) hA hm).trans' (Q' := fun m' => Here c.toEnv F.n hn z c K3 { B2 with stack := B.stack } m')
      (fun m1 hp1 ⟨A1, r15⟩ t1 => ?_) |>.goes fun m' hm' h => ih2 _ hn c m' hf h (by rw [hP.cchB _ _ _ _ _ hf hi (.inr (.inr ⟨_, _, _, rfl⟩))]; exact .nil) hm'
    -- the way back, pushed
    refine (str15_seg.reach hp1 (by simp only [List.length_singleton]; omega) ((List.prefix_append _ _).trans p0)).trans' fun m2 hp2 h t2 => ?_
    have A2 := h c K B A1 (A1.room (D := D + (1 + B.stack.length)) (by omega) hz)
    -- the instructions before the call
    have L1 := hl1.app (some (m1.reg 15) :: B.stack)
    rw [hstk] at L1
    refine (line_ok (code := code) (base := base) L1 hz (by simp only [List.nil_append, hstk]; omega) A2 (t2.trans (t1.trans ht0))
      ((List.prefix_append _ _).trans p1) (by omega) hp2).trans' fun m3 hp3 ⟨A3, t3⟩ _ => ?_
    have H3 : Here c.toEnv F.n hn z c K1 { B1 with stack := B1.stack ++ some (m1.reg 15) :: B.stack } m3 := ⟨A3, rfl, hpos, t3⟩
    -- the call
    have he := hP.ent_low hG
    refine (reach_1 (j := ent g) (dec_bl o3.1 o3.2) hp3 p2 (pc_off hp3 (by omega) he)).trans' fun m4 hp4 e4 t4 => ?_
    have hl' : (B1.stack ++ some (m1.reg 15) :: B.stack).length = B1.stack.length + (1 + B.stack.length) := by rw [List.length_append, hstk]
    refine (call_ok (b := s + 1 + (lineT pre).length + 1) (up := B1.stack ++ none :: B.stack) (s1 := s1) (K1 := K2) hP hG H3 (by rw [hl']; unfold Fits at hfit2 ⊢; omega)
      (by rw [hl']; exact hfG) ⟨by simp, fun j w hj => ?_⟩ (by rw [hl']; exact ih1) (fun r h _ _ => ?_)
      (by rw [e4]; rfl) (by rw [e4]; rfl) (by rw [e4]; rfl) ?_ (.inl hp4)).trans' fun m5 hp5 H5 _ => ?_
    · by_cases hj1 : j < B1.stack.length
      · rw [List.getElem?_append_left hj1] at hj ⊢; exact hj
      · rw [List.getElem?_append_right (by omega)] at hj ⊢
        cases hq : j - B1.stack.length with
        | zero => rw [hq] at hj; simp at hj
        | succ q => rw [hq] at hj; simpa using hj
    · rw [e4]; show upd m3.reg 30 _ r = _; simp [upd, h]
    · rw [e4]; show (upd m3.reg 30 (m3.pc + 4) 30).toNat = _
      simp only [upd, if_true]; exact pc_next hp3 (by omega)
    -- the instructions after it
    have L2 := hl2.app (some (m1.reg 15) :: B.stack)
    rw [hstk] at L2
    refine (line_ok (code := code) (base := base) L2 hz (by show (B1.stack ++ _).length ≤ _; rw [hl']; omega) H5.rep H5.tp
      ((List.prefix_append _ _).trans p3) (by omega) hp5).trans' fun m6 hp6 ⟨A6, t6⟩ _ => ?_
    rw [hnil] at A6
    -- the way back
    refine (ldr15_seg.reach hp6 (by simp only [List.length_singleton]; omega) ((List.prefix_append _ _).trans p4)).trans' fun m7 hp7 h t7 => ?_
    obtain ⟨A7, r7⟩ := h c K3 _ _ _ A6 rfl
    refine (reach_1 (j := adr f t) dec_br15 hp7 p5 (by show (m7.rz 15).toNat = _; show (m7.reg 15).toNat = _; rw [r7]; exact r15)).mono fun m8 e8 => ?_
    rw [e8]
    exact ⟨ARep.pc A7 _, rfl, hpos, t7.trans t6⟩
  | setCenv hf hfit hi hq hkq _ ih =>
    intro F' hn c m hf' H hC hm
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    obtain ⟨hA, rfl, hp, ht0⟩ := H
    have hs : (Ins.setCenv _).spec = true := decide_eq_true hq
    obtain ⟨j, k, ⟨hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have hb := hP.end_low hN
    subst hl
    exact Here.on (((setCenv_seg hq).reach hm hb hI).tp.mono fun m' ⟨h, h1⟩ => ⟨h _ _ _ hA hkq, rfl, hp, h1.trans ht0⟩) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c m' hf h (CInv.sub (show CInv _ _ _ from hC) (hP.cchN _ _ _ _ hf hi hs)) hm'
  | @getCenv f pc z B K r Kr F d w hf hfit hi hd hw _ ih =>
    intro F' hn c m hf' H hC hm
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    obtain ⟨hA, rfl, hp, ht0⟩ := H
    have hs : (Ins.getCenv d).spec = true := decide_eq_true hd
    obtain ⟨j, k, ⟨hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have hb := hP.end_low hN
    subst hl
    exact Here.on (((getCenv_seg hd).reach hm hb hI).tp.mono fun m' ⟨h, h1⟩ => ⟨h _ _ _ _ hA hw, rfl, hp, h1.trans ht0⟩) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c m' hf h (hC.set.sub (hP.cchN _ _ _ _ hf hi hs)) hm'
  | ret hf hfit hi =>
    intro F' hn c m hf' H hC hm
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    obtain ⟨j, k, ⟨hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    exact ret_ok H.rep hm (by rw [← hl]; exact hP.end_low hN) hI

/-- **A function returns.**  The machine is at `f`'s call pad or its prologue, just called (`Entry`:
the return address in x30, `z` bytes of stack free below SP), the thread's window at `E.fs`. -/
theorem function_returns (hP : Placed P code base ent obj adr cch) {f z : Nat} {F : Fn} (hf : P.fn f = some F) {s r : S}
    {up : List (Option UInt64)} {ce : Option UInt64} {K Kr : Nat → Bool} (h : Runs E P f 0 z (start s up ce) K r Kr) {m : A}
    (hp : m.pc.toNat = base + 4 * ent f ∨ m.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m) (hz : m.sp.toNat = E.lo + z) (htp : m.tp = E.fs) :
    Goes code base m (fun m' =>
      -- back at the return address
      m'.pc = m.reg 30 ∧ m'.sp = m.sp ∧
      -- the callee-saved registers, x30 with them
      (∀ q, q ∈ [19, 20, 21, 22, 23, 6, 7, 4, 5, 8, 27, 28, 29, 30] → m'.reg q = m.reg q) ∧
      -- the result: VR, VA, VL and VN, and the heap
      (∀ v p, phys v = some p → 16 ≤ v → Kr v = false → m'.reg p = r.reg v) ∧
      (∀ x : UInt64, E.O x → m'.mem x.toNat = r.mem x.toNat) ∧
      -- the caller's stack
      (∀ x : Nat, m.sp.toNat ≤ x → x < E.hi → m'.mem x = m.mem x)) := by
  letI := Loc.of F.n (hP.size f F hf)
  refine (enter_ok hP hf (runs_ok hP h) hE hz htp hp).mono fun m' R => ⟨R.pc, R.sp, fun q hq => ?_, R.regs, R.heap, R.up⟩
  by_cases h28 : q = 28
  · subst h28; exact R.r28
  · have : ∀ q ∈ [19, 20, 21, 22, 23, 6, 7, 4, 5, 8, 27, 28, 29, 30], q ≠ 28 → ∃ o ∈ (List.range 112), (o, q) ∈ saves := by decide
    obtain ⟨o, _, ho⟩ := this q hq h28
    exact R.saved _ ho

end

end A64proof
