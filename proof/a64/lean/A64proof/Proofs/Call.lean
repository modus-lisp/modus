import A64proof.Proofs.Gc
import A64proof.Proofs.Look
import A64proof.Program
import A64proof.Proofs.Cold
import A64proof.Proofs.Jump
import A64proof.Proofs.Copy
import A64proof.Proofs.Sys
import A64proof.Proofs.Fp
import A64proof.Proofs.Box
import A64proof.Proofs.Lane
import A64proof.Proofs.Block
import A64proof.Proofs.SysA
import A64proof.Proofs.Safe
import A64proof.Proofs.Page
import A64proof.Proofs.Signal
import A64proof.Proofs.Slow
import A64proof.Proofs.Thunk

/-!
# A function returns, or its longjmp lands

`runs_ok`: when the program is in memory (`Placed`) and the spec has a run of function `f` to its
`:ret` (`Runs`), the machine, started where the spec is, comes back to the address that was in x30
when `f` was entered, with SP, x29, x30, x27 and V4-V13 as they were, the spec's result in the registers
and the heap, and every byte of the caller's stack as it was.  By induction on the run: a call uses
the theorem for the callee's run.  When the run ends by a longjmp instead, the machine comes to the handler it was for
(`Fin`).  `function_returns` and `function_throws` are the two ends, for a function called from outside.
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
theorem ARep.back {w : List Ev} (h : ARep c K B m) (hr : ∀ r, r ≠ 30 → r ≠ 16 → r ≠ 17 → r ≠ 9 → m1.reg r = m.reg r) (hsp : m1.sp = m.sp) (hm : m1.mem = m.mem)
    {s1 : S} (R : Ret c.toEnv m1 s1 K1 m2) : ARep { c with w := m2.mem } (kBack K K1) (backA B s1 w) m2 := by
  have f1 := h.fp; have f2 := h.top; have f3 := h.geo; have f4 := h.env.hi; have f5 := Loc.lo; have f6 := h.low
  have r29 : m2.reg 29 = m.reg 29 := (R.saved (0, 29) (by decide)).trans (hr 29 (by decide) (by decide) (by decide) (by decide))
  have rsp : m2.sp = m.sp := R.sp.trans hsp
  have up : ∀ x : Nat, m.sp.toNat ≤ x → x < c.hi → m2.mem x = m.mem x := fun x h1 h2 => by
    rw [← hm]; exact R.up x (by show m1.sp.toNat ≤ x; rw [hsp]; exact h1) h2
  have rd : ∀ a : UInt64, m.sp.toNat ≤ a.toNat → a.toNat + 8 ≤ c.hi → read64 m2.mem a = read64 m.mem a := fun a h1 h2 =>
    rd_congr (by omega) fun x x1 x2 => up x (by omega) (by omega)
  refine ⟨h.env, fun v hv hk => ?_, flagsOk_none _ rfl rfl, R.r18, R.r28.trans ((hr 28 (by decide) (by decide) (by decide) (by decide)).trans h.r28), by rw [r29]; exact f1,
    by rw [r29, rsp]; exact f3, by rw [rsp]; exact f6, f2, R.heap, R.cfg, fun j w hj a e => ?_, fun i w hi hw a e => ?_,
    fun p hp a e => ?_, fun x x1 x2 => ?_, h.args, fun w hw => (R.saved (56, 27) (by decide)).trans ((hr 27 (by decide) (by decide) (by decide) (by decide)).trans (h.cenv w hw)), fun _ _ => rfl, fun v w v1 v2 hw a e => ?_⟩
  · show vget m2 v = if 4 ≤ v ∧ v ≤ 15 then B.s.reg v else s1.reg v
    unfold kBack at hk
    by_cases h4 : 4 ≤ v ∧ v ≤ 15
    · rw [if_pos h4] at hk ⊢
      rw [← h.regs v hv hk]
      unfold vget
      cases hp : phys v with
      | some p =>
        obtain ⟨o, ho, h30⟩ := saved_reg hp h4
        exact (R.saved _ ho).trans (hr p h30 (phys_ok hp).2.1 (phys_ok hp).2.2.1 (by have := phys_cases hp; omega))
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
  · have x1 : c.e.sp.toNat ≤ x := x1
    rw [up x (by omega) x2]; exact h.up x x1 x2
  · rw [r29] at e
    rw [rd a (by omega) (by omega)]; exact h.park v w v1 v2 hw a e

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

/-- Instructions that write no known vreg but Vd keep the cache but for Vd. -/
theorem CInv.x {C : Cache} {B : Act} {K : Nat → Bool} {o : XOp} (h : CInv C B K) (ho : o.ok) (fs : UInt64) :
    CInv (match o.dst with | some d => C.kill d | none => C) { B with s := stepX fs B.s o } (kX o K) := by
  have reg : ∀ v, (∀ d, o.dst = some d → v ≠ d) → (stepX fs B.s o).reg v = B.s.reg v := by
    intro v hv
    cases o with
    | tls o => cases o <;> first | rfl | (simp only [stepX, stepT, S.set, S.clobber, upd]; rw [if_neg (hv _ rfl)])
    | skip _ | poll _ _ | dsb | iflush | u8set _ _ _ | f32set _ _ _ => rfl
    | lic _ _ _ | logi _ _ _ _ | chk _ _ _ _ _ | u8ref _ _ _ | arith _ _ _ _ | shv _ _ _ _ | mulc _ _ _ _ | addi _ _ _ | sapAddr _ _ | f32ref _ _ _ | safe _ | constV _ _ _ => simp only [stepX, S.set, S.clobber, upd]; rw [if_neg (hv _ rfl)]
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

theorem CInv.k99 {C C' : Cache} {B B' : Act} {K K' K2 : Nat → Bool} {d : Nat} (h : CInv C B K) (h' : CInv C' B' K') (h2 : K2 = K' ∨ K2 = A64proof.k99 d K K')
    (e : B'.slot = B.slot) (hs : ∀ e ∈ C', e ∈ C) : CInv C' B' K2 := fun x hx w hw => by
  obtain ⟨a, b⟩ := h' x hx w hw
  refine ⟨?_, b⟩
  rcases h2 with rfl | rfl
  · exact a
  · unfold A64proof.k99; split
    · exact (h x (hs x hx) w (by rw [← e]; exact hw)).1
    · exact a

/-- The machine is at a point of `f`'s run, the handler stack `L` with it. -/
structure Here (E : Env) (n : Nat) (h : n ≤ 256) (z : Nat) (L : List Hfr) (c : Ctx) (K : Nat → Bool) (B : Act) (m : A) : Prop where
  rep : @ARep (Loc.of n h) c K B m
  env : c.toEnv = E
  pos : c.e.sp.toNat = E.lo + z
  tp : m.tp = tpOf E B.w
  win : Win E.fs L c.w
  len : L.length = B.hd + 1
  hd0 : B.hd0 ≤ B.hd
  fp : FpOk B.fp m.q

/-- What a prologue saves of its caller's registers. -/
def svR : List Nat := [4, 5, 6, 7, 8, 19, 20, 21, 22, 23, 27]

/-- `x` is a word of the stack below `hi`. -/
def OnStk (hi : Nat) (m : A) (x : UInt64) : Prop := ∃ c, m.sp.toNat ≤ c ∧ c + 8 ≤ hi ∧ (c - m.sp.toNat) % 8 = 0 ∧ read64 m.mem (UInt64.ofNat c) = x
/-- The program's registers that can hold a pointer, but VA and VL. -/
def rtR : List Nat := svR ++ [0, 1, 2, 3, 26]
/-- The collector finds `x`: in a register that it takes for a root, or on the stack. -/
def Rooted (hi : Nat) (m : A) (x : UInt64) : Prop := (∃ p ∈ rtR, m.reg p = x) ∨ OnStk hi m x
/-- The machine at the collector's call out of a run that began at `e`: where x28 said, on this stack, with the program's registers and memory; `gs` the collections before, `W` the words that
the run's activations hold. -/
structure AtColl (E : Env) (e : A) (s : S) (K : Nat → Bool) (w : List Ev) (gs : List Nat) (W : Bool → UInt64 → Prop) (m : A) : Prop where
  pc : m.pc = e.reg 28
  r28 : m.reg 28 = e.reg 28
  r18 : m.reg 18 = 0x10000000
  low : E.lo ≤ m.sp.toNat
  top : m.sp.toNat ≤ e.sp.toNat
  tp : m.tp = tpOf E w
  regs : ∀ v p, phys v = some p → K v = false → m.reg p = s.reg v
  heap : ∀ a : UInt64, E.O a → m.mem a.toNat = s.mem a.toNat
  cfg : ∀ a : UInt64, Cfg a → m.mem a.toNat = E.g a.toNat
  /-- a stack of whole words -/
  al : ∃ k, m.sp.toNat + 8 * k = e.sp.toNat
  /-- the collector finds every word that is held -/
  held : ∀ h x, W h x → Rooted E.hi m x
  up : ∀ x : Nat, e.sp.toNat ≤ x → x < E.hi → m.mem x = (E.machs gs e).mem x
  /-- the caller's registers are on the stack, too -/
  sv : ∀ q ∈ svR, OnStk E.hi m ((E.machs gs e).reg q)

/-- The machine at a run's end: returned, with the handlers armed at the entry; or where the longjmp lands; or at the `svc` of
`exit_group`, the code in x0.  What is said of the machine at the entry, the caller's stack and registers, is said of what the collections since have made of it. -/
def Fin [Loc] (E : Env) (e : A) (L : List Hfr) (hd0 : Nat) : End → A → Prop
  | .ret r Kr _ gs, m => Ret E (E.machs gs e) r Kr m ∧ Win E.fs (L.take (hd0 + 1)) m.mem
  | .thr d s Kt B KB _ gs, m => Thr E (E.machs gs e) L d s Kt B KB m
  | .exit x s _, m => m.reg 8 = 94 ∧ m.reg 0 = x ∧ ∀ a : UInt64, E.O a → m.mem a.toNat = s.mem a.toNat
  | .stop _ s K _, m => (∀ v p, phys v = some p → K v = false → m.reg p = s.reg v) ∧ ∀ a : UInt64, E.O a → m.mem a.toNat = s.mem a.toNat
  | .away a M B KB _ gs, m => Away E (E.machs gs e) (L.take (hd0 + 1)) a M B KB m
  | .coll s K w gs W, m => AtColl E e s K w gs W m

/-- The word at the machine's end, when the run says it. -/
def End.word : End → Option UInt32
  | .exit _ _ _ => some wSvc
  | .stop i _ _ _ => some i
  | _ => none

/-- The run ends at the collector. -/
def End.isColl : End → Prop
  | .coll _ _ _ _ _ => True
  | _ => False

/-- The kernel was asked what the run says; at a call of the collector x30 is an address in the code; at a run's `exit` the next instruction is the `svc`, and at its `stop` the word it says. -/
def Asked (code : List UInt32) (base : Nat) (O : UInt64 → Prop) (R : End) (m : A) (l : List KEv) : Prop :=
  LogOkA O R.w l ∧ (∀ i, R.word = some i → fetch code base m.pc.toNat = some i) ∧ (R.isColl → ∃ b, (m.reg 30).toNat = base + 4 * b)

/-- `GoesG` in a process: the collector is at `a`. -/
abbrev GoesE (E : Env) (code : List UInt32) (base : Nat) (a : UInt64) (m : A) (l : List KEv) (Q : A → List KEv → Prop) : Prop := GoesG E.gc E E.kern code base a Q m l

/-- The theorem for one run. -/
def Good (code : List UInt32) (base : Nat) (E : Env) (P : Prog) (adr : Nat → Nat → Nat) (cch : Nat → Nat → Cache)
    (f pc z : Nat) (B : Act) (K : Nat → Bool) (R : End) : Prop :=
  ∀ F (hn : F.n ≤ 256) c L m l, P.fn f = some F → Here E F.n hn z L c K B m → CInv (cch f pc) B K → m.pc.toNat = base + 4 * adr f pc →
    LogOkA E.O B.w l → GoesE E code base (c.e.reg 28) m l (fun m' l' => @Fin (Loc.of F.n hn) E c.e L B.hd0 R m' ∧ Asked code base E.O R m' l')

/-- On: the same handlers. -/
theorem Here.to {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K K' : Nat → Bool} {B B' : Act} {m m' : A} (h : Here E n hn z L c K B m)
    (hA : @ARep (Loc.of n hn) c K' B' m') (ht : m'.tp = m.tp ∧ m'.q = m.q) (e1 : B'.hd = B.hd := by rfl) (e2 : B'.hd0 = B.hd0 := by rfl)
    (e3 : B'.fp = B.fp := by rfl) (e4 : B'.w = B.w := by rfl) : Here E n hn z L c K' B' m' :=
  ⟨hA, h.env, h.pos, (ht.1.trans h.tp).trans (by rw [e4]), h.win, by rw [e1]; exact h.len, by rw [e1, e2]; exact h.hd0, by rw [e3, ht.2]; exact h.fp⟩

/-- On, the FP vregs forgotten. -/
theorem Here.toN {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K K' : Nat → Bool} {B B' : Act} {m m' : A} (h : Here E n hn z L c K B m)
    (hA : @ARep (Loc.of n hn) c K' B' m') (ht : m'.tp = tpOf E B'.w) (e1 : B'.hd = B.hd := by rfl) (e2 : B'.hd0 = B.hd0 := by rfl)
    (e3 : B'.fp = (fun _ => none) := by rfl) : Here E n hn z L c K' B' m' :=
  ⟨hA, h.env, h.pos, ht, h.win, by rw [e1]; exact h.len, by rw [e1, e2]; exact h.hd0, by rw [e3]; exact .none⟩

/-- On, with more in the log. -/
theorem Here.toT {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K K' : Nat → Bool} {B B' : Act} {m m' : A} (h : Here E n hn z L c K B m)
    (hA : @ARep (Loc.of n hn) c K' B' m') (ht : m'.tp = tpOf E B'.w) (hq : m'.q = m.q) (e1 : B'.hd = B.hd := by rfl) (e2 : B'.hd0 = B.hd0 := by rfl)
    (e3 : B'.fp = B.fp := by rfl) : Here E n hn z L c K' B' m' :=
  ⟨hA, h.env, h.pos, ht, h.win, by rw [e1]; exact h.len, by rw [e1, e2]; exact h.hd0, by rw [e3, hq]; exact h.fp⟩

theorem stepF_hd {n : Nat} {K : Nat → Bool} {B B' : Act} {o : FOp} (h : stepF n K B o = some B') : B'.hd = B.hd ∧ B'.hd0 = B.hd0 ∧ B'.w = B.w := by
  cases o with
  | push r => cases h; exact ⟨rfl, rfl, rfl⟩
  | pop d =>
    obtain ⟨_, st, _, _, _, _, _, _, _⟩ := B
    cases st with
    | nil => cases h
    | cons w st => cases w <;> cases h <;> exact ⟨rfl, rfl, rfl⟩
  | slotRef d i =>
    simp only [stepF] at h; split at h
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  | slotSet i r => simp only [stepF] at h; split at h <;> cases h; exact ⟨rfl, rfl, rfl⟩
  | slotAref d r =>
    simp only [stepF] at h; split at h
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  | enter np => simp only [stepF] at h; split at h <;> cases h; exact ⟨rfl, rfl, rfl⟩

theorem Line.hd {D : Nat} {l : List SIns} {B B' : Act} {K K' : Nat → Bool} (h : Line E D l B K B' K') : B'.hd = B.hd ∧ B'.hd0 = B.hd0 ∧ B'.w = B.w := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | push _ _ _ ih => exact ih
  | pop _ hs _ ih => have := stepF_hd hs; exact ⟨ih.1.trans this.1, ih.2.1.trans this.2.1, ih.2.2.trans this.2.2⟩
  | mov _ _ _ _ ih => exact ih
  | movU _ _ _ _ ih => exact ih
  | nargs _ _ _ _ ih => exact ih

theorem stepF_fp {n : Nat} {K : Nat → Bool} {B B' : Act} {o : FOp} (h : stepF n K B o = some B') : B'.fp = B.fp := by
  cases o with
  | push r => cases h; rfl
  | pop d =>
    obtain ⟨_, st, _, _, _, _, _, _, _⟩ := B
    cases st with
    | nil => cases h
    | cons w st => cases w <;> cases h <;> rfl
  | slotRef d i =>
    simp only [stepF] at h; split at h
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h
  | slotSet i r => simp only [stepF] at h; split at h <;> cases h; rfl
  | slotAref d r =>
    simp only [stepF] at h; split at h
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h
  | enter np => simp only [stepF] at h; split at h <;> cases h; rfl

theorem Line.fp {D : Nat} {l : List SIns} {B B' : Act} {K K' : Nat → Bool} (h : Line E D l B K B' K') : B'.fp = B.fp := by
  induction h with
  | nil => rfl
  | push _ _ _ ih => exact ih
  | pop _ hs _ ih => exact ih.trans (stepF_fp hs)
  | mov _ _ _ _ ih => exact ih
  | movU _ _ _ _ ih => exact ih
  | nargs _ _ _ _ ih => exact ih

/-- A handler more, at the end, is nothing to a run that does not end in it. -/
theorem Fin.app [Loc] {e : A} {L : List Hfr} {f : Hfr} {hd0 : Nat} {R : End} {m : A} (h : Fin E e L hd0 R m) (h0 : hd0 + 1 ≤ L.length) : Fin E e (L ++ [f]) hd0 R m := by
  cases R with
  | exit _ _ _ | stop _ _ _ _ | coll _ _ _ _ _ => exact h
  | away a M B KB _ gs => show Away _ _ _ _ _ _ _ _; rw [List.take_append_of_le_length h0]; exact h
  | ret r Kr _ gs => exact ⟨h.1, by rw [List.take_append_of_le_length h0]; exact h.2⟩
  | thr d s Kt B KB _ gs =>
    obtain ⟨⟨⟨g, h1, h2⟩, r0, r28, tp, x27, regs, heap, cfg, win⟩, h4⟩ := h
    have hd := (List.getElem?_eq_some_iff.mp h1).1
    exact ⟨⟨⟨g, by rw [List.getElem?_append_left hd]; exact h1, h2⟩, r0, r28, tp, x27, regs, heap, cfg, by rw [List.take_append_of_le_length (by omega)]; exact win⟩, h4⟩

theorem Fin.unapp [Loc] {e : A} {L : List Hfr} {f : Hfr} {hd0 : Nat} {R : End} {m : A} (h : Fin E e (L ++ [f]) hd0 R m) (h0 : hd0 + 1 ≤ L.length)
    (hR : ∀ s Kt B KB w gs, R ≠ .thr L.length s Kt B KB w gs) : Fin E e L hd0 R m := by
  cases R with
  | exit _ _ _ | stop _ _ _ _ | coll _ _ _ _ _ => exact h
  | away a M B KB _ gs => have h : Away _ _ _ _ _ _ _ _ := h; rwa [List.take_append_of_le_length h0] at h
  | ret r Kr _ gs => exact ⟨h.1, by have := h.2; rwa [List.take_append_of_le_length h0] at this⟩
  | thr d s Kt B KB _ gs =>
    obtain ⟨⟨⟨g, h1, h2⟩, r0, r28, tp, x27, regs, heap, cfg, win⟩, h4⟩ := h
    have hd := (List.getElem?_eq_some_iff.mp h1).1
    have hne : d ≠ L.length := fun e => hR s Kt B KB _ _ (by rw [e])
    rw [List.length_append, List.length_singleton] at hd
    have hd : d < L.length := by omega
    rw [List.getElem?_append_left hd] at h1
    rw [List.take_append_of_le_length (by omega)] at win
    exact ⟨⟨⟨g, h1, h2⟩, r0, r28, tp, x27, regs, heap, cfg, win⟩, h4⟩

theorem Reach.trans'' {i j : Nat} {m : A} {Q Q' : A → Prop} (h : Reach code base i m Q)
    (h' : ∀ m1, m1.pc.toNat = base + 4 * i → Q m1 → m1.tp = m.tp ∧ m1.q = m.q → Reach code base j m1 Q') : Reach code base j m Q' :=
  @Reach.trans (Loc.of 1 (by decide)) _ _ _ _ _ _ _ h.tq fun m1 hp ⟨hq, ht⟩ => h' m1 hp hq ht

theorem Goes.bind {m : A} {Q Q' : A → Prop} (h : Goes code base m Q) (h' : ∀ m1, Q m1 → Goes code base m1 Q') : Goes code base m Q' := by
  obtain ⟨n1, m1, hr1, hq1⟩ := h
  obtain ⟨n2, m2, hr2, hq2⟩ := h' m1 hq1
  exact ⟨n1 + n2, m2, by rw [run_add, hr1]; exact hr2, hq2⟩

theorem Here.room {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K : Nat → Bool} {B : Act} {m : A} (h : Here E n hn z L c K B m)
    (hf : Fits n B.stack.length z) : c.lo + 16 ≤ m.sp.toNat := by
  have hp := h.pos
  have f1 := @ARep.fp (Loc.of n hn) _ _ _ _ h.rep; have f3 := @ARep.geo (Loc.of n hn) _ _ _ _ h.rep
  have f1 : (m.reg 29).toNat + localsOf n + 112 = c.e.sp.toNat := f1
  have e : c.lo = E.lo := by rw [← h.env]
  unfold Fits at hf; omega

theorem Here.room2 {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K : Nat → Bool} {B : Act} {m : A} (h : Here E n hn z L c K B m)
    (hf : Fits n (B.stack.length + 1) z) : c.lo + 32 ≤ m.sp.toNat := by
  have hp := h.pos
  have f1 := @ARep.fp (Loc.of n hn) _ _ _ _ h.rep; have f3 := @ARep.geo (Loc.of n hn) _ _ _ _ h.rep
  have f1 : (m.reg 29).toNat + localsOf n + 112 = c.e.sp.toNat := f1
  have e : c.lo = E.lo := by rw [← h.env]
  unfold Fits at hf; omega

theorem Here.room4 {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K : Nat → Bool} {B : Act} {m : A} (h : Here E n hn z L c K B m)
    (hf : Fits n (B.stack.length + 3) z) : c.lo + 64 ≤ m.sp.toNat := by
  have hp := h.pos
  have f1 := @ARep.fp (Loc.of n hn) _ _ _ _ h.rep; have f3 := @ARep.geo (Loc.of n hn) _ _ _ _ h.rep
  have f1 : (m.reg 29).toNat + localsOf n + 112 = c.e.sp.toNat := f1
  have e : c.lo = E.lo := by rw [← h.env]
  unfold Fits at hf; omega

/-- A known vreg that has a register. -/
theorem ARep.reg [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m : A} (h : ARep c K B m) {v p : Nat} (hp : phys v = some p) (hk : K v = false) : m.reg p = B.s.reg v := by
  rw [← h.regs v (by unfold okReg; have := phys_cases hp; omega) hk]; unfold vget; rw [hp]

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

theorem Ret.pc17 {e e' : A} {r : S} {Kr : Nat → Bool} {m : A} (h : Ret E e' r Kr m) (hr : ∀ r, r ≠ 17 → e'.reg r = e.reg r)
    (hs : e'.sp = e.sp) (hm : e'.mem = e.mem) : Ret E e r Kr m :=
  ⟨h.pc.trans (hr 30 (by decide)), h.sp.trans hs, fun p hp => (h.saved p hp).trans (hr p.2 (by
      have : ∀ p ∈ saves, p.2 ≠ 17 := by decide
      exact this p hp)), h.r18, h.r28.trans (hr 28 (by decide)), h.regs, h.heap, h.cfg, fun x h1 h2 => by
      have := h.up x (by show e'.sp.toNat ≤ x; rw [hs]; exact h1) h2
      rw [this]; show e'.mem x = e.mem x; rw [hm]⟩

theorem Placed.ent_low (hP : Placed P code base ent obj adr cch) {g : Nat} {G : Fn} (hG : P.fn g = some G) :
    base + 4 * ent g < 2 ^ 64 := by
  have h1 := (hP.pro g G hG).1; have h2 := hP.low g 0
  cases hd : P.pad g with
  | some c => have := (hP.red g c hd).2.2; omega
  | none => rcases hP.pad g G hG hd with h | ⟨_, _, h, _⟩ <;> omega

theorem ARep.entry17 [Loc] {e e' : A} {w : Nat → UInt8} {KB : Nat → Bool} {B : Act} {mt : A} (T : ARep ⟨E, e', w⟩ KB B mt) (hr : ∀ r, r ≠ 17 → e'.reg r = e.reg r)
    (hs : e'.sp = e.sp) (hm : e'.mem = e.mem) : ARep ⟨E, e, w⟩ KB B mt :=
  ⟨T.env, T.regs, T.flags, T.r18, T.r28.trans (hr 28 (by decide)), by rw [← hs]; exact T.fp, T.geo, T.low, by rw [← hs]; exact T.top, T.heap, T.cfg, T.stk, T.slots,
    fun p hp a ha => (T.save p hp a ha).trans (hr p.2 (by
      have : ∀ p ∈ saves, p.2 ≠ 17 := by decide
      exact this p hp)), by rw [← hs, ← hm]; exact T.up, by rw [← hs, ← hm]; exact T.args, T.cenv, T.win, T.park⟩

theorem Fin.pc17 [Loc] {e e' : A} {L : List Hfr} {hd0 : Nat} {R : End} {m : A} (h : Fin E e' L hd0 R m) (hr : ∀ r, r ≠ 17 → e'.reg r = e.reg r)
    (hs : e'.sp = e.sp) (hm : e'.mem = e.mem) : Fin E e L hd0 R m := by
  have ma : ∀ gs, (∀ r, r ≠ 17 → (E.machs gs e').reg r = (E.machs gs e).reg r) ∧ (E.machs gs e').sp = (E.machs gs e).sp ∧ (E.machs gs e').mem = (E.machs gs e).mem := fun gs =>
    have c := machs_cong (E := E) gs hs hm; ⟨fun r h => c.2.2 r (hr r h), c.1, c.2.1⟩
  cases R with
  | exit _ _ _ | stop _ _ _ _ => exact h
  | coll s K w gs W =>
    obtain ⟨hr', hs', hm'⟩ := ma gs
    exact { h with pc := h.pc.trans (hr 28 (by decide)), r28 := h.r28.trans (hr 28 (by decide)), top := by rw [← hs]; exact h.top, al := by rw [← hs]; exact h.al,
                   up := by rw [← hs, ← hm']; exact h.up, sv := fun q hq => by rw [← hr' q (by rintro rfl; revert hq; decide)]; exact h.sv q hq }
  | away a M B KB _ gs =>
    obtain ⟨hr, hs, hm⟩ := ma gs
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, mt, w, T, up⟩ := h
    exact ⟨h1, h2, h3, h4, h5.trans (hr 28 (by decide)), h6, h7, h8, mt, w, T.entry17 hr hs hm, up⟩
  | ret r Kr _ gs =>
    obtain ⟨hr, hs, hm⟩ := ma gs
    exact ⟨h.1.pc17 hr hs hm, h.2⟩
  | thr d s Kt B KB _ gs =>
    obtain ⟨hr, hs, hm⟩ := ma gs
    obtain ⟨⟨fr, r0, r28, tp, x27, regs, heap, cfg, win⟩, mt, w, T, up⟩ := h
    exact ⟨⟨fr, r0, r28.trans (hr 28 (by decide)), tp, x27, regs, heap, cfg, win⟩, mt, w, T.entry17 hr hs hm, up⟩

/-- Into a function, to its run's end. -/
theorem enter_ok (hP : Placed P code base ent obj adr cch) {g : Nat} {G : Fn} (hG : P.fn g = some G) {s : S}
    {up : List (Option UInt64)} {K : Nat → Bool} {R : End} {z : Nat}
    {ce : Option UInt64} {hd hd0 : Nat} {w : List Ev} {fp : Nat → Option UInt64} (ih : Good code base E P adr cch g 0 z (start s up ce hd hd0 w fp) K R) {m1 : A} {L : List Hfr}
    (hE : @Entry (Loc.of G.n (hP.size g G hG)) E K s up ce m1) (hz : m1.sp.toNat = E.lo + z) (htp : m1.tp = tpOf E w)
    (hW : Win E.fs L m1.mem) (hL : L.length = hd + 1) (h0 : hd0 ≤ hd) (hfp : FpOk fp m1.q)
    (hp : P.pad g = none ∧ m1.pc.toNat = base + 4 * ent g ∨ m1.pc.toNat = base + 4 * obj g) {l : List KEv} (hlog : LogOkA E.O w l) :
    GoesE E code base (m1.reg 28) m1 l (fun m2 l2 => @Fin (Loc.of G.n (hP.size g G hG)) E m1 L hd0 R m2 ∧ Asked code base E.O R m2 l2) := by
  letI := Loc.of G.n (hP.size g G hG)
  obtain ⟨hl, hc⟩ := hP.pro g G hG
  have hlow := hP.low g 0
  -- from the prologue on
  have key : ∀ {m1 : A}, Entry E K s up ce m1 → m1.sp.toNat = E.lo + z → m1.tp = tpOf E w → Win E.fs L m1.mem → FpOk fp m1.q → m1.pc.toNat = base + 4 * obj g →
      GoesE E code base (m1.reg 28) m1 l (fun m2 l2 => Fin E m1 L hd0 R m2 ∧ Asked code base E.O R m2 l2) := fun {m1} hE hz htp hW hfp hp =>
    (prologue_ok.reach hp (by rw [hl] at hlow; exact hlow) hc).tq.goesG fun m2 hp2 ⟨h, ht, hq⟩ =>
      ih G _ _ L m2 l hG ⟨h E K s up ce hd hd0 w fp hE, rfl, hz, ht.trans htp, hW, hL, h0, by rw [hq]; exact hfp⟩ (by rw [hP.cch0]; exact .nil) (by rw [hl]; exact hp2) hlog
  rcases hp with ⟨hd, hp⟩ | hp
  · rcases hP.pad g G hG hd with he | ⟨n, hn, hpad⟩
    · exact key hE hz htp hW hfp (by rw [hp, he])
    · refine (pad_ok hn hpad (by omega) hp).tq.goesG fun m2 hp2 ⟨⟨a1, a2, a3⟩, ht, hq⟩ => ?_
      have k := (key (hE.pc17 a1 a2 a3) (by rw [a2]; exact hz) (ht.trans htp) (by rw [a3]; exact hW) (by rw [hq]; exact hfp) hp2).mono fun m3 l3 ⟨R, o⟩ => And.intro (R.pc17 a1 a2 a3) o
      rw [a1 28 (by decide)] at k; exact k
  · exact key hE hz htp hW hfp hp

/-- The machine after a call's branch-and-link, `m` being the one before. -/
structure Linked1 (m m1 : A) : Prop where
  regs : ∀ r, r ≠ 30 → r ≠ 16 → r ≠ 17 → r ≠ 9 → m1.reg r = m.reg r
  sp : m1.sp = m.sp
  mem : m1.mem = m.mem
  tq : m1.tp = m.tp ∧ m1.q = m.q

/-- A call, from the state just after its branch-and-link to the callee's end. -/
theorem call_go (hP : Placed P code base ent obj adr cch) {g : Nat} {G : Fn} (hG : P.fn g = some G)
    {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K : Nat → Bool} {B : Act} {R : End} {m m1 : A}
    (h : Here E n hn z L c K B m) (hf : Fits n B.stack.length z) (hfG : Fits G.n 0 (down n B.stack.length z))
    {up : List (Option UInt64)} (hu : up.length = B.stack.length ∧ ∀ (j : Nat) (w : UInt64), up[j]? = some (some w) → B.stack[j]? = some (some w))
    (ih : Good code base E P adr cch g 0 (down n B.stack.length z) (B.goIn up) (kIn K) R) (hl : Linked1 m m1)
    (hp : P.pad g = none ∧ m1.pc.toNat = base + 4 * ent g ∨ m1.pc.toNat = base + 4 * obj g) {l : List KEv} (hlog : LogOkA E.O B.w l) :
    GoesE E code base (c.e.reg 28) m1 l (fun m2 l2 => (@Fin (Loc.of G.n (hP.size g G hG)) E m1 L B.hd R m2 ∧ Asked code base E.O R m2 l2) ∧ m2.tp = tpOf E R.w) := by
  obtain ⟨hr, hsp, hm, htp, _⟩ := hl
  obtain ⟨hA, rfl, hpos, ht, hW, hL, h0, _⟩ := h
  have f1 : (m.reg 29).toNat + localsOf n + 112 = c.e.sp.toNat := @ARep.fp (Loc.of n hn) _ _ _ _ hA
  have f3 := @ARep.geo (Loc.of n hn) _ _ _ _ hA
  have f2 := @ARep.top (Loc.of n hn) _ _ _ _ hA
  have env := @ARep.env (Loc.of n hn) _ _ _ _ hA
  have hz : m1.sp.toNat = c.lo + down n B.stack.length z := by rw [hsp]; unfold down Fits at *; omega
  have hE : @Entry (Loc.of G.n (hP.size g G hG)) c.toEnv (kIn K) (inS B.s) up B.cenv m1 := by
    letI := Loc.of G.n (hP.size g G hG)
    refine ⟨env, fun v p hq hk => ?_, ⟨by simp [kIn], by simp [kIn]⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun w hw =>
      (hr 27 (by decide) (by decide) (by decide) (by decide)).trans (@ARep.cenv (Loc.of n hn) _ _ _ _ hA w hw)⟩
    · simp only [kIn, Bool.or_eq_false_iff] at hk
      have hn9 : ¬ (9 ≤ v ∧ v ≤ 15) := fun h => by simp [h.1, h.2] at hk
      show _ = inReg B.s.reg v
      rw [inReg, if_neg hn9]
      have hv : okReg v := by unfold okReg; have := phys_cases hq; omega
      have := @ARep.regs (Loc.of n hn) _ _ _ _ hA v hv hk.1
      rw [hr p (by have := (phys_ok hq).1; omega) (phys_ok hq).2.1 (phys_ok hq).2.2.1 (by have := phys_cases hq; omega), ← this]
      unfold vget; rw [hq]
    · rw [hr 18 (by decide) (by decide) (by decide) (by decide)]; exact @ARep.r18 (Loc.of n hn) _ _ _ _ hA
    · show c.lo + 112 + localsOf G.n ≤ _; rw [hz]; unfold Fits at hfG; omega
    · rw [hsp, hu.1]; omega
    · rw [hm]; exact @ARep.heap (Loc.of n hn) _ _ _ _ hA
    · rw [hm]; exact @ARep.cfg (Loc.of n hn) _ _ _ _ hA
    · rw [hm, hsp]; exact fun j w hj => @ARep.stk (Loc.of n hn) _ _ _ _ hA j w (hu.2 j w hj)
  letI := Loc.of n hn
  have e28 : m1.reg 28 = c.e.reg 28 := (hr 28 (by decide) (by decide) (by decide) (by decide)).trans (@ARep.r28 (Loc.of n hn) _ _ _ _ hA)
  rw [← e28]
  exact ((enter_ok hP hG ih hE hz (htp.trans ht) (hW.congr fun x hx => by rw [hm]; exact @ARep.win (Loc.of n hn) _ _ _ _ hA x hx) hL (Nat.le_refl _) .none hp hlog).tpw (htp.trans ht) hlog).mono
    fun m2 _ h => ⟨h.1, h.2 _ h.1.2.1⟩

/-- The callee returned: on after the call, SP and the bytes above it as they were. -/
theorem call_ok' (hg : E.GcOk base) (hP : Placed P code base ent obj adr cch) {g : Nat} {G : Fn} (hG : P.fn g = some G)
    {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K K1 : Nat → Bool} {B : Act} {s1 : S} {m m1 : A} {b : Nat} {w : List Ev} {gs : List Nat}
    (h : Here E n hn z L c K B m) (hf : Fits n B.stack.length z) (hfG : Fits G.n 0 (down n B.stack.length z))
    {up : List (Option UInt64)} (hu : up.length = B.stack.length ∧ ∀ (j : Nat) (w : UInt64), up[j]? = some (some w) → B.stack[j]? = some (some w))
    (ih : Good code base E P adr cch g 0 (down n B.stack.length z) (B.goIn up) (kIn K) (.ret s1 K1 w gs)) (hl : Linked1 m m1) (h30 : (m1.reg 30).toNat = base + 4 * b)
    (hp : P.pad g = none ∧ m1.pc.toNat = base + 4 * ent g ∨ m1.pc.toNat = base + 4 * obj g) {l : List KEv} (hlog : LogOkA E.O B.w l) :
    GoesE E code base (c.e.reg 28) m1 l (fun m2 l2 => m2.pc.toNat = base + 4 * b ∧ Here E n hn z L { c with e := E.machs gs c.e, w := m2.mem } (kBack K K1) (backA (B.mvs E.gc gs) s1 w) m2 ∧ LogOkA E.O w l2 ∧
      m2.sp = m.sp ∧ ∀ x : Nat, m.sp.toNat ≤ x → x < c.hi → m2.mem x = (E.machs gs m).mem x) := by
  letI := Loc.of n hn
  obtain ⟨n1, n2, n3⟩ := machs_cong (E := E) gs hl.sp hl.mem
  refine (call_go hP hG h hf hfG hu ih hl hp hlog).mono fun m2 l2 ⟨⟨⟨R, W⟩, o⟩, ht2⟩ => ⟨?_, ?_, o.1, R.sp.trans ((machs_sp gs m1).trans hl.sp), fun x h1 h2 => ?_⟩
  · rw [R.pc, machs_reg (by decide), hg.gcod h30]; exact h30
  rotate_left
  · rw [← n2]; obtain ⟨_, he, _⟩ := h; subst he; exact R.up x (by show (Env.machs _ gs m1).sp.toNat ≤ x; rw [machs_sp, hl.sp]; exact h1) h2
  obtain ⟨hA, rfl, hpos, ht, hW, hL, h0, _⟩ := h
  rw [← hL, List.take_length] at W
  obtain ⟨v1, v2, _⟩ := mvs_eq (gc := c.gc) gs B
  exact ⟨@ARep.back (Loc.of n hn) { c with e := c.machs gs c.e } K K1 (B.mvs c.gc gs) (c.machs gs m) (c.machs gs m1) m2 w (@ARep.machs c.toEnv base (Loc.of n hn) hg gs c K B m rfl hA)
    (fun r a b d e => n3 r (hl.regs r a b d e)) n1 n2 s1 R, rfl, by show (c.machs gs c.e).sp.toNat = _; rw [machs_sp]; exact hpos, ht2, W, hL.trans (by show _ = (B.mvs c.gc gs).hd + 1; rw [v1]),
    by show (B.mvs c.gc gs).hd0 ≤ (B.mvs c.gc gs).hd; rw [v1, v2]; exact h0, .none⟩

/-- The callee returned: on after the call. -/
theorem call_ok (hg : E.GcOk base) (hP : Placed P code base ent obj adr cch) {g : Nat} {G : Fn} (hG : P.fn g = some G)
    {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K K1 : Nat → Bool} {B : Act} {s1 : S} {m m1 : A} {b : Nat} {w : List Ev} {gs : List Nat}
    (h : Here E n hn z L c K B m) (hf : Fits n B.stack.length z) (hfG : Fits G.n 0 (down n B.stack.length z))
    {up : List (Option UInt64)} (hu : up.length = B.stack.length ∧ ∀ (j : Nat) (w : UInt64), up[j]? = some (some w) → B.stack[j]? = some (some w))
    (ih : Good code base E P adr cch g 0 (down n B.stack.length z) (B.goIn up) (kIn K) (.ret s1 K1 w gs)) (hl : Linked1 m m1) (h30 : (m1.reg 30).toNat = base + 4 * b)
    (hp : P.pad g = none ∧ m1.pc.toNat = base + 4 * ent g ∨ m1.pc.toNat = base + 4 * obj g) {l : List KEv} (hlog : LogOkA E.O B.w l) :
    GoesE E code base (c.e.reg 28) m1 l (fun m2 l2 => m2.pc.toNat = base + 4 * b ∧ Here E n hn z L { c with e := E.machs gs c.e, w := m2.mem } (kBack K K1) (backA (B.mvs E.gc gs) s1 w) m2 ∧ LogOkA E.O w l2) :=
  (call_ok' hg hP hG h hf hfG hu ih hl h30 hp hlog).mono fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- A longjmp came out of the callee: the caller's stack is as it was at the call. -/
theorem call_thr (hg : E.GcOk base) (hP : Placed P code base ent obj adr cch) {g : Nat} {G : Fn} (hG : P.fn g = some G)
    {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K Kt KB : Nat → Bool} {B B' : Act} {d : Nat} {s : S} {m m1 : A} {hd0 : Nat} {w : List Ev} {gs : List Nat}
    (h : Here E n hn z L c K B m) (hf : Fits n B.stack.length z) (hfG : Fits G.n 0 (down n B.stack.length z))
    {up : List (Option UInt64)} (hu : up.length = B.stack.length ∧ ∀ (j : Nat) (w : UInt64), up[j]? = some (some w) → B.stack[j]? = some (some w))
    (ih : Good code base E P adr cch g 0 (down n B.stack.length z) (B.goIn up) (kIn K) (.thr d s Kt B' KB w gs)) (hl : Linked1 m m1)
    (hp : P.pad g = none ∧ m1.pc.toNat = base + 4 * ent g ∨ m1.pc.toNat = base + 4 * obj g) {l : List KEv} (hlog : LogOkA E.O B.w l) :
    GoesE E code base (c.e.reg 28) m1 l (fun m2 l2 => @Fin (Loc.of n hn) E c.e L hd0 (.thr d s Kt (Act.mvs E.gc gs { B with stack := up }) K w gs) m2 ∧
      Asked code base E.O (.thr d s Kt (Act.mvs E.gc gs { B with stack := up }) K w gs) m2 l2) := by
  letI := Loc.of n hn
  refine (call_go hP hG h hf hfG hu ih hl hp hlog).mono fun m2 l2 ⟨⟨H, o⟩, _⟩ => ⟨?_, o.1, nofun, nofun⟩
  obtain ⟨hA, rfl, hpos, ht, hW, hL, h0, _⟩ := h
  obtain ⟨⟨fr, r0, r28, tp, x27, regs, heap, cfg, win⟩, mt, w', T, hup⟩ := H
  have A' : @ARep (Loc.of n hn) c K { B with stack := up } m := by
    letI := Loc.of n hn
    exact ⟨hA.env, hA.regs, hA.flags, hA.r18, hA.r28, hA.fp, by show _ + 16 * up.length = _; rw [hu.1]; exact hA.geo, hA.low, hA.top, hA.heap, hA.cfg,
      fun j w hj => hA.stk j w (hu.2 j w hj), hA.slots, hA.save, hA.up, hA.args, hA.cenv, hA.win, hA.park⟩
  have e28 : (c.machs gs m1).reg 28 = (c.machs gs c.e).reg 28 := by
    rw [machs_28, machs_28]; exact (hl.regs 28 (by decide) (by decide) (by decide) (by decide)).trans (@ARep.r28 (Loc.of n hn) _ _ _ _ hA)
  obtain ⟨n1, n2, n3⟩ := machs_cong (E := c.toEnv) gs hl.sp hl.mem
  have tsp : mt.sp.toNat ≤ (c.machs gs m1).sp.toNat := by
    have t1 := @ARep.fp (Loc.of G.n (hP.size g G hG)) _ _ _ _ T
    have t2 := @ARep.geo (Loc.of G.n (hP.size g G hG)) _ _ _ _ T
    have t1 : (mt.reg 29).toNat + _ + 112 = (c.machs gs m1).sp.toNat := t1
    omega
  refine ⟨⟨fr, r0, r28.trans e28, tp, x27, regs, heap, cfg, win⟩, c.machs gs m, c.w, @ARep.machs c.toEnv base (Loc.of n hn) hg gs c K _ m rfl A', fun x x1 x2 => ?_⟩
  rw [← n1] at x1
  have t3 := @ARep.up (Loc.of G.n (hP.size g G hG)) _ _ _ _ T x x1 x2
  rw [hup x (by omega) x2, t3]; show (c.machs gs m1).mem x = _; rw [n2]

/-- A switch away in the callee, and back to this stack: it is as it was at the call. -/
theorem call_awy (hg : E.GcOk base) (hP : Placed P code base ent obj adr cch) {g : Nat} {G : Fn} (hG : P.fn g = some G)
    {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K KB : Nat → Bool} {B B' : Act} {a : Ans} {M : Nat → UInt8} {m m1 : A} {hd0 : Nat} {w : List Ev} {gs : List Nat} (hd : B.hd = hd0)
    (h : Here E n hn z L c K B m) (hf : Fits n B.stack.length z) (hfG : Fits G.n 0 (down n B.stack.length z))
    {up : List (Option UInt64)} (hu : up.length = B.stack.length ∧ ∀ (j : Nat) (w : UInt64), up[j]? = some (some w) → B.stack[j]? = some (some w))
    (ih : Good code base E P adr cch g 0 (down n B.stack.length z) (B.goIn up) (kIn K) (.away a M B' KB w gs)) (hl : Linked1 m m1)
    (hp : P.pad g = none ∧ m1.pc.toNat = base + 4 * ent g ∨ m1.pc.toNat = base + 4 * obj g) {l : List KEv} (hlog : LogOkA E.O B.w l) :
    GoesE E code base (c.e.reg 28) m1 l (fun m2 l2 => @Fin (Loc.of n hn) E c.e L hd0 (.away a M (Act.mvs E.gc gs { B with stack := up }) K w gs) m2 ∧
      Asked code base E.O (.away a M (Act.mvs E.gc gs { B with stack := up }) K w gs) m2 l2) := by
  letI := Loc.of n hn
  subst hd
  refine (call_go hP hG h hf hfG hu ih hl hp hlog).mono fun m2 l2 ⟨⟨H, o⟩, _⟩ => ⟨?_, o.1, nofun, nofun⟩
  obtain ⟨hA, rfl, hpos, ht, hW, hL, h0, _⟩ := h
  obtain ⟨apc, asp, regs, r18, r28, heap, cfg, win, mt, w', T, hup⟩ := H
  have A' : @ARep (Loc.of n hn) c K { B with stack := up } m := by
    letI := Loc.of n hn
    exact ⟨hA.env, hA.regs, hA.flags, hA.r18, hA.r28, hA.fp, by show _ + 16 * up.length = _; rw [hu.1]; exact hA.geo, hA.low, hA.top, hA.heap, hA.cfg,
      fun j w hj => hA.stk j w (hu.2 j w hj), hA.slots, hA.save, hA.up, hA.args, hA.cenv, hA.win, hA.park⟩
  have e28 : (c.machs gs m1).reg 28 = (c.machs gs c.e).reg 28 := by
    rw [machs_28, machs_28]; exact (hl.regs 28 (by decide) (by decide) (by decide) (by decide)).trans (@ARep.r28 (Loc.of n hn) _ _ _ _ hA)
  obtain ⟨n1, n2, n3⟩ := machs_cong (E := c.toEnv) gs hl.sp hl.mem
  have tsp : mt.sp.toNat ≤ (c.machs gs m1).sp.toNat := by
    have t1 := @ARep.fp (Loc.of G.n (hP.size g G hG)) _ _ _ _ T
    have t2 := @ARep.geo (Loc.of G.n (hP.size g G hG)) _ _ _ _ T
    have t1 : (mt.reg 29).toNat + _ + 112 = (c.machs gs m1).sp.toNat := t1
    omega
  refine ⟨apc, asp, regs, r18, r28.trans e28, heap, cfg, win, c.machs gs m, c.w, @ARep.machs c.toEnv base (Loc.of n hn) hg gs c K _ m rfl A', fun x x1 x2 => ?_⟩
  rw [← n1] at x1
  have t3 := @ARep.up (Loc.of G.n (hP.size g G hG)) _ _ _ _ T x x1 x2
  rw [hup x (by omega) x2, t3]; show (c.machs gs m1).mem x = _; rw [n2]

theorem phys_rt : ∀ v, v < 20 → ∀ p, phys v = some p → v ≠ 17 → v ≠ 18 → p ∈ rtR ∧ (4 ≤ v → v ≤ 15 → p ∈ svR) := fun v h p hp => by
  have : ∀ v, v < 20 → v ≠ 17 → v ≠ 18 → (phys v).all (fun p => decide (p ∈ rtR ∧ (4 ≤ v → v ≤ 15 → p ∈ svR))) = true := by decide
  intro h1 h2
  have := this v h h1 h2; rw [hp] at this; exact of_decide_eq_true this
theorem phys_no : ∀ v, v < 20 → phys v = none → v = 14 ∨ v = 15 := by decide
theorem rdA {M M' : Nat → UInt8} {a : Nat} (ha : a + 8 ≤ 2 ^ 64) (h : ∀ b, a ≤ b → b < a + 8 → M b = M' b) : read64 M (UInt64.ofNat a) = read64 M' (UInt64.ofNat a) :=
  letI := Loc.of 0 (by decide)
  read64_agree fun i hi => by
    have : (UInt64.ofNat a + i.toUInt64).toNat = a + i := by
      rw [toNat_add, show i.toUInt64.toNat = i by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega, UInt64.toNat_ofNat']; omega
    rw [this]; exact h _ (by omega) (by omega)

/-- **The words that an activation holds are where the collector looks for roots.** -/
theorem ARep.held {n : Nat} {hn : n ≤ 256} {c : Ctx} {K : Nat → Bool} {B : Act} {m : A} (hA : @ARep (Loc.of n hn) c K B m) {call h : Bool} {x : UInt64} (hx : Held n K B call h x) :
    (∃ p ∈ rtR, (call = true → p ∈ svR) ∧ m.reg p = x) ∨ OnStk c.hi m x := by
  letI := Loc.of n hn
  have f1 := hA.fp; have f2 := hA.geo; have f3 := hA.top; have f4 := hA.env.hi; have f5 := Loc.lo; have f6 := Loc.al
  have on : ∀ {a : Nat}, a < 2 ^ 64 → (UInt64.ofNat a).toNat = a := fun h => by rw [UInt64.toNat_ofNat']; omega
  rcases hx with ⟨i, hi, e⟩ | e | e | e | ⟨v, h1, h2, h3, h4, rfl, h5, -⟩
  · have ns : nslots = n := nslots_of hn
    have l : Loc.L = 80 + 8 * n := rfl
    rcases hi with hi | ⟨i1, i2⟩
    · exact .inr ⟨(m.reg 29).toNat + Loc.L - 64 - 8 * i, by omega, by omega, by omega, hA.slots i x (by omega) e _ (by rw [on (by omega)]; omega)⟩
    · exact .inr ⟨(m.reg 29).toNat + Loc.L - 8 - 8 * (i - 265), by omega, by omega, by omega,
        hA.park (i - 256) x (by omega) (by omega) (by rw [show 256 + (i - 256) = i by omega]; exact e) _ (by rw [on (by omega)]; omega)⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp e
    have := (List.getElem?_eq_some_iff.mp hj).1
    exact .inr ⟨m.sp.toNat + 16 * j, by omega, by omega, by omega, hA.stk j x hj _ (on (by omega))⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp e
    have := (List.getElem?_eq_some_iff.mp hj).1
    refine .inr ⟨c.e.sp.toNat + 16 * j, by omega, by omega, by omega, ?_⟩
    rw [← hA.args j x hj (UInt64.ofNat (c.e.sp.toNat + 16 * j)) (on (by omega))]
    exact rdA (by omega) fun y y1 y2 => hA.up y (by omega) (by omega)
  · exact .inl ⟨27, by decide, fun _ => by decide, hA.cenv x e⟩
  · have r := hA.regs v h1 h4
    unfold okReg at h1
    cases hp : phys v with
    | some p =>
      obtain ⟨p1, p2⟩ := phys_rt v h1 p hp h2 h3
      exact .inl ⟨p, p1, fun hc => p2 (h5 hc).1 (h5 hc).2, by rw [← r]; unfold vget; rw [hp]⟩
    | none =>
      have hv : v = 14 ∨ v = 15 := phys_no v h1 hp
      have q := vslot_nat (m := m) (by omega) hv
      refine .inr ⟨(vslot m v).toNat, by omega, by omega, by omega, ?_⟩
      rw [UInt64.ofNat_toNat, ← r]; unfold vget; rw [hp]

/-- What a prologue saved is on the stack. -/
theorem ARep.saved {n : Nat} {hn : n ≤ 256} {c : Ctx} {K : Nat → Bool} {B : Act} {m : A} (hA : @ARep (Loc.of n hn) c K B m) : ∀ q ∈ svR, OnStk c.hi m (c.e.reg q) := fun q hq => by
  letI := Loc.of n hn
  have f1 := hA.fp; have f2 := hA.geo; have f3 := hA.top; have f4 := hA.env.hi; have f6 := Loc.al
  have : ∀ q ∈ svR, ∃ p ∈ saves, p.2 = q ∧ p.1 % 8 = 0 ∧ p.1 ≤ 96 := by decide
  obtain ⟨p, hp, rfl, p1, p2⟩ := this q hq
  exact ⟨(m.reg 29).toNat + Loc.L + p.1, by omega, by omega, by omega, hA.save p hp _ (by rw [UInt64.toNat_ofNat']; omega)⟩

theorem Asked.under {code : List UInt32} {base : Nat} {O : UInt64 → Prop} {R : End} {m : A} {l : List KEv} {gc : Nat → Gc} {n : Nat} {K : Nat → Bool} {B : Act} (h : Asked code base O R m l) :
    Asked code base O (R.under gc n K B) m l := by cases R <;> exact h

/-- An end that no caller goes on after is the caller's, too. -/
theorem Fin.over (hg : E.GcOk base) {i1 : Loc} {n z : Nat} {hn : n ≤ 256} {L L1 L' : List Hfr} {c : Ctx} {K : Nat → Bool} {B : Act} {m m1 m2 : A} {d d' : Nat} {R : End} (hR : R.over = true)
    (h : Here E n hn z L c K B m) (hl : Linked1 m m1) (H : @Fin i1 E m1 L1 d R m2) : @Fin (Loc.of n hn) E c.e L' d' (R.under E.gc n K B) m2 := by
  cases R with
  | exit _ _ _ | stop _ _ _ _ => exact H
  | coll s K1 w gs W =>
    obtain ⟨hA, rfl, -⟩ := h
    have A' := @ARep.machs c.toEnv base (Loc.of n hn) hg gs c K B m rfl hA
    obtain ⟨n1, n2, n3⟩ := machs_cong (E := c.toEnv) gs hl.sp hl.mem
    have e28 : m1.reg 28 = c.e.reg 28 := (hl.regs 28 (by decide) (by decide) (by decide) (by decide)).trans (@ARep.r28 (Loc.of n hn) _ _ _ _ hA)
    have t1 := @ARep.fp (Loc.of n hn) _ _ _ _ hA
    have t2 := @ARep.geo (Loc.of n hn) _ _ _ _ hA
    have t3 := @Loc.al (Loc.of n hn)
    have t4 := @ARep.top (Loc.of n hn) _ _ _ _ hA
    have t5 := (@ARep.env (Loc.of n hn) _ _ _ _ hA).hi
    have H : AtColl c.toEnv m1 s K1 w gs W m2 := H
    obtain ⟨j, al⟩ := H.al
    have esp : m1.sp.toNat = m.sp.toNat := by rw [hl.sp]
    -- a word of the caller's stack is there still
    have st : ∀ {x}, OnStk c.hi (c.machs gs m) x → OnStk c.hi m2 x := fun {x} ⟨a, a1, a2, a3, a4⟩ => by
      rw [machs_sp] at a1 a3
      refine ⟨a, by omega, a2, by omega, ?_⟩
      rw [← a4]
      exact rdA (by omega) fun y y1 y2 => by rw [H.up y (by omega) (by omega), n2]
    have al' : ∃ k, m2.sp.toNat + 8 * k = c.e.sp.toNat := ⟨j + (2 * B.stack.length + (@Loc.L (Loc.of n hn) + 112) / 8), by omega⟩
    refine { H with pc := H.pc.trans e28, r28 := H.r28.trans e28, top := by have := H.top; omega,
                    al := ⟨_, al'.choose_spec⟩, held := fun h x hx => ?_, up := fun x x1 x2 => ?_, sv := fun q hq => ?_ }
    · rcases hx with hx | hx
      · exact H.held h x hx
      · rcases ARep.held A' hx with ⟨p, -, p5, p6⟩ | s1
        · have := H.sv p (p5 rfl)
          have q : ∀ q ∈ svR, q ≠ 16 ∧ q ≠ 17 ∧ q ≠ 30 ∧ q ≠ 9 := by decide
          rw [n3 p (hl.regs p (by have := q p (p5 rfl); omega) (by have := q p (p5 rfl); omega) (by have := q p (p5 rfl); omega) (by have := q p (p5 rfl); omega)), p6] at this
          exact .inr this
        · exact .inr (st s1)
    · rw [H.up x (by omega) x2, n2]
      exact @ARep.up (Loc.of n hn) _ _ _ _ A' x (by show (c.machs gs c.e).sp.toNat ≤ x; rw [machs_sp]; exact x1) x2
    · exact st (@ARep.saved n hn _ _ _ _ A' q hq)
  | ret _ _ _ _ | thr _ _ _ _ _ _ _ | away _ _ _ _ _ _ => cases hR

/-- The run ended in the callee. -/
theorem call_exit (hg : E.GcOk base) (hP : Placed P code base ent obj adr cch) {g : Nat} {G : Fn} (hG : P.fn g = some G)
    {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K : Nat → Bool} {B : Act} {R : End} (hR : R.over = true) {m m1 : A} {hd0 : Nat}
    (h : Here E n hn z L c K B m) (hf : Fits n B.stack.length z) (hfG : Fits G.n 0 (down n B.stack.length z))
    {up : List (Option UInt64)} (hu : up.length = B.stack.length ∧ ∀ (j : Nat) (w : UInt64), up[j]? = some (some w) → B.stack[j]? = some (some w))
    (ih : Good code base E P adr cch g 0 (down n B.stack.length z) (B.goIn up) (kIn K) R) (hl : Linked1 m m1)
    (hp : P.pad g = none ∧ m1.pc.toNat = base + 4 * ent g ∨ m1.pc.toNat = base + 4 * obj g) {l : List KEv} (hlog : LogOkA E.O B.w l) :
    GoesE E code base (c.e.reg 28) m1 l (fun m2 l2 => @Fin (Loc.of n hn) E c.e L hd0 (R.under E.gc n K { B with stack := up }) m2 ∧ Asked code base E.O (R.under E.gc n K { B with stack := up }) m2 l2) := by
  have h' : Here E n hn z L c K { B with stack := up } m := by
    letI := Loc.of n hn
    have hA := h.rep
    exact { h with rep := ⟨hA.env, hA.regs, hA.flags, hA.r18, hA.r28, hA.fp, by show _ + 16 * up.length = _; rw [hu.1]; exact hA.geo, hA.low, hA.top, hA.heap, hA.cfg,
      fun j w hj => hA.stk j w (hu.2 j w hj), hA.slots, hA.save, hA.up, hA.args, hA.cenv, hA.win, hA.park⟩ }
  exact (call_go hP hG h hf hfG hu ih hl hp hlog).mono fun _ _ ⟨⟨H, o⟩, _⟩ => ⟨H.over hg hR h' hl, o.under⟩

/-! ## On after a collection -/

/-- What is said at a run's end of the machine that a collection left is said of the one before it, the collection counted in. -/
theorem Fin.afts [Loc] {e : A} {L : List Hfr} {hd0 : Nat} {R : End} {m : A} (gs : List Nat) (h : Fin E (E.machs gs e) L hd0 R m) : Fin E e L hd0 (R.afts gs) m := by
  induction gs generalizing e with
  | nil => exact h
  | cons n gs ih =>
    have h := ih (e := (E.gc n).mach E e) h
    show Fin E e L hd0 ((R.afts gs).aft n) m
    revert h
    cases R.afts gs with
    | exit _ _ _ | stop _ _ _ _ | ret _ _ _ _ | thr _ _ _ _ _ _ _ | away _ _ _ _ _ _ => exact id
    | coll s K w gs W => exact fun h => { h with }

theorem Asked.afts {code : List UInt32} {base : Nat} {O : UInt64 → Prop} {R : End} {m : A} {l : List KEv} (gs : List Nat) (h : Asked code base O R m l) : Asked code base O (R.afts gs) m l := by
  induction gs with
  | nil => exact h
  | cons n gs ih =>
    show Asked code base O ((R.afts gs).aft n) m l
    revert ih
    cases R.afts gs <;> exact id

/-- The rest of a run, the collections `gs` having been since `c.e`. -/
theorem Good.after {f pc z : Nat} {B : Act} {K : Nat → Bool} {R : End} (ih : Good code base E P adr cch f pc z B K R) {gs : List Nat} {F : Fn} (hn : F.n ≤ 256) {c c' : Ctx} (he : c'.e = E.machs gs c.e)
    (L : List Hfr) (m : A) (l : List KEv) (hf : P.fn f = some F) (H : Here E F.n hn z L c' K B m) (hC : CInv (cch f pc) B K) (hm : m.pc.toNat = base + 4 * adr f pc) (hlog : LogOkA E.O B.w l)
    {hd0 : Nat} (e0 : B.hd0 = hd0) : GoesE E code base (c.e.reg 28) m l (fun m' l' => @Fin (Loc.of F.n hn) E c.e L hd0 (R.afts gs) m' ∧ Asked code base E.O (R.afts gs) m' l') := by
  have h := ih F hn c' L m l hf H hC hm hlog
  rw [he, machs_28, e0] at h
  letI := Loc.of F.n hn
  exact h.mono fun m' l' ⟨a, b⟩ => ⟨a.afts gs, b.afts gs⟩

/-! ## The theorem -/

/-- Past the NOPs after an instruction. -/
theorem Here.on {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K : Nat → Bool} {B : Act} {m : A} {i j k : Nat} {κ : Nat → Ans} {gc : Nat → Gc} {E0 : Env} {a : UInt64} {l : List KEv} {Q : A → List KEv → Prop}
    (h : Reach code base i m (Here E n hn z L c K B)) (hI : HasAt code i (List.replicate k eNop) j) (hb : base + 4 * j < 2 ^ 64)
    (hg : ∀ m', m'.pc.toNat = base + 4 * j → Here E n hn z L c K B m' → GoesG gc E0 κ code base a Q m' l) : GoesG gc E0 κ code base a Q m l := by
  letI := Loc.of n hn
  obtain ⟨rfl, hI⟩ := hI
  refine h.goesG fun m1 hp1 h => ((seg_nops k).reach hp1 hb hI).goesG fun m2 hp2 e => hg m2 hp2 (h.to ?_ (by rw [e]; exact ⟨rfl, rfl⟩))
  rw [e]; exact ARep.pc h.rep _

theorem Placed.end_low (hP : Placed P code base ent obj adr cch) {f pc j k : Nat}
    (h : HasAt code j (List.replicate k eNop) (adr f (pc + 1))) : base + 4 * j < 2 ^ 64 := by
  have := hP.low f (pc + 1); have := h.1; omega

/-- `bl` to a function. -/
theorem bl_in {ent : Nat → Nat} {g : Nat} (hlow : base + 4 * ent g < 2 ^ 64) {i j : Nat} {m : A}
    (hI : ∃ off : Int, -2 ^ 25 ≤ off ∧ off < 2 ^ 25 ∧ (i : Int) + off = ent g ∧ HasAt code i [eBl off] j) (hb : base + 4 * j < 2 ^ 64) (hm : m.pc.toNat = base + 4 * i) :
    Reach code base (ent g) m (fun m1 => Linked1 m m1 ∧ (∀ r, r ≠ 30 → m1.reg r = m.reg r) ∧ (m1.reg 30).toNat = base + 4 * j) := by
  letI := Loc.of 0 (by decide)
  obtain ⟨off, o1, o2, ht, rfl, hI⟩ := hI
  rw [List.length_singleton] at hb ⊢
  refine (reach_1 (j := ent g) (dec_bl o1 o2) hm hI (pc_off hm ht hlow)).mono fun m1 e1 => ⟨⟨fun r h _ _ _ => ?_, by rw [e1]; rfl, by rw [e1]; rfl, by rw [e1]; exact ⟨rfl, rfl⟩⟩, fun r h => ?_, ?_⟩
  · rw [e1]; show upd m.reg 30 _ r = _; simp [upd, h]
  · rw [e1]; show upd m.reg 30 _ r = _; simp [upd, h]
  · rw [e1]; show (upd m.reg 30 (m.pc + 4) 30).toNat = _
    simp only [upd, if_true]; exact pc_next hm hb

theorem call_in (hP : Placed P code base ent obj adr cch) {g : Nat} {G : Fn} (hG : P.fn g = some G) {i j : Nat} {m : A}
    (hI : ∃ off : Int, -2 ^ 25 ≤ off ∧ off < 2 ^ 25 ∧ (i : Int) + off = ent g ∧ HasAt code i [eBl off] j) (hb : base + 4 * j < 2 ^ 64) (hm : m.pc.toNat = base + 4 * i) :
    Reach code base (ent g) m (fun m1 => Linked1 m m1 ∧ (m1.reg 30).toNat = base + 4 * j) :=
  letI := Loc.of 0 (by decide)
  (bl_in (hP.ent_low hG) hI hb hm).mono fun _ h => ⟨h.1, h.2.2⟩

theorem Late.spec {t : UInt64} {s : S} {K : Nat → Bool} {i : Ins} {g : Nat} {N : Nat → UInt8} (h : Late E P t s K i g N) : i.spec = true := by
  cases i <;> first | rfl | exact h.elim

theorem Late.next {t : UInt64} {s : S} {K : Nat → Bool} {i : Ins} {g : Nat} {N : Nat → UInt8} (h : Late E P t s K i g N) {C : Cache} : C.next i = [] := by
  cases i <;> first | rfl | exact h.elim

theorem pc_page {pc : UInt64} {off : Int} {a : Nat} (ha : a < 2 ^ 64) (h : ((pc.toNat / 4096 : Nat) : Int) + off = (a / 4096 : Nat)) :
    (pc - pc % 4096 + UInt64.ofInt (4096 * off)).toNat = a / 4096 * 4096 := by
  have e : (UInt64.ofInt (4096 * off)).toNat = (4096 * off % 2 ^ 64).toNat := by rw [UInt64.ofInt, UInt64.toNat_ofNat']; omega
  have hm : (pc % 4096).toNat = pc.toNat % 4096 := by simp
  have hs : (pc - pc % 4096).toNat = pc.toNat - pc.toNat % 4096 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hm]; exact Nat.mod_le _ _), hm]
  have := pc.toNat_lt
  rw [toNat_add, e, hs]; omega

/-- `adrp x16; ldr x16; blr x16`: to the address in the cell. -/
theorem callC_ok {a : UInt64} {off : Int} {i j : Nat} {m : A} (h1 : -2 ^ 20 ≤ off) (h2 : off < 2 ^ 20) (h3 : (((base + 4 * i) / 4096 : Nat) : Int) + off = (a.toNat / 4096 : Nat))
    (h8 : a.toNat % 8 = 0) (hI : HasAt code i (callCT off a.toNat) j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    ∀ t, (read64 m.mem a).toNat = base + 4 * t → Reach code base t m (fun m' => (∀ r, r ≠ 30 → r ≠ 16 → r ≠ 17 → m'.reg r = m.reg r) ∧
      m'.sp = m.sp ∧ m'.mem = m.mem ∧ (m'.reg 30).toNat = base + 4 * j) := by
  letI := Loc.of 0 (by decide)
  intro t ht
  obtain ⟨rfl, hI⟩ := hI
  unfold callCT at hI hb ⊢
  simp only [List.length_cons, List.length_nil] at hb ⊢
  have ha := a.toNat_lt
  refine (reach_1 (j := i + 1) (dec_adrp h1 h2) hp hI (by simp only [exec, A.wz]; exact pc_next hp (by omega))).trans fun m1 hp1 e1 => ?_
  have hI1 := prefix_right (t := [eAdrp 16 off]) hI
  have r1 : (m1.reg 16).toNat = a.toNat / 4096 * 4096 := by
    rw [e1]; show (upd m.reg 16 _ 16).toNat = _; simp only [upd, if_true]
    exact pc_page ha (by rw [hp]; exact h3)
  have ea : m1.reg 16 + UInt64.ofNat (a.toNat % 4096) = a := by
    apply u64_eq; rw [toNat_add, r1, UInt64.toNat_ofNat']; omega
  have mm : m1.mem = m.mem := by rw [e1]; rfl
  refine (reach_1 (j := i + 1 + 1) (dec_ldr (by decide) (by decide) (by omega) (by omega)) hp1 hI1
    (by rw [ex_ldr (by decide) (by decide)]; exact pc_next hp1 (by omega))).trans fun m2 hp2 e2 => ?_
  rw [ex_ldr (by decide) (by decide), ea, mm] at e2
  have hI2 := prefix_right (t := [eLdr 16 16 (a.toNat % 4096)]) hI1
  refine (reach_1 (j := t) (dec_blr (by decide)) hp2 hI2 (by
    show (m2.reg 16).toNat = _; rw [← ht, e2]; simp [A.put, upd])).mono fun m3 e3 => ?_
  refine ⟨fun r h30 h16 _ => ?_, ?_, ?_, ?_⟩
  · rw [e3]; show upd m2.reg 30 _ r = _; rw [e2, e1]; simp [A.put, A.next, A.wz, exec, upd, h16, h30]
  · rw [e3]; show m2.sp = _; rw [e2, e1]; rfl
  · rw [e3]; show m2.mem = _; rw [e2]; exact mm
  · rw [e3]; show (upd m2.reg 30 (m2.pc + 4) 30).toNat = _
    have := pc_next hp2 (by omega)
    simp only [upd, if_true]; rw [this]

/-- With the memory `M`. -/
def _root_.A64proof.A.withM (m : A) (M : Nat → UInt8) : A := { m with mem := M }

theorem Thru.at (hP : Placed P code base ent obj adr cch) {t w : UInt64} {M N : Nat → UInt8} {g : Nat} (h : Thru E P t M w g N) : ∃ k, w.toNat = base + 4 * k + 3 ∧ w.toNat % 16 = 3 := by
  cases h with
  | fn h => exact ⟨obj g, by have := hP.ptr _ _ h; omega⟩
  | hit h _ _ _ _ | miss h _ _ => obtain ⟨_, _, i, h, h16, _⟩ := hP.thk _ _ h; exact ⟨i, h, by omega⟩

theorem tag3 {x : UInt64} {y : Nat} (h : (x + 3).toNat = y + 3) : x.toNat = y := by
  rw [toNat_add, show (3 : UInt64).toNat = 3 from rfl] at h; have := x.toNat_lt; omega

theorem thkC_at {pc w : UInt64} (hp : pc.toNat + 3 = w.toNat) : pc + 88 = thkC w := by
  have h : w = pc + 3 := by
    apply u64_eq; rw [toNat_add, ← hp, show (3 : UInt64).toNat = 3 by decide, Nat.mod_eq_of_lt (by have := w.toNat_lt; omega)]
  rw [h, thkC, UInt64.add_assoc]; congr 1

theorem thk_word [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m : A} {w : UInt64} (hA : ARep c K B m) (hp : m.pc.toNat + 3 = w.toNat)
    (hO : ∀ i : Nat, i < 8 → c.O (thkC w + i.toUInt64)) : read64 m.mem (m.pc + 88) = readZ B.s.mem (thkC w) 8 := by
  rw [thkC_at hp, readZ_8]; exact read64_agree fun i hi => hA.heap _ (hO i hi)

theorem Scr3.live {m m1 : A} (h : Scr3 m m1) {r : Nat} (hr : Live r) : m1.reg r = m.reg r :=
  h.regs r (by unfold Live at hr; omega) (by unfold Live at hr; omega) (by unfold Live at hr; omega)

theorem Scr3.back [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m1 : A} {M' : Nat → UInt8} (h : Scr3 m m1) (hA : ARep c K B (m1.withM M')) : ARep c K B (m.withM M') :=
  hA.same (s' := B.s) (fun _ hr => (h.live hr).symm) h.sp.symm rfl (flagsOk_keep (m := m1.withM M') rfl rfl h.fl.symm hA.flags) rfl rfl

/-- Through the thunks, from the first word: the memory is what `Thru` says, and nothing else is changed that a callee may look at. -/
theorem thru_in [Loc] {c : Ctx} {K : Nat → Bool} (hP : Placed P code base ent obj adr cch) {t w : UInt64} {M N : Nat → UInt8} {g : Nat} (hT : Thru c.toEnv P t M w g N) :
    ∀ {B : Act} {m : A}, B.s.mem = M → ARep c K B m → m.tp = t → m.pc.toNat + 3 = w.toNat →
    Reach code base (obj g) m (fun m1 => ARep c K (B.withM N) (m.withM m1.mem) ∧ (∀ r, r ≠ 9 → r ≠ 16 → r ≠ 17 → m1.reg r = m.reg r) ∧ m1.sp = m.sp) := by
  induction hT with
  | fn hptr =>
    intro B m hM hA _ hp
    subst hM
    exact ⟨0, m, rfl, by have := (hP.ptr _ _ hptr).1; omega, hA, fun _ _ _ _ => rfl, rfl⟩
  | @hit w g N T hthk hca hO h0 hT ih =>
    intro B m hM hA ht hp
    subst hM
    obtain ⟨k, hk, _⟩ := hT.at hP
    obtain ⟨_, _, i, hi, _, hc, hb⟩ := hP.thk _ _ hthk
    rw [hca, thunkT_true] at hc
    have hr := thk_word hA hp hO
    refine (hit_ok (t := k) hc hb (by rw [hr]; exact tag3 hk) (by rw [hr]; exact h0) (by omega)).tq.trans fun m1 hp1 ⟨⟨a, b⟩, ta, _⟩ => ?_
    have hA1 : ARep c K B m1 := hA.same (s' := B.s) (fun _ hr => a.live hr) a.sp b
      (flagsOk_keep rfl rfl a.fl hA.flags) rfl rfl
    refine (ih rfl hA1 (ta.trans ht) (by omega)).mono fun m2 ⟨h1, h2, h3⟩ => ⟨a.back h1, fun r x y z => (h2 r x y z).trans (a.regs r x y z), h3.trans a.sp⟩
  | @miss w T hthk hca hO =>
    intro B m hM hA ht hp
    subst hM
    obtain ⟨hx, hto, i, hi, _, hc, hb⟩ := hP.thk _ _ hthk
    have fin : ∀ {m1 : A}, Scr3 m m1 → m1.mem = writeN m.mem (m.tp + idxA) (UInt64.ofNat T.idx) 4 →
        ARep c K (B.withM (writeN B.s.mem (t + idxA) (UInt64.ofNat T.idx) 4)) (m.withM m1.mem) := fun {m1} a b =>
      hA.storeK (a := t + idxA) (v := UInt64.ofNat T.idx) (w := 4) hO (fun _ _ => rfl) rfl (by rw [← ht]; exact b) rfl rfl
    cases hcc : T.cache with
    | false =>
      rw [hcc, thunkT_false] at hc
      exact (miss_ok (by omega) hc (by omega) hto (by omega)).mono fun m1 ⟨a, b⟩ => ⟨fin a b, a.regs, a.sp⟩
    | true =>
      rw [hcc, thunkT_true] at hc
      obtain ⟨hO', h0⟩ := hca hcc
      refine (empty_ok hc hb (by rw [thk_word hA hp hO', h0]) (by omega)).trans fun m1 hp1 ⟨a, b, ta⟩ => ?_
      refine (miss_ok (by omega) (pre_at 3 hc rfl rfl) (by omega) hto hp1).mono fun m2 ⟨a', b'⟩ => ?_
      have a2 : Scr3 m m2 := ⟨fun r x y z => (a'.regs r x y z).trans (a.regs r x y z), a'.sp.trans a.sp, a'.fl.trans a.fl⟩
      exact ⟨fin a2 (by rw [b', b, ta]), a2.regs, a2.sp⟩

/-- Into a function whose address is found at the call. -/
theorem late_in [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} (hP : Placed P code base ent obj adr cch) {g : Nat} {ad : Nat → Nat} {C : Cache} {t : UInt64} {N : Nat → UInt8}
    {i0 : Ins} {i j : Nat} {m : A} (hl : Late c.toEnv P t B.s K i0 g N) (hA : ARep c K B m) (ht : m.tp = t) (hI : InsAt code base ent ad C i j i0)
    (hb : base + 4 * j < 2 ^ 64) (hm : m.pc.toNat = base + 4 * i) :
    Reach code base (obj g) m (fun m1 => ARep c K (B.withM N) (m.withM m1.mem) ∧ Linked1 (m.withM m1.mem) m1 ∧ (m1.reg 30).toNat = base + 4 * j) := by
  have go : ∀ {k : Nat} {w : UInt64}, w.toNat = base + 4 * k + 3 → Thru c.toEnv P t B.s.mem w g N →
      Reach code base k m (fun m' => (∀ r, r ≠ 30 → r ≠ 16 → r ≠ 17 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ (m'.reg 30).toNat = base + 4 * j) →
      Reach code base (obj g) m (fun m1 => ARep c K (B.withM N) (m.withM m1.mem) ∧ Linked1 (m.withM m1.mem) m1 ∧ (m1.reg 30).toNat = base + 4 * j) := fun {k w} hk hT h => by
    refine h.trans'' fun m1 hp1 ⟨a1, a2, a3, a5⟩ t1 => ?_
    have lv : ∀ r, Live r → m1.reg r = m.reg r := fun r hr => a1 r (by unfold Live at hr; omega) (by unfold Live at hr; omega) (by unfold Live at hr; omega)
    have hA1 : ARep c K { B with s := B.s.clobber } m1 := hA.same lv a2 a3 (flagsOk_none _ rfl rfl) rfl rfl
    refine (thru_in (B := { B with s := B.s.clobber }) hP hT rfl hA1 (t1.1.trans ht) (by omega)).tq.mono fun m2 ⟨⟨b1, b2, b3⟩, t2⟩ => ⟨?_, ⟨fun r h1 h2 h3 h4 => (b2 r h4 h2 h3).trans (a1 r h1 h2 h3), b3.trans a2, rfl,
      t2.1.trans t1.1, t2.2.trans t1.2⟩, by rw [b2 30 (by decide) (by decide) (by decide)]; exact a5⟩
    exact b1.same (s' := (B.withM N).s) (fun r hr => (lv r hr).symm) a2.symm rfl (flagsOk_keep (s := B.s) (m := m) rfl rfl rfl hA.flags) rfl rfl
  cases i0 with
  | callInd q =>
    obtain ⟨hq, hkq, hT⟩ := hl
    obtain ⟨k, w1, w2⟩ := hT.at hP
    have hv := hA.regs q hq hkq
    refine go w1 hT ?_
    rw [← hv] at w1 w2
    exact callInd_ok hq hI hb hm (by omega) k (by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, w1]; simp), w1]; simp)
  | callC a =>
    obtain ⟨hO, hT⟩ := hl
    obtain ⟨off, h1, h2, h3, h8, hI⟩ := hI
    obtain ⟨k, w1, _⟩ := hT.at hP
    have hr : read64 m.mem a = readZ B.s.mem a 8 := by rw [readZ_8]; exact read64_agree fun i hi => hA.heap _ (hO i hi)
    refine go w1 hT (callC_ok h1 h2 h3 h8 hI hb hm k ?_)
    rw [hr]; exact tag3 w1
  | call g0 =>
    obtain ⟨a, hd, hO, hT⟩ := hl
    obtain ⟨r1, r2, r3⟩ := hP.red _ _ hd
    obtain ⟨k, w1, _⟩ := hT.at hP
    refine go w1 hT ((bl_in (ent := ent) (g := g0) (by omega) hI hb hm).trans fun m1 hp1 ⟨l1, x1, h30⟩ => ?_)
    have ha : m1.pc + 8 = a := by
      apply u64_eq; rw [toNat_add, hp1, r1, show (8 : UInt64).toNat = 8 by decide]; exact Nat.mod_eq_of_lt (by omega)
    have hr : read64 m1.mem (m1.pc + 8) = readZ B.s.mem a 8 := by rw [ha, l1.mem, readZ_8]; exact read64_agree fun i hi => hA.heap _ (hO i hi)
    refine (patch_ok (t := k) r2 r3 (by rw [hr]; exact tag3 w1) hp1).mono fun m2 ⟨a1, a2, _, a4⟩ =>
      ⟨fun r h1 _ h3 => (a1 r h3).trans (x1 r h1), a2.trans l1.sp, a4.trans l1.mem, by rw [a1 30 (by decide)]; exact h30⟩
  | _ => exact hl.elim

/-- The word under a cold call's own, unknown to the callee. -/
theorem under_none (l q : List (Option UInt64)) (x : Option UInt64) : (l ++ none :: q).length = (l ++ x :: q).length ∧
    ∀ (j : Nat) (w : UInt64), (l ++ none :: q)[j]? = some (some w) → (l ++ x :: q)[j]? = some (some w) := by
  refine ⟨by simp, fun j w hj => ?_⟩
  by_cases hj1 : j < l.length
  · rw [List.getElem?_append_left hj1] at hj ⊢; exact hj
  · rw [List.getElem?_append_right (by omega)] at hj ⊢
    cases hq : j - l.length with
    | zero => rw [hq] at hj; simp at hj
    | succ q => rw [hq] at hj; simpa using hj

/-- Where a cold call goes: past the call pad when the address was in a cell, or in the pad. -/
def _root_.A64proof.Callee.to (P : Prog) (ent obj : Nat → Nat) (g : Nat) : Callee → Nat
  | .fn g' => if (P.pad g').isNone then ent g else obj g
  | .cell _ => obj g
theorem to_pc {ent obj : Nat → Nat} {g : Nat} {ce : Callee} {x base : Nat} {t : UInt64} {s : S} {N : Nat → UInt8} (hc : Calls E P t s ce g N) (h : x = base + 4 * ce.to P ent obj g) :
    P.pad g = none ∧ x = base + 4 * ent g ∨ x = base + 4 * obj g := by
  cases ce with
  | fn g' =>
    rcases hc with ⟨h1, rfl, _⟩ | ⟨c, h1, _⟩
    · exact .inl ⟨h1, by rw [h]; simp [Callee.to, h1]⟩
    · exact .inr (by rw [h]; simp [Callee.to, h1])
  | cell _ => exact .inr h

/-- The call itself. -/
theorem callee_in [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} (hP : Placed P code base ent obj adr cch) {g : Nat} {G : Fn} (hG : P.fn g = some G)
    {ce : Callee} {H : List UInt32} {i : Nat} {m : A} {t : UInt64} {N : Nat → UInt8} (hl : Calls c.toEnv P t B.s ce g N) (hA : ARep c K B m) (ht : m.tp = t) (hC : CalleeAt base ent i H ce) (hI : H <+: code.drop i)
    (hb : base + 4 * (i + H.length) < 2 ^ 64) (hm : m.pc.toNat = base + 4 * i) :
    Reach code base (ce.to P ent obj g) m (fun m1 => ARep c K (B.withM N) (m.withM m1.mem) ∧ Linked1 (m.withM m1.mem) m1 ∧ (m1.reg 30).toNat = base + 4 * (i + H.length)) := by
  cases ce with
  | fn g' =>
    obtain ⟨k, hk, he, rfl⟩ := hC
    rcases hl with ⟨h1, rfl, rfl⟩ | hl
    case inr =>
      have e : Callee.to P ent obj g (.fn g') = obj g := by obtain ⟨c, h1, _⟩ := hl; simp [Callee.to, h1]
      rw [e]; exact late_in (ad := fun _ => 0) (C := []) (i0 := .call g') hP hl hA ht ⟨k, hk.1, hk.2, he, rfl, hI⟩ hb hm
    rw [show Callee.to P ent obj g' (.fn g') = ent g' by simp [Callee.to, h1]]
    refine (call_in hP hG ⟨k, hk.1, hk.2, he, rfl, hI⟩ hb hm).mono fun m1 ⟨h1, h2⟩ => ?_
    rw [h1.mem]; exact ⟨hA, h1, h2⟩
  | cell a =>
    obtain ⟨off, h1, h2, h3, h8, rfl⟩ := hC
    exact late_in (ad := fun _ => 0) (C := []) (i0 := .callC a) hP hl hA ht ⟨off, h1, h2, h3, h8, rfl, hI⟩ hb hm

/-- Into a cold call's stub, to its callee's first word; and, from the callee's return, out of the stub. -/
theorem cold_in (hP : Placed P code base ent obj adr cch) {g : Nat} {G : Fn} (hG : P.fn g = some G) {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx}
    {K K1 : Nat → Bool} {B B1 : Act} {pre post : List SIns} {ce : Callee} {i j t D : Nat} {m : A}
    (hI : letI := Loc.of n hn; ∃ (off so : Int) (s : Nat) (H : List UInt32), (-2 ^ 18 ≤ off ∧ off < 2 ^ 18) ∧ (-2 ^ 25 ≤ so ∧ so < 2 ^ 25) ∧
      (i : Int) + off = t ∧ (i : Int) + 1 + so = s ∧ CalleeAt base ent (s + 1 + (lineT pre).length) H ce ∧
      stubT pre post H <+: code.drop s ∧ base + 4 * (s + (stubT pre post H).length) < 2 ^ 64 ∧ HasAt code i [eAdr 15 off, eB26 so] j)
    (hj : base + 4 * j < 2 ^ 64) (ht : base + 4 * t < 2 ^ 64) (hfit2 : Fits n (D + (1 + B.stack.length)) z)
    (hl1 : Line E D pre { B with stack := [] } K B1 K1) {N : Nat → UInt8} (hcl : Calls E P (tpOf E B1.w) B1.s ce g N) (H : Here E n hn z L c K B m) (hm : m.pc.toNat = base + 4 * i) :
    Reach code base (ce.to P ent obj g) m (fun m4 => ∃ (m3 : A) (w : UInt64) (b : Nat), Here E n hn z L c K1 { B1.withM N with stack := B1.stack ++ some w :: B.stack } m3 ∧ Linked1 m3 m4 ∧
      w.toNat = base + 4 * t ∧ (m4.reg 30).toNat = base + 4 * b ∧
      ∀ (c' : Ctx) (Ba B2 : Act) (Ka K3 : Nat → Bool) (m5 : A) (st : List (Option UInt64)), st.length = B.stack.length → Line E D post Ba Ka B2 K3 → B2.stack = [] → Ba.stack.length ≤ D → m5.pc.toNat = base + 4 * b →
        Here E n hn z L c' Ka { Ba with stack := Ba.stack ++ some w :: st } m5 → Reach code base t m5 (Here E n hn z L c' K3 { B2 with stack := st })) := by
  letI := Loc.of n hn
  have hA := H.rep; have hpos := H.pos; have ht0 := H.tp; have he := H.env; subst he
  obtain ⟨off, so, s, W, o1, o2, e1, e2, e3, hS, hsb, hI⟩ := hI
  have zz : ∀ c' : Ctx, c'.toEnv = c.toEnv → c'.e.sp.toNat = c.lo + z → c'.lo + 16 * (D + (1 + B.stack.length) + 1) + localsOf n + 112 ≤ c'.e.sp.toNat := fun c' h1 h2 => by
    rw [h1, h2]; unfold Fits at hfit2; omega
  have hz := zz c rfl hpos
  have hlen : (stubT pre post W).length = 1 + (lineT pre).length + W.length + (lineT post).length + 2 := by
    simp only [stubT, List.length_cons, List.length_append, List.length_nil]; omega
  rw [hlen] at hsb
  have p0 : [eStr15] ++ (lineT pre ++ (W ++ (lineT post ++ ([eLdr15] ++ [eBr 15])))) <+: code.drop s := by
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
  refine (site_ok o1 o2 e1 e2 hI hj ht (by omega) hA hm).trans'' fun m1 hp1 ⟨A1, r15⟩ t1 => ?_
  -- the way back, pushed
  refine (str15_seg.reach hp1 (by simp only [List.length_singleton]; omega) ((List.prefix_append _ _).trans p0)).trans'' fun m2 hp2 h t2 => ?_
  have A2 := h c K B A1 (A1.room (D := D + (1 + B.stack.length)) (by omega) hz)
  -- the instructions before the call
  have L1 := hl1.app (some (m1.reg 15) :: B.stack)
  rw [hstk] at L1
  refine (line_ok (code := code) (base := base) L1 hz (by simp only [List.nil_append, hstk]; omega) A2 (t2.1.trans (t1.1.trans ht0))
    ((List.prefix_append _ _).trans p1) (by omega) hp2).trans'' fun m3 hp3 ⟨A3, t3⟩ u3 => ?_
  have H3 : Here c.toEnv n hn z L c K1 { B1 with stack := B1.stack ++ some (m1.reg 15) :: B.stack } m3 := H.to A3 ⟨t3.trans ((by rw [hl1.hd.2.2] : tpOf c.toEnv B1.w = tpOf c.toEnv B.w).trans ht0.symm), u3.2.trans (t2.2.trans t1.2)⟩ hl1.hd.1 hl1.hd.2.1 hl1.fp hl1.hd.2.2
  -- the call
  refine (callee_in (B := { B1 with stack := B1.stack ++ some (m1.reg 15) :: B.stack }) hP hG hcl A3 (H3.tp) e3 ((List.prefix_append _ _).trans p2) (by omega) hp3).mono fun m4 ⟨A4, l4, h30⟩ =>
    ⟨m3.withM m4.mem, m1.reg 15, s + 1 + (lineT pre).length + W.length, H3.to A4 ⟨rfl, rfl⟩, l4, r15, h30, fun c' Ba B2 Ka K3 m5 st hst hl2 hnil hBa hp5 H5 => ?_⟩
  -- the instructions after it
  have hstk' : (some (m1.reg 15) :: st).length = 1 + B.stack.length := by rw [List.length_cons, hst]; omega
  have L2 := hl2.app (some (m1.reg 15) :: st)
  rw [hstk', ← H5.env] at L2
  refine (line_ok (code := code) (base := base) L2 (zz c' H5.env H5.pos) (by rw [List.length_append, hstk']; omega) H5.rep (H5.tp.trans (by rw [H5.env]))
    ((List.prefix_append _ _).trans p3) (by omega) hp5).trans'' fun m6 hp6 ⟨A6, t6⟩ u6 => ?_
  rw [hnil] at A6
  -- the way back
  refine (ldr15_seg.reach hp6 (by simp only [List.length_singleton]; omega) ((List.prefix_append _ _).trans p4)).trans'' fun m7 hp7 h t7 => ?_
  obtain ⟨A7, r7⟩ := h c' K3 _ _ _ A6 rfl
  refine (reach_1 (j := t) dec_br15 hp7 p5 (by show (m7.rz 15).toNat = _; show (m7.reg 15).toNat = _; rw [r7]; exact r15)).mono fun m8 e8 => ?_
  rw [e8]
  exact H5.to (ARep.pc A7 _) ⟨show m7.tp = m5.tp from t7.1.trans (t6.trans (by rw [H5.tp, H5.env, hl2.hd.2.2])), show m7.q = m5.q from t7.2.trans u6.2⟩ hl2.hd.1 hl2.hd.2.1 hl2.fp hl2.hd.2.2

/-- Into `%JIT-CALL`'s callee: x30 is pushed. -/
theorem jit_in (hP : Placed P code base ent obj adr cch) {g : Nat} {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K : Nat → Bool} {B : Act}
    {i : Nat} {m : A} (hI : jitT <+: code.drop i) (hb : base + 4 * (i + 4) < 2 ^ 64) (hfit : Fits n (1 + B.stack.length) z)
    (h0 : K 0 = false) {N : Nat → UInt8} (hg : Thru E P (tpOf E B.w) B.s.mem (sarW (B.s.reg 0) 1 + 3) g N) (H : Here E n hn z L c K B m) (hm : m.pc.toNat = base + 4 * i) :
    Reach code base (obj g) m (fun m4 => ∃ (m3 : A) (w : UInt64), Here E n hn z L c (kill K 0) ((jitB B (some w)).withM N) m3 ∧ Linked1 m3 m4 ∧ (m4.reg 30).toNat = base + 4 * (i + 3)) := by
  letI := Loc.of n hn
  have hA := H.rep; have hpos := H.pos; have he := H.env; subst he
  have r0 : m.reg 0 = B.s.reg 0 := hA.regs 0 (by decide) h0
  have hz : c.lo + 16 ≤ m.sp.toNat := by
    have g1 := hA.fp; have g2 := hA.geo
    have g1 : (m.reg 29).toNat + localsOf n + 112 = c.e.sp.toNat := g1
    unfold Fits at hfit; omega
  have hs : Seg [eAsr 0 0 1] (fun m m' => m' = m.put 0 (sarW (m.reg 0) 1)) :=
    (seg_w (dec_asr (d := 0) (n := 0) (k := 1) (by decide) (by decide) (by decide))).mono fun m m' h => by rw [ex_asr (by decide)] at h; exact h
  have p1 := prefix_right (t := [eAsr 0 0 1]) hI
  have p2 := prefix_right (t := [eStr30]) p1
  refine (hs.reach hm (by simp only [List.length_singleton]; omega) ((List.prefix_append [_] _).trans hI)).trans'' fun m1 hp1 e1 t1 => ?_
  rw [r0] at e1
  have A1 : ARep c (kill K 0) { B with s := B.s.set 0 (sarW (B.s.reg 0) 1) } m1 := by
    refine hA.wrh (d := 0) (w := sarW (B.s.reg 0) 1) (by decide) ⟨fun r _ hd => ?_, by rw [e1]; rfl, fun p hp => ?_, nofun⟩ (flagsOk_keep rfl rfl (by rw [e1]; rfl) hA.flags) rfl rfl
    · have h0 : r ≠ 0 := fun h => hd (by subst h; rfl)
      rw [e1]; simp [A.put, upd, h0]
    · cases hp; rw [e1]; exact ⟨by simp [A.put, upd], rfl⟩
  refine (str30_seg.reach hp1 (by simp only [List.length_singleton]; omega) ((List.prefix_append [_] _).trans p1)).trans'' fun m2 hp2 ⟨h, hr⟩ t2 => ?_
  have A2 := h c _ _ A1 (by rw [e1]; exact hz)
  obtain ⟨k, w1, _⟩ := hg.at hP
  have H2 := H.to A2 ⟨t2.1.trans t1.1, t2.2.trans t1.2⟩
  refine (reach_1 (j := k) (dec_blr (n := 0) (by decide)) hp2 p2 (by
    show (m2.reg 0).toNat = _
    rw [hr, e1]
    show (upd m.reg 0 (sarW (B.s.reg 0) 1) 0).toNat = _
    simp only [upd, if_true]
    exact tag3 w1)).trans'' fun m4 hp4 e4 t4 => ?_
  have r4 : ∀ r, r ≠ 30 → m4.reg r = m2.reg r := fun r h => by rw [e4]; show upd m2.reg 30 _ r = _; simp [upd, h]
  have f4 : m4.sp = m2.sp ∧ m4.mem = m2.mem ∧ m4.fl = m2.fl := by rw [e4]; exact ⟨rfl, rfl, rfl⟩
  have lv : ∀ r, Live r → m4.reg r = m2.reg r := fun r hr => r4 r (by unfold Live at hr; omega)
  have h30 : (m4.reg 30).toNat = base + 4 * (i + 3) := by
    rw [e4]; show (upd m2.reg 30 (m2.pc + 4) 30).toNat = _
    simp only [upd, if_true]; exact pc_next hp2 (by omega)
  have A4 := A2.same (s' := (jitB B (some (m1.reg 30))).s) (m' := m4) lv f4.1 f4.2.1 (flagsOk_keep rfl rfl f4.2.2 A2.flags) rfl rfl
  refine (thru_in (B := jitB B (some (m1.reg 30))) hP hg rfl A4 (t4.1.trans H2.tp) (by omega)).tq.mono fun m5 ⟨⟨b1, b2, b3⟩, t5⟩ => ⟨m2.withM m5.mem, m1.reg 30, H2.to ?_ ⟨rfl, rfl⟩,
    ⟨fun r h1 h2 h3 h4 => (b2 r h4 h2 h3).trans (r4 r h1), b3.trans f4.1, rfl, t5.1.trans t4.1, t5.2.trans t4.2⟩, by rw [b2 30 (by decide) (by decide) (by decide)]; exact h30⟩
  exact b1.same (s' := ((jitB B (some (m1.reg 30))).withM N).s) (fun r hr => (lv r hr).symm) f4.1.symm rfl (flagsOk_keep (m := m4.withM m5.mem) rfl rfl f4.2.2.symm b1.flags) rfl rfl

/-- And out: x30 is popped. -/
theorem jit_out {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K : Nat → Bool} {B : Act} {w : UInt64} {st : List (Option UInt64)}
    {i : Nat} {m : A} (hI : jitT <+: code.drop i) (hb : base + 4 * (i + 4) < 2 ^ 64)
    (H : Here E n hn z L c K { B with stack := some w :: st } m) (hm : m.pc.toNat = base + 4 * (i + 3)) :
    Reach code base (i + 4) m (Here E n hn z L c K { B with stack := st }) := by
  letI := Loc.of n hn
  have p3 := prefix_right (t := [eAsr 0 0 1, eStr30, eBlr 0]) hI
  exact (ldr30_seg.reach (i := i + 3) hm (by simp only [List.length_singleton]; omega) p3).tq.mono fun m1 ⟨h, t⟩ => H.to (h c K _ w st H.rep rfl).1 t

/-! ## The slow ways -/

/-- What the instructions of the checked arithmetic end with. -/
theorem gen_words [Loc] {o : XOp} {k : Gen} {d a b : Nat} (h : o.gen = some (k, d, a, b)) (ho : o.ok) :
    ∃ t, emitX o = t ++ storeDst 16 d ∧ t.length = o.site + 1 ∧ okReg d ∧ okReg a ∧ okReg b := by
  cases o with
  | chk sub d a b off => cases h; exact ⟨_, List.append_cons _ _ _, by simp [XOp.site]; omega, ho.1, ho.2.1, ho.2.2.1⟩
  | mulc d a b off => cases h; exact ⟨_, List.append_cons _ _ _, by simp [XOp.site]; omega, ho.1, ho.2.1, ho.2.2.1⟩
  | _ => cases h

/-- From an overflowing instruction into the function behind it. -/
theorem gen_enter {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K : Nat → Bool} {B : Act} {o : XOp} {kd : Gen} {d a b g i s : Nat} {T : List UInt32} {k : Int} {m : A}
    (hg : o.gen = some (kd, d, a, b)) (ho : o.ok) (ka : K a = false) (kb : K b = false) (hov : ¬ o.pre B.s) (hfs : tpOf E B.w = E.fs)
    (hO : ∀ i : Nat, i < 4 → E.O (E.fs + nargsA + i.toUInt64)) (hfit : Fits n (2 + B.stack.length) z) (hw : GenAdr T (base + 4 * obj g))
    (hI : letI := Loc.of n hn; emitX o <+: code.drop i ∧ base + 4 * (i + (emitX o).length) < 2 ^ 64 ∧ ((i + o.site : Nat) : Int) + o.far = s ∧
      genT a b T k <+: code.drop s ∧ base + 4 * (s + T.length + 16) < 2 ^ 64)
    (H : Here E n hn z L c K B m) (hm : m.pc.toNat = base + 4 * i) :
    Reach code base (obj g) m (fun m4 => ∃ (m3 : A) (x0 x1 x2 x3 : UInt64), Here E n hn z L c (kGen K) (genB E.fs B a b (some x0 :: some x2 :: B.stack)) m3 ∧ Linked1 m3 m4 ∧
      (m4.reg 30).toNat = base + 4 * (s + T.length + 12) ∧ read64 m3.mem (m3.sp + 8) = x1 ∧ read64 m3.mem (m3.sp + 24) = x3 ∧
      (K 0 = false → x0 = B.s.reg 0) ∧ (K 16 = false → x0 = B.s.reg 16) ∧ (K 1 = false → x1 = B.s.reg 1) ∧ (K 2 = false → x2 = B.s.reg 2) ∧ (K 3 = false → x3 = B.s.reg 3)) := by
  have hz : c.lo + 32 ≤ m.sp.toNat := H.room2 (by unfold Fits at hfit ⊢; omega)
  letI := Loc.of n hn
  have hA := H.rep; have he := H.env; subst he
  obtain ⟨i1, i2, i3, i4, i5⟩ := hI
  obtain ⟨t, et, lt, _, oa, ob⟩ := gen_words hg ho
  rw [et, List.length_append, lt] at i2
  refine (gen_far hg ho hA ka kb hov hm i1 (by omega) i3 (by omega)).trans'' fun m1 hp1 A1 t1 => ?_
  refine (gen_in oa ob ka kb A1 (t1.1.trans (H.tp.trans hfs)) (by
    have := A1.fp; have := A1.geo; have f1 := hA.fp; have f2 := hA.geo
    have e : ({ B with s := B.s.clobber } : Act).stack = B.stack := rfl
    rw [e] at *; omega) hO hw i4 i5 hp1).trans'' fun m2 hp2 ⟨A2, r16, x1, x3⟩ t2 => ?_
  have p5 := (gen_parts i4).2.2.2.2.1
  refine (reach_1 (j := obj g) (dec_blr (n := 16) (by decide)) hp2 p5 (by
    show (m2.reg 16).toNat = _
    rw [r16, UInt64.toNat_ofNat']
    rcases hw with ⟨_, h⟩ | ⟨_, h⟩ <;> omega)).mono fun m4 e4 => ⟨m2, _, _, _, _, H.to A2 ⟨t2.1.trans t1.1, t2.2.trans t1.2⟩,
      ⟨fun r h _ _ _ => ?_, by rw [e4]; rfl, by rw [e4]; rfl, by rw [e4]; exact ⟨rfl, rfl⟩⟩, ?_, x1, x3,
      A1.regs 0 (by decide), A1.regs 16 (by decide), A1.regs 1 (by decide), A1.regs 2 (by decide), A1.regs 3 (by decide)⟩
  · rw [e4]; show upd m2.reg 30 _ r = _; simp [upd, h]
  · rw [e4]; show (upd m2.reg 30 (m2.pc + 4) 30).toNat = _
    simp only [upd, if_true]; exact pc_next hp2 (by omega)

/-- The cache behind it. -/
theorem CInv.got {C C' : Cache} {B : Act} {K K1 : Nat → Bool} {d : Nat} {s1 : S} {w : List Ev} (gs : List Nat) (h : CInv C B K) (h1 : ∀ e ∈ C', e ∈ C.kill d) (h2 : ∀ e ∈ C', e.2 ≤ 16) :
    CInv C' (gotA (B.mvs E.gc gs) d s1 w) (kGot K K1 d) := fun e he x hx => by
  obtain ⟨a1, a2, a3⟩ := Cache.mem_kill.mp (h1 e he)
  have c1 := h2 e he
  obtain ⟨b1, b2⟩ := CInv.mvs (E := E) (C := [e]) (fun q hq => by rw [List.mem_singleton.mp hq]; exact h e a1) (fun q hq => by rw [List.mem_singleton.mp hq]; exact c1) gs e (.head _) x hx
  refine ⟨kill_keep (by simp only [if_pos c1]; exact b1) a2 a3, ?_⟩
  show (gotA (B.mvs E.gc gs) d s1 w).s.reg e.2 = x
  unfold gotA; simp only [upd, if_neg a2, if_pos c1]; exact b2

theorem CInv.gcd {C C' : Cache} {B : Act} {K : Nat → Bool} {o : Op} {g : Gc} (h : CInv C B K) (hs : ∀ e ∈ C', e ∈ C.next (.op o)) (hin : InCheck o = true) : CInv C' (B.gcd g) K := fun e he x hx => by
  obtain ⟨h1, h2⟩ := Cache.next_op (hs e he)
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨b1, b2⟩ := h e (Cache.mem_foldl h1).1 w hw
  have := h2 hin
  exact ⟨b1, by show g.reg B.s.reg e.2 = _; unfold Gc.reg; rw [ite_eq_right (by omega), ite_eq_right (by omega), b2]⟩

theorem CInv.trapd {C C' : Cache} {B : Act} {K : Nat → Bool} {out : Bool} {g : Gc} (h : CInv C B K) (hs : ∀ e ∈ C', e ∈ C.next (.trap out)) : CInv C' (B.trapd g) (kill K 16) := fun e he x hx => by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp (show e ∈ (C.kill 16).filter fun e => decide (e.2 ≤ 16) from hs e he)
  have h2 := of_decide_eq_true h2
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨h1, h3⟩ := Cache.mem_kill.mp h1
  obtain ⟨b1, b2⟩ := h e h1 w hw
  refine ⟨kill_keep b1 h3.1 h3.2, ?_⟩
  show upd (g.reg B.s.reg) 16 _ e.2 = _
  simp only [upd, ite_eq_right h3.1]
  unfold Gc.reg; rw [ite_eq_right (by omega), ite_eq_right (by omega), b2]

theorem CInv.of_nil {C : Cache} {B : Act} {K : Nat → Bool} (h : ∀ e ∈ C, e ∈ ([] : Cache)) : CInv C B K := fun e he => by cases h e he

theorem CInv.look {C C' : Cache} {B : Act} {K : Nat → Bool} {off : Int} (h : CInv C B K) (hs : ∀ e ∈ C', e ∈ C.next (.look off)) : CInv C' { B with s := B.s.clobber } K ∧ ∀ e ∈ C', e.2 ≤ 16 := by
  have k : ∀ e ∈ C', e ∈ C ∧ e.2 ≤ 16 := fun e he => by
    obtain ⟨a, b⟩ := List.mem_filter.mp (show e ∈ C.filter fun e => decide (e.2 ≤ 16) from hs e he); exact ⟨a, of_decide_eq_true b⟩
  exact ⟨fun e he => h e (k e he).1, fun e he => (k e he).2⟩

theorem CInv.clamp {C : Cache} {B : Act} {K : Nat → Bool} {fs : UInt64} (h : CInv C B K) (h2 : ∀ e ∈ C, e.2 ≤ 16) : CInv C { B with s := clampS fs B.s } K := fun e he x hx => by
  obtain ⟨b1, b2⟩ := h e he x hx
  refine ⟨b1, ?_⟩
  have := h2 e he
  show (clampS fs B.s).reg e.2 = x
  unfold clampS; split
  · exact b2
  · show upd _ 18 _ e.2 = x; simp only [upd, if_neg (show e.2 ≠ 18 by omega)]; exact b2

attribute [local irreducible] altRun sigsRun

/-- (Said once, so that nothing unfolds the handler's words.) -/
theorem sig_at [Loc] {ent adr : Nat → Nat} {C : Cache} {i b : Nat} (h : ∃ j k, InsAt code base ent adr C i j .signals ∧ HasAt code j (List.replicate k eNop) b) :
    ∃ j k, HasAt code i sigT j ∧ HasAt code j (List.replicate k eNop) b := by
  obtain ⟨j, k, h⟩ := h
  unfold InsAt at h; exact ⟨j, k, h⟩

/-- The handler armed last, on its own. -/
theorem Here.last {n z : Nat} {hn : n ≤ 256} {L : List Hfr} {c : Ctx} {K : Nat → Bool} {B : Act} {m : A} (h : Here E n hn z L c K B m) :
    ∃ L' x, L = L' ++ [x] ∧ L'.length = B.hd := by
  have hl := h.len
  rcases List.eq_nil_or_concat L with rfl | ⟨L', x, rfl⟩
  · cases hl
  · exact ⟨L', x, by simp, by simpa using hl⟩

theorem runs_ok (hg : E.GcOk base) (hP : Placed P code base ent obj adr cch) {f pc z : Nat} {B : Act} {K : Nat → Bool} {R : End}
    (h : Runs E P f pc z B K R) : Good code base E P adr cch f pc z B K R := by
  induction h with
  | op hf hfit hi hc hst hlet _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi hc.cov
    exact Here.on ((op_ok (hI) (hP.end_low hN) hA hc hst (by rw [ht0]; exact hlet) hm).tq.mono fun m' ⟨hA', h1⟩ => H.to hA' h1) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c L m' l hf h ((hC.op (.inl hst)).outS.sub fun e he => (Cache.next_op (hP.cchN _ _ _ _ hf hi hc.cov e he)).1) hm' hlog
  | opM hf hfit hi hin hO hc hst _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi hc.cov
    exact Here.on ((opM_ok hI (hP.end_low hN) hin hA hO hc hst hm).tq.mono fun m' ⟨hA', h1⟩ => H.to hA' h1) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c L m' l hf h ((hC.op (.inl hst)).outM.sub fun e he => (Cache.next_op (hP.cchN _ _ _ _ hf hi hc.cov e he)).1) hm' hlog
  | @opR f pc z B K F o p hf hfit hi hin ho hu hpr hR =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    have hs : (Ins.op o).spec = true := show Covered o = true by unfold Covered; rw [hin]; simp
    obtain ⟨j, k, ⟨g, k', hI, _, _, hg⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    unfold opT at hI; rw [if_pos hin] at hI
    obtain ⟨n, h⟩ := barrier_stuck hin hA ho hu hpr (by rw [ht0]; exact hR) hI (hg hin) (hP.end_low hN) hm
    have he : gSite (.op o) ≠ 0 := by show gEnd o ≠ 0; cases o <;> first | (cases hin; done) | (simp only [gEnd]; omega)
    refine h.goesG fun m1 _ ⟨h1, h2, h3⟩ => .here ⟨⟨h2, fun a ha => ?_⟩, hlog, fun _ h => by cases h; exact h1, nofun⟩
    rw [h3 a ha, ht0, hP.site _ _ _ _ hf hi he]; rfl
  | @movU f pc z B K R F d s hf hfit hi h1 h2 hk _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    exact Here.on ((op_ok (hI) (hP.end_low hN) (hA.guess s) (can_mov h1 h2 (by simp [know])) rfl nofun hm).tq.mono
        fun m' ⟨hA', h1⟩ => H.to (ARep.unmov hk hA') h1) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c L m' l hf h (CInv.sub (hC.movU s) fun e he => (Cache.next_op (hP.cchN _ _ _ _ hf hi rfl e he)).1) hm' hlog
  | brNext hf hfit hi hbr ho hu hst _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    obtain ⟨j, k, ⟨off, o1, o2, ht, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    exact Here.on (((br_ok hI ht o1 o2 hbr ho (hP.end_low hN) (hP.low _ _) hA hu hm).1 _ hst).tq.mono fun m' ⟨hA', h1⟩ => H.to hA' h1) hN
      (hP.low _ _) fun m' hm' h => ih _ hn c L m' l hf h ((hC.op (.inl hst)).sub (hP.cchN _ _ _ _ hf hi rfl)) hm' hlog
  | brJump hf hfit hi hbr ho hu hst _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    obtain ⟨j, k, ⟨off, o1, o2, ht, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    exact ((br_ok hI ht o1 o2 hbr ho (hP.end_low hN) (hP.low _ _) hA hu hm).2 _ hst).tq.goesG
      fun m' hm' ⟨hA', h1⟩ => ih _ hn c L m' l hf (H.to hA' h1) (by rw [hP.cchB _ _ _ _ _ hf hi (.inl ⟨_, rfl⟩)]; exact .nil) hm' hlog
  | bchkOn hf hfit hi hx hxd hkx hc hst hoob _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    obtain ⟨j, k, ⟨off, o1, o2, ht, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    have := bchk_ok hI ht o1 o2 (hP.end_low hN) (hP.low _ _) hA hx hxd hkx hc hst hm
    rw [hoob, if_neg (by decide)] at this
    exact Here.on (this.tq.mono fun m' ⟨hA', h1⟩ => H.to hA' h1) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c L m' l hf h ((hC.op (.inl hst)).sub (hP.cchN _ _ _ _ hf hi rfl)) hm' hlog
  | bchkBad hf hfit hi hx hxd hkx hc hst hoob _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    obtain ⟨j, k, ⟨off, o1, o2, ht, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    have := bchk_ok hI ht o1 o2 (hP.end_low hN) (hP.low _ _) hA hx hxd hkx hc hst hm
    rw [hoob, if_pos rfl] at this
    exact this.tq.goesG fun m' hm' ⟨hA', h1⟩ => ih _ hn c L m' l hf (H.to hA' h1)
      (by rw [hP.cchB _ _ _ _ _ hf hi (.inr (.inl ⟨_, _, _, rfl⟩))]; exact .nil) hm' hlog
  | @fr f pc z B K R F o B' hf hfit hi ho hu hst _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    have hz := H.room hfit
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    have hst' : stepF nslots K B o = some B' := by rw [nslots_of]; exact hst
    obtain ⟨e1, e2, e3⟩ := stepF_hd hst
    have hb := hP.end_low hN
    have plain : HasAt code (adr f pc) (emitF o) j → Reach code base j m (Here c.toEnv F.n hn z L c (kF K B o) B') := fun ⟨hl, hI'⟩ => by
      subst hl
      exact ((emitF_impl ho hst').reach hm hb hI').tq.mono fun m' ⟨h, h1⟩ => H.to (h c _ _ _ hA hz hst' hu) h1 e1 e2 (stepF_fp hst) e3
    have Rr : Reach code base j m (Here c.toEnv F.n hn z L c (kF K B o) B') := by
      cases o with
      | slotRef d s =>
        rcases hI with hI | ⟨v, he, hv, pv, pd, hl, hI'⟩
        · exact plain hI
        · subst hl
          exact ((slotC_ok hC he hv ho pv pd).reach hm hb hI').tq.mono fun m' ⟨h, h1⟩ => H.to (h hA hst') h1 e1 e2 (stepF_fp hst) e3
      | push _ | pop _ | slotSet _ _ | slotAref _ _ | enter _ => exact plain hI
    rw [← e2]
    exact Here.on Rr hN (hP.low _ _) fun m' hm' h => ih _ hn c L m' l hf h ((hC.fr hst).sub (hP.cchN _ _ _ _ hf hi rfl)) hm' (by rw [e3]; exact hlog)
  | @call f pc z B K R F g s1 K1 w1 gs hf hfit hi hpd hrun _ ih1 ih2 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    refine ((call_in hP hG hI (hP.end_low hN) hm).goesG fun m1 hp1 ⟨hl, h30⟩ =>
      (call_ok hg hP hG H hfit hfG ⟨rfl, fun _ _ h => h⟩ ih1 hl h30 (.inl ⟨hpd, hp1⟩) hlog).bind fun m2 l2 ⟨hm2, h2, hlog⟩ => ?_)
    exact Here.on (.here hm2 h2) hN (hP.low _ _) fun m3 hm3 h3 => ih2.after (gs := gs) hn (c := c) (c' := { c with e := E.machs gs c.e, w := m2.mem }) rfl L m3 l2 hf h3 (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm3 hlog (mvs_eq gs B).2.1
  | @callInd f pc z B K R F i0 g s1 K1 w1 N gs hf hfit hi hl0 hrun _ ih1 ih2 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi hl0.spec
    refine (late_in (N := N) hP (by rw [H.env]; exact hl0) H.rep H.tp hI (hP.end_low hN) hm).goesG fun m1 hp1 ⟨hA1, hl, h30⟩ => ?_
    have H := H.to hA1 ⟨rfl, rfl⟩
    refine (call_ok hg hP hG H hfit hfG ⟨rfl, fun _ _ h => h⟩ ih1 hl h30 (.inr hp1) hlog).bind fun m2 l2 ⟨hm2, h2, hlog⟩ => ?_
    rw [backA_withM] at h2
    exact Here.on (.here hm2 h2) hN (hP.low _ _) fun m3 hm3 h3 => ih2.after (gs := gs) hn (c := c) (c' := { c with e := E.machs gs c.e, w := m2.mem }) rfl L m3 l2 hf h3 (CInv.nil.sub (by have := hP.cchN _ _ _ _ hf hi hl0.spec; rwa [hl0.next] at this)) hm3 hlog (mvs_eq gs B).2.1
  | x hf hfit hi ho hwin hu hO hbs hpre _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    have hs : (Ins.x _).spec = true := decide_eq_true ho
    obtain ⟨j, k, ⟨hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have hb := hP.end_low hN
    subst hl
    exact Here.on ((emitX_ok ho ⟨hA, fun h => ht0.trans (hwin h), ho, hu, hO, hbs, hpre⟩ hm hb hI).tq.mono fun m' ⟨hA', h1⟩ => H.to hA' h1) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c L m' l hf h ((hC.x ho _).sub (hP.cchN _ _ _ _ hf hi hs)) hm' hlog
  | @f f pc z B K R F o B' hf hfit hi ho hu hO hst _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    have hs : (Ins.f o).spec = true := decide_eq_true ho
    obtain ⟨j, k, ⟨hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have hb := hP.end_low hN
    subst hl
    obtain ⟨e1, e2, e3⟩ := stepFpA_hd hst
    refine ((emitFp_impl ho).goes hm hb hI).bindG fun m1 l1 ⟨⟨hm1, h, t1⟩, el⟩ => ?_
    subst el
    obtain ⟨A1, q1⟩ := h c K B B' hA H.fp hu hO hst
    have H1 : Here c.toEnv F.n hn z L c (kFp o K) B' m1 :=
      ⟨A1, rfl, H.pos, (t1.trans ht0).trans (by rw [e3]), H.win, by rw [e1]; exact H.len, by rw [e1, e2]; exact H.hd0, q1⟩
    rw [← e2]
    exact Here.on (.here hm1 H1) hN (hP.low _ _) fun m' hm' h => ih _ hn c L m' l1 hf h ((hC.f hst).sub (hP.cchN _ _ _ _ hf hi hs)) hm' (by rw [e3]; exact hlog)
  | @b f pc z B K R F o B' hf hfit hi ho hu hO hH hn' hst _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    have hs : (Ins.b o).spec = true := decide_eq_true ho
    obtain ⟨j, k, ⟨ms, hL, ⟨hl, hI⟩⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have hb := hP.end_low hN
    subst hl
    obtain ⟨e1, e2, e3⟩ := stepB_hd hst
    refine (box_ok ho hA H.fp hu hO hH hn' hst hm hb hI hL).bindG fun m1 l1 ⟨⟨hm1, ⟨A1, q1, _⟩, t1⟩, el⟩ => ?_
    subst el
    have H1 : Here c.toEnv F.n hn z L c (kB o K) B' m1 :=
      ⟨A1, rfl, H.pos, (t1.trans ht0).trans (by rw [e3]), H.win, by rw [e1]; exact H.len, by rw [e1, e2]; exact H.hd0, q1⟩
    rw [← e2]
    exact Here.on (.here hm1 H1) hN (hP.low _ _) fun m' hm' h => ih _ hn c L m' l1 hf h ((hC.b hst).sub (hP.cchN _ _ _ _ hf hi hs)) hm' (by rw [e3]; exact hlog)
  | @bM f pc z B K R F o B' hf hfit hi ho hu hb0 hO hn' hst _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    have hs : (Ins.b o).spec = true := decide_eq_true ho
    obtain ⟨j, k, ⟨ms, hL, ⟨hl, hI⟩⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have hb := hP.end_low hN
    subst hl
    obtain ⟨e1, e2, e3⟩ := stepBM_hd hst
    refine (boxM_ok ho hA H.fp hu hb0 hO hn' hst hm hb hI hL).bindG fun m1 l1 ⟨⟨hm1, ⟨A1, q1⟩, t1⟩, el⟩ => ?_
    subst el
    have H1 : Here c.toEnv F.n hn z L c (kB o K) B' m1 :=
      ⟨A1, rfl, H.pos, (t1.trans ht0).trans (by rw [e3]), H.win, by rw [e1]; exact H.len, by rw [e1, e2]; exact H.hd0, q1⟩
    rw [← e2]
    exact Here.on (.here hm1 H1) hN (hP.low _ _) fun m' hm' h => ih _ hn c L m' l1 hf h ((hC.bM hst).sub (hP.cchN _ _ _ _ hf hi hs)) hm' (by rw [e3]; exact hlog)
  | @lane f pc z B K R F o B' hf hfit hi ho hu hO hst _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    have hs : (Ins.lane o).spec = true := decide_eq_true ho
    obtain ⟨j, k, ⟨hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have hb := hP.end_low hN
    subst hl
    obtain ⟨⟨e1, e2, e3⟩, _⟩ := stepLane_same hst
    refine ((emitLane_impl ho).goes hm hb hI).bindG fun m1 l1 ⟨⟨hm1, h, t1⟩, el⟩ => ?_
    subst el
    obtain ⟨A1, q1⟩ := h c K B B' hA H.fp hu hO hst
    have H1 : Here c.toEnv F.n hn z L c K B' m1 :=
      ⟨A1, rfl, H.pos, (t1.trans ht0).trans (by rw [e3]), H.win, by rw [e1]; exact H.len, by rw [e1, e2]; exact H.hd0, q1⟩
    rw [← e2]
    exact Here.on (.here hm1 H1) hN (hP.low _ _) fun m' hm' h => ih _ hn c L m' l1 hf h ((hC.lane hst).sub (hP.cchN _ _ _ _ hf hi hs)) hm' (by rw [e3]; exact hlog)
  | blk hf hfit hi ho hu hfn hw hr hz hlet _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    have hs : (Ins.blk _).spec = true := decide_eq_true ho
    obtain ⟨j, k, ⟨g, k', hL, ⟨hl, hI⟩⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have hb := hP.end_low hN
    subst hl
    exact Here.on ((blk_ok ho hA hu hfn hw hr hm hb hI (fun h => (hL h).1) (fun h => (hL h).2) (fun h1 h2 => H.room2 (hz h1 h2)) (by rw [ht0]; exact hlet)).tq.mono fun m' ⟨⟨hA', _⟩, h1⟩ => H.to hA' h1) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c L m' l hf h ((hC.blk ho).sub (hP.cchN _ _ _ _ hf hi hs)) hm' hlog
  | @blkR f pc z B K F o J hf hfit hi ho hu hfn hr hz hJ hlet hR =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have hr2 := H.room2 hz; have he := H.env; subst he
    have hs : (Ins.blk o).spec = true := decide_eq_true ho
    have hB : o.barrier = true := by
      cases o with
      | kern => cases ho
      | move d di s si n k => by_cases h : k = 0
                              · subst h; rfl
                              · simp only [blkPairs, if_neg h] at hJ; cases hJ
      | fill a i n v k => by_cases h : k = 0
                          · subst h; rfl
                          · simp only [blkPairs, if_neg h] at hJ; cases hJ
    obtain ⟨j, k, ⟨g, k', hL, ⟨hl, hI⟩⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have hb := hP.end_low hN
    subst hl
    obtain ⟨n, h⟩ := blk_stuck ho hA hu hfn hr hm hb hI (fun h => (hL h).2) hr2 hJ (by rw [ht0]; exact hlet) (by rw [ht0]; exact hR)
    have e : gSite (.blk o) = guardAt o + 1 := by rw [guardAt_eq ho]; exact if_pos hB
    refine h.goesG fun m1 _ ⟨h1, h2, h3⟩ => .here ⟨⟨h2, fun a ha => ?_⟩, hlog, fun _ h => by cases h; exact h1, nofun⟩
    rw [h3 a ha, ht0, hP.site _ _ _ _ hf hi (by rw [e]; omega), e]; rfl
  | @cold f pc z B K R F pre ce g post t D B1 K1 s1 K2 B2 K3 w1 N gs hf hfit hi hfit2 hl1 hcl hrun hl2 hnil _ ih1 ih2 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    obtain ⟨e1, e2, e6⟩ := hl1.hd
    obtain ⟨e3, e4, e7⟩ := hl2.hd
    have e5 : B2.hd0 = B.hd0 := e4.trans ((mvs_eq gs B1).2.1.trans e2)
    have hl' : ∀ x : Option UInt64, (B1.stack ++ x :: B.stack).length = B1.stack.length + (1 + B.stack.length) := fun x => by
      simp only [List.length_append, List.length_cons]; omega
    refine (cold_in hP hG hI (hP.end_low hN) (hP.low _ _) hfit2 hl1 hcl H hm).goesG fun m4 hp4 ⟨m3, w, sr, H3, hl, r15, h30, out⟩ => ?_
    refine (call_ok (gs := gs) (s1 := s1) (K1 := K2) (w := w1) (up := B1.stack ++ none :: B.stack) hg hP hG H3 (by show Fits _ (B1.stack ++ some w :: B.stack).length _; rw [hl']; have := hl1.le (Nat.zero_le _); unfold Fits at hfit2 ⊢; omega)
      (by show Fits _ 0 (down _ (B1.stack ++ some w :: B.stack).length _); rw [hl']; exact hfG) (under_none _ _ _) (by show Good _ _ _ _ _ _ _ _ (down _ (B1.stack ++ some w :: B.stack).length _) _ _ _; rw [hl']; exact ih1) hl h30 (to_pc hcl hp4) (by show LogOkA _ B1.w l; rw [e6]; exact hlog)).bind fun m5 l5 ⟨hp5, H5, hlog5⟩ => ?_
    have hw : E.gcw gs w = w := hg.gcod r15 gs
    have eB : backA (Act.mvs E.gc gs { B1.withM N with stack := B1.stack ++ some w :: B.stack }) s1 w1 =
        { backA (B1.mvs E.gc gs) s1 w1 with stack := (backA (B1.mvs E.gc gs) s1 w1).stack ++ some w :: (B.mvs E.gc gs).stack } := by
      rw [backA_mvs (B := B1) (B' := { B1.withM N with stack := B1.stack ++ some w :: B.stack }) gs s1 w1 (fun _ _ _ => rfl) rfl rfl rfl rfl rfl]
      show ({ backA (B1.mvs E.gc gs) s1 w1 with stack := (B1.stack ++ some w :: B.stack).map _ } : Act) = { backA (B1.mvs E.gc gs) s1 w1 with stack := (B1.mvs E.gc gs).stack ++ some w :: (B.mvs E.gc gs).stack }
      rw [(mvs_words gs B1).1, (mvs_words gs B).1, List.map_append, List.map_cons, Option.map_some, hw]
    rw [eB] at H5
    obtain ⟨v1, v2, v3, v4, v5, _⟩ := mvs_eq (gc := E.gc) gs B1
    refine (out _ _ _ _ _ m5 (B.mvs E.gc gs).stack (mvs_eq gs B).2.2.2.2.1 hl2 hnil (by show (B1.mvs E.gc gs).stack.length ≤ _; rw [v5]; exact hl1.le (Nat.zero_le _)) hp5 H5).goesG fun m6 hp6 H6 => ?_
    exact ih2.after (gs := gs) hn (c := c) (c' := { c with e := E.machs gs c.e, w := m5.mem }) rfl L m6 l5 hf H6 (by rw [hP.cchB _ _ _ _ _ hf hi (.inr (.inr ⟨_, _, _, rfl⟩))]; exact .nil) hp6 (by show LogOkA _ B2.w l5; rw [e7]; exact hlog5) e5
  | setCenv hf hfit hi hq hkq _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    have hs : (Ins.setCenv _).spec = true := decide_eq_true hq
    obtain ⟨j, k, ⟨hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have hb := hP.end_low hN
    subst hl
    exact Here.on (((setCenv_seg hq).reach hm hb hI).tq.mono fun m' ⟨h, h1⟩ => H.to (h _ _ _ hA hkq) h1) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c L m' l hf h (CInv.sub (show CInv _ _ _ from hC) (hP.cchN _ _ _ _ hf hi hs)) hm' hlog
  | @getCenv f pc z B K R F d w hf hfit hi hd hw _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    have hs : (Ins.getCenv d).spec = true := decide_eq_true hd
    obtain ⟨j, k, ⟨hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have hb := hP.end_low hN
    subst hl
    exact Here.on (((getCenv_seg hd).reach hm hb hI).tq.mono fun m' ⟨h, h1⟩ => H.to (h _ _ _ _ hA hw) h1) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c L m' l hf h (hC.set.sub (hP.cchN _ _ _ _ hf hi hs)) hm' hlog
  | @movH f pc z B K R F d s K2 hf hfit hi hd hs hk h2 _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    have hsp : (Ins.movH d s).spec = true := by simp [Ins.spec, hd, hs]
    obtain ⟨j, k, ⟨hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi hsp
    have hb := hP.end_low hN
    subst hl
    exact Here.on (((movH_ok hd hs hk).reach hm hb hI).tq.mono fun m' ⟨h, h1⟩ => H.to ((h hA).k99' h2) h1) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c L m' l hf h ((hC.k99 hC.set h2 rfl fun _ he => (Cache.mem_kill.mp he).1).sub (hP.cchN _ _ _ _ hf hi hsp)) hm' hlog
  | @movHU f pc z B K R F d s K2 hf hfit hi hd hs hk h2 _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    have hsp : (Ins.movH d s).spec = true := by simp [Ins.spec, hd, hs]
    obtain ⟨j, k, ⟨hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi hsp
    have hb := hP.end_low hN
    subst hl
    exact Here.on (((movHU_ok hd hs).reach hm hb hI).tq.mono fun m' ⟨h, h1⟩ => H.to ((h hA).k99' h2) h1) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c L m' l hf h ((hC.k99 (hC.movU s) h2 rfl fun _ he => (Cache.mem_kill.mp he).1).sub (hP.cchN _ _ _ _ hf hi hsp)) hm' hlog
  | @enterH f pc z B K R F np hs hf hfit hi hh hu hnp _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    have hsp : (Ins.enterH np hs).spec = true := decide_eq_true hh
    obtain ⟨j, k, ⟨hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi hsp
    have hb := hP.end_low hN
    subst hl
    obtain ⟨e1, e2, e3, e4⟩ := enterHS_same hs B K (np - 4)
    rw [← e2]
    exact Here.on (((enterHT_ok hh (np - 4) (fun _ => by rw [nslots_of]; omega)).reach hm hb hI).tq.mono fun m' ⟨h, h1⟩ => H.to (h _ _ _ hA hu) h1 e1 e2 e3 e4) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c L m' l hf h (CInv.nil.sub (hP.cchN _ _ _ _ hf hi hsp)) hm' (by rw [e4]; exact hlog)
  | @callT f pc z B K F g d s Kt B' KB w1 gs hf hfit hi hpd hrun ih1 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    exact (call_in hP hG hI (hP.end_low hN) hm).goesG fun m1 hp1 ⟨hl, _⟩ => call_thr hg hP hG H hfit hfG ⟨rfl, fun _ _ h => h⟩ ih1 hl (.inl ⟨hpd, hp1⟩) hlog
  | @callIndT f pc z B K F i0 g d s Kt B' KB w1 N gs hf hfit hi hl0 hrun ih1 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi hl0.spec
    refine (late_in (N := N) hP (by rw [H.env]; exact hl0) H.rep H.tp hI (hP.end_low hN) hm).goesG fun m1 hp1 ⟨hA1, hl, h30⟩ => ?_
    have H := H.to hA1 ⟨rfl, rfl⟩
    exact call_thr hg hP hG H hfit hfG ⟨rfl, fun _ _ h => h⟩ ih1 hl (.inr hp1) hlog
  | @coldT f pc z B K F pre ce g post t D B1 K1 d s Kt B' KB w1 N gs hf hfit hi hfit2 hl1 hcl hrun ih1 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    have hl' : ∀ x : Option UInt64, (B1.stack ++ x :: B.stack).length = B1.stack.length + (1 + B.stack.length) := fun x => by
      simp only [List.length_append, List.length_cons]; omega
    refine (cold_in hP hG hI (hP.end_low hN) (hP.low _ _) hfit2 hl1 hcl H hm).goesG fun m4 hp4 ⟨m3, w, sr, H3, hl, _, _, _⟩ => ?_
    exact call_thr (up := B1.stack ++ none :: B.stack) hg hP hG H3 (by show Fits _ (B1.stack ++ some w :: B.stack).length _; rw [hl']; have := hl1.le (Nat.zero_le _); unfold Fits at hfit2 ⊢; omega)
      (by show Fits _ 0 (down _ (B1.stack ++ some w :: B.stack).length _); rw [hl']; exact hfG) (under_none _ _ _) (by show Good _ _ _ _ _ _ _ _ (down _ (B1.stack ++ some w :: B.stack).length _) _ _ _; rw [hl']; exact ih1) hl (to_pc hcl hp4) (by show LogOkA _ B1.w l; rw [hl1.hd.2.2]; exact hlog)
  | @ret f pc z B K F hf hfit hi hd =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have he := H.env; subst he
    obtain ⟨j, k, ⟨hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    refine (ret_ok H.rep hm (by rw [← hl]; exact hP.end_low hN) hI).k.toG.mono fun m' l' ⟨⟨h1, h2⟩, el⟩ => ⟨⟨h1, ?_⟩, by rw [el]; exact hlog, nofun, nofun⟩
    rw [← hd, ← H.len, List.take_length]; exact H.win.congr h2
  | @setjmp f pc z B K R F v hf hfit hi hv hfs h19 h170 _ hR ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have he := H.env; subst he
    obtain ⟨j, k, ⟨HC, hK, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    refine (setjmp_ok H.rep hv (H.tp.trans hfs) H.win H.len h170 h19 hK hI (hP.end_low hN) hm).tp.goesG fun m1 hm1 ⟨⟨A1, ip, _, W1⟩, t1⟩ => ?_
    have H1 : Here c.toEnv F.n hn z (L ++ [⟨m.sp, m.reg 29, ip⟩]) { c with w := m1.mem } (kill K 16) (arm K B) m1 :=
      ⟨A1, rfl, H.pos, t1.trans H.tp, W1, by show _ = B.hd + 1 + 1; rw [List.length_append, H.len]; rfl, by show B.hd0 ≤ B.hd + 1; have := H.hd0; omega, .none⟩
    refine (Here.on (.here hm1 H1) hN (hP.low _ _) fun m2 hm2 h2 => ih _ hn _ _ m2 l hf h2 (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm2 hlog).mono fun m3 l3 ⟨h3, o3⟩ => ⟨?_, o3⟩
    exact Fin.unapp h3 (by have := H.len; have := H.hd0; show B.hd0 + 1 ≤ _; omega) (by rw [H.len]; exact hR)
  | @caught f pc z B K R F v s Kt B' KB w1 gs hf hfit hi hv hfs h19 h170 _ hS _ ih1 ih2 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have he := H.env; subst he
    obtain ⟨j, k, ⟨HC, hK, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    have hb := hP.end_low hN
    refine (setjmp_ok H.rep hv (H.tp.trans hfs) H.win H.len h170 h19 hK hI hb hm).tp.goesG fun m1 hm1 ⟨⟨A1, ip, hip, W1⟩, t1⟩ => ?_
    have H1 : Here c.toEnv F.n hn z (L ++ [⟨m.sp, m.reg 29, ip⟩]) { c with w := m1.mem } (kill K 16) (arm K B) m1 :=
      ⟨A1, rfl, H.pos, t1.trans H.tp, W1, by show _ = B.hd + 1 + 1; rw [List.length_append, H.len]; rfl, by show B.hd0 ≤ B.hd + 1; have := H.hd0; omega, .none⟩
    refine ((Here.on (.here hm1 H1) hN (hP.low _ _) fun m2 hm2 h2 => ih1 _ hn _ _ m2 l hf h2 (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm2 hlog).tpw H1.tp hlog).bind fun m3 l3 ⟨⟨h3, o3⟩, t3⟩ => ?_
    -- where it lands
    obtain ⟨hj, hI⟩ := hI
    have hj : j = adr f pc + 5 + HC.length + 25 := by
      rw [hj]; have := keep_len HC; have : (parkT ++ (armT ++ landT)).length = 20 := rfl
      unfold setjmpT; rw [List.length_append]; omega
    have pL : landT <+: code.drop (adr f pc + 5 + HC.length + 19) := by
      have := prefix_right hI
      rw [keep_len, show adr f pc + (5 + HC.length + 5) = adr f pc + 5 + HC.length + 5 by omega] at this
      exact prefix_right (prefix_right this)
    obtain ⟨v1, v2, v3, v4, v5, _⟩ := mvs_eq (gc := c.gc) gs B
    have g1 := H.rep.fp; have g2 := H.rep.geo; have g3 := H.rep.low; have g4 := H.rep.top
    refine (land_ok (c := { c with e := c.machs gs c.e }) (H.rep.machs hg gs rfl) (wl := w1) (d := B.hd + 1) (by rw [← H.len, machs_sp, machs_reg (by decide), hg.gstk (by omega) (by omega)]; simp) h3 (by rw [v5]; exact hS) hip (by omega) pL).goesG fun m4 hm4 ⟨A4, W4, t4⟩ => ?_
    rw [← H.len, List.take_left] at W4
    have H4 : Here c.toEnv F.n hn z L { c with e := c.machs gs c.e, w := m4.mem } (kLand Kt B' KB) (land (B.mvs c.gc gs) s Kt B' w1) m4 := ⟨A4, rfl, by show (c.machs gs c.e).sp.toNat = _; rw [machs_sp]; exact H.pos, t4.trans (h3.1.tp.symm.trans (t3 _ o3.1)), W4, H.len.trans (by show _ = (B.mvs c.gc gs).hd + 1; rw [v1]), by show (B.mvs c.gc gs).hd0 ≤ (B.mvs c.gc gs).hd; rw [v1, v2]; exact H.hd0, .none⟩
    exact Here.on (.here (by rw [hm4, hj]) H4) hN (hP.low _ _) fun m5 hm5 h5 => ih2.after (gs := gs) hn (c := c) (c' := { c with e := c.machs gs c.e, w := m4.mem }) rfl L m5 l3 hf h5 (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm5 o3.1 v2
  | @clearH f pc z B K R F v hf hfit hi hv hfs h0 _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have he := H.env; subst he
    obtain ⟨j, k, ⟨HC, hK, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    obtain ⟨L', x, rfl, hL'⟩ := H.last
    refine (clear_ok H.rep hv (H.tp.trans hfs) H.win hL' (by omega) hK hI (hP.end_low hN) hm).tq.goesG fun m1 hm1 ⟨⟨A1, W1⟩, t1, q1⟩ => ?_
    have H1 : Here c.toEnv F.n hn z L' { c with w := m1.mem } K { B with s := B.s.clobber, hd := B.hd - 1 } m1 :=
      ⟨A1, rfl, H.pos, t1.trans H.tp, W1, by show _ = B.hd - 1 + 1; omega, by show B.hd0 ≤ B.hd - 1; omega, by rw [q1]; exact H.fp⟩
    refine (Here.on (.here hm1 H1) hN (hP.low _ _) fun m2 hm2 h2 => ih _ hn _ _ m2 l hf h2 (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm2 hlog).mono fun m3 l3 ⟨h3, o3⟩ => ⟨?_, o3⟩
    exact Fin.app h3 (by show B.hd0 + 1 ≤ _; omega)
  | @copyArgs f pc z B K R F hf hfit hi hfs hO hw hle _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have he := H.env; subst he
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    exact Here.on ((copy_ok H.rep (H.tp.trans hfs) hO hw (by rw [nslots_of]; exact hle) hI (hP.end_low hN) hm).tq.mono fun m' ⟨hA', h1⟩ => H.to hA' h1) hN
      (hP.low _ _) fun m' hm' h => ih _ hn c L m' l hf h (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm' hlog
  | @longjmp f pc z B K F v hf hfit hi hv hfs h0 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have he := H.env; subst he
    obtain ⟨j, k, ⟨HC, hK, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    obtain ⟨L', x, rfl, hL'⟩ := H.last
    exact (longjmp_ok H.rep hv (H.tp.trans hfs) H.win hL' h0 hK hI (hP.end_low hN) hm).k.toG.mono fun m' l' ⟨h1, el⟩ => ⟨h1, by rw [el]; exact hlog, nofun, nofun⟩
  | @sys f pc z B K R F k hf hfit hi hk hfit2 hu hn hw _ ih =>
    intro F' hn' c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    have hz := H.room2 hfit2
    letI := Loc.of _ hn'
    have he := H.env; subst he
    obtain ⟨j, kn, hI, hN⟩ := hP.ins _ _ _ _ hf hi hk
    refine ((sys_ok H.rep hz hk hu hn hw hlog hI (hP.end_low hN) hm).tpw H.tp hlog).bindG fun m1 l1 ⟨⟨hm1, A1, hlog1⟩, t1⟩ => ?_
    exact Here.on (.here hm1 (H.toN A1 (t1 _ hlog1))) hN (hP.low _ _) fun m' hm' h => ih _ hn' c L m' l1 hf h (CInv.nil.sub (hP.cchN _ _ _ _ hf hi hk)) hm' hlog1
  | @sysA f pc z B K R F k hf hfit hi hfit2 hu hpr hn hw _ ih =>
    intro F' hn' c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    have hz := H.room2 hfit2
    letI := Loc.of _ hn'
    have he := H.env; subst he
    obtain ⟨j, kn, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    refine ((sysA_ok H.rep hz hu hpr hn hw hlog hI (hP.end_low hN) hm).tpw H.tp hlog).bindG fun m1 l1 ⟨⟨hm1, A1, hlog1⟩, t1⟩ => ?_
    exact Here.on (.here hm1 (H.toN A1 (t1 _ hlog1))) hN (hP.low _ _) fun m' hm' h => ih _ hn' c L m' l1 hf h (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm' hlog1
  | @clock f pc z B K R F q hf hfit hi _ ih =>
    intro F' hn' c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn'
    have he := H.env; subst he
    obtain ⟨j, kn, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    refine ((clock_ok H.rep hlog hI (hP.end_low hN) hm).tpw H.tp hlog).bindG fun m1 l1 ⟨⟨hm1, ⟨A1, t1⟩, hlog1⟩, t2⟩ => ?_
    exact Here.on (.here hm1 (H.toT A1 (t2 _ hlog1) t1.2)) hN (hP.low _ _) fun m' hm' h => ih _ hn' c L m' l1 hf h (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm' hlog1
  | @pageBump f pc z B K R F hf hfit hi hfit2 h0 hO hc _ ih =>
    intro F' hn' c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    have hz := H.room2 hfit2
    letI := Loc.of _ hn'
    have he := H.env; subst he
    obtain ⟨j, kn, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    exact Here.on ((pageBump_ok H.rep hz h0 hO hc hI (hP.end_low hN) hm).tq.mono fun m' ⟨hA', h1⟩ => H.to hA' h1) hN
      (hP.low _ _) fun m' hm' h => ih _ hn' c L m' l hf h (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm' hlog
  | @pageMap f pc z B K R F hf hfit hi hfit2 h0 hO hc hw _ ih =>
    intro F' hn' c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    have hz := H.room2 hfit2
    letI := Loc.of _ hn'
    have he := H.env; subst he
    obtain ⟨j, kn, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    refine ((pageMap_ok H.rep hz h0 hO hc hw hlog hI (hP.end_low hN) hm).tpw H.tp hlog).bindG fun m1 l1 ⟨⟨hm1, A1, hlog1⟩, t1⟩ => ?_
    exact Here.on (.here hm1 (H.toN A1 (t1 _ hlog1))) hN (hP.low _ _) fun m' hm' h => ih _ hn' c L m' l1 hf h (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm' hlog1
  | @jit f pc z B K R F g s1 K1 w1 N gs hf hfit hi hfit2 h0 hptr hrun _ ih1 ih2 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, ⟨hj, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    change j = _ + 4 at hj; subst hj
    have hl' : ∀ x : Option UInt64, ((jitB B x).withM N).stack.length = 1 + B.stack.length := fun x => by show (x :: B.stack).length = _; rw [List.length_cons]; omega
    have hb := hP.end_low hN
    refine (jit_in hP hI hb hfit2 h0 hptr H hm).goesG fun m4 hp4 ⟨m3, w, H3, hl, h30⟩ => ?_
    refine (call_ok (gs := gs) (up := none :: B.stack) (s1 := s1) (K1 := K1) (w := w1) hg hP hG H3 (by rw [hl']; exact hfit2) (by rw [hl']; exact hfG) (under_none [] _ _) (by rw [hl']; exact ih1) hl h30 (.inr hp4) hlog).bind fun m5 l5 ⟨hm5, h5, hlog5⟩ => ?_
    have q : ∀ v, 4 ≤ v → v ≤ 15 → ∀ x, ((jitB B x).withM N).s.reg v = B.s.reg v := fun v a _ x => by
      show upd B.s.reg 0 _ v = _; simp only [upd]; rw [ite_eq_right (by omega)]
    have eB : backA (((jitB B (some w)).withM N).mvs E.gc gs) s1 w1 = { backA (((jitB B none).withM N).mvs E.gc gs) s1 w1 with stack := some (E.gcw gs w) :: (B.mvs E.gc gs).stack } := by
      rw [backA_mvs (B := B) gs s1 w1 (fun v a b => q v a b _) rfl rfl rfl rfl rfl, backA_mvs (B := B) gs s1 w1 (fun v a b => q v a b _) rfl rfl rfl rfl rfl, (mvs_words gs B).1]; rfl
    refine Here.on (jit_out (B := { backA (((jitB B none).withM N).mvs E.gc gs) s1 w1 with stack := [] }) (st := (B.mvs E.gc gs).stack) (w := E.gcw gs w) hI hb (by rw [← eB]; exact h5) hm5) hN (hP.low _ _) fun m6 hm6 h6 => ?_
    refine ih2.after (gs := gs) hn (c := c) (c' := { c with e := E.machs gs c.e, w := m5.mem }) rfl L m6 l5 hf ?_ (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm6 hlog5 (mvs_eq gs B).2.1
    have e1 : kBack (kill K 0) K1 = kBack K K1 := by
      funext v; unfold kBack; split
      · rename_i hv; unfold kill; rw [if_neg (by omega), if_neg (by show v ≠ 16; omega)]
      · rfl
    have e2 : ({ backA (((jitB B none).withM N).mvs E.gc gs) s1 w1 with stack := (B.mvs E.gc gs).stack } : Act) = backA (B.mvs E.gc gs) s1 w1 := by
      rw [backA_mvs (B := B) gs s1 w1 (fun v a b => q v a b _) rfl rfl rfl rfl rfl]; rfl
    rw [← e1, ← e2]; exact h6
  | @jitTh f pc z B K F g d s Kt B' KB w1 N gs hf hfit hi hfit2 h0 hptr hrun ih1 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, ⟨hj, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    change j = _ + 4 at hj; subst hj
    have hl' : ∀ x : Option UInt64, ((jitB B x).withM N).stack.length = 1 + B.stack.length := fun x => by show (x :: B.stack).length = _; rw [List.length_cons]; omega
    refine (jit_in hP hI (hP.end_low hN) hfit2 h0 hptr H hm).goesG fun m4 hp4 ⟨m3, w, H3, hl, h30⟩ => ?_
    exact call_thr (up := none :: B.stack) hg hP hG H3 (by rw [hl']; exact hfit2) (by rw [hl']; exact hfG) (under_none [] _ _) (by rw [hl']; exact ih1) hl (.inr hp4) hlog
  | @jitX f pc z B K F g R N hf hfit hi hfit2 h0 hptr hrun hR ih1 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, ⟨hj, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    change j = _ + 4 at hj; subst hj
    have hl' : ∀ x : Option UInt64, ((jitB B x).withM N).stack.length = 1 + B.stack.length := fun x => by show (x :: B.stack).length = _; rw [List.length_cons]; omega
    refine (jit_in hP hI (hP.end_low hN) hfit2 h0 hptr H hm).goesG fun m4 hp4 ⟨m3, w, H3, hl, h30⟩ => ?_
    exact call_exit (up := none :: B.stack) hg hP hG hR H3 (by rw [hl']; exact hfit2) (by rw [hl']; exact hfG) (under_none [] _ _) (by rw [hl']; exact ih1) hl (.inr hp4) hlog
  | @sysX f pc z B K F k hf hfit hi hk hfit2 hu hn =>
    intro F' hn' c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    have hz := H.room2 hfit2
    letI := Loc.of _ hn'
    have he := H.env; subst he
    obtain ⟨j, kn, hI, hN⟩ := hP.ins _ _ _ _ hf hi hk
    exact (sysX_ok H.rep hz hk hu hn hI (hP.end_low hN) hm).k.toG.mono fun m' l' ⟨⟨h1, h2⟩, el⟩ => ⟨h1, by rw [el]; exact hlog, fun _ h => by cases h; exact h2, nofun⟩
  | @serial f pc z B K R F hf hfit hi hfit2 h0 hw _ ih =>
    intro F' hn' c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    have hz := H.room2 hfit2
    letI := Loc.of _ hn'
    have he := H.env; subst he
    obtain ⟨j, kn, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    refine ((serial_ok H.rep hz h0 hw hlog hI (hP.end_low hN) hm).tpw H.tp hlog).bindG fun m1 l1 ⟨⟨hm1, A1, hlog1⟩, t1⟩ => ?_
    exact Here.on (.here hm1 (H.toN A1 (t1 _ hlog1))) hN (hP.low _ _) fun m' hm' h => ih _ hn' c L m' l1 hf h (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm' hlog1
  | @exit f pc z B K F hf hfit hi hfit2 h0 =>
    intro F' hn' c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    have hz := H.room2 hfit2
    letI := Loc.of _ hn'
    have he := H.env; subst he
    obtain ⟨j, kn, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    exact (exit_ok H.rep hz h0 hI (hP.end_low hN) hm).k.toG.mono fun m' l' ⟨⟨h1, h2⟩, el⟩ => ⟨h1, by rw [el]; exact hlog, fun _ h => by cases h; exact h2, nofun⟩
  | @callX f pc z B K F g R hf hfit hi hpd hrun hR ih1 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    exact (call_in hP hG hI (hP.end_low hN) hm).goesG fun m1 hp1 ⟨hl, _⟩ => call_exit hg hP hG hR H hfit hfG ⟨rfl, fun _ _ h => h⟩ ih1 hl (.inl ⟨hpd, hp1⟩) hlog
  | @callIndX f pc z B K F i0 g R N hf hfit hi hl0 hrun hR ih1 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi hl0.spec
    refine (late_in (N := N) hP (by rw [H.env]; exact hl0) H.rep H.tp hI (hP.end_low hN) hm).goesG fun m1 hp1 ⟨hA1, hl, h30⟩ => ?_
    have H := H.to hA1 ⟨rfl, rfl⟩
    exact call_exit hg hP hG hR H hfit hfG ⟨rfl, fun _ _ h => h⟩ ih1 hl (.inr hp1) hlog
  | @coldX f pc z B K F pre ce g post t D B1 K1 R N hf hfit hi hfit2 hl1 hcl hrun hR ih1 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    have hl' : ∀ x : Option UInt64, (B1.stack ++ x :: B.stack).length = B1.stack.length + (1 + B.stack.length) := fun x => by
      simp only [List.length_append, List.length_cons]; omega
    refine (cold_in hP hG hI (hP.end_low hN) (hP.low _ _) hfit2 hl1 hcl H hm).goesG fun m4 hp4 ⟨m3, w, sr, H3, hl, _, _, _⟩ => ?_
    exact call_exit (up := B1.stack ++ none :: B.stack) hg hP hG hR H3 (by show Fits _ (B1.stack ++ some w :: B.stack).length _; rw [hl']; have := hl1.le (Nat.zero_le _); unfold Fits at hfit2 ⊢; omega)
      (by show Fits _ 0 (down _ (B1.stack ++ some w :: B.stack).length _); rw [hl']; exact hfG) (under_none _ _ _) (by show Good _ _ _ _ _ _ _ _ (down _ (B1.stack ++ some w :: B.stack).length _) _ _ _; rw [hl']; exact ih1) hl (to_pc hcl hp4) (by show LogOkA _ B1.w l; rw [hl1.hd.2.2]; exact hlog)
  | @callA f pc z B K F g a M B' KB w1 gs hf hfit hi hpd hhd hrun ih1 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    exact (call_in hP hG hI (hP.end_low hN) hm).goesG fun m1 hp1 ⟨hl, _⟩ => call_awy hg hP hG hhd H hfit hfG ⟨rfl, fun _ _ h => h⟩ ih1 hl (.inl ⟨hpd, hp1⟩) hlog
  | @callIndA f pc z B K F i0 g a M B' KB w1 N gs hf hfit hi hl0 hhd hrun ih1 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi hl0.spec
    refine (late_in (N := N) hP (by rw [H.env]; exact hl0) H.rep H.tp hI (hP.end_low hN) hm).goesG fun m1 hp1 ⟨hA1, hl, h30⟩ => ?_
    have H := H.to hA1 ⟨rfl, rfl⟩
    exact call_awy (B := B.withM N) hg hP hG hhd H hfit hfG ⟨rfl, fun _ _ h => h⟩ ih1 hl (.inr hp1) hlog
  | @coldA f pc z B K F pre ce g post t D B1 K1 a M B' KB w1 N gs hf hfit hi hfit2 hhd hl1 hcl hrun ih1 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    have hl' : ∀ x : Option UInt64, (B1.stack ++ x :: B.stack).length = B1.stack.length + (1 + B.stack.length) := fun x => by
      simp only [List.length_append, List.length_cons]; omega
    refine (cold_in hP hG hI (hP.end_low hN) (hP.low _ _) hfit2 hl1 hcl H hm).goesG fun m4 hp4 ⟨m3, w, sr, H3, hl, _, _, _⟩ => ?_
    exact call_awy (up := B1.stack ++ none :: B.stack) hg hP hG (show ({ B1.withM N with stack := B1.stack ++ some w :: B.stack } : Act).hd = B.hd0 from hl1.hd.1.trans hhd) H3 (by show Fits _ (B1.stack ++ some w :: B.stack).length _; rw [hl']; have := hl1.le (Nat.zero_le _); unfold Fits at hfit2 ⊢; omega)
      (by show Fits _ 0 (down _ (B1.stack ++ some w :: B.stack).length _); rw [hl']; exact hfG) (under_none _ _ _) (by show Good _ _ _ _ _ _ _ _ (down _ (B1.stack ++ some w :: B.stack).length _) _ _ _; rw [hl']; exact ih1) hl (to_pc hcl hp4) (by show LogOkA _ B1.w l; rw [hl1.hd.2.2]; exact hlog)
  | @jitA f pc z B K F g a M B' KB w1 N gs hf hfit hi hfit2 h0 hptr hhd hrun ih1 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨j, k, ⟨hj, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    change j = _ + 4 at hj; subst hj
    have hl' : ∀ x : Option UInt64, ((jitB B x).withM N).stack.length = 1 + B.stack.length := fun x => by show (x :: B.stack).length = _; rw [List.length_cons]; omega
    refine (jit_in hP hI (hP.end_low hN) hfit2 h0 hptr H hm).goesG fun m4 hp4 ⟨m3, w, H3, hl, h30⟩ => ?_
    exact call_awy (up := none :: B.stack) hg hP hG (show ((jitB B (some w)).withM N).hd = B.hd0 from hhd) H3 (by rw [hl']; exact hfit2) (by rw [hl']; exact hfG) (under_none [] _ _) (by rw [hl']; exact ih1) hl (.inr hp4) hlog
  | @gc f pc z B K F o s' hf hfit hi hin hc hst =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi hc.cov
    obtain ⟨g, k', hh, _⟩ := hI
    unfold opT at hh
    rw [if_neg (show InBarrier o ≠ true by cases o <;> first | (cases hin; done) | nofun), if_neg (show InAlloc o ≠ true by cases o <;> first | (cases hin; done) | nofun), if_pos hin] at hh
    obtain ⟨_, n, m', h1, h2, h3, h4, h5, h6⟩ := check_gc hin hA hc hst hh (hP.end_low hN) hm
    have q1 := hA.fp; have q2 := hA.geo
    have stk : ∀ {x}, OnStk c.hi m x → OnStk c.hi m' x := fun {x} ⟨a, b⟩ => ⟨a, by rw [h5, h6]; exact b⟩
    refine GoesK.toG ⟨n, m', l, run_k h1, ⟨h2, (h4 28 (by decide) (by decide) (by decide)).trans hA.r28, (h4 18 (by decide) (by decide) (by decide)).trans hA.r18, by rw [h6]; exact hA.low, by rw [h6]; omega,
      (run_tp h1).trans ht0, fun v p hp hk => (h4 p (by have := phys_ok hp; omega) (by have := phys_ok hp; omega) (by have := phys_ok hp; omega)).trans (hA.reg hp hk),
      fun a ha => by rw [h5]; exact hA.heap a ha, fun a ha => by rw [h5]; exact hA.cfg a ha, ⟨2 * B.stack.length + (Loc.L + 112) / 8, by rw [h6]; have := Loc.al; omega⟩,
      fun h x hx => ?_, fun x x1 x2 => by rw [h5]; exact hA.up x x1 x2, fun q hq => stk (ARep.saved hA q hq)⟩, hlog, nofun, fun _ => ⟨_, h3⟩⟩
    rcases ARep.held hA hx with ⟨p, p1, -, rfl⟩ | s1
    · have : ∀ p ∈ rtR, p ≠ 16 ∧ p ≠ 17 ∧ p ≠ 30 := by decide
      exact .inl ⟨p, p1, h4 p (this p p1).1 (this p p1).2.1 (this p p1).2.2⟩
    · exact .inr (stk s1)
  | @gcOn f pc z B K R F o s' hf hfit hi hin hc hst h17 hv0 hz8 hpre _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi hc.cov
    obtain ⟨g, k', hh, _⟩ := hI
    unfold opT at hh
    rw [if_neg (show InBarrier o ≠ true by cases o <;> first | (cases hin; done) | nofun), if_neg (show InAlloc o ≠ true by cases o <;> first | (cases hin; done) | nofun), if_pos hin] at hh
    obtain ⟨_, n, m', h1, h2, h3, h4, h5, h6⟩ := check_gc hin hA hc hst hh (hP.end_low hN) hm
    have q1 := hA.fp; have q2 := hA.geo; have q3 := hA.top
    refine GoesK.bindG (Q := fun m1 l1 => m1 = m' ∧ l1 = l) ⟨n, m', l, run_k h1, rfl, rfl⟩ fun _ _ ⟨e1, e2⟩ => ?_
    rw [e1, e2]
    have q4 := H.pos; have q5 := Loc.al
    have at' : AtGc c.toEnv base (c.e.reg 28) B.s.mem (B.s.reg 17) (tpOf c.toEnv B.w) m' := ⟨h2, (h4 28 (by decide) (by decide) (by decide)).trans hA.r28, (h4 18 (by decide) (by decide) (by decide)).trans hA.r18, by rw [h6]; exact hA.low,
      by rw [h6]; omega, (h4 24 (by decide) (by decide) (by decide)).trans (hA.reg rfl h17), fun a ha => by rw [h5]; exact hA.heap a ha,
      fun a ha => by rw [h5]; exact hA.cfg a ha, by rw [h6]; omega, (run_tp h1).trans ht0, ⟨_, h3⟩,
      by rw [(h4 25 (by decide) (by decide) (by decide)).trans (hA.reg (v := 18) rfl (hc.uses 18 (by cases o <;> first | (cases hin; done) | simp [uses])))]; exact hv0⟩
    refine .coll at' (by rw [hlog.length]; exact hpre) fun m1 l1 d => ?_
    rw [hlog.length] at d
    obtain ⟨N1, N2, el, hN12⟩ := d.log
    obtain ⟨c1, c2, c3⟩ := machs_cong (E := c.toEnv) [B.w.length] h6 h5
    have A1 : ARep { c with e := (c.gc B.w.length).mach c.toEnv c.e } K (B.gcd (c.gc B.w.length)) m1 := by
      refine ARep.log ((hA.mach (hg.stk B.w.length)).seen (m' := m1) ⟨fun r a1 a2 a3 a4 => (d.seen.reg r a1 a2 a3 a4).trans (c3 r (h4 r a1 a2 a3)), d.seen.sp.trans c1, fun x hx => ?_⟩ rfl rfl) _
      exact (d.seen.mem x (by show (m'.sp.toNat ≤ _ ∧ _) ∨ _; rw [h6]; exact hx)).trans (congrFun c2 _)
    have w1 : LogOkA c.O (B.gcd (c.gc B.w.length)).w l1 := by
      rw [el]; exact ⟨.inl ⟨(clk_nr false).symm, fun _ _ => rfl, fun x hx => (hN12 x hx).2⟩, .inl ⟨(clk_nr false).symm, fun _ _ => rfl, fun x hx => (hN12 x hx).1⟩, hlog⟩
    have H1 : Here c.toEnv F.n hn z L { c with e := (c.gc B.w.length).mach c.toEnv c.e } K (B.gcd (c.gc B.w.length)) m1 :=
      ⟨A1, rfl, H.pos, by rw [d.tq.1, run_tp h1, ht0]; rfl, H.win, H.len, H.hd0, by rw [d.tq.2, run_q h1]; exact H.fp⟩
    have hm1 : m1.pc.toNat = base + 4 * j := by rw [d.pc]; exact h3
    exact Here.on (.here hm1 H1) hN (hP.low _ _) fun m2 hm2 h2 => ih.after (gs := [B.w.length]) hn (c := c) (c' := { c with e := (c.gc B.w.length).mach c.toEnv c.e }) rfl L m2 l1 hf h2
      (CInv.gcd hC (hP.cchN _ _ _ _ hf hi hc.cov) hin) hm2 w1 rfl
  | @trap f pc z B K R F out hf hfit hi k19 htr _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    obtain ⟨ej, hI⟩ : HasAt code (adr f pc) (trapT out) j := hI
    refine .trap ⟨⟨_, hm, hI, by rw [← ej]; exact hP.end_low hN⟩, hA.low⟩ (by rw [hlog.length]; exact htr) fun m1 l1 d => ?_
    rw [hlog.length] at d
    obtain ⟨N, el, hN1⟩ := d.log
    have A1 : ARep { c with e := (c.gc B.w.length).mach c.toEnv c.e } (kill K 16) (B.trapd (c.gc B.w.length)) m1 :=
      ARep.log ((hA.mach (hg.stk B.w.length)).trapd k19 rfl rfl d.reg d.x0 d.sp d.mem) _
    have w1 : LogOkA c.O (B.trapd (c.gc B.w.length)).w l1 := by rw [el]; exact ⟨.inl ⟨(clk_nr false).symm, fun _ _ => rfl, hN1⟩, hlog⟩
    have H1 : Here c.toEnv F.n hn z L { c with e := (c.gc B.w.length).mach c.toEnv c.e } (kill K 16) (B.trapd (c.gc B.w.length)) m1 :=
      ⟨A1, rfl, H.pos, by rw [d.tq.1, ht0]; rfl, H.win, H.len, H.hd0, by rw [d.tq.2]; exact H.fp⟩
    have hm1 : m1.pc.toNat = base + 4 * j := by rw [d.pc, hm, ej]; omega
    exact Here.on (.here hm1 H1) hN (hP.low _ _) fun m2 hm2 h2 => ih.after (gs := [B.w.length]) hn (c := c) (c' := { c with e := (c.gc B.w.length).mach c.toEnv c.e }) rfl L m2 l1 hf h2
      (hC.trapd (hP.cchN _ _ _ _ hf hi rfl)) hm2 w1 rfl
  | @wake f pc z B K R F hf hfit hi k19 htr _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    obtain ⟨ej, hI⟩ : HasAt code (adr f pc) (trapT true) j := hI
    refine .wake ⟨⟨_, hm, hI, by rw [← ej]; exact hP.end_low hN⟩, hA.low⟩ (by rw [hlog.length]; exact htr) fun m1 l1 d => ?_
    rw [hlog.length] at d
    obtain ⟨N, el, hN1⟩ := d.log
    have A1 : ARep { c with e := (c.gc B.w.length).mach c.toEnv c.e } (kWake K) (B.waked (c.gc B.w.length)) m1 :=
      ARep.log ((hA.mach (hg.stk B.w.length)).waked k19 rfl rfl d.reg d.x0 d.sp d.mem) _
    have w1 : LogOkA c.O (B.waked (c.gc B.w.length)).w l1 := by rw [el]; exact ⟨.inl ⟨(clk_nr false).symm, fun _ _ => rfl, hN1⟩, hlog⟩
    have H1 : Here c.toEnv F.n hn z L { c with e := (c.gc B.w.length).mach c.toEnv c.e } (kWake K) (B.waked (c.gc B.w.length)) m1 :=
      ⟨A1, rfl, H.pos, by rw [d.tq.1, ht0]; rfl, H.win, H.len, H.hd0, by rw [d.tq.2]; exact H.fp⟩
    have hm1 : m1.pc.toNat = base + 4 * j := by rw [d.pc, hm, ej]; omega
    exact Here.on (.here hm1 H1) hN (hP.low _ _) fun m2 hm2 h2 => ih.after (gs := [B.w.length]) hn (c := c) (c' := { c with e := (c.gc B.w.length).mach c.toEnv c.e }) rfl L m2 l1 hf h2
      (CInv.of_nil (hP.cchN _ _ _ _ hf hi rfl)) hm2 w1 rfl
  | @gcW f pc z B K R F o s' hf hfit hi hin hc hst h17 hz8 hpre _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have ht0 := H.tp; have he := H.env; subst he
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi hc.cov
    obtain ⟨g, k', hh, _⟩ := hI
    unfold opT at hh
    rw [if_neg (show InBarrier o ≠ true by cases o <;> first | (cases hin; done) | nofun), if_neg (show InAlloc o ≠ true by cases o <;> first | (cases hin; done) | nofun), if_pos hin] at hh
    obtain ⟨_, n, m', h1, h2, h3, h4, h5, h6⟩ := check_gc hin hA hc hst hh (hP.end_low hN) hm
    have q1 := hA.fp; have q2 := hA.geo; have q3 := hA.top
    refine GoesK.bindG (Q := fun m1 l1 => m1 = m' ∧ l1 = l) ⟨n, m', l, run_k h1, rfl, rfl⟩ fun _ _ ⟨e1, e2⟩ => ?_
    rw [e1, e2]
    have q4 := H.pos; have q5 := Loc.al
    have at' : AtGw c.toEnv base (c.e.reg 28) B.s.mem (B.s.reg 17) (tpOf c.toEnv B.w) m' := ⟨h2, (h4 28 (by decide) (by decide) (by decide)).trans hA.r28, (h4 18 (by decide) (by decide) (by decide)).trans hA.r18, by show _ ≤ m'.sp.toNat; rw [h6]; exact hA.low,
      by show m'.sp.toNat ≤ _; rw [h6]; omega, (h4 24 (by decide) (by decide) (by decide)).trans (hA.reg rfl h17), fun a ha => by show m'.mem _ = _; rw [h5]; exact hA.heap a ha,
      fun a ha => by show m'.mem _ = _; rw [h5]; exact hA.cfg a ha, by show m'.sp.toNat % 8 = 0; rw [h6]; omega, (run_tp h1).trans ht0, ⟨_, h3⟩, by show upd m'.reg 25 1 25 ≠ 0; simp [upd]⟩
    refine .wait at' (by rw [hlog.length]; exact hpre) fun m1 l1 d => ?_
    rw [hlog.length] at d
    obtain ⟨N1, N2, el, hN12⟩ := d.log
    obtain ⟨c1, c2, c3⟩ := machs_cong (E := c.toEnv) [B.w.length] h6 h5
    have A1 : ARep { c with e := (c.gc B.w.length).mach c.toEnv c.e } K (B.gcd (c.gc B.w.length)) m1 := by
      refine ARep.log ((hA.mach (hg.stk B.w.length)).seen (m' := m1) ⟨fun r a1 a2 a3 a4 => (d.seen.reg r a1 a2 a3 a4).trans (c3 r (h4 r a1 a2 a3)), d.seen.sp.trans c1, fun x hx => ?_⟩ rfl rfl) _
      exact (d.seen.mem x (by show (m'.sp.toNat ≤ _ ∧ _) ∨ _; rw [h6]; exact hx)).trans (congrFun c2 _)
    have w1 : LogOkA c.O (B.gcd (c.gc B.w.length)).w l1 := by
      rw [el]; exact ⟨.inl ⟨(clk_nr false).symm, fun _ _ => rfl, fun x hx => (hN12 x hx).2⟩, .inl ⟨(clk_nr false).symm, fun _ _ => rfl, fun x hx => (hN12 x hx).1⟩, hlog⟩
    have H1 : Here c.toEnv F.n hn z L { c with e := (c.gc B.w.length).mach c.toEnv c.e } K (B.gcd (c.gc B.w.length)) m1 :=
      ⟨A1, rfl, H.pos, by rw [d.tq.1, run_tp h1, ht0]; rfl, H.win, H.len, H.hd0, by rw [d.tq.2, run_q h1]; exact H.fp⟩
    have hm1 : m1.pc.toNat = base + 4 * j := by rw [d.pc]; exact h3
    exact Here.on (.here hm1 H1) hN (hP.low _ _) fun m2 hm2 h2 => ih.after (gs := [B.w.length]) hn (c := c) (c' := { c with e := (c.gc B.w.length).mach c.toEnv c.e }) rfl L m2 l1 hf h2
      (CInv.gcd hC (hP.cchN _ _ _ _ hf hi hc.cov) hin) hm2 w1 rfl
  | @look0 f pc z B K R F off hf hfit hi ho hlk _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have he := H.env; subst he
    have hs : (Ins.look off).spec = true := decide_eq_true ho
    obtain ⟨j, k, ⟨⟨s0, kk, hk, hs0, ht, hT, hsb⟩, hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have hb := hP.end_low hN
    change j = adr f pc + 4 at hl
    subst hl
    change ((adr f pc + 3 : Nat) : Int) + off = s0 at hs0
    change base + 4 * (s0 + 28 + 1) < 2 ^ 64 at hsb
    refine look_goes ho hA hm hI (by omega) hs0 (by omega) (by rw [hlog.length]; exact hlk) fun m1 N hN1 hp1 A1 t1 => ?_
    rw [hlog.length] at hN1
    exact Here.on (.here (by rw [hp1, if_pos rfl]) (H.toT (B' := B.looked (c.gc B.w.length)) (A1.log _) (t1.1.trans H.tp) t1.2)) hN (hP.low _ _) fun m' hm' h => ih _ hn c L m' _ hf h
      (CInv.look hC (hP.cchN _ _ _ _ hf hi hs)).1 hm' ⟨.inl ⟨(clk_nr false).symm, fun _ _ => rfl, hN1⟩, hlog⟩
  | @lookS f pc z B K R F off v hf hfit hi ho hlk hv hfs h18 hcl _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have he := H.env; subst he
    have hs : (Ins.look off).spec = true := decide_eq_true ho
    obtain ⟨j, k, ⟨⟨s0, kk, hk, hs0, ht, hT, hsb⟩, hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have hb := hP.end_low hN
    change j = adr f pc + 4 at hl
    subst hl
    change ((adr f pc + 3 : Nat) : Int) + off = s0 at hs0
    change ((s0 + 28 : Nat) : Int) + kk = ((adr f pc + 4 : Nat) : Int) at ht
    change base + 4 * (s0 + 28 + 1) < 2 ^ 64 at hsb
    refine look_goes ho hA hm hI (by omega) hs0 (by omega) (by rw [hlog.length]; exact hlk) fun m1 N hN1 hp1 A1 t1 => ?_
    rw [hlog.length] at hN1
    rw [if_neg hv] at hp1
    refine Here.on ((clamp_ok (B := { B with s := B.s.clobber }) A1 h18 (t1.1.trans (H.tp.trans hfs)) hcl hT (by omega) hp1 hk ht (by omega)).tq.mono fun m2 ⟨A2, t2⟩ =>
      H.toT (B' := { B.looked (c.gc B.w.length) with s := clampS c.fs B.s }) (A2.log _) (t2.1.trans (t1.1.trans H.tp)) (t2.2.trans t1.2)) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c L m' _ hf h (CInv.clamp (CInv.look hC (hP.cchN _ _ _ _ hf hi hs)).1 (CInv.look hC (hP.cchN _ _ _ _ hf hi hs)).2) hm' ⟨.inl ⟨(clk_nr false).symm, fun _ _ => rfl, hN1⟩, hlog⟩
  | @stop f pc z B K F o hf hfit hi =>
    intro F' hn' c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn'
    have he := H.env; subst he
    obtain ⟨j, kn, ⟨_, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    exact .here ⟨⟨fun v p hp hk => H.rep.reg hp hk, H.rep.heap⟩, hlog, fun _ h => by cases h; exact fetch_at hm hI, nofun⟩
  | @restoreOff f pc z B K F q hf hfit hi hq =>
    intro F' hn' c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn'
    have he := H.env; subst he
    obtain ⟨j, kn, ⟨_, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi (show (Ins.restoreCtx q).spec = true from decide_eq_true hq)
    have hI : eMovReg 16 (dreg q) :: ([eLdr 17 16 0x28, eLdr 19 16 0x18, eLdr 29 16 8, eLdr 27 16 0x10, eLdr 0 16 0, eAddImm 31 0 0] ++ (unlockT ++ [wAway])) <+: code.drop (adr f pc) := by
      unfold restoreCtxT leaveLdT at hI; simpa only [List.cons_append, List.append_assoc] using hI
    exact .here ⟨⟨fun v p hp hk => H.rep.reg hp hk, H.rep.heap⟩, hlog, fun _ h => (Option.some.inj h) ▸ fetch_at hm hI, nofun⟩
  | @setTp f pc z B K R F hf hfit hi hfit2 h0 _ ih =>
    intro F' hn' c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    have hz := H.room2 hfit2
    letI := Loc.of _ hn'
    have he := H.env; subst he
    obtain ⟨j, kn, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    refine ((setTp_ok H.rep hz h0 hlog hI (hP.end_low hN) hm).tpw H.tp hlog).bindG fun m1 l1 ⟨⟨hm1, A1, hlog1⟩, t1⟩ => ?_
    exact Here.on (.here hm1 (H.toN A1 (t1 _ hlog1))) hN (hP.low _ _) fun m' hm' h => ih _ hn' c L m' l1 hf h (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm' hlog1
  | @clone f pc z B K R F hf hfit hi hfit2 hu h1 hr hw _ ih =>
    intro F' hn' c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    have hz := H.room4 hfit2
    letI := Loc.of _ hn'
    have he := H.env; subst he
    obtain ⟨j, kn, hI, hN⟩ := hP.ins _ _ _ _ hf hi rfl
    refine ((clone_ok H.rep hz hu h1 hr hw hlog hI (hP.end_low hN) hm).tpw H.tp hlog).bindG fun m1 l1 ⟨⟨hm1, A1, hlog1⟩, t1⟩ => ?_
    exact Here.on (.here hm1 (H.toN A1 (t1 _ hlog1))) hN (hP.low _ _) fun m' hm' h => ih _ hn' c L m' l1 hf h (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm' hlog1
  | @signals f pc z B K R F hf hfit hi hfit2 hw _ ih =>
    intro F' hn' c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    have hz := H.room4 hfit2
    letI := Loc.of _ hn'
    have he := H.env; subst he
    obtain ⟨j, kn, hI, hN⟩ := sig_at (hP.ins _ _ _ _ hf hi rfl)
    refine ((signals_ok H.rep hz hw (hP.sig _ _ _ hf hi) hlog hI (hP.end_low hN) hm).tpw H.tp hlog).bindG fun m1 l1 ⟨⟨hm1, A1, hlog1⟩, t1⟩ => ?_
    have t1 : m1.tp = tpOf c.toEnv (signalsA B c.kern (P.sig f pc)).w := t1 _ hlog1
    have e1 : (signalsA B c.kern (P.sig f pc)).hd = B.hd := by unfold signalsA; rfl
    have e2 : (signalsA B c.kern (P.sig f pc)).hd0 = B.hd0 := by unfold signalsA; rfl
    have e3 : (signalsA B c.kern (P.sig f pc)).fp = fun _ => none := by unfold signalsA; rfl
    generalize signalsA B c.kern (P.sig f pc) = B1 at *
    exact Here.on (.here hm1 (H.toN A1 t1 e1 e2 e3)) hN (hP.low _ _) fun m' hm' h => e2 ▸ ih _ hn' c L m' l1 hf h (CInv.nil.sub (hP.cchN _ _ _ _ hf hi rfl)) hm' hlog1
  | @saveCtx f pc z B K R F q sp bp cx ip hf hfit hi hq kq k4 hc ha hlab hbp hsp _ ih =>
    intro F' hn' c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn'
    have he := H.env; subst he
    have hs : (Ins.saveCtx q).spec = true := decide_eq_true hq
    obtain ⟨j, kn, hI, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have f1 := H.rep.fp; have f3 := H.rep.geo; have f4 := H.pos
    have f1 : (m.reg 29).toNat + localsOf F.n + 112 = c.e.sp.toNat := f1
    exact Here.on ((save_ok H.rep hq kq k4 hc ha (hP.lab _ _ _ hlab) (u64_eq (by omega)) (u64_eq (by omega)) hI (hP.end_low hN) hm).tq.mono fun m' ⟨hA', h1⟩ => H.to hA' h1) hN
      (hP.low _ _) fun m' hm' h => ih _ hn' c L m' l hf h (CInv.nil.sub (hP.cchN _ _ _ _ hf hi hs)) hm' hlog
  | @restoreCtx f pc z B K F q hf hfit hi hq kq hhd ha hL hw =>
    intro F' hn' c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn'
    have he := H.env; subst he
    obtain ⟨j, kn, hI, hN⟩ := hP.ins _ _ _ _ hf hi (show (Ins.restoreCtx q).spec = true from decide_eq_true hq)
    refine (leave_ok H.rep H.win H.tp hq kq ha hL hw hlog hI (hP.end_low hN) hm).toG.mono fun m' l' ⟨h1, o1⟩ => ⟨?_, o1, nofun, nofun⟩
    show Away _ _ (L.take (B.hd0 + 1)) _ _ _ _ _
    rw [← hhd, ← H.len, List.take_length]; exact h1
  | @resume f pc z B K R F p q len a M B' KB w gs hf hfit hhd _ hi hq hlab h29 hsp hlen _ ih1 ih2 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have he := H.env; subst he
    refine ((ih1 _ hn c L m l hf H hC hm hlog).tpw H.tp hlog).bind fun m1 l1 ⟨⟨h1, o1⟩, t1⟩ => ?_
    have h1 : Away c.toEnv (c.machs gs c.e) (L.take (B.hd0 + 1)) a M B' KB m1 := h1
    rw [← hhd, ← H.len, List.take_length] at h1
    have hs : (Ins.saveCtx q).spec = true := decide_eq_true hq
    obtain ⟨j, k, hI, hN⟩ := hP.ins _ _ _ _ hf hi hs
    obtain ⟨v1, v2, v3, v4, v5, _⟩ := mvs_eq (gc := c.gc) gs B
    refine (back_ok (c := { c with e := c.machs gs c.e }) (w := w) (H.rep.machs hg gs rfl) h1 hq (hP.lab _ _ _ hlab) (by show _ = (c.machs gs c.e).sp.toNat; rw [machs_sp]; exact h29.trans H.pos.symm) hsp hlen hI (hP.end_low hN)).tp.goesG fun m2 hm2 ⟨⟨A2, W2⟩, t2⟩ => ?_
    have H2 : Here c.toEnv F.n hn z L { c with e := c.machs gs c.e, w := m2.mem } (kCtx q (kBackC KB)) (backC (B.mvs c.gc gs) B' q len a M w) m2 := ⟨A2, rfl, by show (c.machs gs c.e).sp.toNat = _; rw [machs_sp]; exact H.pos, t2.trans (t1 _ o1.1), W2, H.len.trans (by show _ = (B.mvs c.gc gs).hd + 1; rw [v1]), by show (B.mvs c.gc gs).hd0 ≤ (B.mvs c.gc gs).hd; rw [v1, v2]; exact H.hd0, .none⟩
    exact Here.on (.here hm2 H2) hN (hP.low _ _) fun m3 hm3 h3 => ih2.after (gs := gs) hn (c := c) (c' := { c with e := c.machs gs c.e, w := m2.mem }) rfl L m3 l1 hf h3 (CInv.nil.sub (hP.cchN _ _ _ _ hf hi hs)) hm3 o1.1 v2
  | @slow f pc z B K R F o g d a b s1 K1 w1 gs hf hfit hq hrun h16 _ ih1 ih2 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨kd, hgen, hPg⟩ := hq.gen
    obtain ⟨jj, k, ⟨hj, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hq.ins (decide_eq_true hq.ok)
    have hb := hP.end_low hN
    subst hj
    obtain ⟨TA, hw, ⟨s0, kk, hk, hs, ht, hT, hsb⟩, hC16⟩ := hP.gen _ _ _ _ _ _ _ _ _ hf hq.ins hgen hPg
    have hl' : ∀ x y : Option UInt64, (genB E.fs B a b (x :: y :: B.stack)).stack.length = 2 + B.stack.length := fun x y => by show (x :: y :: B.stack).length = _; simp only [List.length_cons]; omega
    have hu : ∀ x y : UInt64, (none :: none :: B.stack).length = (some x :: some y :: B.stack).length ∧ ∀ (j : Nat) (w : UInt64), (none :: none :: B.stack)[j]? = some (some w) → (some x :: some y :: B.stack)[j]? = some (some w) := fun x y =>
      ⟨rfl, fun j w hj => by
        match j, hj with
        | 0, hj => cases hj
        | 1, hj => cases hj
        | j + 2, hj => exact hj⟩
    refine (gen_enter hgen hq.ok hq.ka hq.kb hq.over hq.tp hq.cnt hq.fit hw ⟨hI, hb, hs, hT, hsb⟩ H hm).goesG fun m4 hp4 ⟨m3, x0, x1, x2, x3, H3, hl, h30, y1, y3, q0, q16, q1, q2, q3⟩ => ?_
    obtain ⟨tw, et, lt, od, _, _⟩ := gen_words hgen hq.ok
    refine (call_ok' (up := none :: none :: B.stack) (s1 := s1) (K1 := K1) (w := w1) (gs := gs) hg hP hG H3 (by rw [hl']; exact hq.fit) (by rw [hl']; exact hfG) (hu _ _) (by rw [hl']; exact ih1) hl h30 (.inr hp4) hlog).bind fun m5 l5 ⟨hm5, h5, hlog5, e5, u5⟩ => ?_
    have A3 := H3.rep
    have f1 := A3.fp; have f2 := A3.top; have f3 := A3.geo; have f4 := A3.env.hi
    have f3 : m3.sp.toNat + 16 * (some x0 :: some x2 :: B.stack).length = (m3.reg 29).toNat := f3
    simp only [List.length_cons] at f3
    have rd : ∀ o : UInt64, o.toNat % 8 = 0 → o.toNat + 8 ≤ 32 → read64 m5.mem (m5.sp + o) = E.gcw gs (read64 m3.mem (m3.sp + o)) := fun o h8 h => by
      have n1 : (m3.sp + o).toNat = m3.sp.toNat + o.toNat := by rw [toNat_add]; omega
      have he := H3.env
      rw [← A3.machsRd hg gs he (by omega) (by omega) (by rw [← he]; omega), e5]; exact rd_congr (by omega) fun x x1 x2 => u5 x (by omega) (by omega)
    obtain ⟨z1, z2, z3, z4, z5⟩ := mvs_words (E := E) gs B
    have eB : backA ((genB E.fs B a b (some x0 :: some x2 :: B.stack)).mvs E.gc gs) s1 w1 =
        { genB E.fs (B.mvs E.gc gs) a b (some (E.gcw gs x0) :: some (E.gcw gs x2) :: (B.mvs E.gc gs).stack) with
          s := ⟨fun v => if 4 ≤ v ∧ v ≤ 15 then (genB E.fs (B.mvs E.gc gs) a b []).s.reg v else s1.reg v, none, none, s1.mem⟩, w := w1, fp := fun _ => none } := by
      have q : ∀ (B : Act) v st, 4 ≤ v → (genB E.fs B a b st).s.reg v = B.s.reg v := fun B v st h => by
        show (if v = 0 then _ else if v = 1 then _ else _) = _; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [backA_mvs (B := B) gs s1 w1 (fun v h _ => q B v _ h) rfl rfl rfl rfl rfl, z1]
      unfold backA genB; simp only [Act.mk.injEq, S.mk.injEq, and_true]
      refine ⟨funext fun v => ?_, rfl⟩
      split
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rfl
    have q5 := h5.rep; rw [eB] at q5
    have hI2 : storeDst 16 d <+: code.drop (adr f pc + o.site + 1) := by
      rw [et] at hI; exact pre_at (t := tw) (o.site + 1) hI lt (by omega)
    have hlen : adr f pc + o.site + 1 + (storeDst 16 d).length = adr f pc + (emitX o).length := by rw [et, List.length_append, lt]; omega
    have H6 := ((gen_out od q5 ((rd 8 (by decide) (by decide)).trans (congrArg _ y1)) ((rd 24 (by decide) (by decide)).trans (congrArg _ y3))
      (fun h => (congrArg _ (q0 h)).trans (z5 0 (by decide) (by decide)).symm) (fun h => (congrArg _ (q16 h)).trans (z5 16 (by decide) (by decide)).symm) (fun h => (congrArg _ (q1 h)).trans (z5 1 (by decide) (by decide)).symm)
      (fun h => (congrArg _ (q2 h)).trans (z5 2 (by decide) (by decide)).symm) (fun h => (congrArg _ (q3 h)).trans (z5 3 (by decide) (by decide)).symm) h16 (gen_parts hT).2.2.2.2.2.1 (gen_parts hT).2.2.2.2.2.2 hsb hm5 hk (by omega) hI2 (by rw [hlen]; exact hb)).tq.mono
      fun m6 ⟨A6, t6⟩ => h5.toN (B' := gotA (B.mvs E.gc gs) d s1 w1) A6 (t6.1.trans h5.tp)
        (by show (B.mvs E.gc gs).hd = (Act.mvs E.gc gs (genB E.fs B a b (some x0 :: some x2 :: B.stack))).hd; rw [(mvs_eq gs _).1, (mvs_eq gs _).1]; rfl)
        (by show (B.mvs E.gc gs).hd0 = (Act.mvs E.gc gs (genB E.fs B a b (some x0 :: some x2 :: B.stack))).hd0; rw [(mvs_eq gs _).2.1, (mvs_eq gs _).2.1]; rfl))
    rw [hlen] at H6
    exact Here.on H6 hN (hP.low _ _) fun m7 hm7 h7 => ih2.after (gs := gs) hn (c := c) (c' := { c with e := E.machs gs c.e, w := m5.mem }) rfl L m7 l5 hf h7 (hC.got gs (fun e he => by
      have h1 := hP.cchN _ _ _ _ hf hq.ins (decide_eq_true hq.ok) e he
      have h2 : o.dst = some d := by cases o <;> cases hgen <;> rfl
      unfold Cache.next at h1; simp only [h2] at h1; exact h1) hC16) hm7 hlog5 (mvs_eq gs B).2.1
  | @slowT f pc z B K F o g d a b d' s Kt B' KB w1 gs hf hfit hq hrun ih1 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨kd, hgen, hPg⟩ := hq.gen
    obtain ⟨jj, k, ⟨hj, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hq.ins (decide_eq_true hq.ok)
    have hb := hP.end_low hN
    subst hj
    obtain ⟨TA, hw, ⟨s0, kk, hk, hs, ht, hT, hsb⟩, hC16⟩ := hP.gen _ _ _ _ _ _ _ _ _ hf hq.ins hgen hPg
    have hl' : ∀ x y : Option UInt64, (genB E.fs B a b (x :: y :: B.stack)).stack.length = 2 + B.stack.length := fun x y => by show (x :: y :: B.stack).length = _; simp only [List.length_cons]; omega
    have hu : ∀ x y : UInt64, (none :: none :: B.stack).length = (some x :: some y :: B.stack).length ∧ ∀ (j : Nat) (w : UInt64), (none :: none :: B.stack)[j]? = some (some w) → (some x :: some y :: B.stack)[j]? = some (some w) := fun x y =>
      ⟨rfl, fun j w hj => by
        match j, hj with
        | 0, hj => cases hj
        | 1, hj => cases hj
        | j + 2, hj => exact hj⟩
    refine (gen_enter hgen hq.ok hq.ka hq.kb hq.over hq.tp hq.cnt hq.fit hw ⟨hI, hb, hs, hT, hsb⟩ H hm).goesG fun m4 hp4 ⟨m3, x0, x1, x2, x3, H3, hl, h30, y1, y3, q0, q16, q1, q2, q3⟩ => ?_
    exact call_thr (up := none :: none :: B.stack) hg hP hG H3 (by rw [hl']; exact hq.fit) (by rw [hl']; exact hfG) (hu _ _) (by rw [hl']; exact ih1) hl (.inr hp4) hlog
  | @slowX f pc z B K F o g d a b R hf hfit hq hrun hR ih1 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨kd, hgen, hPg⟩ := hq.gen
    obtain ⟨jj, k, ⟨hj, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hq.ins (decide_eq_true hq.ok)
    have hb := hP.end_low hN
    subst hj
    obtain ⟨TA, hw, ⟨s0, kk, hk, hs, ht, hT, hsb⟩, hC16⟩ := hP.gen _ _ _ _ _ _ _ _ _ hf hq.ins hgen hPg
    have hl' : ∀ x y : Option UInt64, (genB E.fs B a b (x :: y :: B.stack)).stack.length = 2 + B.stack.length := fun x y => by show (x :: y :: B.stack).length = _; simp only [List.length_cons]; omega
    have hu : ∀ x y : UInt64, (none :: none :: B.stack).length = (some x :: some y :: B.stack).length ∧ ∀ (j : Nat) (w : UInt64), (none :: none :: B.stack)[j]? = some (some w) → (some x :: some y :: B.stack)[j]? = some (some w) := fun x y =>
      ⟨rfl, fun j w hj => by
        match j, hj with
        | 0, hj => cases hj
        | 1, hj => cases hj
        | j + 2, hj => exact hj⟩
    refine (gen_enter hgen hq.ok hq.ka hq.kb hq.over hq.tp hq.cnt hq.fit hw ⟨hI, hb, hs, hT, hsb⟩ H hm).goesG fun m4 hp4 ⟨m3, x0, x1, x2, x3, H3, hl, h30, y1, y3, q0, q16, q1, q2, q3⟩ => ?_
    exact call_exit (up := none :: none :: B.stack) hg hP hG hR H3 (by rw [hl']; exact hq.fit) (by rw [hl']; exact hfG) (hu _ _) (by rw [hl']; exact ih1) hl (.inr hp4) hlog
  | @slowA f pc z B K F o g d a b x M B' KB w1 gs hf hfit hq hhd hrun ih1 =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    obtain ⟨G, hG, hfG⟩ := hrun.fits
    letI := Loc.of _ hn
    obtain ⟨kd, hgen, hPg⟩ := hq.gen
    obtain ⟨jj, k, ⟨hj, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hq.ins (decide_eq_true hq.ok)
    have hb := hP.end_low hN
    subst hj
    obtain ⟨TA, hw, ⟨s0, kk, hk, hs, ht, hT, hsb⟩, hC16⟩ := hP.gen _ _ _ _ _ _ _ _ _ hf hq.ins hgen hPg
    have hl' : ∀ x y : Option UInt64, (genB E.fs B a b (x :: y :: B.stack)).stack.length = 2 + B.stack.length := fun x y => by show (x :: y :: B.stack).length = _; simp only [List.length_cons]; omega
    have hu : ∀ x y : UInt64, (none :: none :: B.stack).length = (some x :: some y :: B.stack).length ∧ ∀ (j : Nat) (w : UInt64), (none :: none :: B.stack)[j]? = some (some w) → (some x :: some y :: B.stack)[j]? = some (some w) := fun x y =>
      ⟨rfl, fun j w hj => by
        match j, hj with
        | 0, hj => cases hj
        | 1, hj => cases hj
        | j + 2, hj => exact hj⟩
    refine (gen_enter hgen hq.ok hq.ka hq.kb hq.over hq.tp hq.cnt hq.fit hw ⟨hI, hb, hs, hT, hsb⟩ H hm).goesG fun m4 hp4 ⟨m3, x0, x1, x2, x3, H3, hl, h30, y1, y3, q0, q16, q1, q2, q3⟩ => ?_
    exact call_awy (up := none :: none :: B.stack) hg hP hG (show (genB E.fs B a b (some x0 :: some x2 :: B.stack)).hd = B.hd0 from hhd) H3 (by rw [hl']; exact hq.fit) (by rw [hl']; exact hfG) (hu _ _) (by rw [hl']; exact ih1) hl (.inr hp4) hlog
  | @pollS f pc z B K R F off hf hfit hi ho hw hfs h18 hO hst hcl _ ih =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have he := H.env; subst he
    have hs : (Ins.x (.poll off false)).spec = true := decide_eq_true ho
    obtain ⟨j, k, ⟨hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have hb := hP.end_low hN
    change j = adr f pc + 4 at hl
    subst hl
    obtain ⟨⟨s0, kk, hk, hs0, ht, hT, hsb⟩, hC16⟩ := hP.stw _ _ _ _ _ hf hi hw
    change ((adr f pc + 3 : Nat) : Int) + off = s0 at hs0
    change ((s0 + 28 : Nat) : Int) + kk = ((adr f pc + 4 : Nat) : Int) at ht
    change base + 4 * (s0 + 28 + 1) < 2 ^ 64 at hsb
    refine Here.on ((poll_far ho hA hO hst hm hI (by omega) hs0 (by omega)).trans'' fun m1 hp1 A1 t1 =>
      (clamp_ok (B := { B with s := B.s.clobber }) A1 h18 (t1.1.trans (H.tp.trans hfs)) hcl hT (by omega) hp1 hk ht (by omega)).tq.mono fun m2 ⟨A2, t2⟩ => H.to A2 ⟨t2.1.trans t1.1, t2.2.trans t1.2⟩) hN (hP.low _ _)
      fun m' hm' h => ih _ hn c L m' l hf h (CInv.clamp (hC.sub (hP.cchN _ _ _ _ hf hi hs)) hC16) hm' hlog
  | @pollP f pc z B K F off hf hfit hi ho hw hfs h18 hO hst hcl =>
    intro F' hn c L m l hf' H hC hm hlog
    rw [hf] at hf'; cases hf'
    letI := Loc.of _ hn
    have hA := H.rep; have he := H.env; subst he
    have hs : (Ins.x (.poll off true)).spec = true := decide_eq_true ho
    obtain ⟨j, k, ⟨hl, hI⟩, hN⟩ := hP.ins _ _ _ _ hf hi hs
    have hb := hP.end_low hN
    change j = adr f pc + 4 at hl
    subst hl
    obtain ⟨⟨s0, kk, hk, hs0, ht, hT, hsb⟩, -⟩ := hP.stw _ _ _ _ _ hf hi hw
    change ((adr f pc + 3 : Nat) : Int) + off = s0 at hs0
    change base + 4 * (s0 + 30 + 1) < 2 ^ 64 at hsb
    have R : Reach code base (s0 + 28) m (ARep c K { B with s := clampS c.fs B.s }) :=
      (poll_far ho hA hO hst hm hI (by omega) hs0 (by omega)).trans'' fun m1 hp1 A1 t1 =>
        clamp_in (B := { B with s := B.s.clobber }) A1 h18 (t1.1.trans (H.tp.trans hfs)) hcl hT (by omega) hp1
    exact R.goesG fun m2 hp2 A2 =>
      .here ⟨⟨fun v p hp hk => A2.reg hp hk, A2.heap⟩, hlog, fun _ h => by cases h; exact fetch_at hp2 (clamp_last hT), nofun⟩

/-- **A function's run in the machine.**  The machine is at `f`'s call pad or its prologue, just called (`Entry`:
the return address in x30, `z` bytes of stack free below SP), the thread's window at `E.fs`, with the handler stack `L` in it,
`hd` handlers armed by the program; `w` is what the program has asked of the kernel so far, `l` what the machine has.  `hc`: the run may go through
collections, each doing what `E.gc` says; of a process where that says nothing it is no condition. -/
theorem function_runs (hP : Placed P code base ent obj adr cch) {f z : Nat} {F : Fn} (hf : P.fn f = some F) {s : S} {R : End}
    {up : List (Option UInt64)} {ce : Option UInt64} {hd : Nat} {L : List Hfr} {w : List Ev} {l : List KEv} {K : Nat → Bool} (h : Runs E P f 0 z (start s up ce hd hd w) K R) {m : A}
    (hp : P.pad f = none ∧ m.pc.toNat = base + 4 * ent f ∨ m.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m) (hz : m.sp.toNat = E.lo + z) (htp : m.tp = tpOf E w) (hW : Win E.fs L m.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l)
    (hc : E.Gcs code base m l := by exact .none rfl) :
    GoesK E.kern code base m l (fun m' l' => @Fin (Loc.of F.n (hP.size f F hf)) E m L hd R m' ∧ Asked code base E.O R m' l') :=
  (enter_ok hP hf (runs_ok hc.ok hP h) hE hz htp hW hL (Nat.le_refl _) .none hp hlog).k hc.runs

/-- What the machine is, back from a function that has returned. -/
def Back (E : Env) (gs : List Nat) (L : List Hfr) (r : S) (Kr : Nat → Bool) (w' : List Ev) (m m' : A) (l' : List KEv) : Prop :=
      -- back at the return address
      m'.pc = E.gcw gs (m.reg 30) ∧ m'.sp = m.sp ∧
      -- the callee-saved registers, x30 with them
      (∀ q, q ∈ [19, 20, 21, 22, 23, 6, 7, 4, 5, 8, 27, 28, 29, 30] → m'.reg q = (E.machs gs m).reg q) ∧
      -- the result: VR, VA, VL and VN, and the heap
      (∀ v p, phys v = some p → 16 ≤ v → Kr v = false → m'.reg p = r.reg v) ∧
      (∀ x : UInt64, E.O x → m'.mem x.toNat = r.mem x.toNat) ∧
      -- the caller's stack
      (∀ x : Nat, m.sp.toNat ≤ x → x < E.hi → m'.mem x = (E.machs gs m).mem x) ∧
      -- the handlers armed before, and no other
      Win E.fs L m'.mem ∧
      -- what the kernel was asked
      LogOkA E.O w' l'

theorem Fin.back {n : Nat} {hn : n ≤ 256} {r : S} {hd : Nat} {L : List Hfr} {w' : List Ev} {l' : List KEv} {Kr : Nat → Bool} {gs : List Nat} {m m' : A}
    (h : @Fin (Loc.of n hn) E m L hd (.ret r Kr w' gs) m') (hL : L.length = hd + 1) (o : LogOkA E.O w' l') : Back E gs L r Kr w' m m' l' := by
  letI := Loc.of n hn
  obtain ⟨R, W⟩ := h
  refine ⟨R.pc.trans (machs_reg (by decide) gs m), R.sp.trans (machs_sp gs m), fun q hq => ?_, R.regs, R.heap, fun x x1 x2 => R.up x (by rw [machs_sp]; exact x1) x2, ?_, o⟩
  · by_cases h28 : q = 28
    · subst h28; exact R.r28
    · have : ∀ q ∈ [19, 20, 21, 22, 23, 6, 7, 4, 5, 8, 27, 28, 29, 30], q ≠ 28 → ∃ o ∈ (List.range 112), (o, q) ∈ saves := by decide
      obtain ⟨o, _, ho⟩ := this q hq h28
      exact R.saved _ ho
  · rwa [← hL, List.take_length] at W

/-- **A function returns.**  `gs`: the collections it went through, in which a word `w` of the caller's became `E.gcw gs w`; `E.machs gs m` is the caller's machine with its registers and stack so.  With none
they are `w` and `m`. -/
theorem function_returns (hP : Placed P code base ent obj adr cch) {f z : Nat} {F : Fn} (hf : P.fn f = some F) {s r : S}
    {up : List (Option UInt64)} {ce : Option UInt64} {hd : Nat} {L : List Hfr} {w w' : List Ev} {l : List KEv} {K Kr : Nat → Bool} {gs : List Nat} (h : Runs E P f 0 z (start s up ce hd hd w) K (.ret r Kr w' gs)) {m : A}
    (hp : P.pad f = none ∧ m.pc.toNat = base + 4 * ent f ∨ m.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m) (hz : m.sp.toNat = E.lo + z) (htp : m.tp = tpOf E w) (hW : Win E.fs L m.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l)
    (hc : E.Gcs code base m l := by exact .none rfl) :
    GoesK E.kern code base m l (fun m' l' =>
      -- back at the return address
      m'.pc = E.gcw gs (m.reg 30) ∧ m'.sp = m.sp ∧
      -- the callee-saved registers, x30 with them
      (∀ q, q ∈ [19, 20, 21, 22, 23, 6, 7, 4, 5, 8, 27, 28, 29, 30] → m'.reg q = (E.machs gs m).reg q) ∧
      -- the result: VR, VA, VL and VN, and the heap
      (∀ v p, phys v = some p → 16 ≤ v → Kr v = false → m'.reg p = r.reg v) ∧
      (∀ x : UInt64, E.O x → m'.mem x.toNat = r.mem x.toNat) ∧
      -- the caller's stack
      (∀ x : Nat, m.sp.toNat ≤ x → x < E.hi → m'.mem x = (E.machs gs m).mem x) ∧
      -- the handlers armed before, and no other
      Win E.fs L m'.mem ∧
      -- what the kernel was asked
      LogOkA E.O w' l') :=
  (function_runs hP hf h hp hE hz htp hW hL hlog hc).mono fun _ _ ⟨F, o⟩ => F.back hL o.1

/-- What `E.machs gs m` is, in the caller's own terms: its registers and its stack's words are what they have become. -/
theorem machs_caller (hg : E.GcOk base) {f z : Nat} {F : Fn} {hn : F.n ≤ 256} {K : Nat → Bool} {s : S} {up : List (Option UInt64)} {ce : Option UInt64} {m : A}
    (_ : @Entry (Loc.of F.n hn) E K s up ce m) (gs : List Nat) : (∀ q ∈ [19, 20, 21, 22, 23, 6, 7, 4, 5, 8, 27, 29, 30], (E.machs gs m).reg q = E.gcw gs (m.reg q)) ∧ (E.machs gs m).reg 28 = m.reg 28 :=
  ⟨fun q hq => machs_reg ((by decide : ∀ q ∈ [19, 20, 21, 22, 23, 6, 7, 4, 5, 8, 27, 29, 30], q ≠ 18 ∧ q ≠ 28 ∧ q ≠ 24 ∧ q ≠ 25) q hq) gs m, machs_28 gs m⟩

/-- **A function's longjmp lands** at the handler `L[d]` armed before it was called: at its address, with its SP and x29, T in VR's
register, that handler and the ones above it gone, and the stack from the caller's SP up as it was. -/
theorem function_throws (hP : Placed P code base ent obj adr cch) {f z : Nat} {F : Fn} (hf : P.fn f = some F) {s t : S}
    {up : List (Option UInt64)} {ce : Option UInt64} {hd d : Nat} {L : List Hfr} {w w' : List Ev} {l : List KEv} {K Kt KB : Nat → Bool} {B : Act} {gs : List Nat}
    (h : Runs E P f 0 z (start s up ce hd hd w) K (.thr d t Kt B KB w' gs)) {m : A}
    (hp : P.pad f = none ∧ m.pc.toNat = base + 4 * ent f ∨ m.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m) (hz : m.sp.toNat = E.lo + z) (htp : m.tp = tpOf E w) (hW : Win E.fs L m.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l)
    (hc : E.Gcs code base m l := by exact .none rfl) :
    GoesK E.kern code base m l (fun m' l' => (∃ g, L[d]? = some g ∧ m'.sp = g.sp ∧ m'.reg 29 = g.fp ∧ m'.pc = g.ip) ∧ m'.reg 0 = tW ∧ m'.reg 28 = m.reg 28 ∧
      (∀ v p, phys v = some p → 17 ≤ v → Kt v = false → m'.reg p = t.reg v) ∧
      (∀ x : UInt64, E.O x → m'.mem x.toNat = t.mem x.toNat) ∧
      (∀ x : Nat, m.sp.toNat ≤ x → x < E.hi → m'.mem x = (E.machs gs m).mem x) ∧ Win E.fs (L.take d) m'.mem ∧
      LogOkA E.O w' l') := by
  letI := Loc.of F.n (hP.size f F hf)
  refine (function_runs hP hf h hp hE hz htp hW hL hlog hc).mono fun m' l' ⟨⟨T, mt, _, A, hup⟩, o⟩ => ⟨T.fr, T.r0, (T.r28.trans (machs_28 gs m)), T.regs, T.heap, fun x x1 x2 => ?_, T.win, o.1⟩
  have t1 := A.fp; have t2 := A.geo
  have t1 : (mt.reg 29).toNat + Loc.L + 112 = (E.machs gs m).sp.toNat := t1
  rw [machs_sp] at t1
  rw [hup x (by omega) x2]; exact A.up x (by show (E.machs gs m).sp.toNat ≤ x; rw [machs_sp]; exact x1) x2

/-- **A function ends the process**: the machine comes to an `svc` with `exit_group` in x8 and the program's code in x0, the heap
as the program left it. -/
theorem function_exits (hP : Placed P code base ent obj adr cch) {f z : Nat} {F : Fn} (hf : P.fn f = some F) {s t : S}
    {up : List (Option UInt64)} {ce : Option UInt64} {hd : Nat} {L : List Hfr} {w w' : List Ev} {l : List KEv} {K : Nat → Bool} {x : UInt64}
    (h : Runs E P f 0 z (start s up ce hd hd w) K (.exit x t w')) {m : A}
    (hp : P.pad f = none ∧ m.pc.toNat = base + 4 * ent f ∨ m.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m) (hz : m.sp.toNat = E.lo + z) (htp : m.tp = tpOf E w) (hW : Win E.fs L m.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l)
    (hc : E.Gcs code base m l := by exact .none rfl) :
    GoesK E.kern code base m l (fun m' l' => fetch code base m'.pc.toNat = some wSvc ∧ m'.reg 8 = 94 ∧ m'.reg 0 = x ∧
      (∀ a : UInt64, E.O a → m'.mem a.toNat = t.mem a.toNat) ∧ LogOkA E.O w' l') :=
  (function_runs hP hf h hp hE hz htp hW hL hlog hc).mono fun _ _ ⟨⟨h8, h0, hm⟩, o⟩ => ⟨o.2.1 _ rfl, h8, h0, hm, o.1⟩

/-- **A function stops**: the machine comes to the word `i`, which the program says no run goes past, with the program's registers and heap. -/
theorem function_stops (hP : Placed P code base ent obj adr cch) {f z : Nat} {F : Fn} (hf : P.fn f = some F) {s t : S}
    {up : List (Option UInt64)} {ce : Option UInt64} {hd : Nat} {L : List Hfr} {w w' : List Ev} {l : List KEv} {K Kt : Nat → Bool} {i : UInt32}
    (h : Runs E P f 0 z (start s up ce hd hd w) K (.stop i t Kt w')) {m : A}
    (hp : P.pad f = none ∧ m.pc.toNat = base + 4 * ent f ∨ m.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m) (hz : m.sp.toNat = E.lo + z) (htp : m.tp = tpOf E w) (hW : Win E.fs L m.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l)
    (hc : E.Gcs code base m l := by exact .none rfl) :
    GoesK E.kern code base m l (fun m' l' => fetch code base m'.pc.toNat = some i ∧ (∀ v p, phys v = some p → Kt v = false → m'.reg p = t.reg v) ∧
      (∀ a : UInt64, E.O a → m'.mem a.toNat = t.mem a.toNat) ∧ LogOkA E.O w' l') :=
  (function_runs hP hf h hp hE hz htp hW hL hlog hc).mono fun _ _ ⟨⟨hr, hm⟩, o⟩ => ⟨o.2.1 _ rfl, hr, hm, o.1⟩

/-- **A function comes to the collector**: a GC check of its own or of a function it called found no room, and the machine is where x28 says. -/
theorem function_collects (hP : Placed P code base ent obj adr cch) {f z : Nat} {F : Fn} (hf : P.fn f = some F) {s t : S}
    {up : List (Option UInt64)} {ce : Option UInt64} {hd : Nat} {L : List Hfr} {w w' : List Ev} {l : List KEv} {K Kt : Nat → Bool} {gs : List Nat} {W : Bool → UInt64 → Prop}
    (h : Runs E P f 0 z (start s up ce hd hd w) K (.coll t Kt w' gs W)) {m : A}
    (hp : P.pad f = none ∧ m.pc.toNat = base + 4 * ent f ∨ m.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m) (hz : m.sp.toNat = E.lo + z) (htp : m.tp = tpOf E w) (hW : Win E.fs L m.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l)
    (hc : E.Gcs code base m l := by exact .none rfl) :
    GoesK E.kern code base m l (fun m' l' => AtColl E m t Kt w' gs W m' ∧ LogOkA E.O w' l') :=
  (function_runs hP hf h hp hE hz htp hW hL hlog hc).mono fun _ _ ⟨T, o⟩ => ⟨T, o.1⟩

/-- **A function switches away**, and something switches back to its stack, not to it but to a caller further out: the machine is as that switch
found it (`a`), and the stack from the caller's SP up is as it was. -/
theorem function_away (hP : Placed P code base ent obj adr cch) {f z : Nat} {F : Fn} (hf : P.fn f = some F) {s : S}
    {up : List (Option UInt64)} {ce : Option UInt64} {hd : Nat} {L : List Hfr} {w w' : List Ev} {l : List KEv} {K KB : Nat → Bool} {a : Ans} {M : Nat → UInt8} {B : Act} {gs : List Nat}
    (h : Runs E P f 0 z (start s up ce hd hd w) K (.away a M B KB w' gs)) {m : A}
    (hp : P.pad f = none ∧ m.pc.toNat = base + 4 * ent f ∨ m.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m) (hz : m.sp.toNat = E.lo + z) (htp : m.tp = tpOf E w) (hW : Win E.fs L m.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l)
    (hc : E.Gcs code base m l := by exact .none rfl) :
    GoesK E.kern code base m l (fun m' l' => m'.pc = a.pc ∧ m'.sp = a.sp ∧ (∀ r, r ≠ 18 → r ≠ 28 → m'.reg r = a.reg r) ∧ m'.reg 28 = m.reg 28 ∧
      (∀ x : UInt64, E.O x → m'.mem x.toNat = M x.toNat) ∧
      (∀ x : Nat, m.sp.toNat ≤ x → x < E.hi → m'.mem x = (E.machs gs m).mem x) ∧ Win E.fs L m'.mem ∧ LogOkA E.O w' l') := by
  letI := Loc.of F.n (hP.size f F hf)
  refine (function_runs hP hf h hp hE hz htp hW hL hlog hc).mono fun m' l' ⟨T, o⟩ => ?_
  have T : Away E (E.machs gs m) (L.take (hd + 1)) a M B KB m' := T
  rw [← hL, List.take_length] at T
  obtain ⟨mt, _, A, hup⟩ := T.own
  refine ⟨T.pc, T.sp, T.regs, (T.r28.trans (machs_28 gs m)), T.heap, fun x x1 x2 => ?_, T.win, o.1⟩
  have t1 := A.fp; have t2 := A.geo
  have t1 : (mt.reg 29).toNat + Loc.L + 112 = (E.machs gs m).sp.toNat := t1
  rw [machs_sp] at t1
  rw [hup x (by omega) x2]; exact A.up x (by show (E.machs gs m).sp.toNat ≤ x; rw [machs_sp]; exact x1) x2

end

end A64proof
