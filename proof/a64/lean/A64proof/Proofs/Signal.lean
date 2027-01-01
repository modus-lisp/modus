import A64proof.Proofs.Switch

/-!
# The signal handler installed

`trap #x0520`: four `rt_sigaction`, a stack from `mmap`, and `sigaltstack` when there is one.  What the kernel is given lies in 32 bytes below the pushed
pairs, and the log says what it is (`SetIs`).
-/
namespace A64proof
open Mvmproof

variable [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A} {code : List UInt32} {base : Nat}

/-- What lies in the 32 bytes at `a`. -/
def Four (M : Nat → UInt8) (a w0 w1 w2 w3 : UInt64) : Prop :=
  read64 M a = w0 ∧ read64 M (a + 8) = w1 ∧ read64 M (a + 16) = w2 ∧ read64 M (a + 24) = w3

/-- In the midst of it: `m` the machine at the trap, `n` with the pairs pushed, `M` the program's memory by now. -/
structure Mid (c : Ctx) (m n : A) (M0 M : Nat → UInt8) (w0 w1 w2 w3 : UInt64) (m1 : A) : Prop where
  regs : ∀ r, r ∉ [0, 1, 2, 3, 4, 5, 8, 16] → m1.reg r = m.reg r
  sp : m1.sp = m.sp - 64
  heap : ∀ x : UInt64, c.O x → m1.mem x.toNat = M x.toNat
  rest : ∀ x : Nat, (∀ y : UInt64, c.O y → y.toNat ≠ x) → ¬ (m.sp.toNat ≤ x + 64 ∧ x + 32 < m.sp.toNat) → m1.mem x = n.mem x
  four : Four m1.mem (m.sp - 64) w0 w1 w2 w3
  off : ∀ x : Nat, (∀ y : UInt64, c.O y → y.toNat ≠ x) → M x = M0 x

/-- Four words written. -/
theorem four_write {M : Nat → UInt8} {a w0 w1 w2 w3 : UInt64} (h : a.toNat + 32 ≤ 2 ^ 64) :
    Four (write64 (write64 (write64 (write64 M a w0) (a + 8) w1) (a + 16) w2) (a + 24) w3) a w0 w1 w2 w3 ∧
    ∀ x : Nat, x < a.toNat ∨ a.toNat + 32 ≤ x → write64 (write64 (write64 (write64 M a w0) (a + 8) w1) (a + 16) w2) (a + 24) w3 x = M x := by
  have a8 : (a + 8).toNat = a.toNat + 8 := by rw [toNat_add]; simp only [UInt64.reduceToNat]; omega
  have a16 : (a + 16).toNat = a.toNat + 16 := by rw [toNat_add]; simp only [UInt64.reduceToNat]; omega
  have a24 : (a + 24).toNat = a.toNat + 24 := by rw [toNat_add]; simp only [UInt64.reduceToNat]; omega
  refine ⟨⟨?_, ?_, ?_, read64_write64 ..⟩, fun x hx => ?_⟩
  · rw [rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · rw [rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · rw [rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · rw [wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega)]

theorem Four.congr {M M' : Nat → UInt8} {a w0 w1 w2 w3 : UInt64} (h : Four M a w0 w1 w2 w3) (ha : a.toNat + 32 ≤ 2 ^ 64)
    (e : ∀ x : Nat, a.toNat ≤ x → x < a.toNat + 32 → M' x = M x) : Four M' a w0 w1 w2 w3 := by
  have a8 : (a + 8).toNat = a.toNat + 8 := by rw [toNat_add]; simp only [UInt64.reduceToNat]; omega
  have a16 : (a + 16).toNat = a.toNat + 16 := by rw [toNat_add]; simp only [UInt64.reduceToNat]; omega
  have a24 : (a + 24).toNat = a.toNat + 24 := by rw [toNat_add]; simp only [UInt64.reduceToNat]; omega
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨(rd_congr (by omega) fun x _ _ => e x (by omega) (by omega)).trans h0, (rd_congr (by omega) fun x _ _ => e x (by omega) (by omega)).trans h1,
    (rd_congr (by omega) fun x _ _ => e x (by omega) (by omega)).trans h2, (rd_congr (by omega) fun x _ _ => e x (by omega) (by omega)).trans h3⟩

omit [Loc] in
theorem sp64 (h : 64 ≤ m.sp.toNat) : (m.sp - 64).toNat = m.sp.toNat - 64 := by
  rw [toNat_sub, show (64 : UInt64).toNat = 64 from rfl]; have := m.sp.toNat_lt; omega

/-- A call from the midst, and back: `m1` is at the `svc`, `R` the registers that were set for it. -/
theorem Mid.ask {n m0 m1 : A} {M0 M : Nat → UInt8} {w0 w1 w2 w3 : UInt64} {i : Nat} {t : List UInt32} {w : List Ev} {l : List KEv} {kc : KCall}
    (hA : ARep c K B m) (hz : c.lo + 64 ≤ m.sp.toNat) (H : Mid c m n M0 M w0 w1 w2 w3 m0) (r : ∀ r, r ∉ [0, 1, 2, 3, 4, 5, 8] → m1.reg r = m0.reg r)
    (hs : m1.sp = m0.sp) (hmm : m1.mem = m0.mem) (hn : nrOkA (m1.reg 8) = true) (hw : WrOk c.O (c.kern w.length)) (hlog : LogOkA c.O w l)
    (hev : EvOkA c.O (.call kc M) ⟨m1.kcall, m1.mem⟩) (hc : (wSvc :: t) <+: code.drop i) (hb : base + 4 * (i + 1) < 2 ^ 64) (hp : m1.pc.toNat = base + 4 * i) :
    GoesK c.kern code base m1 l (fun m' l' => m'.pc.toNat = base + 4 * (i + 1) ∧ m'.reg 0 = (c.kern w.length).ret ∧
      Mid c m n M0 ((c.kern w.length).put M) w0 w1 w2 w3 m' ∧ LogOkA c.O (.call kc M :: w) l') := by
  have g2 := hA.top; have g3 := hA.geo; have g1 := hA.fp; have g4 := hA.env.hi
  have n0 := sp64 (m := m) (by omega)
  refine (svc_goes hp hc hn).mono fun m2 l2 ⟨e2, el⟩ => ?_
  rw [hlog.length] at e2
  have mm : m2.mem = (c.kern w.length).put m0.mem := by rw [e2, ← hmm]; rfl
  have stay' : ∀ (N : Nat → UInt8) (x : Nat), (∀ y : UInt64, c.O y → y.toNat ≠ x) → (c.kern w.length).put N x = N x := fun N x hx => by
    unfold Ans.put
    cases h : (c.kern w.length).wr x with
    | none => rfl
    | some b => obtain ⟨y, hy, e⟩ := hw x (by rw [h]; exact nofun); exact absurd e (hx y hy)
  have stay : ∀ x : Nat, (∀ y : UInt64, c.O y → y.toNat ≠ x) → m2.mem x = m0.mem x := fun x hx => by rw [mm]; exact stay' _ x hx
  refine ⟨by rw [e2]; exact pc_next hp hb, by rw [e2]; simp [A.sysret, upd], ⟨fun q hq => ?_, by rw [e2]; exact hs.trans H.sp, fun x hx => ?_, fun x x1 x2 => ?_, ?_, fun x hx => (stay' _ x hx).trans (H.off x hx)⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [e2]; show upd m1.reg 0 _ q = _
    simp only [upd]; rw [if_neg hq.1, r q (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
    exact H.regs q (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · rw [mm]; unfold Ans.put; rw [H.heap x hx]
  · rw [stay x x1]; exact H.rest x x1 x2
  · refine H.four.congr (by omega) fun x x1 x2 => stay x fun y hy e => ?_
    have := hy.1; omega
  · rw [el]; exact ⟨hev, hlog⟩

/-! ## The words -/

theorem seg_sigSet : Seg sigSetT (fun m m' => 32 ≤ m.sp.toNat → m'.reg = upd m.reg 16 0x48000004 ∧ m'.sp = m.sp - 32 ∧
    m'.mem = write64 (write64 (write64 (write64 m.mem (m.sp - 32) (m.pc + 4 - 3512)) (m.sp - 32 + 8) 0x48000004) (m.sp - 32 + 16) 0) (m.sp - 32 + 24) 0) := by
  refine (seg_cons (i := .addsub true false 31 31 (.imm 32)) (by decide) <| seg_cons (i := .adr 16 (-3512)) (by decide) <| seg_cons (i := .str 16 31 0) (by decide) <|
    seg_cons (i := .movz 16 4 0) (by decide) <| seg_cons (i := .movk 16 0x4800 1) (by decide) <| seg_cons (i := .str 16 31 8) (by decide) <|
    seg_cons (i := .str 31 31 16) (by decide) <| seg_w (i := .str 31 31 24) (by decide)).mono fun m m' e hs => ?_
  rw [ex_subSpSp, ex_movz (by decide), ex_movk (by decide)] at e
  have e2 : m.pc + 4 + UInt64.ofInt (-3512) = m.pc + 4 - 3512 := by rw [show UInt64.ofInt (-3512) = -3512 by decide, ← UInt64.sub_eq_add_neg]
  have e3 : UInt64.ofNat ((UInt64.ofNat (4 * 2 ^ (16 * 0))).toNat - (UInt64.ofNat (4 * 2 ^ (16 * 0))).toNat / 2 ^ (16 * 1) % 65536 * 2 ^ (16 * 1) + 0x4800 * 2 ^ (16 * 1)) = 0x48000004 := by decide +kernel
  have e4 : m.sp - 32 + UInt64.ofNat 0 = m.sp - 32 := UInt64.add_zero _
  subst e
  refine ⟨funext fun r => ?_, rfl, ?_⟩
  · simp only [exec, A.put, A.mvsp, A.wz, upd, if_true, e3]
    split <;> simp_all [upd]
  · simp only [exec, A.put, A.mvsp, A.wz, A.rz, A.rs, upd, if_true, Nat.reduceEqDiff, if_false, e2, e3, e4]
    rfl

theorem mz (v : Nat) : UInt64.ofNat (v * 2 ^ (16 * 0)) = UInt64.ofNat v := by rw [Nat.mul_zero, Nat.pow_zero, Nat.mul_one]

theorem seg_sigAsk {n : Nat} (h : n < 65536) : Seg (sigAskT n) (fun m m' => m'.reg = upd (upd (upd (upd (upd m.reg 0 (UInt64.ofNat n)) 1 m.sp) 2 0) 3 8) 8 134 ∧
    m'.sp = m.sp ∧ m'.mem = m.mem) := by
  refine (seg_cons (dec_movz (d := 0) (i := n) (hw := 0) (by decide) h (by decide)) <| seg_cons (dec_addImm (d := 1) (n := 31) (i := 0) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_movz (d := 2) (i := 0) (hw := 0) (by decide) (by decide) (by decide)) <| seg_cons (dec_movz (d := 3) (i := 8) (hw := 0) (by decide) (by decide) (by decide)) <|
    seg_w (dec_movz (d := 8) (i := 134) (hw := 0) (by decide) (by decide) (by decide))).mono fun m m' e => ?_
  rw [ex_movz (by decide), ex_fromSp (by decide), ex_movz (by decide), ex_movz (by decide), ex_movz (by decide)] at e
  simp only [mz] at e
  subst e
  refine ⟨?_, rfl, rfl⟩
  show upd (upd (upd (upd (upd m.reg 0 _) 1 (m.sp + UInt64.ofNat 0)) 2 _) 3 _) 8 _ = _
  rw [show m.sp + UInt64.ofNat 0 = m.sp from UInt64.add_zero _]; rfl

def altMapMvs : List Mv := [.z 0 0, .z 1 0x10000, .z 2 3, .z 3 0x22, .cpl 4 0, .z 5 0, .z 8 222]

theorem seg_altMap : Seg altMapT (fun m m' => m'.reg = upd (upd (upd (upd (upd (upd (upd m.reg 0 0) 1 0x10000) 2 3) 3 0x22) 4 0xFFFFFFFFFFFFFFFF) 5 0) 8 222 ∧
    m'.sp = m.sp ∧ m'.mem = m.mem) := by
  refine (seg_cons (i := .movz 0 0 0) (by decide) <| seg_cons (i := .movz 1 1 1) (by decide) <| seg_cons (i := .movz 2 3 0) (by decide) <| seg_cons (i := .movz 3 0x22 0) (by decide) <|
    seg_cons (i := .movn 4 0 0) (by decide) <| seg_cons (i := .movz 5 0 0) (by decide) <| seg_w (i := .movz 8 222 0) (by decide)).mono fun m m' e => ?_
  rw [ex_movz (by decide), ex_movz (by decide), ex_movz (by decide), ex_movz (by decide), ex_movn (by decide), ex_movz (by decide), ex_movz (by decide)] at e
  have h1 : UInt64.ofNat (1 * 2 ^ (16 * 1)) = 0x10000 := by decide +kernel
  have h2 : UInt64.ofNat (2 ^ 64 - 1 - 0 * 2 ^ (16 * 0)) = 0xFFFFFFFFFFFFFFFF := by decide +kernel
  simp only [mz, h1, h2] at e
  subst e; exact ⟨rfl, rfl, rfl⟩

theorem seg_altSet : Seg altSetT (fun m m' => m'.reg = upd (upd (upd (upd m.reg 16 0x10000) 0 m.sp) 1 0) 8 132 ∧ m'.sp = m.sp ∧
    m'.mem = write64 (write64 (write64 m.mem m.sp (m.reg 0)) (m.sp + 8) 0) (m.sp + 16) 0x10000) := by
  refine (seg_cons (i := .str 0 31 0) (by decide) <| seg_cons (i := .str 31 31 8) (by decide) <| seg_cons (i := .movz 16 1 1) (by decide) <| seg_cons (i := .str 16 31 16) (by decide) <|
    seg_cons (i := .addsub false false 0 31 (.imm 0)) (by decide) <| seg_cons (i := .movz 1 0 0) (by decide) <| seg_w (i := .movz 8 132 0) (by decide)).mono fun m m' e => ?_
  rw [ex_movz (by decide), ex_fromSp (by decide), ex_movz (by decide), ex_movz (by decide)] at e
  have h1 : UInt64.ofNat (1 * 2 ^ (16 * 1)) = 0x10000 := by decide +kernel
  have e4 : ∀ x : UInt64, x + UInt64.ofNat 0 = x := UInt64.add_zero
  have e5 : ∀ x : UInt64, x + 0 = x := UInt64.add_zero
  simp only [mz, h1] at e
  subst e
  refine ⟨?_, rfl, ?_⟩
  · simp only [exec, A.put, e5]; rfl
  · simp only [exec, A.put, A.rz, A.rs, upd, if_true, Nat.reduceEqDiff, if_false, e4]; rfl

theorem seg_sigEnd : Seg sigEndT (fun m m' => m'.reg = upd m.reg 0 (m.reg 26) ∧ m'.sp = m.sp + 32 ∧ m'.mem = m.mem) := by
  refine (seg_cons (i := .addsub false false 31 31 (.imm 32)) (by decide) (seg_w (i := .logic .orr 0 31 (.reg 26)) (by decide))).mono fun m m' e => ?_
  rw [ex_addSpSp, ex_mvR (by decide)] at e
  subst e; exact ⟨rfl, rfl, rfl⟩

/-- `cmn x0, #4095; b.hs`: an address, or an error. -/
theorem seg_altTest : Seg [altTestT] (fun m m' => m' = m.next.setNZCV (addF (m.reg 0) 4095)) := by
  refine (seg_w (i := .addsub false true 31 0 (.imm 4095)) (by decide)).mono fun m m' e => ?_
  rw [e]; simp only [exec, Op2.val]; rfl

theorem cond_carry {m : A} {x y : UInt64} (h : m.fl = addF x y) : m.cond 2 = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  have : m.cond 2 = m.fl.2.2.1 := by simp [A.cond, A.fl]
  rw [this, h]; simp [addF, addWithCarry]

/-! ## The four -/

theorem sigsRun_len (κ : Nat → Ans) (h : UInt64) : ∀ (l : List Nat) (x : (Nat → UInt8) × List Ev), (sigsRun κ h l x).2.length = x.2.length + l.length
  | [], _ => rfl
  | n :: l, x => by
    show (sigsRun κ h l (askA κ x (sigCall n h))).2.length = _
    rw [sigsRun_len κ h l]; simp only [askA, List.length_cons]; omega

theorem asks_ok {n : A} {M0 : Nat → UInt8} {h : UInt64} (hA : ARep c K B m) (hz : c.lo + 64 ≤ m.sp.toNat) {rest : List UInt32} :
    ∀ (ns : List Nat) {i : Nat} {M : Nat → UInt8} {w : List Ev} {l : List KEv} {m1 : A}, (∀ n ∈ ns, n < 65536) → (∀ k, k < ns.length → WrOk c.O (c.kern (w.length + k))) →
      Mid c m n M0 M h 0x48000004 0 0 m1 → LogOkA c.O w l → sigAsksT ns rest <+: code.drop i → base + 4 * (i + 6 * ns.length) < 2 ^ 64 → m1.pc.toNat = base + 4 * i →
      GoesK c.kern code base m1 l (fun m' l' => m'.pc.toNat = base + 4 * (i + 6 * ns.length) ∧
        Mid c m n M0 (sigsRun c.kern h ns (M, w)).1 h 0x48000004 0 0 m' ∧ LogOkA c.O (sigsRun c.kern h ns (M, w)).2 l')
  | [], i, M, w, l, m1, _, _, H, hlog, _, _, hp => .here ⟨hp, H, hlog⟩
  | k :: ns, i, M, w, l, m1, hn, hw, H, hlog, hc, hb, hp => by
    simp only [List.length_cons] at hb hw ⊢
    have hc : sigAskT k ++ (wSvc :: sigAsksT ns rest) <+: code.drop i := hc
    have p1 := prefix_right hc
    refine ((seg_sigAsk (hn k List.mem_cons_self)).reach hp (by show base + 4 * (i + 5) < _; omega) ((List.prefix_append _ _).trans hc)).goesK fun m2 hp2 ⟨e1, e2, e3⟩ => ?_
    change _ = base + 4 * (i + 5) at hp2
    have s0 : m2.reg 1 = m.sp - 64 := by rw [e1]; exact H.sp
    refine (Mid.ask (kc := sigCall k h) hA hz H (fun r hr => ?_) e2 e3 (by rw [e1]; show nrOkA 134 = true; decide) (hw 0 (by omega)) hlog (.inr ⟨.inl ?_, fun x hx => ?_⟩) p1 (by show base + 4 * (i + 5 + 1) < _; omega) hp2).bind
      fun m3 l3 ⟨hp3, _, H3, hl3⟩ => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [e1]; simp [upd, hr]
    · refine ⟨rfl, by show m2.reg 8 = _; rw [e1]; rfl, by show m2.reg 0 = _; rw [e1]; rfl, by show m2.reg 2 = _; rw [e1]; rfl, by show m2.reg 3 = _; rw [e1]; rfl, ?_⟩
      show read64 m2.mem (m2.reg 1) = h ∧ read64 m2.mem (m2.reg 1 + 8) = _ ∧ read64 m2.mem (m2.reg 1 + 16) = _ ∧ read64 m2.mem (m2.reg 1 + 24) = _
      rw [s0, e3]; exact H.four
    · show m2.mem _ = _; rw [e3]; exact H.heap x hx
    · refine (asks_ok hA hz ns (fun n h => hn n (List.mem_cons_of_mem _ h)) (fun j hj => ?_) H3 hl3 (i := i + 6) (prefix_right (t := [wSvc]) p1) (by omega) hp3).mono fun m4 l4 ⟨a, b, d⟩ =>
        ⟨by rw [a]; omega, b, d⟩
      have := hw (j + 1) (by omega)
      rwa [show w.length + (j + 1) = (Ev.call (sigCall k h) M :: w).length + j by simp only [List.length_cons]; omega] at this

/-! ## All of it -/

theorem sigStub_len : sigStub.length = 877 := by decide +kernel

open Classical in
/-- What the kernel did in all these calls, as one answer. -/
noncomputable def allAns (O : UInt64 → Prop) (M : Nat → UInt8) : Ans := { ret := 0, wr := fun x => if ∃ y, O y ∧ y.toNat = x then some (M x) else none }

omit [Loc] in
theorem allAns_in {O : UInt64 → Prop} {M N : Nat → UInt8} {x : UInt64} (h : O x) : (allAns O M).put N x.toNat = M x.toNat := by
  unfold Ans.put allAns; simp only; rw [if_pos ⟨x, h, rfl⟩]; rfl
omit [Loc] in
theorem allAns_out {O : UInt64 → Prop} {M N : Nat → UInt8} {x : Nat} (h : ∀ y : UInt64, O y → y.toNat ≠ x) : (allAns O M).put N x = N x := by
  unfold Ans.put allAns; simp only; rw [if_neg fun ⟨y, a, b⟩ => h y a b]; rfl
omit [Loc] in
theorem allAns_wr {O : UInt64 → Prop} {M : Nat → UInt8} : WrOk O (allAns O M) := fun x h => by
  unfold allAns at h; simp only at h
  by_cases hh : ∃ y, O y ∧ y.toNat = x
  · exact hh
  · rw [if_neg hh] at h; exact absurd rfl h

/-- From the midst to the end: `add sp,sp,#32; mov x0,x26`, and the pops. -/
theorem Mid.back {X : List Nat} {n m1 : A} {M : Nat → UInt8} {w0 w1 w2 w3 : UInt64} {i j : Nat} {w : List Ev} {f : Nat → Option UInt64}
    (hA : ARep c K B m) (hz : c.lo + 64 ≤ m.sp.toNat) (F : Front X m n) (H : Mid c m n B.s.mem M w0 w1 w2 w3 m1)
    (hc : sigEndT ++ restT <+: code.drop i) (hj : j = i + 4) (hb : base + 4 * j < 2 ^ 64) (hp : m1.pc.toNat = base + 4 * i) (hf : f = fun _ => none) :
    Reach code base j m1 (fun m' => ARep c (kSig K) { B with s := ⟨fun v => if v = 0 ∨ v = 16 then B.s.reg 19 else B.s.reg v, none, none, M⟩, w := w, fp := f } m') := by
  subst hj hf
  have g2 := hA.top; have g3 := hA.geo; have g1 := hA.fp; have g4 := hA.env.hi
  have n0 := sp64 (m := m) (by omega); have n1 := sp32 (m := m) (by omega)
  refine ((seg_sigEnd.seq seg_rest).reach hp (by show base + 4 * (i + 4) < _; omega) hc).mono fun m7 ⟨m6, ⟨a1, a2, a3⟩, h7⟩ => ?_
  have nO : ∀ x : Nat, c.lo ≤ x → x < c.hi → ∀ y : UInt64, c.O y → y.toNat ≠ x := fun x h1 h2 y hy => by have := hy.1; omega
  have hA0 : ARep c K B { m with mem := fun x => if m.sp.toNat ≤ x + 64 ∧ x + 32 < m.sp.toNat then m6.mem x else m.mem x } :=
    hA.scratch fun x hx => by show (if _ then _ else _) = _; rw [if_neg (by omega)]
  let mv : A := { m6 with mem := (allAns c.O n.mem).put m6.mem }
  have oth : ∀ x : Nat, ¬ (m.sp.toNat ≤ x + 64 ∧ x + 32 < m.sp.toNat) → mv.mem x = n.mem x := fun x hx => by
    show (allAns c.O n.mem).put m6.mem x = _
    by_cases h : ∃ y, c.O y ∧ y.toNat = x
    · obtain ⟨y, h1, rfl⟩ := h; exact allAns_in h1
    · have h : ∀ y : UInt64, c.O y → y.toNat ≠ x := fun y a b => h ⟨y, a, b⟩
      rw [allAns_out h, a3]; exact H.rest x h hx
  have rf : ∀ y : UInt64, m.sp.toNat ≤ y.toNat + 32 → y.toNat + 8 ≤ m.sp.toNat → read64 mv.mem y = read64 n.mem y := fun y y1 y2 =>
    rd_congr (by have := m.sp.toNat_lt; omega) fun x h1 h2 => oth x (by omega)
  have a8 : (m.sp - 32 + 8).toNat = m.sp.toNat - 24 := by rw [toNat_add, n1]; simp only [UInt64.reduceToNat]; omega
  have a16 : (m.sp - 32 + 16).toNat = m.sp.toNat - 16 := by rw [toNat_add, n1]; simp only [UInt64.reduceToNat]; omega
  have sp6 : m6.sp = m.sp - 32 := by
    rw [a2, H.sp]; apply UInt64.toNat_inj.mp; rw [toNat_add, n0, n1]; simp only [UInt64.reduceToNat]; omega
  have F0 : Front [0, 1, 2, 3, 4, 5, 8, 16] { m with mem := fun x => if m.sp.toNat ≤ x + 64 ∧ x + 32 < m.sp.toNat then m6.mem x else m.mem x } mv := by
    refine ⟨fun r hr => ?_, sp6, fun x hx => ?_, ?_, ?_, ?_⟩
    · show m6.reg r = m.reg r
      rw [a1, ← H.regs r hr]; simp only [List.mem_cons, not_or] at hr; simp only [upd]; rw [if_neg hr.1]
    · show mv.mem x = if _ then _ else _
      split
      · rename_i h; exact allAns_out (nO x (by omega) (by omega))
      · rename_i h; exact (oth x h).trans (F.mem x hx)
    · exact (rf _ (by rw [n1]; omega) (by rw [n1]; omega)).trans F.x4
    · exact (rf (m.sp - 32 + 8) (by omega) (by omega)).trans F.x5
    · exact (rf (m.sp - 32 + 16) (by omega) (by omega)).trans F.x8
  refine ARep.log ((sys_back (s' := ⟨fun v => if v = 0 ∨ v = 16 then B.s.reg 19 else B.s.reg v, none, none, M⟩) (a := allAns c.O m6.mem) (K' := kSig K) hA0
    (by show c.lo + 32 ≤ m.sp.toNat; omega) F0 (by decide) allAns_wr (m3 := m6) (fun _ _ => rfl) rfl ?_ h7 rfl rfl ?_ (fun v hv hk => ?_) (fun v hv v0 v16 hk' => ?_)).fpv _) _
  · funext x
    by_cases h : ∃ y, c.O y ∧ y.toNat = x
    · obtain ⟨y, h1, rfl⟩ := h; exact (allAns_in h1).symm
    · have h : ∀ y : UInt64, c.O y → y.toNat ≠ x := fun y a b => h ⟨y, a, b⟩
      rw [allAns_out h]; exact (allAns_out h).symm
  · funext x
    show M x = _
    by_cases h : ∃ y, c.O y ∧ y.toNat = x
    · obtain ⟨y, h1, rfl⟩ := h; rw [allAns_in h1, a3]; exact (H.heap y h1).symm
    · have h : ∀ y : UInt64, c.O y → y.toNat ≠ x := fun y a b => h ⟨y, a, b⟩
      rw [allAns_out h]; exact H.off x h
  · unfold kSig at hk; rw [if_pos hv] at hk
    show m6.reg 0 = if v = 0 ∨ v = 16 then _ else _
    rw [if_pos hv, a1, ← hA.regs 19 (by decide) hk]
    show m1.reg 26 = m.reg 26
    exact H.regs 26 (by decide)
  · unfold kSig at hk'; rw [if_neg (by omega)] at hk'
    split at hk'
    · cases hk'
    refine ⟨hk', by show (if v = 0 ∨ v = 16 then _ else _) = _; rw [if_neg (by omega)], fun p hp => ?_⟩
    have := phys_cases hp
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-- Its words, without the handler's. -/
theorem sig_parts {i : Nat} (h : sigT <+: code.drop i) : saveT <+: code.drop i ∧ (∃ r, (0x1400036E :: r) <+: code.drop (i + 2)) ∧ sigTailT <+: code.drop (i + 880) := by
  have hl := sigStub_len
  unfold sigT at h
  generalize sigStub = t at h hl
  have h1 := prefix_right h
  have h2 := prefix_right (t := t) (prefix_right (t := [0x1400036E]) h1)
  rw [hl] at h2
  exact ⟨(List.prefix_append _ _).trans h, ⟨_, h1⟩, h2⟩

theorem pre_at {t e : List UInt32} {i k : Nat} (n : Nat) (h : (t ++ e) <+: code.drop i) (hn : t.length = n) (hk : i + n = k) : e <+: code.drop k := by
  subst hn hk; exact prefix_right h

/-- `Seg.reach`, the place after it by number. -/
theorem reach_at {t : List UInt32} {R : A → A → Prop} {i k : Nat} {m : A} (n : Nat) (h : Seg t R) (hn : t.length = n) (hk : i + n = k) (hp : m.pc.toNat = base + 4 * i)
    (hb : base + 4 * k < 2 ^ 64) (hc : t <+: code.drop i) : Reach code base k m (R m) := by
  subst hn hk; exact h.reach hp hb hc

theorem signals_ok {i j : Nat} {h : UInt64} {l : List KEv} (hA : ARep c K B m) (hz : c.lo + 64 ≤ m.sp.toNat) (hw : ∀ k, k < 6 → WrOk c.O (c.kern (B.w.length + k)))
    (hh : h = UInt64.ofNat (base + 4 * (i + sigEntry))) (hlog : LogOkA c.O B.w l) (hI : HasAt code i sigT j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    GoesK c.kern code base m l (fun m' l' => m'.pc.toNat = base + 4 * j ∧ ARep c (kSig K) (signalsA B c.kern h) m' ∧ LogOkA c.O (signalsA B c.kern h).w l') := by
  obtain ⟨hj, hI⟩ := hI
  have hl : sigT.length = 934 := by
    show (saveT ++ (_ :: (sigStub ++ sigTailT))).length = _
    simp only [List.length_append, List.length_cons, sigStub_len]; rfl
  rw [hl] at hj; clear hl; subst hj
  have g2 := hA.top; have g3 := hA.geo; have g1 := hA.fp; have g4 := hA.env.hi
  have n0 := sp64 (m := m) (by omega); have n1 := sp32 (m := m) (by omega)
  obtain ⟨q0, ⟨_, q1⟩, q2⟩ := sig_parts hI
  clear hI
  have q4 : sigAsksT sigNrs (altMapT ++ (wSvc :: (altTestT :: (0x54000122 :: (altSetT ++ (wSvc :: (sigEndT ++ restT))))))) <+: code.drop (i + 888) := pre_at 8 (t := sigSetT) q2 rfl (by omega)
  have q5 : altMapT ++ (wSvc :: (altTestT :: (0x54000122 :: (altSetT ++ (wSvc :: (sigEndT ++ restT)))))) <+: code.drop (i + 912) :=
    pre_at (i := i + 906) 6 (t := sigAskT 4 ++ [wSvc]) (pre_at (i := i + 900) 6 (t := sigAskT 8 ++ [wSvc]) (pre_at (i := i + 894) 6 (t := sigAskT 7 ++ [wSvc])
      (pre_at (i := i + 888) 6 (t := sigAskT 11 ++ [wSvc]) q4 rfl (by omega)) rfl (by omega)) rfl (by omega)) rfl (by omega)
  have q6 := pre_at (k := i + 919) 7 q5 rfl (by omega)
  have q7 := pre_at (k := i + 920) 1 (t := [wSvc]) q6 rfl (by omega)
  have q8 := pre_at (k := i + 921) 1 (t := [altTestT]) q7 rfl (by omega)
  have q9 : altSetT ++ (wSvc :: (sigEndT ++ restT)) <+: code.drop (i + 922) := pre_at 1 (t := [0x54000122]) q8 rfl (by omega)
  have q10 := pre_at (k := i + 929) 7 q9 rfl (by omega)
  have q11 := pre_at (k := i + 930) 1 (t := [wSvc]) q10 rfl (by omega)
  -- (`omega` runs out of depth on two bounds with large constants)
  have low : ∀ k, k ≤ 934 → base + 4 * (i + k) < 2 ^ 64 := fun k hk => by omega
  have hb' : base + 4 * (i + 934) < 2 ^ 64 := hb
  clear hb
  -- the pairs, and over the handler
  refine (reach_at (k := i + 2) 2 seg_save rfl rfl hp (low 2 (by decide)) q0).goesK fun n hpn hn => ?_
  have F := hn (by omega)
  refine (reach_bI (j := i + 880) (off := 878) (by decide) hpn q1 (by omega) (low 880 (by decide))).goesK fun m2 hp2 e2 => ?_
  have s2 := same_pc e2
  -- the structure
  refine (reach_at (k := i + 888) 8 seg_sigSet rfl (by omega) hp2 (low 888 (by decide)) ((List.prefix_append sigSetT _).trans q2)).goesK fun m3 hp3 h3 => ?_
  have ss : n.sp - 32 = m.sp - 64 := by
    rw [F.sp]; apply UInt64.toNat_inj.mp; rw [toNat_sub, n1, n0]; simp only [UInt64.reduceToNat]; omega
  obtain ⟨b1, b2, b3⟩ := h3 (by rw [s2.2.1, F.sp, n1]; omega)
  have ph : m2.pc + 4 - 3512 = h := by
    rw [hh]; apply UInt64.toNat_inj.mp
    rw [toNat_sub, toNat_add, hp2, UInt64.toNat_ofNat']; unfold sigEntry; simp only [UInt64.reduceToNat]; omega
  rw [s2.2.1, s2.2.2, ph, ss] at b3
  rw [s2.2.1, ss] at b2
  obtain ⟨w1, w2⟩ := four_write (M := n.mem) (a := m.sp - 64) (w0 := h) (w1 := 0x48000004) (w2 := 0) (w3 := 0) (by omega)
  rw [← b3] at w1 w2
  have H3 : Mid c m n B.s.mem B.s.mem h 0x48000004 0 0 m3 := by
    refine ⟨fun r hr => ?_, b2, fun x hx => ?_, fun x _ hx => w2 x (by omega), w1, fun _ _ => rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [b1, s2.1]; simp only [upd]; rw [if_neg hr.2.2.2.2.2.2.2]; exact F.regs r (by simp)
    · have := hx.1
      rw [w2 _ (by omega), F.mem _ (by omega)]; exact hA.heap x hx
  -- the four calls
  refine (asks_ok hA hz sigNrs (by decide) (fun k hk => hw k (by have : sigNrs.length = 4 := rfl; omega)) H3 hlog q4 (low 912 (by decide)) hp3).bind
    fun m4 l4 ⟨hp4, H4, hl4⟩ => ?_
  replace hp4 : m4.pc.toNat = base + 4 * (i + 912) := by have : sigNrs.length = 4 := rfl; omega
  have len : (sigsRun c.kern h sigNrs (B.s.mem, B.w)).2.length = B.w.length + 4 := sigsRun_len ..
  unfold signalsA; dsimp only
  generalize sigsRun c.kern h sigNrs (B.s.mem, B.w) = x at H4 hl4 len ⊢
  obtain ⟨M, w⟩ := x
  change w.length = _ at len
  -- the stack
  refine (reach_at (k := i + 919) 7 seg_altMap rfl (by omega) hp4 (low 919 (by decide)) ((List.prefix_append _ _).trans q5)).goesK fun m5 hp5 ⟨c1, c2, c3⟩ => ?_
  refine (Mid.ask (kc := altMapCall) hA hz H4 (fun r hr => ?_) c2 c3 (by rw [c1]; show nrOkA 222 = true; decide) (by rw [len]; exact hw 4 (by decide)) hl4
    (.inl ⟨?_, fun k _ => ?_, fun x hx => by show m5.mem _ = _; rw [c3]; exact H4.heap x hx⟩) q6 (low 920 (by decide)) hp5).bind fun m6 l6 ⟨hp6, r6, H6, hl6⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [c1]; simp [upd, hr]
  · show m5.reg 8 = remap 9; rw [c1]; show (222 : UInt64) = remap 9; decide +kernel
  · unfold argOf; show (match k with | 0 => m5.reg 0 | 1 => m5.reg 1 | 2 => m5.reg 2 | 3 => m5.reg 3 | 4 => m5.reg 4 | _ => m5.reg 5) = _
    rw [c1]; match k with | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl
  refine (reach_at (k := i + 921) 1 seg_altTest rfl (by omega) hp6 (low 921 (by decide)) ((List.prefix_append [_] _).trans q7)).goesK fun m7 hp7 e7 => ?_
  have cc : m7.cond 2 = decide (2 ^ 64 ≤ (c.kern w.length).ret.toNat + 4095) := by
    rw [cond_carry (x := m6.reg 0) (y := 4095) (by rw [e7]; rfl), r6]; rfl
  have H7 : ∀ m8 : A, SameM m7 m8 → Mid c m n B.s.mem ((c.kern w.length).put M) h 0x48000004 0 0 m8 := fun m8 s => by
    have r : m8.reg = m6.reg := s.1.trans (by rw [e7]; rfl)
    have p : m8.sp = m6.sp := s.2.1.trans (by rw [e7]; rfl)
    have q : m8.mem = m6.mem := s.2.2.trans (by rw [e7]; rfl)
    exact ⟨by rw [r]; exact H6.regs, by rw [p]; exact H6.sp, by rw [q]; exact H6.heap, by rw [q]; exact H6.rest, by rw [q]; exact H6.four, H6.off⟩
  unfold altRun
  simp only
  by_cases hr : (c.kern w.length).ret.toNat + 4095 < 2 ^ 64
  · rw [if_pos hr]
    refine (reach_bcond (j := i + 922) (cc := 2) (off := 9) (by decide) hp7 q8 (by rw [cc, decide_eq_false (by omega)]; rfl) (low _ (by decide))).goesK fun m8 hp8 e8 => ?_
    have H8 := H7 m8 (same_pc e8)
    have r8 : m8.reg 0 = (c.kern w.length).ret := by rw [(same_pc e8).1, e7]; exact r6
    refine (reach_at (k := i + 929) 7 seg_altSet rfl (by omega) hp8 (low 929 (by decide)) ((List.prefix_append _ _).trans q9)).goesK fun m9 hp9 h9 => ?_
    obtain ⟨d1, d2, d3⟩ := h9
    rw [H8.sp, r8] at d3
    have a8 : (m.sp - 64 + 8).toNat = m.sp.toNat - 56 := by rw [toNat_add, n0]; simp only [UInt64.reduceToNat]; omega
    have a16 : (m.sp - 64 + 16).toNat = m.sp.toNat - 48 := by rw [toNat_add, n0]; simp only [UInt64.reduceToNat]; omega
    have a24 : (m.sp - 64 + 24).toNat = m.sp.toNat - 40 := by rw [toNat_add, n0]; simp only [UInt64.reduceToNat]; omega
    have out : ∀ x : Nat, ¬ (m.sp.toNat ≤ x + 64 ∧ x + 32 < m.sp.toNat) → m9.mem x = m8.mem x := fun x hx => by
      rw [d3, wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega)]
    have H9 : Mid c m n B.s.mem ((c.kern w.length).put M) (c.kern w.length).ret 0 0x10000 0 m9 := by
      refine ⟨fun r hr => ?_, d2.trans H8.sp, fun x hx => ?_, fun x x1 x2 => (out x x2).trans (H8.rest x x1 x2), ⟨?_, ?_, ?_, ?_⟩, H8.off⟩
      · rw [← H8.regs r hr]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [d1]; simp [upd, hr]
      · have := hx.1; rw [out _ (by omega)]; exact H8.heap x hx
      · rw [d3, rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
      · rw [d3, rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
      · rw [d3, read64_write64]
      · rw [d3, rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega)]
        exact H8.four.2.2.2
    refine (Mid.ask (kc := altCall (c.kern w.length).ret) hA hz H9 (fun _ _ => rfl) rfl rfl (by rw [d1]; show nrOkA 132 = true; decide)
      (by show WrOk c.O (c.kern (w.length + 1)); rw [len]; exact hw 5 (by decide)) hl6
      (.inr ⟨.inr ⟨rfl, by show m9.reg 8 = _; rw [d1]; rfl, by show m9.reg 1 = _; rw [d1]; rfl, ?_⟩, H9.heap⟩) q10 (low 930 (by decide)) hp9).bind
      fun m10 l10 ⟨hp10, _, H10, hl10⟩ => ?_
    · have : m9.reg 0 = m.sp - 64 := by rw [d1]; exact H8.sp
      show read64 m9.mem (m9.reg 0) = _ ∧ read64 m9.mem (m9.reg 0 + 8) = _ ∧ read64 m9.mem (m9.reg 0 + 16) = _
      rw [this]; exact ⟨H9.four.1, H9.four.2.1, H9.four.2.2.1⟩
    exact (Mid.back hA hz F H10 q11 rfl hb' hp10 rfl).goesK fun m' hp' h => .here ⟨hp', h, hl10⟩
  · rw [if_neg hr]
    refine (reach_bcond (j := i + 930) (cc := 2) (off := 9) (by decide) hp7 q8 (by rw [cc, decide_eq_true (by omega)]; rfl) (low _ (by decide))).goesK fun m8 hp8 e8 => ?_
    exact (Mid.back hA hz F (H7 m8 (same_pc e8)) q11 rfl hb' hp8 rfl).goesK fun m' hp' h => .here ⟨hp', h, hl6⟩

end A64proof
