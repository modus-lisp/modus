import A64proof.Proofs.Page
import A64proof.Proofs.Jump

/-!
# Threads, and context switches

`setTp_ok`, `clone_ok`: the thread's window moved, and a thread made, as the thread that asks sees them.  `save_ok`: the way in of a
`save-ctx`.  `leave_ok`: a `restore-ctx`, to where the machine is when something switches back to this stack (`Away`); `back_ok`: from there
through the second half of the `save-ctx` that the switch went to.
-/
namespace A64proof
open Mvmproof

variable [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A} {code : List UInt32} {base : Nat}

/-! ## Memory -/

omit [Loc] in
theorem w64_out {M : Nat → UInt8} {a w x : UInt64} (h : ∀ i : Nat, i < 8 → a + i.toUInt64 ≠ x) : write64 M a w x.toNat = M x.toNat := by
  unfold write64; rw [if_neg]
  rintro ⟨h1, -⟩
  rw [UInt64.ofNat_toNat] at h1
  exact h _ h1 (by show a + UInt64.ofNat (x - a).toNat = x; rw [UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel])

omit [Loc] in
theorem w64_congr {M N : Nat → UInt8} {a w : UInt64} {x : Nat} (h : M x = N x) : write64 M a w x = write64 N a w x := by
  unfold write64; split
  · rfl
  · exact h

omit [Loc] in
theorem ctxMem_congr {M N : Nat → UInt8} {a s b x v i : UInt64} {y : Nat} (h : M y = N y) : ctxMem M a s b x v i y = ctxMem N a s b x v i y :=
  w64_congr (w64_congr (w64_congr (w64_congr (w64_congr h))))

omit [Loc] in
theorem ctxMem_out {E : Env} {M : Nat → UInt8} {a s b x v i y : UInt64} (ha : E.area a) (hy : ¬ E.O y) : ctxMem M a s b x v i y.toNat = M y.toNat := by
  have n : ∀ o ∈ [0, 8, 0x10, 0x18, 0x28], ∀ i : Nat, i < 8 → a + o + i.toUInt64 ≠ y := fun o ho i hi e => hy (e ▸ ha o ho i hi)
  unfold ctxMem
  rw [w64_out (n 0x28 (by decide)), w64_out (n 0x18 (by decide)), w64_out (n 0x10 (by decide)), w64_out (n 8 (by decide)),
    w64_out (fun i hi => by have := n 0 (by decide) i hi; rwa [UInt64.add_zero] at this)]

/-- A spilled vreg, when the stack from SP up is as it was. -/
theorem vget_up (hA : ARep c K B m) {v : Nat} (hv : okReg v) (hp : phys v = none) (r29 : m'.reg 29 = m.reg 29)
    (hi : ∀ x : UInt64, m.sp.toNat ≤ x.toNat → x.toNat < c.hi → m'.mem x.toNat = m.mem x.toNat) : vget m' v = vget m v := by
  have g3 := hA.geo; have g1 := hA.fp; have g2 := hA.top; have g4 := hA.env.hi; have g5 := Loc.lo
  have hv' := phys_none hv hp
  have := vslot_nat hA.big hv'
  unfold vget; rw [hp]; simp only
  rw [vslot_eq r29]
  refine rd_congr (by omega) fun x x1 x2 => ?_
  have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
  have := hi (UInt64.ofNat x) (by omega) (by omega)
  rwa [e] at this

/-- The free bytes of the stack are nobody's. -/
theorem ARep.scratch (hA : ARep c K B m) {M : Nat → UInt8} (h : ∀ x : Nat, x < c.lo ∨ m.sp.toNat ≤ x → M x = m.mem x) : ARep c K B { m with mem := M } := by
  have g3 := hA.geo; have g1 := hA.fp; have g2 := hA.top
  refine hA.finish (s' := B.s) (fun v hv hk => ?_) (flagsOk_keep rfl rfl rfl hA.flags) (fun _ _ => rfl) rfl
    (fun x hx => (h _ (by have := hx.1; omega)).trans (hA.heap x hx)) (fun x x1 _ _ => h _ (.inr x1))
    (fun x hx => h _ (by have := hA.env.apart x (hA.env.fixT hx); omega))
  rw [← hA.regs v hv hk]
  cases hp : phys v with
  | some p => unfold vget; rw [hp]
  | none => exact vget_up hA hv hp rfl fun x x1 _ => h _ (.inr x1)

/-! ## The window -/

theorem seg_setTpFront : Seg setTpFrontT (fun m m' => 32 ≤ m.sp.toNat → Front [0] m m' ∧ m'.reg 0 = sarW (m.reg 0) 1) := by
  refine (seg_save.seq (seg_w (dec_asr (d := 0) (n := 0) (k := 1) (by decide) (by decide) (by decide)))).mono fun m m' ⟨m1, h1, e⟩ hs => ?_
  have F := h1 hs
  rw [ex_asr (by decide)] at e
  refine ⟨F.trans (Y := [0]) ⟨fun r hr => ?_, by rw [e]; rfl⟩ (by rw [e]; rfl) (fun _ h => nomatch h) (fun _ h => h), by rw [e]; simp [A.put, upd, A.rz, F.regs 0 (by simp)]⟩
  simp only [List.mem_singleton] at hr; rw [e]; simp [A.put, upd, hr]

/-- An answer that says nothing. -/
def noAns : Ans := { ret := 0, wr := fun _ => none }
omit [Loc] in
theorem noAns_put (M : Nat → UInt8) : noAns.put M = M := rfl

theorem setTp_ok {i j : Nat} {l : List KEv} (hA : ARep c K B m) (hz : c.lo + 32 ≤ m.sp.toNat) (h0 : K 0 = false) (hlog : LogOkA c.O B.w l)
    (hI : HasAt code i setTpT j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    GoesK c.kern code base m l (fun m' l' => m'.pc.toNat = base + 4 * j ∧ ARep c (kRes K) (tpdA B) m' ∧ LogOkA c.O (tpdA B).w l') := by
  obtain ⟨p0, p1, hj, hb1⟩ := hI.split hb
  refine (seg_setTpFront.reach hp hb1 p0).goesK fun m1 hp1 h => ?_
  obtain ⟨F, r0⟩ := h (by omega)
  have e : m.reg 0 = B.s.reg 0 := hA.regs 0 (by decide) h0
  refine (tp_goes hp1 p1).bind fun m2 l2 ⟨e2, el⟩ => ?_
  have p2 := prefix_right (t := [wTp]) p1
  have hl : (wTp :: ([eMovz 0 0 0] ++ restT)).length = 4 := rfl
  rw [hl] at hj
  refine (((seg_w (dec_movz (d := 0) (i := 0) (hw := 0) (by decide) (by decide) (by decide))).seq seg_rest).reach (i := i + setTpFrontT.length + 1)
    (by rw [e2]; exact pc_next hp1 (by omega)) (by show base + 4 * (_ + 3) < _; omega) p2).goesK fun m4 hp4 ⟨m3, e3, h4⟩ => .here ?_
  rw [ex_movz (by decide)] at e3
  refine ⟨by rw [hp4]; show base + 4 * (_ + 3) = _; omega, ?_, ?_⟩
  · refine ARep.log ((sys_back (s' := (tpdA B).s) (a := noAns) (K' := kRes K) hA hz F (by decide) (fun x hx => absurd rfl hx) (m3 := m3) (fun r hr => ?_) ?_ ?_ h4 rfl rfl rfl
      (fun v hv _ => ?_) (fun v hv v0 v16 hk' => ?_)).fpv _) _
    · rw [e3, e2]; simp [A.put, A.tpset, upd, hr]
    · rw [e3, e2]; rfl
    · rw [e3, e2]; rfl
    · rw [e3]; show _ = (if v = 0 ∨ v = 16 then _ else _); rw [if_pos hv]; simp [A.put, upd]
    · unfold kRes at hk'; rw [if_neg (by omega)] at hk'
      refine ⟨hk', by show (if v = 0 ∨ v = 16 then _ else _) = _; rw [if_neg (by omega)], fun p hp => .inl ?_⟩
      have := phys_cases hp
      simp only [List.mem_singleton]; omega
  · rw [el, r0, e]; exact ⟨.inl ⟨by show (0x100000002 : UInt64) = remap 0x100000002; decide +kernel, fun _ _ => rfl, fun x hx => F.heap hA hz x hx⟩, hlog⟩

/-! ## `clone` -/

theorem seg_save2 : Seg save2T (fun m m' => 32 ≤ m.sp.toNat → m'.reg = m.reg ∧ m'.sp = m.sp - 32 ∧
    (∀ x : Nat, x + 32 < m.sp.toNat ∨ m.sp.toNat ≤ x → m'.mem x = m.mem x) ∧ read64 m'.mem (m.sp - 32) = m.reg 1 ∧ read64 m'.mem (m.sp - 32 + 8) = m.reg 2 ∧
    read64 m'.mem (m.sp - 32 + 16) = m.reg 3 ∧ read64 m'.mem (m.sp - 32 + 16 + 8) = m.reg 9) := by
  refine (seg_cons (i := .stpPre 1 2 31 (-32)) (by decide) (seg_w (i := .stp 3 9 31 16) (by decide))).mono fun m m' h hs => ?_
  have e : m.sp + UInt64.ofInt (-32) = m.sp - 32 := by rw [show UInt64.ofInt (-32) = -32 by decide, UInt64.sub_eq_add_neg]
  have h : m' = { m with pc := m.pc + 4 + 4, sp := m.sp - 32, mem := write64 (write64 (write64 (write64 m.mem (m.sp - 32) (m.reg 1)) (m.sp - 32 + 8) (m.reg 2)) (m.sp - 32 + 16) (m.reg 3)) (m.sp - 32 + 16 + 8) (m.reg 9) } := by
    rw [h, ← e]; rfl
  have n0 := sp32 hs
  have hl := m.sp.toNat_lt
  have a8 : (m.sp - 32 + 8).toNat = m.sp.toNat - 24 := by rw [toNat_add, n0]; simp only [UInt64.reduceToNat]; omega
  have a16 : (m.sp - 32 + 16).toNat = m.sp.toNat - 16 := by rw [toNat_add, n0]; simp only [UInt64.reduceToNat]; omega
  have a24 : (m.sp - 32 + 16 + 8).toNat = m.sp.toNat - 8 := by rw [toNat_add, a16]; simp only [UInt64.reduceToNat]; omega
  subst h
  refine ⟨rfl, rfl, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · show write64 _ _ _ x = _
    rw [wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega)]
  · show read64 (write64 _ _ _) _ = _
    rw [rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · show read64 (write64 _ _ _) _ = _
    rw [rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · show read64 (write64 _ _ _) _ = _
    rw [rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · show read64 (write64 _ _ _) _ = _
    rw [read64_write64]

theorem seg_cloneNr : Seg cloneNrT (fun m m' => m'.reg = upd (upd m.reg 0 cloneFl) 8 220 ∧ m'.sp = m.sp ∧ m'.mem = m.mem) := by
  refine (seg_cons (i := .movz 0 0xF00 0) (by decide) <| seg_cons (i := .movk 0 0x35 1) (by decide) <| seg_w (i := .movz 8 220 0) (by decide)).mono fun m m' h => ?_
  rw [ex_movz (by decide), ex_movk (by decide), ex_movz (by decide)] at h
  have e : UInt64.ofNat ((UInt64.ofNat (0xF00 * 2 ^ (16 * 0))).toNat - (UInt64.ofNat (0xF00 * 2 ^ (16 * 0))).toNat / 2 ^ (16 * 1) % 65536 * 2 ^ (16 * 1) + 0x35 * 2 ^ (16 * 1)) = cloneFl := by decide +kernel
  have e8 : UInt64.ofNat (220 * 2 ^ (16 * 0)) = 220 := by decide +kernel
  subst h
  refine ⟨funext fun r => ?_, rfl, rfl⟩
  rw [e8]; simp only [A.put, upd, if_true, e]
  split
  · rfl
  · split <;> rfl

theorem seg_cloneBack : Seg cloneBackT (fun m m' => m'.reg = upd (upd (upd (upd (upd m.reg 0 (m.reg 0 + m.reg 0)) 3 (read64 m.mem (m.sp + 16))) 9 (read64 m.mem (m.sp + 16 + 8))) 1 (read64 m.mem m.sp)) 2 (read64 m.mem (m.sp + 8)) ∧
    m'.sp = m.sp + 32 ∧ m'.mem = m.mem) := by
  refine (seg_cons (i := .lsl 0 0 1) (by decide) (seg_cons (i := .ldp 3 9 31 16) (by decide) (seg_w (i := .ldpPost 1 2 31 32) (by decide)))).mono fun m m' h => ?_
  rw [ex_lsl (by decide)] at h
  subst h
  refine ⟨?_, rfl, rfl⟩
  rw [← dbl]; rfl

theorem clone_ok {i j : Nat} {l : List KEv} (hA : ARep c K B m) (hz : c.lo + 64 ≤ m.sp.toNat) (hu : ∀ v, v < 3 → K v = false)
    (h1 : sarW (B.s.reg 1) 1 ≠ 0) (hr : (c.kern B.w.length).ret ≠ 0) (hw : WrOk c.O (c.kern B.w.length)) (hlog : LogOkA c.O B.w l)
    (hI : HasAt code i cloneT j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    GoesK c.kern code base m l (fun m' l' => m'.pc.toNat = base + 4 * j ∧ ARep c (kRes K) (clonedA B (c.kern B.w.length)) m' ∧
      LogOkA c.O (clonedA B (c.kern B.w.length)).w l') := by
  obtain ⟨hj, hI⟩ := hI
  change j = i + 34 at hj; subst hj
  have a : ∀ v, v < 3 → m.reg v = B.s.reg v := fun v hv => by
    rw [← hA.regs v (by unfold okReg; omega) (hu v hv)]
    have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  have g1 := hA.fp; have g2 := hA.top; have g3 := hA.geo; have g4 := hA.env.hi
  have n0 := sp32 (m := m) (by omega)
  -- to the `svc`
  have p0 : cloneFrontT <+: code.drop i := (List.prefix_append _ _).trans hI
  refine ((seg_save.seq (seg_save2.seq ((seg_mvs cloneMvs (by decide)).seq seg_cloneNr))).reach hp (by show base + 4 * (i + 12) < _; omega) p0).goesK
    fun m1 hp1 ⟨n1, f1, n2, f2, n3, ⟨b1, b2, b3⟩, d1, d2, d3⟩ => ?_
  change _ = base + 4 * (i + 12) at hp1
  have F := f1 (by omega)
  have q1 : n1.reg = m.reg := funext fun r => F.regs r (by simp)
  have nn : (n1.sp - 32).toNat = m.sp.toNat - 64 := by rw [sp32 (by rw [F.sp, n0]; omega), F.sp, n0]; omega
  obtain ⟨c1, c2, c3, x1, x2, x3, x9⟩ := f2 (by rw [F.sp, n0]; omega)
  rw [q1] at x1 x2 x3 x9 c1
  have mm1 : m1.mem = n2.mem := d3.trans b3
  have sp1 : m1.sp = n1.sp - 32 := d2.trans (b2.trans c2)
  have rr : m1.reg = upd (upd (evs cloneMvs m.reg) 0 cloneFl) 8 220 := by rw [d1, b1, c1]
  have kc : m1.kcall = ⟨220, cloneFl, sarW (m.reg 1) 1, sarW (m.reg 2) 1, UInt64.ofNat 0, sarW (m.reg 2) 1, m.reg 5⟩ := by unfold A.kcall; rw [rr]; rfl
  have p1 : (wSvc :: (0xF100001F :: (0x540000A0 :: (cloneBackT ++ (0x1400000E :: (cloneChildT ++ restT)))))) <+: code.drop (i + 12) := prefix_right (t := cloneFrontT) hI
  have p2 := prefix_right (t := [wSvc]) p1
  have p3 := prefix_right (t := [0xF100001F]) p2
  have p4 := prefix_right (t := [0x540000A0]) p3
  have p5 := prefix_right (t := cloneBackT) p4
  have p6 := prefix_right (t := cloneChildT) (prefix_right (t := [0x1400000E]) p5)
  refine (clone_goes hp1 p1 ⟨by rw [rr]; rfl, by rw [show m1.reg 1 = sarW (m.reg 1) 1 by rw [rr]; rfl, a 1 (by decide)]; exact h1, by rw [hlog.length]; exact hr⟩).bind fun m2 l2 ⟨e2, el⟩ => ?_
  rw [hlog.length] at e2
  -- not the child
  refine ((seg_w (i := .addsub true true 31 0 (.imm 0)) (by decide)).reach (i := i + 12 + 1) (by rw [e2]; exact pc_next hp1 (by omega)) (by simp only [List.length_singleton]; omega) ((List.prefix_append [_] _).trans p2)).goesK fun m3 hp3 e3 => ?_
  have e3 : m3 = m2.next.setNZCV (subF (m2.reg 0) 0) := e3.trans (ex_cmpI (by decide))
  have r0 : m2.reg 0 = (c.kern B.w.length).ret := by rw [e2]; simp [A.sysret, upd]
  refine (reach_bcond (j := i + 15) (cc := 0) (off := 5) (by decide) hp3 p3 (by
    have : m3.cond 0 = (m2.reg 0 == 0) := cond_0 (by rw [e3]; rfl)
    rw [this, r0, if_neg (fun h => hr (eq_of_beq h))]; rfl) (by omega)).goesK fun m4 hp4 e4 => ?_
  have s4 := same_pc e4
  refine (seg_cloneBack.reach (i := i + 15) hp4 (by show base + 4 * (i + 15 + 3) < _; omega) ((List.prefix_append _ _).trans p4)).goesK fun m5 hp5 ⟨t1, t2, t3⟩ => ?_
  change _ = base + 4 * (i + 18) at hp5
  refine (reach_bI (j := i + 32) (off := 14) (by decide) hp5 p5 (by omega) (by omega)).goesK fun m6 hp6 e6 => ?_
  have s6 := same_pc e6
  refine (seg_rest.reach (i := i + 32) hp6 (by show base + 4 * (i + 32 + 2) < _; omega) p6).goesK fun m7 hp7 h7 => .here ?_
  -- what is where
  have r3 : m4.reg = upd m1.reg 0 (c.kern B.w.length).ret := by rw [s4.1, e3, e2]; rfl
  have sp4 : m4.sp = n1.sp - 32 := by rw [s4.2.1, e3, e2]; exact sp1
  have mm4 : m4.mem = (c.kern B.w.length).put m1.mem := by rw [s4.2.2, e3, e2]; rfl
  have stk : ∀ x : Nat, c.lo ≤ x → x < c.hi → m4.mem x = m1.mem x := fun x h1 h2 => by
    have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
    have := hw.out (M := m1.mem) (x := UInt64.ofNat x) fun h => by have := h.1; omega
    rw [e] at this; rw [mm4]; exact this
  have rd : ∀ y w : UInt64, m.sp.toNat ≤ y.toNat + 64 → y.toNat + 40 ≤ m.sp.toNat → read64 n2.mem y = w → read64 m4.mem y = w := fun y w y1 y2 h => by
    rw [← h, ← mm1]; exact rd_congr (by omega) fun x h1 h2 => stk x (by omega) (by omega)
  have a8 : (n1.sp - 32 + 8).toNat = m.sp.toNat - 56 := by rw [toNat_add, nn]; simp only [UInt64.reduceToNat]; omega
  have a16 : (n1.sp - 32 + 16).toNat = m.sp.toNat - 48 := by rw [toNat_add, nn]; simp only [UInt64.reduceToNat]; omega
  have a24 : (n1.sp - 32 + 16 + 8).toNat = m.sp.toNat - 40 := by rw [toNat_add, a16]; simp only [UInt64.reduceToNat]; omega
  rw [sp4, rd _ _ (by omega) (by omega) x1, rd _ _ (by omega) (by omega) x2, rd _ _ (by omega) (by omega) x3, rd _ _ (by omega) (by omega) x9] at t1
  -- the second pushed pairs are under the first
  have hA0 : ARep c K B { m with mem := fun x => if m.sp.toNat ≤ x + 64 ∧ x + 32 < m.sp.toNat then m1.mem x else m.mem x } :=
    hA.scratch fun x hx => by show (if _ then _ else _) = _; rw [if_neg (by omega)]
  have out : ∀ x : Nat, ¬ (m.sp.toNat ≤ x + 64 ∧ x + 32 < m.sp.toNat) → m1.mem x = n1.mem x := fun x hx => by
    rw [mm1]; exact c3 x (by rw [F.sp, n0]; omega)
  let mv : A := { m1 with reg := upd (upd (upd (upd m1.reg 1 (m.reg 1)) 2 (m.reg 2)) 3 (m.reg 3)) 9 (m.reg 9), sp := m.sp - 32 }
  have a8' : (m.sp - 32 + 8).toNat = m.sp.toNat - 24 := by rw [toNat_add, n0]; simp only [UInt64.reduceToNat]; omega
  have a16' : (m.sp - 32 + 16).toNat = m.sp.toNat - 16 := by rw [toNat_add, n0]; simp only [UInt64.reduceToNat]; omega
  have rf : ∀ y : UInt64, m.sp.toNat ≤ y.toNat + 32 → y.toNat + 16 ≤ m.sp.toNat → read64 m1.mem y = read64 n1.mem y := fun y y1 y2 =>
    rd_congr (by have := m.sp.toNat_lt; omega) fun x h1 h2 => out x (by omega)
  have F0 : Front [0, 4, 5, 8] { m with mem := fun x => if m.sp.toNat ≤ x + 64 ∧ x + 32 < m.sp.toNat then m1.mem x else m.mem x } mv := by
    refine ⟨fun r hr => ?_, rfl, fun x hx => ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      show upd (upd (upd (upd m1.reg 1 (m.reg 1)) 2 (m.reg 2)) 3 (m.reg 3)) 9 (m.reg 9) r = m.reg r
      unfold upd
      split
      · rename_i h; rw [h]
      split
      · rename_i h; rw [h]
      split
      · rename_i h; rw [h]
      split
      · rename_i h; rw [h]
      rw [rr]; simp only [upd]; rw [if_neg hr.2.2.2, if_neg hr.1]
      exact evs_other _ _ _ (by simp only [cloneMvs, List.map_cons, List.map_nil, Mv.dst, List.mem_cons, List.not_mem_nil, or_false]; omega)
    · show m1.mem x = if m.sp.toNat ≤ x + 64 ∧ x + 32 < m.sp.toNat then m1.mem x else m.mem x
      split
      · rfl
      · rename_i h; exact (out x h).trans (F.mem x hx)
    · show read64 m1.mem _ = _; rw [rf _ (by rw [n0]; omega) (by rw [n0]; omega)]; exact F.x4
    · show read64 m1.mem (m.sp - 32 + 8) = _; rw [rf _ (by omega) (by omega)]; exact F.x5
    · show read64 m1.mem (m.sp - 32 + 16) = _; rw [rf _ (by omega) (by omega)]; exact F.x8
  refine ⟨by rw [hp7]; rfl, ?_, ?_⟩
  · refine ARep.log ((sys_back (s' := (clonedA B (c.kern B.w.length)).s) (a := c.kern B.w.length) (K' := kRes K) hA0 (by show c.lo + 32 ≤ m.sp.toNat; omega) F0 (by decide) hw (m3 := m6)
      (fun r hr => ?_) ?_ ?_ h7 rfl rfl rfl (fun v hv _ => ?_) (fun v hv v0 v16 hk' => ?_)).fpv _) _
    · rw [s6.1, t1, r3]
      show _ = upd (upd (upd (upd m1.reg 1 (m.reg 1)) 2 (m.reg 2)) 3 (m.reg 3)) 9 (m.reg 9) r
      simp only [upd]
      by_cases h1 : r = 1
      · subst h1; rfl
      by_cases h2 : r = 2
      · subst h2; rfl
      by_cases h3 : r = 3
      · subst h3; rfl
      by_cases h9 : r = 9
      · subst h9; rfl
      simp only [h1, h2, h3, h9, hr, if_false]
    · rw [s6.2.1, t2, sp4]; show n1.sp - 32 + 32 = m.sp - 32; rw [UInt64.sub_add_cancel]; exact F.sp
    · rw [s6.2.2, t3, mm4]
    · rw [s6.1, t1, r3]; show _ = (if v = 0 ∨ v = 16 then _ else _); rw [if_pos hv]; simp [upd]
    · unfold kRes at hk'; rw [if_neg (by omega)] at hk'
      refine ⟨hk', by show (if v = 0 ∨ v = 16 then _ else _) = _; rw [if_neg (by omega)], fun p hp => ?_⟩
      have := phys_cases hp
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · rw [el, kc, a 1 (by decide), a 2 (by decide)]
    refine ⟨.inl ⟨by show (220 : UInt64) = remap 56; decide +kernel, fun k hk => ?_, fun x hx => ?_⟩, hlog⟩
    · have hk : k < 5 := by rw [show arity (remap (cloneCall B.s.reg).nr) = 5 from by show arity (remap 56) = 5; decide +kernel] at hk; exact hk
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 4, _ => rfl
      | 3, _ => exact numE.1
    · show m1.mem x.toNat = _
      have := hx.1
      rw [out _ (by omega), F.mem _ (by omega)]; exact hA.heap x hx

/-! ## `save-ctx` -/

theorem okCtx.phys {q : Nat} (h : okCtx q) : ∃ p, phys q = some p ∧ dreg q = p ∧ p < 27 ∧ p ≠ 16 ∧ p ≠ 17 ∧ p ≠ 18 := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h.2
  exact ⟨p, hp, by unfold dreg; rw [hp]; rfl, by have := phys_cases hp; omega⟩

theorem seg_ctxHead {p : Nat} (h : p < 31) (h17 : p ≠ 17) : Seg (ctxHeadT p) (fun m m' => m'.reg = upd (upd m.reg 17 (m.pc + 36)) 0 0 ∧ m'.sp = m.sp ∧
    m'.mem = ctxMem m.mem (m.reg p) m.sp (m.reg 29) (m.reg 27) (m.reg 19) (m.pc + 36)) := by
  refine (seg_cons (dec_addImm (d := 17) (n := 31) (i := 0) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_str (t := 17) (n := p) (off := 0) (by decide) (by omega) (by decide) (by decide)) <|
    seg_cons (dec_str (t := 29) (n := p) (off := 8) (by decide) (by omega) (by decide) (by decide)) <|
    seg_cons (dec_str (t := 27) (n := p) (off := 0x10) (by decide) (by omega) (by decide) (by decide)) <|
    seg_cons (dec_str (t := 19) (n := p) (off := 0x18) (by decide) (by omega) (by decide) (by decide)) <|
    seg_cons (i := .adr 17 16) (by decide) <|
    seg_cons (dec_str (t := 17) (n := p) (off := 0x28) (by decide) (by omega) (by decide) (by decide)) <|
    seg_w (dec_movz (d := 0) (i := 0) (hw := 0) (by decide) (by decide) (by decide))).mono fun m m' e => ?_
  rw [ex_fromSp (by decide), ex_str (by decide) h, ex_str (by decide) h, ex_str (by decide) h, ex_str (by decide) h, ex_str (by decide) h, ex_movz (by decide)] at e
  have pc : m.pc + 4 + 4 + 4 + 4 + 4 + UInt64.ofInt 16 = m.pc + 36 := by simp only [UInt64.add_assoc]; rfl
  have z : ∀ x : UInt64, x + UInt64.ofNat 0 = x := UInt64.add_zero
  subst e
  refine ⟨?_, rfl, ?_⟩
  · funext r
    show upd (upd (upd m.reg 17 _) 17 (m.pc + 4 + 4 + 4 + 4 + 4 + UInt64.ofInt 16)) 0 (UInt64.ofNat (0 * 2 ^ (16 * 0))) r = _
    rw [pc]; simp only [upd]
    split
    · rfl
    · split <;> rfl
  · unfold ctxMem
    simp only [A.put, A.next, exec, A.wz, upd, h17, if_false, if_true, Nat.reduceEqDiff, z, pc]
    rfl

theorem seg_ctxDst {q p : Nat} (hp : dreg q = p) (h : p < 31) : Seg (ctxDstT q) (fun m m' => m'.reg = upd m.reg p (m.reg 0) ∧ m'.sp = m.sp ∧ m'.mem = m.mem) := by
  unfold ctxDstT; rw [hp]
  split
  · rename_i h0; subst h0
    refine seg_nil.mono fun m m' e => ?_
    subst e; exact ⟨funext fun r => by simp only [upd]; split <;> simp [*], rfl, rfl⟩
  · refine (seg_w (dec_orrReg (d := p) (n := 31) (m := 0) (by omega) (by decide) (by decide))).mono fun m m' e => ?_
    rw [ex_mvR h] at e; subst e; exact ⟨rfl, rfl, rfl⟩

/-- Vregs in registers of their own. -/
theorem phys_ne {v q p p' : Nat} (hq : phys q = some p) (hv : phys v = some p') (h : v ≠ q) (h0 : v ≠ 0) (h16 : v ≠ 16) : p' ≠ p ∧ p' ≠ 0 := by
  have := phys_cases hq; have := phys_cases hv; omega

theorem save_ok {q i j : Nat} {sp bp cx ip : UInt64} (hA : ARep c K B m) (hq : okCtx q) (kq : K q = false) (k4 : K 4 = false) (hc : B.cenv = some cx)
    (ha : c.toEnv.area (B.s.reg q)) (hip : ip.toNat = base + 4 * (i + ctxBack)) (hsp : sp = m.sp) (hbp : bp = m.reg 29)
    (hI : HasAt code i (saveCtxT q) j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    Reach code base j m (ARep c (kCtx q K) (savedA B q (ctxMem B.s.mem (B.s.reg q) sp bp cx (B.s.reg 4) ip))) := by
  obtain ⟨p, pq, dq, p27, p16, p17, p18⟩ := hq.phys
  obtain ⟨hj, hI⟩ := hI
  have hl : (saveCtxT q).length = 10 + (ctxDstT q).length := by unfold saveCtxT ctxHeadT; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hl] at hj; subst hj
  have hI : ctxHeadT p ++ (eB26 2 :: (eMovz 0 2 0 :: ctxDstT q)) <+: code.drop i := by unfold saveCtxT at hI; rwa [dq] at hI
  have p1 : (eB26 2 :: (eMovz 0 2 0 :: ctxDstT q)) <+: code.drop (i + 8) := prefix_right (t := ctxHeadT p) hI
  have p2 := prefix_right (t := [eMovz 0 2 0]) (prefix_right (t := [eB26 2]) p1)
  subst hsp hbp
  refine ((seg_ctxHead (by omega) p17).reach hp (by show base + 4 * (i + 8) < _; omega) ((List.prefix_append _ _).trans hI)).trans fun m1 hp1 ⟨a1, a2, a3⟩ => ?_
  change _ = base + 4 * (i + 8) at hp1
  refine (reach_bI (j := i + 10) (off := 2) (dec_b26 (by decide) (by decide)) hp1 p1 (by omega) (by omega)).trans fun m2 hp2 e2 => ?_
  have s2 := same_pc e2
  have := (seg_ctxDst dq (by omega)).reach (i := i + 10) hp2 (by omega) p2
  rw [Nat.add_assoc] at this
  refine this.mono fun m3 ⟨b1, b2, b3⟩ => ?_
  have vq : m.reg p = B.s.reg q := by rw [← hA.regs q hq.1 kq]; unfold vget; rw [pq]
  have v4 : m.reg 19 = B.s.reg 4 := hA.regs 4 (by decide) k4
  have eip : m.pc + 36 = ip := u64_eq (by rw [toNat_add, hip, hp]; show (_ + 36) % _ = _; unfold ctxBack; omega)
  rw [vq, hA.cenv cx hc, v4, eip] at a3
  have M3 : m3.mem = ctxMem m.mem (B.s.reg q) m.sp (m.reg 29) cx (B.s.reg 4) ip := by rw [b3, s2.2.2, a3]
  have r0 : m2.reg 0 = 0 := by rw [s2.1, a1]; simp [upd]
  rw [r0, s2.1, a1] at b1
  have rr : ∀ r, r ≠ 0 → r ≠ p → r ≠ 17 → m3.reg r = m.reg r := fun r h1 h2 h3 => by rw [b1]; simp [upd, h1, h2, h3]
  have g1 := hA.fp; have g2 := hA.top; have g3 := hA.geo; have g5 := hA.low
  have up : ∀ x : UInt64, m.sp.toNat ≤ x.toNat → x.toNat < c.hi → m3.mem x.toNat = m.mem x.toNat := fun x x1 x2 => by
    rw [M3]; exact ctxMem_out ha fun h => by have := h.1; omega
  refine hA.finish (fun v hv hk => ?_) (flagsOk_none _ rfl rfl) (fun r hr => rr r (by omega) (by omega) (by omega)) (b2.trans (s2.2.1.trans a2))
    (fun x hx => by rw [M3]; exact ctxMem_congr (hA.heap x hx)) (fun x x1 x2 _ => up x x1 x2) (fun x hx => by rw [M3]; exact ctxMem_out ha fun h => h.2 (hA.env.fixT hx))
  show vget m3 v = if v = 0 ∨ v = 16 ∨ v = q then 0 else B.s.reg v
  unfold kCtx at hk
  split
  · rename_i h
    have : phys v = some 0 ∨ phys v = some p := by rcases h with rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr pq
    unfold vget
    rcases this with h | h <;> rw [h, b1] <;> simp [upd]
  · rename_i h
    rw [if_neg h] at hk
    rw [← hA.regs v hv hk]
    cases hpv : phys v with
    | some p' =>
      have := phys_ne pq hpv (by omega) (by omega) (by omega)
      unfold vget; rw [hpv]; exact rr p' this.2 this.1 (phys_ok hpv).2.2.1
    | none => exact vget_up hA hv hpv (rr 29 (by decide) (by omega) (by decide)) up

/-! ## Away, and back -/

/-- The machine when something switched back to this stack, as the answer `a` says: the program's memory is `M`, and the stack is as the activation `B`
left it. -/
structure Away (E : Env) (e : A) (L : List Hfr) (a : Ans) (M : Nat → UInt8) (B : Act) (KB : Nat → Bool) (m : A) : Prop where
  pc : m.pc = a.pc
  sp : m.sp = a.sp
  regs : ∀ r, r ≠ 18 → r ≠ 28 → m.reg r = a.reg r
  r18 : m.reg 18 = 0x10000000
  r28 : m.reg 28 = e.reg 28
  heap : ∀ x : UInt64, E.O x → m.mem x.toNat = M x.toNat
  cfg : ∀ x : UInt64, Cfg x → m.mem x.toNat = E.g x.toNat
  win : Win E.fs L m.mem
  own : ∃ mt w, ARep ⟨E, e, w⟩ KB B mt ∧ ∀ x, mt.sp.toNat ≤ x → x < E.hi → m.mem x = mt.mem x

theorem seg_leave {p : Nat} (h : p < 31) : Seg (leaveLdT p ++ unlockT) (fun m m' => m'.reg 17 = read64 m.mem (m.reg p + 0x28) ∧ m'.reg 19 = read64 m.mem (m.reg p + 0x18) ∧
    m'.reg 29 = read64 m.mem (m.reg p + 8) ∧ m'.reg 27 = read64 m.mem (m.reg p + 0x10) ∧ m'.sp = read64 m.mem (m.reg p) ∧ m'.mem = write64 m.mem lockA 0 ∧
    m'.reg 18 = m.reg 18 ∧ m'.reg 28 = m.reg 28) := by
  refine (seg_cons (dec_orrReg (d := 16) (n := 31) (m := p) (by decide) (by decide) (by omega)) <|
    seg_cons (dec_ldr (t := 17) (n := 16) (off := 0x28) (by decide) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_ldr (t := 19) (n := 16) (off := 0x18) (by decide) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_ldr (t := 29) (n := 16) (off := 8) (by decide) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_ldr (t := 27) (n := 16) (off := 0x10) (by decide) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_ldr (t := 0) (n := 16) (off := 0) (by decide) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_addImm (d := 31) (n := 0) (i := 0) (by decide) (by decide) (by decide)) <|
    seg_cons (i := .dmb) (by decide) <| seg_cons (i := .movz 0 0xFC0 0) (by decide) <| seg_cons (i := .movk 0 0x1000 1) (by decide) <|
    seg_cons (i := .str 31 0 0) (by decide) <| seg_w (i := .dmb) (by decide)).mono fun m m' e => ?_
  rw [ex_mvR (by decide), ex_ldr (by decide) (by decide), ex_ldr (by decide) (by decide), ex_ldr (by decide) (by decide), ex_ldr (by decide) (by decide), ex_ldr (by decide) (by decide),
    ex_addSp (by decide), ex_movz (by decide), ex_movk (by decide)] at e
  have ek : UInt64.ofNat ((UInt64.ofNat (0xFC0 * 2 ^ (16 * 0))).toNat - (UInt64.ofNat (0xFC0 * 2 ^ (16 * 0))).toNat / 2 ^ (16 * 1) % 65536 * 2 ^ (16 * 1) + 0x1000 * 2 ^ (16 * 1)) = lockA := by decide +kernel
  have z : ∀ x : UInt64, x + UInt64.ofNat 0 = x := UInt64.add_zero
  subst e
  simp only [exec, A.put, A.mvsp, A.rz, A.rs, upd, if_true, if_false, Nat.reduceEqDiff, z, ek, if_neg (show ¬ p = 31 by omega)]
  exact ⟨rfl, rfl, rfl, rfl, trivial, trivial, trivial, trivial⟩

theorem fetch_prev {t : List UInt32} {w : UInt32} {i : Nat} {m : A} (hp : m.pc.toNat = base + 4 * (i + t.length)) (hl : t.getLast? = some w) (h0 : t ≠ [])
    (hc : t <+: code.drop i) (hw : w ≠ wLit17 := by decide) : fetch code base (m.pc.toNat - 4) ≠ some wLit17 := by
  have hn := List.length_pos_iff.mpr h0
  obtain ⟨r, hr⟩ := hc
  have e : code[i + (t.length - 1)]? = some w := by
    rw [← List.getElem?_drop, ← hr, List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?]; exact hl
  unfold fetch
  rw [if_pos (by omega), show (m.pc.toNat - 4 - base) / 4 = i + (t.length - 1) by omega, e]
  exact fun h => hw (Option.some.inj h)

theorem leave_ok {q i j : Nat} {L : List Hfr} {l : List KEv} (hA : ARep c K B m) (hW : Win c.fs L c.w) (ht : m.tp = tpOf c.toEnv B.w) (hq : okCtx q) (kq : K q = false)
    (ha : c.toEnv.area (B.s.reg q)) (hL : ∀ i : Nat, i < 8 → c.O (lockA + i.toUInt64)) (hw : WrOk c.O (c.kern B.w.length)) (hlog : LogOkA c.O B.w l)
    (hI : HasAt code i (restoreCtxT q) j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    GoesK c.kern code base m l (fun m' l' => Away c.toEnv c.e L (c.kern B.w.length) ((c.kern B.w.length).put (write64 B.s.mem lockA 0)) B K m' ∧
      LogOkA c.O (.call (leaveCall c.toEnv B q) (write64 B.s.mem lockA 0) :: B.w) l') := by
  obtain ⟨p, pq, dq, p27, p16, p17, p18⟩ := hq.phys
  obtain ⟨p0, p1, hj, hb1⟩ := (show HasAt code i ((leaveLdT p ++ unlockT) ++ [wAway]) j by rw [← dq]; exact hI).split hb
  refine ((seg_leave (by omega)).reach hp hb1 p0).tp.goesK fun m1 hp1 ⟨⟨a17, a19, a29, a27, asp, am, a18, a28⟩, at1⟩ => ?_
  refine (away_goes hp1 p1 (fetch_prev (w := 0xD5033BBF) hp1 (by simp [leaveLdT, unlockT]) (by simp [leaveLdT]) p0)).mono fun m2 l2 ⟨e2, el⟩ => ?_
  rw [hlog.length] at e2
  have vq : m.reg p = B.s.reg q := by rw [← hA.regs q hq.1 kq]; unfold vget; rw [pq]
  rw [vq] at a17 a19 a29 a27 asp
  have rd : ∀ o ∈ [0, 8, 0x10, 0x18, 0x28], read64 m.mem (B.s.reg q + o) = readZ B.s.mem (B.s.reg q + o) 8 := fun o ho => by
    rw [readZ_8]; exact read64_agree fun i hi => hA.heap _ (ha o ho i hi)
  have g1 := hA.fp; have g2 := hA.top; have g3 := hA.geo; have g4 := hA.env.hi; have g5 := hA.low
  have keep : ∀ x : UInt64, ¬ c.O x → m2.mem x.toNat = m.mem x.toNat := fun x hx => by
    rw [e2]; show (c.kern B.w.length).put m1.mem x.toNat = _
    rw [hw.out hx, am]; exact w64_out fun i hi e => hx (e ▸ hL i hi)
  refine ⟨⟨by rw [e2]; rfl, by rw [e2]; rfl, fun r h1 h2 => ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_, ?_, m, c.w, hA, fun x x1 x2 => ?_⟩, ?_⟩
  · rw [e2]; exact if_neg (by omega)
  · rw [e2]; exact a18.trans hA.r18
  · rw [e2]; exact a28.trans hA.r28
  · rw [e2]; show (c.kern B.w.length).put m1.mem x.toNat = _
    unfold Ans.put; rw [am, w64_congr (hA.heap x hx)]
  · exact (keep x fun h => h.2 (hA.env.cfg x hx)).trans (hA.cfg x hx)
  · exact hW.congr fun x hx => (keep x fun h => h.2 (hA.env.fixT (.inr hx))).trans (hA.win x hx)
  · have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
    have := keep (UInt64.ofNat x) fun h => by have := h.1; omega
    rwa [e] at this
  · rw [el]
    have e : m1.away = leaveCall c.toEnv B q := by
      unfold A.away leaveCall
      simp only
      rw [← rd 0 (by decide), ← rd 8 (by decide), ← rd 0x10 (by decide), ← rd 0x18 (by decide), ← rd 0x28 (by decide), a17, a19, a29, a27, asp, at1, ht, UInt64.add_zero]
    rw [e]
    exact ⟨.inl ⟨by show (0x100000003 : UInt64) = remap 0x100000003; decide +kernel, fun _ _ => rfl, fun x hx => by show m1.mem _ = _; rw [am]; exact w64_congr (hA.heap x hx)⟩, hlog⟩

theorem back_ok {q i j len : Nat} {L : List Hfr} {a : Ans} {M : Nat → UInt8} {B' : Act} {KB : Nat → Bool} {m1 : A} {w : List Ev} (hA : ARep c K B m)
    (hT : Away c.toEnv c.e L a M B' KB m1) (hq : okCtx q) (hpc : a.pc.toNat = base + 4 * (i + ctxBack)) (h29 : (a.reg 29).toNat + Loc.L + 112 = c.e.sp.toNat)
    (hsp : a.sp.toNat + 16 * len = (a.reg 29).toNat) (hlen : len ≤ B'.stack.length) (hI : HasAt code i (saveCtxT q) j) (hb : base + 4 * j < 2 ^ 64) :
    Reach code base j m1 (fun m' => ARep { c with w := m'.mem } (kCtx q (kBackC KB)) (backC B B' q len a M w) m' ∧ Win c.fs L m'.mem) := by
  obtain ⟨p, pq, dq, p27, p16, p17, p18⟩ := hq.phys
  obtain ⟨hj, hI⟩ := hI
  have hl : (saveCtxT q).length = 10 + (ctxDstT q).length := by unfold saveCtxT ctxHeadT; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hl] at hj; subst hj
  have p2 : ([eMovz 0 2 0] ++ ctxDstT q) <+: code.drop (i + 9) := prefix_right (t := ctxHeadT (dreg q) ++ [eB26 2]) (by unfold saveCtxT at hI; simpa using hI)
  obtain ⟨pc, sp, regs, r18, r28, heap, cfg, win, mt, wt, T, up⟩ := hT
  have := ((seg_w (dec_movz (d := 0) (i := 2) (hw := 0) (by decide) (by decide) (by decide))).seq (seg_ctxDst dq (by omega))).reach (i := i + 9) (m := m1) (by rw [pc]; exact hpc)
    (by simp only [List.length_append, List.length_singleton]; omega) p2
  rw [show i + 9 + ([eMovz 0 2 0] ++ ctxDstT q).length = i + (10 + (ctxDstT q).length) by simp only [List.length_append, List.length_singleton]; omega] at this
  refine this.mono fun m2 ⟨n, e, b1, b2, b3⟩ => ?_
  rw [ex_movz (by decide)] at e; subst e
  have b1 : m2.reg = upd (upd m1.reg 0 2) p 2 := b1
  have b2 : m2.sp = a.sp := b2.trans sp
  have b3 : m2.mem = m1.mem := b3
  have h2 := hA.top; have h4 := hA.env.hi; have h5 := Loc.lo; have h6 := hA.low
  have g1 := T.fp; have g3 := T.geo; have g6 := T.low
  have g1 : (mt.reg 29).toNat + Loc.L + 112 = c.e.sp.toNat := g1
  have g6 : c.lo ≤ mt.sp.toNat := g6
  have m29 : mt.reg 29 = a.reg 29 := u64_eq (by omega)
  have rr : ∀ r, r ≠ 0 → r ≠ p → r ≠ 18 → r ≠ 28 → m2.reg r = a.reg r := fun r h1 h2 h3 h4 => by rw [b1]; simp [upd, h1, h2, regs r h3 h4]
  have r29 : m2.reg 29 = a.reg 29 := rr 29 (by decide) (by omega) (by decide) (by decide)
  have up : ∀ x, mt.sp.toNat ≤ x → x < c.hi → m2.mem x = mt.mem x := fun x h1 h2 => by rw [b3]; exact up x h1 h2
  have rd : ∀ a : UInt64, mt.sp.toNat ≤ a.toNat → a.toNat + 8 ≤ c.hi → read64 m2.mem a = read64 mt.mem a := fun a h1 h2 =>
    rd_congr (by omega) fun x x1 x2 => up x (by omega) (by omega)
  rw [m29] at g3 g1
  refine ⟨⟨hA.env, fun v hv hk => ?_, flagsOk_none _ rfl rfl, by rw [b1]; simp only [upd]; rw [if_neg (by omega), if_neg (by decide)]; exact r18,
    by rw [b1]; simp only [upd]; rw [if_neg (by omega), if_neg (by decide)]; exact r28, by rw [r29]; exact h29, ?_, by rw [b2]; show c.lo ≤ _; omega, hA.top,
    fun x hx => by rw [b3]; exact heap x hx, fun x hx => by rw [b3]; exact cfg x hx, fun j w' hj a' e => ?_, fun i w' hi hw a' e => ?_, fun p hp a' e => ?_,
    fun x x1 x2 => ?_, hA.args, fun w h => ?_, fun x _ => rfl, fun v w' v1 v2 hw a' e => ?_⟩, by rw [b3]; exact win⟩
  · show vget m2 v = if v = 0 ∨ v = 16 ∨ v = q then 2 else if v = 14 ∨ v = 15 then B'.s.reg v else a.reg (dreg v)
    unfold kCtx at hk
    by_cases h : v = 0 ∨ v = 16 ∨ v = q
    · rw [if_pos h]
      have : phys v = some 0 ∨ phys v = some p := by rcases h with rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr pq
      unfold vget
      rcases this with h | h <;> rw [h, b1] <;> simp [upd]
    rw [if_neg h] at hk ⊢
    unfold kBackC at hk
    cases hpv : phys v with
    | some p' =>
      have := phys_ne pq hpv (by omega) (by omega) (by omega)
      have o := phys_ok hpv; have := phys_cases hpv
      rw [if_neg (by omega)]
      unfold vget dreg; rw [hpv]; exact rr p' (by omega) (by omega) (by omega) (by omega)
    | none =>
      have h14 := phys_none hv hpv
      rw [if_pos h14] at hk ⊢
      have n := vslot_nat T.big h14
      rw [m29] at n
      rw [← T.regs v hv hk]; unfold vget; rw [hpv]; simp only
      rw [vslot_eq (m := mt) (m' := m2) (r29.trans m29.symm)]
      exact rd _ (by omega) (by omega)
  · show m2.sp.toNat + 16 * (B'.stack.drop (B'.stack.length - len)).length = _
    rw [b2, r29, List.length_drop]; omega
  · have hj : (B'.stack.drop (B'.stack.length - len))[j]? = some (some w') := hj
    rw [List.getElem?_drop] at hj
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    rw [b2] at e
    rw [rd a' (by omega) (by omega)]; exact T.stk _ w' hj a' (by omega)
  · rw [r29] at e
    have : 8 * i + 80 < Loc.L := by unfold nslots at hi; omega
    rw [rd a' (by omega) (by omega)]; exact T.slots i w' hi hw a' (by rw [m29]; exact e)
  · rw [r29] at e
    have := saves_le p hp
    rw [rd a' (by omega) (by omega)]; exact T.save p hp a' (by rw [m29]; exact e)
  · have x1 : c.e.sp.toNat ≤ x := x1
    rw [up x (by omega) x2]; exact T.up x x1 x2
  · cases h; exact rr 27 (by decide) (by omega) (by decide) (by decide)
  · rw [r29] at e
    rw [rd a' (by omega) (by omega)]; exact T.park v w' v1 v2 hw a' (by rw [m29]; exact e)

end A64proof
