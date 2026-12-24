import A64proof.Proofs.Sys

/-!
# The system calls with their number in the trap

As `Sys.lean`'s, with other words before the `svc`: a list of moves (`Mv`), whose registers afterwards `evs` computes.
-/
namespace A64proof
open Mvmproof

variable [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A} {code : List UInt32} {base : Nat}

def Mv.ok : Mv → Prop
  | .asr d n | .mov d n => d < 31 ∧ n < 31
  | .z d i | .cpl d i => d < 31 ∧ i < 65536
instance (x : Mv) : Decidable x.ok := by cases x <;> (unfold Mv.ok; infer_instance)

def Mv.dst : Mv → Nat
  | .asr d _ | .mov d _ | .z d _ | .cpl d _ => d

def Mv.ev (g : Nat → UInt64) : Mv → UInt64
  | .asr _ n => sarW (g n) 1
  | .mov _ n => g n
  | .z _ i => UInt64.ofNat i
  | .cpl _ i => UInt64.ofNat (2 ^ 64 - 1 - i)

def evs : List Mv → (Nat → UInt64) → Nat → UInt64
  | [], g => g
  | x :: l, g => evs l (upd g x.dst (x.ev g))

omit [Loc] in
theorem evs_other : ∀ (l : List Mv) (g : Nat → UInt64) (r : Nat), r ∉ l.map Mv.dst → evs l g r = g r
  | [], _, _, _ => rfl
  | x :: l, g, r, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [evs, evs_other l _ r h.2]; simp [upd, h.1]

theorem seg_mv1 {x : Mv} (h : x.ok) : Seg [x.w] (fun m m' => m'.reg = upd m.reg x.dst (x.ev m.reg) ∧ m'.sp = m.sp ∧ m'.mem = m.mem) := by
  cases x with
  | asr d n =>
    refine (seg_w (dec_asr (by have := h.1; omega) (by have := h.2; omega) (by decide))).mono fun m m' e => ?_
    rw [ex_asr h.1, rz_of h.2] at e; subst e; exact ⟨rfl, rfl, rfl⟩
  | mov d n =>
    refine (seg_w (dec_orrReg (by have := h.1; omega) (by decide) (by have := h.2; omega))).mono fun m m' e => ?_
    rw [ex_mvR h.1, rz_of h.2] at e; subst e; exact ⟨rfl, rfl, rfl⟩
  | z d i =>
    refine (seg_w (dec_movz (by have := h.1; omega) h.2 (by decide))).mono fun m m' e => ?_
    rw [ex_movz h.1] at e; subst e; exact ⟨by show upd _ _ _ = _; simp [Mv.dst, Mv.ev], rfl, rfl⟩
  | cpl d i =>
    refine (seg_w (dec_movn (by have := h.1; omega) h.2 (by decide))).mono fun m m' e => ?_
    rw [ex_movn h.1] at e; subst e; exact ⟨by show upd _ _ _ = _; simp [Mv.dst, Mv.ev], rfl, rfl⟩

theorem seg_mvs : ∀ (l : List Mv), (∀ x ∈ l, x.ok) → Seg (l.map Mv.w) (fun m m' => m'.reg = evs l m.reg ∧ m'.sp = m.sp ∧ m'.mem = m.mem)
  | [], _ => seg_nil.mono fun m m' h => by subst h; exact ⟨rfl, rfl, rfl⟩
  | x :: l, h => ((seg_mv1 (h x (List.mem_cons_self ..))).seq (seg_mvs l fun y hy => h y (List.mem_cons_of_mem _ hy))).mono
      fun m m' ⟨m1, ⟨a1, a2, a3⟩, b1, b2, b3⟩ => ⟨by rw [b1, a1]; rfl, b2.trans a2, b3.trans a3⟩

omit [Loc] in
theorem mvs_ok (k : SysA) : ∀ x ∈ k.mvs, x.ok := by cases k <;> decide
omit [Loc] in
theorem mvs_dst (k : SysA) : ∀ r ∈ k.mvs.map Mv.dst, r ∈ sysX := by cases k <;> decide

theorem seg_sysAFront (k : SysA) : Seg (sysAFrontT k) (fun m m' => 32 ≤ m.sp.toNat → Front sysX m m' ∧ m'.reg = evs k.mvs m.reg) := by
  refine (seg_save.seq (seg_mvs k.mvs (mvs_ok k))).mono fun m m' ⟨m1, h1, a1, a2, a3⟩ hs => ?_
  have F := h1 hs
  have q : m1.reg = m.reg := funext fun r => F.regs r (by simp)
  refine ⟨F.trans (Y := k.mvs.map Mv.dst) ⟨fun r hr => ?_, a2⟩ a3 (fun _ h => nomatch h) (mvs_dst k), by rw [a1, q]⟩
  rw [a1]; exact evs_other _ _ _ hr

omit [Loc] in
theorem cplE : UInt64.ofNat (2 ^ 64 - 1 - 99) = cwd ∧ UInt64.ofNat (2 ^ 64 - 1 - 0) = 0xFFFFFFFFFFFFFFFF := by decide +kernel

omit [Loc] in
theorem numE : UInt64.ofNat 0 = 0 ∧ UInt64.ofNat 3 = 3 ∧ UInt64.ofNat 0x21 = 0x21 := by decide +kernel

/-- `KCall` after the moves. -/
def SysA.kc (k : SysA) (g : Nat → UInt64) : KCall := ⟨evs k.mvs g 8, evs k.mvs g 0, evs k.mvs g 1, evs k.mvs g 2, evs k.mvs g 3, evs k.mvs g 4, evs k.mvs g 5⟩

/-- `x`, made from the machine's registers `g`, is the call asked for with the vregs `r`. -/
def CallIs (k : SysA) (g r : Nat → UInt64) : Prop :=
  (k.kc g).nr = remap (k.call r).nr ∧ ∀ i, i < arity (remap (k.call r).nr) → argOf (k.kc g) i = argOf (k.call r) i

omit [Loc] in
theorem call_raw {g r : Nat → UInt64} (a : ∀ v, v ∈ SysA.raw.uses → g v = r v) (hpr : SysA.raw.pre r) : CallIs .raw g r := by
  obtain ⟨p1, p2⟩ := hpr
  have b0 := a 0 (by decide); have b1 := a 1 (by decide)
  have b2 := a 2 (by decide); have b3 := a 3 (by decide)
  refine ⟨?_, fun i hi => ?_⟩
  · show sarW (g 0) 1 = remap (sarW (r 0) 1); rw [b0, p1]
  · have hi : i < arity (remap (sarW (r 0) 1)) := hi
    rw [p1] at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact b1
    · exact b2
    · exact b3

omit [Loc] in
theorem call_map {g r : Nat → UInt64} (a : ∀ v, v ∈ SysA.map.uses → g v = r v) : CallIs .map g r := by
  have b0 := a 0 (by decide)
  refine ⟨by show UInt64.ofNat 222 = remap 9; decide +kernel, fun i _ => ?_⟩
  match i with
  | 0 => exact numE.1
  | 1 => show sarW (g 0) 1 = sarW (r 0) 1; rw [b0]
  | 2 => exact numE.2.1
  | 3 => exact numE.2.2
  | 4 => exact cplE.2
  | n + 5 => exact numE.1

omit [Loc] in
theorem call_openat {g r : Nat → UInt64} (a : ∀ v, v ∈ SysA.openat.uses → g v = r v) : CallIs .openat g r := by
  have b1 := a 1 (by decide); have b2 := a 2 (by decide); have b3 := a 3 (by decide)
  refine ⟨by show UInt64.ofNat 56 = remap 257; decide +kernel, fun i hi => ?_⟩
  have hi : i < 4 := by rw [show arity (remap (SysA.openat.call r).nr) = 4 from by show arity (remap 257) = 4; decide +kernel] at hi; exact hi
  match i, hi with
  | 0, _ => exact cplE.1
  | 1, _ => show sarW (g 1) 1 = sarW (r 1) 1; rw [b1]
  | 2, _ => show sarW (g 2) 1 = sarW (r 2) 1; rw [b2]
  | 3, _ => show sarW (g 3) 1 = sarW (r 3) 1; rw [b3]

omit [Loc] in
theorem call_unlinkat {g r : Nat → UInt64} (a : ∀ v, v ∈ SysA.unlinkat.uses → g v = r v) : CallIs .unlinkat g r := by
  have b1 := a 1 (by decide)
  refine ⟨by show UInt64.ofNat 35 = remap 263; decide +kernel, fun i hi => ?_⟩
  have hi : i < 3 := by rw [show arity (remap (SysA.unlinkat.call r).nr) = 3 from by show arity (remap 263) = 3; decide +kernel] at hi; exact hi
  match i, hi with
  | 0, _ => exact cplE.1
  | 1, _ => show sarW (g 1) 1 = sarW (r 1) 1; rw [b1]
  | 2, _ => exact numE.1

omit [Loc] in
theorem call_fstatat {g r : Nat → UInt64} (a : ∀ v, v ∈ SysA.fstatat.uses → g v = r v) : CallIs .fstatat g r := by
  have b1 := a 1 (by decide); have b2 := a 2 (by decide)
  refine ⟨by show UInt64.ofNat 79 = remap 262; decide +kernel, fun i hi => ?_⟩
  have hi : i < 4 := by rw [show arity (remap (SysA.fstatat.call r).nr) = 4 from by show arity (remap 262) = 4; decide +kernel] at hi; exact hi
  match i, hi with
  | 0, _ => exact cplE.1
  | 1, _ => show sarW (g 1) 1 = sarW (r 1) 1; rw [b1]
  | 2, _ => show sarW (g 2) 1 = sarW (r 2) 1; rw [b2]
  | 3, _ => exact numE.1

omit [Loc] in
theorem call_mkdirat {g r : Nat → UInt64} (a : ∀ v, v ∈ SysA.mkdirat.uses → g v = r v) : CallIs .mkdirat g r := by
  have b1 := a 1 (by decide); have b2 := a 2 (by decide)
  refine ⟨by show UInt64.ofNat 34 = remap 34; decide +kernel, fun i hi => ?_⟩
  have hi : i < 3 := by rw [show arity (remap (SysA.mkdirat.call r).nr) = 3 from by show arity (remap 34) = 3; decide +kernel] at hi; exact hi
  match i, hi with
  | 0, _ => exact cplE.1
  | 1, _ => show sarW (g 1) 1 = sarW (r 1) 1; rw [b1]
  | 2, _ => show sarW (g 2) 1 = sarW (r 2) 1; rw [b2]

omit [Loc] in
theorem call_renameat {g r : Nat → UInt64} (a : ∀ v, v ∈ SysA.renameat.uses → g v = r v) : CallIs .renameat g r := by
  have b1 := a 1 (by decide); have b2 := a 2 (by decide)
  refine ⟨by show UInt64.ofNat 38 = remap 38; decide +kernel, fun i hi => ?_⟩
  have hi : i < 4 := by rw [show arity (remap (SysA.renameat.call r).nr) = 4 from by show arity (remap 38) = 4; decide +kernel] at hi; exact hi
  match i, hi with
  | 0, _ => exact cplE.1
  | 1, _ => show sarW (g 1) 1 = sarW (r 1) 1; rw [b1]
  | 2, _ => exact cplE.1
  | 3, _ => show sarW (g 2) 1 = sarW (r 2) 1; rw [b2]

omit [Loc] in
theorem call_unmap {g r : Nat → UInt64} (a : ∀ v, v ∈ SysA.unmap.uses → g v = r v) : CallIs .unmap g r := by
  have b0 := a 0 (by decide); have b1 := a 1 (by decide)
  refine ⟨by show UInt64.ofNat 215 = remap 11; decide +kernel, fun i hi => ?_⟩
  have hi : i < 2 := by rw [show arity (remap (SysA.unmap.call r).nr) = 2 from by show arity (remap 11) = 2; decide +kernel] at hi; exact hi
  match i, hi with
  | 0, _ => show sarW (g 0) 1 = sarW (r 0) 1; rw [b0]
  | 1, _ => show sarW (g 1) 1 = sarW (r 1) 1; rw [b1]

/-- The number and the arguments the call takes are the program's. -/
theorem kcallA (k : SysA) (hA : ARep c K B m) (hu : ∀ v ∈ k.uses, K v = false) (hpr : k.pre B.s.reg) {m1 : A} (h : m1.reg = evs k.mvs m.reg) :
    m1.kcall.nr = remap (k.call B.s.reg).nr ∧ ∀ i, i < arity (remap (k.call B.s.reg).nr) → argOf m1.kcall i = argOf (k.call B.s.reg) i := by
  have a : ∀ v, v < 4 → K v = false → m.reg v = B.s.reg v := fun v hv hk => by
    have e := hA.regs v (by unfold okReg; omega) hk
    have : phys v = some v := by have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
                                 rcases this with rfl | rfl | rfl | rfl <;> rfl
    rw [← e]; unfold vget; rw [this]
  have a : ∀ v, v ∈ k.uses → m.reg v = B.s.reg v := fun v hv => a v (by revert v hv; cases k <;> decide) (hu v hv)
  have e : m1.kcall = k.kc m.reg := by unfold A.kcall; rw [h]; rfl
  rw [e]
  cases k with
  | raw => exact call_raw a hpr
  | map => exact call_map a
  | openat => exact call_openat a
  | unlinkat => exact call_unlinkat a
  | fstatat => exact call_fstatat a
  | mkdirat => exact call_mkdirat a
  | renameat => exact call_renameat a
  | unmap => exact call_unmap a

theorem seg_tag (k : SysA) : Seg (sysATagT k) (fun m m' => m'.reg 0 = k.res (m.reg 0) ∧ (∀ r, r ≠ 0 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem) := by
  unfold sysATagT SysA.res
  split
  · exact seg_nil.mono fun m m' h => by subst h; exact ⟨rfl, fun _ _ => rfl, rfl, rfl⟩
  · refine (seg_w (dec_lsl (d := 0) (n := 0) (k := 1) (by decide) (by decide) (by decide) (by decide))).mono fun m m' h => ?_
    rw [ex_lsl (by decide)] at h; subst h
    exact ⟨by show m.rz 0 <<< (1 : Nat).toUInt64 = _; exact dbl _, fun r hr => by simp [A.put, upd, hr], rfl, rfl⟩

/-- A vreg known after a system call and not its result: it was known, and its register is not one of the trap's, or is one of the three pushed. -/
theorem sysK_keep {s : S} {x : UInt64} {v : Nat} (hv : okReg v) (v0 : v ≠ 0) (v16 : v ≠ 16) (hk' : kSys K v = false) :
    K v = false ∧ (if v = 0 ∨ v = 16 then x else s.reg v) = s.reg v ∧ ∀ p, phys v = some p → p ∉ sysX ∨ p = 4 ∨ p = 5 ∨ p = 8 := by
  unfold kSys at hk'
  rw [if_neg (by omega)] at hk'
  split at hk'
  · cases hk'
  · refine ⟨hk', by rw [if_neg (by omega)], fun p hp => ?_⟩
    have := phys_cases hp
    simp only [sysX, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- From the `svc` on: the words that tag the result, if any (`T`), and what was pushed. -/
theorem callTail_ok {kc : KCall} {res : UInt64 → UInt64} {T : List UInt32} (hT : Seg T (fun m m' => m'.reg 0 = res (m.reg 0) ∧ (∀ r, r ≠ 0 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem))
    {i j : Nat} {l : List KEv} {m1 : A} (hA : ARep c K B m) (hz : c.lo + 32 ≤ m.sp.toNat) (F : Front sysX m m1)
    (n1 : m1.kcall.nr = remap kc.nr) (n2 : ∀ i, i < arity (remap kc.nr) → argOf m1.kcall i = argOf kc i)
    (hn : nrOkA (remap kc.nr) = true) (hw : WrOk c.O (c.kern B.w.length)) (hlog : LogOkA c.O B.w l)
    (p1 : (wSvc :: (T ++ restT)) <+: code.drop i) (hj : j = i + (wSvc :: (T ++ restT)).length) (hb : base + 4 * j < 2 ^ 64) (hp1 : m1.pc.toNat = base + 4 * i) :
    GoesK c.kern code base m1 l (fun m' l' => m'.pc.toNat = base + 4 * j ∧
      ARep c (kSys K) { B with s := ⟨fun v => if v = 0 ∨ v = 16 then res (c.kern B.w.length).ret else B.s.reg v, none, none, (c.kern B.w.length).put B.s.mem⟩, w := .call kc B.s.mem :: B.w, fp := fun _ => none } m' ∧
      LogOkA c.O (.call kc B.s.mem :: B.w) l') := by
  refine (svc_goes hp1 p1 (by rw [show m1.reg 8 = _ from n1]; exact hn)).bind fun m2 l2 ⟨e2, el⟩ => ?_
  have p2 := prefix_right (t := [wSvc]) p1
  have hl : (wSvc :: (T ++ restT)).length = 1 + (T ++ restT).length := by rw [List.length_cons]; omega
  rw [hl] at hj
  refine ((hT.seq seg_rest).reach (i := i + 1) (by rw [e2]; exact pc_next hp1 (by omega)) (by omega) p2).goesK
    fun m4 hp4 ⟨m3, ⟨t0, t1, t2, t3⟩, h4⟩ => .here ?_
  rw [hlog.length] at e2
  refine ⟨by rw [hp4]; omega, ?_, ?_⟩
  · refine ARep.log ((sys_back (s' := ⟨fun v => if v = 0 ∨ v = 16 then res (c.kern B.w.length).ret else B.s.reg v, none, none, (c.kern B.w.length).put B.s.mem⟩) hA hz F (X := sysX) (by decide) hw (a := c.kern B.w.length) (m3 := m3) (fun r hr => ?_) ?_ ?_ h4 rfl rfl rfl (fun v hv _ => ?_) (fun v hv v0 v16 hk' => ?_)).fpv _) _
    · rw [t1 r hr, e2]; simp [A.sysret, upd, hr]
    · rw [t2, e2]; rfl
    · rw [t3, e2]; rfl
    · rw [t0, e2]; show res (c.kern B.w.length).ret = (if v = 0 ∨ v = 16 then _ else _)
      rw [if_pos hv]
    · exact sysK_keep hv v0 v16 hk'
  · rw [el]; exact ⟨.inl ⟨n1, n2, fun x hx => F.heap hA hz x hx⟩, hlog⟩

theorem sysA_ok {k : SysA} {i j : Nat} {l : List KEv} (hA : ARep c K B m) (hz : c.lo + 32 ≤ m.sp.toNat) (hu : ∀ v ∈ k.uses, K v = false)
    (hpr : k.pre B.s.reg) (hn : nrOkA (remap (k.call B.s.reg).nr) = true) (hw : WrOk c.O (c.kern B.w.length)) (hlog : LogOkA c.O B.w l)
    (hI : HasAt code i (sysAT k) j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    GoesK c.kern code base m l (fun m' l' => m'.pc.toNat = base + 4 * j ∧ ARep c (kSys K) (sysdN B k (c.kern B.w.length)) m' ∧
      LogOkA c.O (sysdN B k (c.kern B.w.length)).w l') := by
  obtain ⟨p0, p1, hj, hb1⟩ := hI.split hb
  refine ((seg_sysAFront k).reach hp hb1 p0).goesK fun m1 hp1 h => ?_
  obtain ⟨F, hr⟩ := h (by omega)
  obtain ⟨n1, n2⟩ := kcallA k hA hu hpr hr
  exact callTail_ok (kc := k.call B.s.reg) (res := k.res) (seg_tag k) hA hz F n1 n2 hn hw hlog p1 hj hb hp1

end A64proof
