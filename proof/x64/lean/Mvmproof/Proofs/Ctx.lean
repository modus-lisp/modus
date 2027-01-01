import Mvmproof.Program
import Mvmproof.Proofs.FnAddr
import Mvmproof.Proofs.Traps
import Mvmproof.Proofs.Yield

/-!
# The context switch, run

`save_run`: the way in through `save-ctx`.  `cont_run`: the way back, from the address it saved.
`leave_run`: `restore-ctx` up to its `jmp rax`.  `ARep.back2`: the activation where a switch back lands.
-/
namespace Mvmproof
variable [Gca]

variable {code : List UInt8} {base a b : Nat} {m : X}

/-- What the program does not know may be said to be anything. -/
theorem ARep.regs' {c : Ctx} {K : Nat → Bool} {A : Act} (h : ARep c K A m) {s' : S} (hm : s'.mem = A.s.mem)
    (hr : ∀ v, okReg v → K v = false → s'.reg v = A.s.reg v) (hf : FlagsOk s' m) : ARep c K { A with s := s' } m :=
  { h with regs := fun v hv hk => (h.regs v hv hk).trans (hr v hv hk).symm, flags := hf,
           heap := fun x h1 h2 => (h.heap x h1 h2).trans (by rw [hm]) }

theorem leaCont_eq : ([rexW 0 0, 0x8D, modrm 0 0 5] ++ le32 19 : List UInt8) = leaRipB 0 19 := rfl

theorem R11 : R16 11 := by decide

/-- The stores of RSP, RBX and RBP. -/
theorem saveSt_seg {q : Nat} : Seg (saveStT q) (fun m m' => m'.reg = upd m.reg 11 (vget m q) ∧
    m'.mem = write64 (write64 (write64 m.mem (vget m q) (m.reg 4)) (vget m q + 0x18) (m.reg 3)) (vget m q + 0x38) (m.reg 5)) := by
  refine ((seg_loadV (v := q) R11).seq ((seg_storeM (base := 11) (s := 4) (off := 0) (by decide) (by decide) (by decide) (by decide)).seq
    ((seg_storeM (base := 11) (s := 3) (off := 0x18) (by decide) (by decide) (by decide) (by decide)).seq
      (seg_storeM (base := 11) (s := 5) (off := 0x38) (by decide) (by decide) (by decide) (by decide))))).mono ?_
  rintro m m4 ⟨m1, ⟨r1, e1, -⟩, m2, ⟨r2, -, e2⟩, m3, ⟨r3, -, e3⟩, r4, -, e4⟩
  have z : ∀ w : UInt64, w + wOfInt 0 = w := fun w => UInt64.add_zero w
  refine ⟨by rw [r4, r3, r2, r1], ?_⟩
  rw [e4, e3, e2, r3, r2, r1, e1, upd_eq, upd_ne (by decide), upd_ne (by decide), upd_ne (by decide), z]
  rfl

/-- The address stored and RAX 0, `t` the address. -/
theorem saveIp_seg : Seg (eStoreM 11 0 0x28 ++ eMovImm 0 0) (fun m m' => m'.reg = upd m.reg 0 0 ∧
    m'.mem = write64 m.mem (m.reg 11 + 0x28) (m.reg 0)) := by
  refine ((seg_storeM (base := 11) (s := 0) (off := 0x28) (by decide) (by decide) (by decide) (by decide)).seq (seg_movImm (by decide) 0)).mono ?_
  rintro m m2 ⟨m1, ⟨r1, -, e1⟩, h2⟩
  exact ⟨by rw [h2]; show upd m1.reg 0 0 = _; rw [r1], by rw [h2]; exact e1⟩

/-- Four of the program's words. -/
theorem ARep.ctx {c : Ctx} {K : Nat → Bool} {A : Act} {m' : X} {w sp bx bp ip : UInt64} (h : ARep c K A m)
    (hO : ∀ o ∈ [0, 0x18, 0x38, 0x28], ∀ i : Nat, i < 8 → c.O (w + o + i.toUInt64))
    (hr : m'.reg = m.reg) (hm : m'.mem = ctxWords m.mem w sp bx bp ip) :
    ARep c K { A with s := { A.s with mem := ctxWords A.s.mem w sp bx bp ip }.clobber } m' := by
  have h0 := h.clobF (m' := m) rfl rfl
  have O0 : ∀ i : Nat, i < 8 → c.O (w + i.toUInt64) := fun i hi => by
    have := hO 0 (by simp) i hi; rwa [UInt64.add_zero] at this
  have h1 := h0.window (m' := { m with mem := write64 m.mem w sp }) O0 rfl rfl rfl
  have h2 := h1.window (m' := { m with mem := write64 (write64 m.mem w sp) (w + 0x18) bx }) (hO _ (by simp)) rfl rfl rfl
  have h3 := h2.window (m' := { m with mem := write64 (write64 (write64 m.mem w sp) (w + 0x18) bx) (w + 0x38) bp }) (hO _ (by simp)) rfl rfl rfl
  have h4 := h3.window (m' := { m with mem := ctxWords m.mem w sp bx bp ip }) (hO _ (by simp)) rfl rfl rfl
  exact h4.clobF hr hm

theorem save_run {c : Ctx} {K : Nat → Bool} {A : Act} {q : Nat} (hh : HasAt code base a (ctxSaveT q) b) (hm : m.rip = a)
    (hq : okReg q) (hA : ARep c K A m) (hkq : K q = false) (h4 : K 4 = false)
    (hO : ∀ o ∈ [0, 0x18, 0x38, 0x28], ∀ i : Nat, i < 8 → c.O (A.s.reg q + o + i.toUInt64))
    {sp bp ip : UInt64} (hsp : sp = m.reg 4) (hbp : bp = m.reg 5) (hip : ip.toNat = a + contOff q) :
    Reaches code base (fun m' => m'.rip = b ∧
      ARep c (kSave q K) { A with s := ({ A.s with mem := ctxWords A.s.mem (A.s.reg q) sp (A.s.reg 4) bp ip }.set q 0).clobber } m') m := by
  obtain ⟨hb, he, rest, hd⟩ := hh
  have vq : vget m q = A.s.reg q := hA.regs q hq hkq
  have v4 : m.reg 3 = A.s.reg 4 := by rw [← hA.regs 4 (by decide) h4]; rfl
  unfold ctxSaveT savePreT at hd he
  rw [leaCont_eq] at hd he
  unfold contOff savePreT at hip
  rw [leaCont_eq] at hip
  simp only [List.append_assoc] at hd
  have l7 : (leaRipB 0 19).length = 7 := rfl
  have l14 : (eStoreM 11 0 0x28 ++ eMovImm 0 0).length = 14 := rfl
  have l5 : (eJmpTo 10).length = 5 := rfl
  have l10 : (eMovImm 0 2).length = 10 := rfl
  simp only [List.length_append, l7, l14, l5, l10] at hip he
  have l14' : (eStoreM 11 0 0x28).length + (eMovImm 0 0).length = 14 := rfl
  have hip' : ip.toNat = a + (saveStT q).length + 26 := by omega
  have he' : b = a + (saveStT q).length + 36 + (fromRax q).length := by omega
  refine (saveSt_seg code _ base a hb hd m hm).trans fun m1 ⟨r1, g1, e1⟩ => ?_
  have hd1 := drop_at hb hd
  refine (seg_leaRip (dd := 0) (by decide) (k := 19) ⟨by decide, by decide⟩ code _ base _ (by omega) hd1 m1 r1).trans fun m2 ⟨r2, h2⟩ => ?_
  have hd2 := drop_at (by omega) hd1
  rw [← List.append_assoc (eStoreM 11 0 0x28)] at hd2
  refine (saveIp_seg code _ base _ (by omega) hd2 m2 r2).trans fun m3 ⟨r3, g3, e3⟩ => ?_
  have hd3 := drop_at (by omega) hd2
  refine (reach_jmp (by decide) (by decide) (by omega) hd3 r3).trans fun m4 h4 => ?_
  have hd4 := drop_at (by omega) hd3
  have hd5 := drop_at (by omega) hd4
  have ipE : UInt64.ofNat ((m1.rip : Int) + 7 + 19).toNat = ip := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', r1, hip', Nat.mod_eq_of_lt (by have := toNat_lt64 ip; omega)]; omega
  have g2 : m2.reg = upd (upd m.reg 11 (vget m q)) 0 ip := by rw [h2, ← ipE, ← g1]
  have e2 : m2.mem = m1.mem := by rw [h2]
  have g4 : m4.reg = upd (upd m.reg 11 (vget m q)) 0 0 := by rw [h4]; show m3.reg = _; rw [g3, g2, upd_upd]
  have e4 : m4.mem = ctxWords m.mem (A.s.reg q) sp (A.s.reg 4) bp ip := by
    rw [h4]; show m3.mem = _
    rw [e3, g2, upd_eq, upd_ne (by decide), upd_eq, e2, e1, vq, v4, ← hsp, ← hbp]; rfl
  have A1 := hA.setRegF (m' := { m with reg := upd m.reg 11 (vget m q) }) (show phys 8 = some 11 from rfl) rfl rfl
  have A2 := A1.raxF (m' := { m with reg := upd (upd m.reg 11 (vget m q)) 0 0 }) rfl rfl
  have A3 := A2.ctx (m' := m4) hO g4 e4
  refine (fromRax_seg hq code rest base _ (by omega) hd5 m4 ?_).mono fun m5 ⟨r5, h5⟩ => ⟨?_, ?_⟩
  · rw [h4]; dsimp only; simp only [l5, l10]; omega
  · rw [r5]; simp only [l5, l10, l7, List.length_append]; omega
  · have := h5 c _ _ A3
    rw [show m4.reg 0 = 0 by rw [g4, upd_eq]] at this
    refine (this.mono (k' := kSave q K) fun v _ hk => ?_).regs' rfl (fun v _ hk => ?_) (clobbered _ _)
    · unfold kSave at hk; revert hk; cases K v <;> cases (v == 8) <;> cases (v == 16) <;> cases (v != q) <;> simp
    · show upd _ _ _ _ = upd _ _ _ _
      unfold upd
      by_cases e : v = q
      · simp [e]
      · have : v ≠ 8 := fun e8 => by subst e8; simp [kSave, e] at hk
        simp [e, this, S.clobber, S.set, upd]

/-- The way back: RAX 2, and to Vq. -/
theorem cont_run {c : Ctx} {K : Nat → Bool} {A : Act} {q : Nat} (hh : HasAt code base a (ctxSaveT q) b) (hm : m.rip = a + contOff q)
    (hq : okReg q) (hA : ARep c K A m) :
    Reaches code base (fun m' => m'.rip = b ∧ ARep c (fun v => (K v || v == 16) && v != q) { A with s := (A.s.set q 2).clobber } m') m := by
  obtain ⟨hb, he, rest, hd⟩ := hh
  unfold ctxSaveT at hd he
  simp only [List.append_assoc] at hd
  have l5 : (eJmpTo 10).length = 5 := rfl
  have hd1 := drop_at (by omega) (drop_at hb hd)
  rw [l5, Nat.add_assoc] at hd1
  refine (((seg_movImm (by decide : R16 0) 2).seq (fromRax_seg hq)) code rest base (a + contOff q) (by omega)
    (by rw [List.append_assoc]; exact hd1) m hm).mono fun m2 ⟨r2, m1, h1, h2⟩ => ⟨?_, ?_⟩
  · rw [r2, he]; unfold contOff; simp only [List.length_append, l5]; omega
  · have := h2 c _ _ (hA.raxF (m' := m1) (w := 2) (by rw [h1]) (by rw [h1]))
    rw [show m1.reg 0 = 2 by rw [h1]; show upd m.reg 0 2 0 = 2; exact upd_eq ..] at this
    exact (this.mono fun v _ hk => by revert hk; cases K v <;> cases (v == 16) <;> simp).regs' rfl (fun _ _ _ => rfl) (clobbered _ _)

theorem unlock_seg : Seg unlockT (fun m m' => m' = { m with rip := m'.rip, mem := write64 m.mem schedLock 0 }) :=
  Seg.oneX (i := .storeAbsI schedLock 0) (fun _ _ => rfl) (fun _ => ⟨_, .storeAbsI⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; rfl)

/-- `restore-ctx` up to the jump: R11 the area, the lock released. -/
theorem leave_run {q : Nat} (hh : HasAt code base a (ctxLoadT q) b) (hm : m.rip = a) :
    Reaches code base (fun m' => JmpAt code base m' ∧ m'.reg 11 = vget m q ∧ m'.mem = write64 m.mem schedLock 0 ∧
      m'.reg 0 = read64 m.mem (vget m q + 0x28) ∧ m'.reg 3 = read64 m.mem (vget m q + 0x18) ∧
      m'.reg 4 = read64 m.mem (vget m q) ∧ m'.reg 5 = read64 m.mem (vget m q + 0x38) ∧
      ∀ p, p ≠ 0 → p ≠ 3 → p ≠ 4 → p ≠ 5 → p ≠ 11 → m'.reg p = m.reg p) m := by
  obtain ⟨hb, he, rest, hd⟩ := hh
  unfold ctxLoadT at hd
  have ld : ∀ {d : Nat} (off : Int), R16 d → -2^31 ≤ off → off < 2^31 → Seg (eLoadM d 11 off) _ := fun off hd h1 h2 =>
    seg_loadM hd R11 h1 h2
  simp only [← List.append_assoc] at hd
  rw [List.append_assoc _ [0xFF, 0xE0]] at hd
  refine ((((((seg_loadV (v := q) R11).seq (ld (d := 0) 0x28 (by decide) (by decide) (by decide))).seq
    (ld (d := 3) 0x18 (by decide) (by decide) (by decide))).seq (ld (d := 5) 0x38 (by decide) (by decide) (by decide))).seq
    (ld (d := 4) 0 (by decide) (by decide) (by decide))).seq unlock_seg code _ base a hb hd m hm).mono ?_
  rintro m6 ⟨r6, m5, ⟨m4, ⟨m3, ⟨m2, ⟨m1, ⟨r1, e1, -⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  have hd6 := drop_at hb hd
  have g6 := congrArg X.reg h6; have g5 := congrArg X.reg h5; have g4 := congrArg X.reg h4
  have g3 := congrArg X.reg h3; have g2 := congrArg X.reg h2
  have e6 := congrArg X.mem h6; have e5 := congrArg X.mem h5; have e4 := congrArg X.mem h4
  have e3 := congrArg X.mem h3; have e2 := congrArg X.mem h2
  dsimp only at g6 g5 g4 g3 g2 e6 e5 e4 e3 e2
  have z : ∀ w : UInt64, w + wOfInt 0 = w := fun w => UInt64.add_zero w
  have r2 : m2.reg 11 = vget m q := by rw [g2, upd_ne (by decide), r1, upd_eq]
  have r3 : m3.reg 11 = vget m q := by rw [g3, upd_ne (by decide), r2]
  have r4 : m4.reg 11 = vget m q := by rw [g4, upd_ne (by decide), r3]
  have r5 : m5.reg 11 = vget m q := by rw [g5, upd_ne (by decide), r4]
  refine ⟨⟨by omega, by rw [r6, hd6]; rfl⟩, by rw [g6, r5], by rw [e6, e5, e4, e3, e2, e1], ?_, ?_, ?_, ?_, fun p p0 p3 p4 p5 p11 => ?_⟩
  · rw [g6, g5, upd_ne (by decide), g4, upd_ne (by decide), g3, upd_ne (by decide), g2, upd_eq, r1, upd_eq, e1]; rfl
  · rw [g6, g5, upd_ne (by decide), g4, upd_ne (by decide), g3, upd_eq, r2, e2, e1]; rfl
  · rw [g6, g5, upd_eq, r4, e4, e3, e2, e1, z]
  · rw [g6, g5, upd_ne (by decide), g4, upd_eq, r3, e3, e2, e1]; rfl
  · rw [g6, g5, upd_ne p4, g4, upd_ne p5, g3, upd_ne p3, g2, upd_ne p0, r1, upd_ne p11]

/-- Where a switch back lands: `B` at `ml` the activation as it left, `m'` right after the jump back. -/
theorem ARep.back2 {c : Ctx} {KB : Nat → Bool} {B : Act} {ml m' : X} {HM HMl M : Nat → UInt8} {r : Nat → UInt64} {len h : Nat} {b : Bases} {w : List Ev}
    (hB : ARep { c with HM := HMl } KB B ml) (hle : len ≤ B.stack.length)
    (hag : ∀ x : Nat, (ml.reg 4).toNat ≤ x → (r 4).toNat ≤ x → x < c.hi → m'.mem x = ml.mem x)
    (hr : m'.reg = r) (r5 : r 5 = c.bp) (r4 : (r 4).toNat + frameBytes c.n + 8 * len = c.bp.toNat)
    (heap : ∀ x, c.O x → m'.mem x.toNat = M x.toNat) (hH : ∀ x, c.H x → m'.mem x.toNat = HM x.toNat) :
    ARep { c with HM := HM } (kBack2 KB) (B.back2 r M b len h w) m' := by
  have hgB := hB.geo; have hbB := hB.bp; have htB := hB.top; have hhB := hB.hi; have hlB := hB.low
  dsimp only at hgB hbB htB hhB hlB
  unfold frameBytes at hgB r4
  have hbl := toNat_lt64 c.bp
  have r4l : (ml.reg 4).toNat ≤ (r 4).toNat := by omega
  have rd : ∀ a : UInt64, (r 4).toNat ≤ a.toNat → a.toNat + 8 ≤ c.hi → read64 m'.mem a = read64 ml.mem a :=
    fun a h1 h2 => rd_congr (by omega) fun x hx1 hx2 => hag x (by omega) (by omega) (by omega)
  have eD : (ml.reg 4).toNat + 8 * (B.stack.length - len) = (m'.reg 4).toNat := by rw [hr]; omega
  refine ⟨fun v hv hk => ?_, ⟨fun _ h => by simp [Act.back2] at h, fun _ h => by simp [Act.back2] at h⟩,
    by rw [hr]; exact r5, ?_, by dsimp only; omega, htB, hhB, fun x hx hT => heap x ⟨hx, hT⟩,
    fun j w hj a e => ?_, fun i w hi hw a e => ?_, fun a e => ?_, fun x h1 h2 => ?_, hB.args,
    fun _ hw => by simp [Act.back2] at hw, hH⟩
  · show vget m' v = (match phys v with | some p => r p | none => B.s.reg v)
    cases hp : phys v with
    | some p => rw [vget_phys hp, hr]
    | none =>
      have hsp := phys_none hv hp
      have hk' : KB v = false := by unfold kBack2 at hk; rwa [if_pos hsp] at hk
      have ⟨l, _⟩ := hB.slotIn hsp (i := 0) (by decide)
      have ⟨_, u7⟩ := hB.slotIn hsp (i := 7) (by decide)
      have sl := slot_toNat (m := ml) hsp (by rw [hB.bp]; dsimp only; omega)
      have := spilled_range hsp
      rw [hB.bp] at sl
      dsimp only at sl u7
      rw [show vslot ml v + (0 : Nat).toUInt64 = vslot ml v from UInt64.add_zero _] at l
      rw [vget_spill hp, vslot_regs (show m'.reg 5 = ml.reg 5 by rw [hr, r5, hbB]) v, rd (vslot ml v) (by omega) (by omega), ← vget_spill hp]
      exact hB.regs v hv hk'
  · show (m'.reg 4).toNat + frameBytes c.n + 8 * (B.stack.drop (B.stack.length - len)).length = c.bp.toNat
    rw [List.length_drop]; unfold frameBytes; omega
  · have hj' : (B.stack.drop (B.stack.length - len))[j]? = some (some w) := hj
    rw [List.getElem?_drop] at hj'
    have hj2 := (List.getElem?_eq_some_iff.mp hj').1
    have e' : a.toNat = (ml.reg 4).toNat + 8 * (B.stack.length - len + j) := by omega
    rw [rd a (by omega) (by omega)]; exact hB.stk _ w hj' a e'
  · dsimp only at e hi; rw [rd a (by omega) (by omega)]; exact hB.slots i w hi hw a e
  · dsimp only at e; rw [rd a (by omega) (by omega)]; exact hB.rbx a e
  · dsimp only at h1 h2; rw [hag x (by omega) (by omega) h2]; exact hB.up x h1 h2

end Mvmproof
