import Mvmproof.Proofs.Handler
import Mvmproof.Proofs.CopyArgs

/-!
# The handler traps, run

The memory the helpers leave (`pushM`, `popM`, `saveM`), what the handler stack then holds,
and the runs of `__handler_push`, `__handler_pop` and the three traps' templates.  What a run
changes is said by `Chg`: bytes of a range of the stack (below RSP) and the handler stack's.
-/
namespace Mvmproof
variable [Gca]

/-! ## What changes -/

/-- `M'` is `M` but for the bytes from `lo` to `hi` and the handler stack's. -/
def Chg (fs : UInt64) (lo hi : Nat) (M M' : Nat → UInt8) : Prop :=
  ∀ x : UInt64, ¬ hByte (x - fs).toNat → (x.toNat < lo ∨ hi ≤ x.toNat) → M' x.toNat = M x.toNat

theorem Chg.refl (fs : UInt64) (lo hi : Nat) (M : Nat → UInt8) : Chg fs lo hi M M := fun _ _ _ => rfl

theorem Chg.trans {fs : UInt64} {lo hi : Nat} {M1 M2 M3 : Nat → UInt8} (a : Chg fs lo hi M1 M2)
    (b : Chg fs lo hi M2 M3) : Chg fs lo hi M1 M3 := fun x h1 h2 => (b x h1 h2).trans (a x h1 h2)

theorem Chg.wide {fs : UInt64} {lo hi lo' hi' : Nat} {M M' : Nat → UInt8} (a : Chg fs lo hi M M')
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : Chg fs lo' hi' M M' := fun x hx e => a x hx (by omega)

/-- A word written in the range. -/
theorem Chg.w (fs : UInt64) {lo hi : Nat} (M : Nat → UInt8) {a : UInt64} (v : UInt64) (h1 : lo ≤ a.toNat)
    (h2 : a.toNat + 8 ≤ hi) (h3 : hi ≤ 2 ^ 64) : Chg fs lo hi M (write64 M a v) :=
  fun x _ e => wr_byte _ _ (by omega) (by omega)

/-- A word of the handler stack's written. -/
theorem Chg.h (fs : UInt64) (lo hi : Nat) (M : Nat → UInt8) {a : Nat} (v : UInt64)
    (ha : ∀ i, i < 8 → hByte (a + i)) (ha' : a < 2 ^ 40) : Chg fs lo hi M (write64 M (fs + UInt64.ofNat a) v) :=
  fun _ hx _ => wrw_other _ _ _ ha ha' hx

/-- The stack from `r` up is kept. -/
theorem Chg.stack {E : Env} (hw : E.Hw) {lo hi : Nat} {M M' : Nat → UInt8} (h : Chg E.fs lo hi M M')
    {r : Nat} (hr : hi ≤ r) (hl : E.lo ≤ r) (hh : E.hi < 2 ^ 64) : ∀ x : Nat, r ≤ x → x < E.hi → M' x = M x := by
  intro x h1 h2
  have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have := h (UInt64.ofNat x) (hw.not (.inl (by rw [e]; omega))) (by rw [e]; omega)
  rwa [e] at this

/-- Bytes outside the stack and the tables are kept. -/
theorem Chg.out {E : Env} (hw : E.Hw) {lo hi : Nat} {M M' : Nat → UInt8} (h : Chg E.fs lo hi M M')
    (hl : E.lo ≤ lo) (hh : hi ≤ E.hi) : ∀ x : UInt64, x.toNat < E.lo ∨ E.hi ≤ x.toNat → ¬ E.T x →
      M' x.toNat = M x.toNat :=
  fun x h1 h2 => h x (hw.not (.inr h2)) (by omega)

/-- The activation, the handler stack's bytes now `HM`, the registers as they were, the flags lost. -/
theorem ARep.chg {E : Env} (hw : E.Hw) {c : Ctx} (hc : c.toEnv = E) {k : Nat → Bool} {A : Act} {m m' : X}
    (h : ARep c k A m) {lo : Nat} (hl : c.lo ≤ lo) (hC : Chg c.fs lo (m.reg 4).toNat m.mem m'.mem)
    (hr : m'.reg = m.reg) {HM : Nat → UInt8} (hH : ∀ x, c.H x → m'.mem x.toNat = HM x.toNat)
    (hd : Nat) {fp : Nat → Option FV} : ARep { c with HM := HM } k { A with s := A.s.clobber, hd := hd, fp := fp } m' := by
  subst hc
  have hg := h.geo; have hb := h.bp_big; have ht := h.top; have hh := h.hi; have hlo := h.low
  unfold frameBytes at hg hb
  have st := hC.stack hw (r := (m.reg 4).toNat) (Nat.le_refl _) hlo hh
  have rd : ∀ a : UInt64, (m.reg 4).toNat ≤ a.toNat → a.toNat + 8 ≤ c.hi → read64 m'.mem a = read64 m.mem a :=
    fun a h1 h2 => rd_congr (by omega) fun x hx1 hx2 => st x (by omega) (by omega)
  refine ⟨fun v hv hk => ?_, clobbered _ _, by rw [hr]; exact h.bp, by rw [hr]; exact h.geo,
    by rw [hr]; exact hlo, ht, hh, fun x hx hT => ?_, fun j w hj a e => ?_, fun i w hi hw' a e => ?_, fun a e => ?_,
    fun x h1 h2 => ?_, h.args, fun w hw' => by rw [hr]; exact h.cenv w hw', hH⟩
  · show vget m' v = A.s.reg v
    rw [← h.regs v hv hk]
    cases hp : phys v with
    | some p => rw [vget_phys hp, vget_phys hp, hr]
    | none =>
      have hs := phys_none hv hp
      have ⟨l, _⟩ := h.slotIn hs (i := 0) (by decide)
      have ⟨_, u7⟩ := h.slotIn hs (i := 7) (by decide)
      have sl := slot_toNat (m := m) hs (by rw [h.bp]; omega)
      have := spilled_range hs
      rw [h.bp] at sl
      rw [show vslot m v + (0 : Nat).toUInt64 = vslot m v from UInt64.add_zero _] at l
      rw [vget_spill hp, vget_spill hp, vslot_regs (show m'.reg 5 = m.reg 5 by rw [hr]), rd _ l (by omega)]
  · show _ = A.s.mem _; rw [hC.out hw hl (by omega) x hx hT]; exact h.heap x hx hT
  · have hj' := (List.getElem?_eq_some_iff.mp hj).1
    have hj' : j < A.stack.length := hj'
    rw [hr] at e
    rw [rd a (by omega) (by omega)]; exact h.stk j w hj a e
  · dsimp only at e hi; rw [rd a (by omega) (by omega)]; exact h.slots i w hi hw' a e
  · dsimp only at e; rw [rd a (by omega) (by omega)]; exact h.rbx a e
  · dsimp only at h1 h2; rw [st x (by omega) h2]; exact h.up x h1 h2

/-! ## The push -/

/-- The memory `__handler_push` leaves at depth `d`: the armed frame to frame `d`, depth `d + 1`. -/
def pushM (fs : UInt64) (M : Nat → UInt8) (d : Nat) : Nat → UInt8 :=
  let M1 := write64 M (fs + UInt64.ofNat (hFr + 32 * d)) (read64 M (fs + UInt64.ofNat 0x10000180))
  let M2 := write64 M1 (fs + UInt64.ofNat (hFr + 32 * d + 8)) (read64 M1 (fs + UInt64.ofNat (0x10000180 + 8)))
  let M3 := write64 M2 (fs + UInt64.ofNat (hFr + 32 * d + 16)) (read64 M2 (fs + UInt64.ofNat (0x10000180 + 16)))
  let M4 := write64 M3 (fs + UInt64.ofNat (hFr + 32 * d + 24)) (read64 M3 (fs + UInt64.ofNat (0x10000180 + 24)))
  write64 M4 (fs + UInt64.ofNat 0x10000400) (UInt64.ofNat (d + 1))

theorem pushM_chg (fs : UInt64) (lo hi : Nat) (M : Nat → UInt8) {d : Nat} (hd : d < 512) :
    Chg fs lo hi M (pushM fs M d) := by
  have hor := hFr_or
  unfold pushM
  refine ((((Chg.h _ _ _ _ _ ?_ ?_).trans (Chg.h _ _ _ _ _ ?_ ?_)).trans (Chg.h _ _ _ _ _ ?_ ?_)).trans
    (Chg.h _ _ _ _ _ ?_ ?_)).trans (Chg.h _ _ _ _ _ ?_ ?_) <;>
    first | (intro i hi; unfold hByte; omega) | omega

theorem pushM_win {fs : UInt64} {M : Nat → UInt8} {d : Nat} {L : List Hfr} {f : Hfr} (hd : d < 512)
    (hL : L.length = d + 1) (hW : Win fs L M) (hf : L.getLast? = some f) : Win fs (L ++ [f]) (pushM fs M d) := by
  obtain ⟨h1, h2, h3, h4⟩ := hW
  have hor := hFr_or
  have ha := h3 f hf
  rw [hArmed_eq, frameAt_eq] at ha
  unfold pushM
  refine ⟨?_, fun i hi => ?_, fun f' hf' => ?_, fun hB => ?_⟩
  · rw [hDepth_eq, read64_write64, List.length_append, hL]; rfl
  · simp only [List.length_append, List.length_singleton, hL] at hi
    rw [frames_eq, frameAt_w _ _ _ (by omega) (by omega) (by omega)]
    by_cases e : i < d
    · rw [frameAt_w _ _ _ (by omega) (by omega) (by omega), frameAt_w _ _ _ (by omega) (by omega) (by omega),
        frameAt_w _ _ _ (by omega) (by omega) (by omega), frameAt_w _ _ _ (by omega) (by omega) (by omega),
        List.getElem_append_left (by omega), ← frames_eq]
      exact h2 i (by omega)
    · have e : i = d := by omega
      subst e
      have lf : L[i]'(by omega) = f := by
        rw [List.getLast?_eq_getElem?] at hf; simp only [hL, Nat.add_sub_cancel] at hf
        exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hf)
      rw [List.getElem_append_left (by omega), lf, ← ha, frameAt_eq]
      simp only [rdw _ _ _ (a := hFr + 32 * i + 24) (b := hFr + 32 * i) (by omega) (by omega) (by omega),
        rdw _ _ _ (a := hFr + 32 * i + 24) (b := hFr + 32 * i + 8) (by omega) (by omega) (by omega),
        rdw _ _ _ (a := hFr + 32 * i + 24) (b := hFr + 32 * i + 16) (by omega) (by omega) (by omega),
        rdw _ _ _ (a := hFr + 32 * i + 16) (b := hFr + 32 * i) (by omega) (by omega) (by omega),
        rdw _ _ _ (a := hFr + 32 * i + 16) (b := hFr + 32 * i + 8) (by omega) (by omega) (by omega),
        rdw _ _ _ (a := hFr + 32 * i + 8) (b := hFr + 32 * i) (by omega) (by omega) (by omega),
        rdw _ _ _ (a := hFr + 32 * i + 16) (b := 0x10000180 + 24) (by omega) (by omega) (by omega),
        rdw _ _ _ (a := hFr + 32 * i + 8) (b := 0x10000180 + 24) (by omega) (by omega) (by omega),
        rdw _ _ _ (a := hFr + 32 * i) (b := 0x10000180 + 24) (by omega) (by omega) (by omega),
        rdw _ _ _ (a := hFr + 32 * i + 8) (b := 0x10000180 + 16) (by omega) (by omega) (by omega),
        rdw _ _ _ (a := hFr + 32 * i) (b := 0x10000180 + 16) (by omega) (by omega) (by omega),
        rdw _ _ _ (a := hFr + 32 * i) (b := 0x10000180 + 8) (by omega) (by omega) (by omega),
        read64_write64]
  · have : f' = f := by simp at hf'; exact hf'.symm
    subst this
    rw [hArmed_eq, frameAt_w _ _ _ (by omega) (by omega) (by omega), frameAt_w _ _ _ (by omega) (by omega) (by omega),
      frameAt_w _ _ _ (by omega) (by omega) (by omega), frameAt_w _ _ _ (by omega) (by omega) (by omega),
      frameAt_w _ _ _ (by omega) (by omega) (by omega), frameAt_eq, ha]
  · have := hFr_bare hB
    rw [rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega)]
    exact h4 hB

/-! ## Stepping through a template -/

theorem dropH {code rest T : List UInt8} {base a : Nat} (hd : code.drop (a - base) = T ++ rest)
    (hb : base ≤ a) {o : Nat} (ho : o ≤ T.length) : code.drop (a + o - base) = T.drop o ++ rest := by
  rw [show a + o - base = (a - base) + o by omega, ← List.drop_drop, hd, List.drop_append_of_le_length ho]

/-- The instruction at `a + o` of the template `T` at `a`. -/
theorem stepH {code rest T : List UInt8} {base a : Nat} (hd : code.drop (a - base) = T ++ rest)
    (hb : base ≤ a) {o : Nat} (ho : o ≤ T.length) {i : Instr} {len : Nat} {P : X → Prop} {m : X}
    (hf : fetch (a + o) (T.drop o ++ rest) = some (i, len)) (hm : m.rip = a + o)
    (hex : ∃ m', Exec (a + o + len) i m m') (h : ∀ m', Exec (a + o + len) i m m' → Reaches code base P m') :
    Reaches code base P m :=
  Reaches.atF hm (by omega) (by rw [dropH hd hb ho]; exact hf) hex h

section fetches
variable (h : Nat) (r : List UInt8)
theorem fP0 : fetch h (hPushT.drop 0 ++ r) = some (.loadFsAbs 10 hDepth, 9) := rfl
theorem fP9 : fetch h (hPushT.drop 9 ++ r) = some (.aluImm .cmp 10 512, 7) := rfl
theorem fP16 : fetch h (hPushT.drop 16 ++ r) = some (.jcc .ae (h + 6 + 82), 6) := rfl
theorem fP22 : fetch h (hPushT.drop 22 ++ r) = some (.imulImm 11 10 32, 4) := rfl
theorem fP26 : fetch h (hPushT.drop 26 ++ r) = some (.aluImm .add 11 0x10001000, 7) := rfl
theorem fP33 : fetch h (hPushT.drop 33 ++ r) = some (.loadFsAbs 0 hArmed, 9) := rfl
theorem fP42 : fetch h (hPushT.drop 42 ++ r) = some (.storeRFs 11 0 0, 4) := rfl
theorem fP46 : fetch h (hPushT.drop 46 ++ r) = some (.loadFsAbs 0 (hArmed + 8), 9) := rfl
theorem fP55 : fetch h (hPushT.drop 55 ++ r) = some (.storeRFs 11 8 0, 5) := rfl
theorem fP60 : fetch h (hPushT.drop 60 ++ r) = some (.loadFsAbs 0 (hArmed + 16), 9) := rfl
theorem fP69 : fetch h (hPushT.drop 69 ++ r) = some (.storeRFs 11 16 0, 5) := rfl
theorem fP74 : fetch h (hPushT.drop 74 ++ r) = some (.loadFsAbs 0 (hArmed + 24), 9) := rfl
theorem fP83 : fetch h (hPushT.drop 83 ++ r) = some (.storeRFs 11 24 0, 5) := rfl
theorem fP88 : fetch h (hPushT.drop 88 ++ r) = some (.inc 10, 3) := rfl
theorem fP91 : fetch h (hPushT.drop 91 ++ r) = some (.storeFsAbs hDepth 10, 9) := rfl
theorem fP100 : fetch h (hPushT.drop 100 ++ r) = some (.alu .xor 11 11, 3) := rfl
theorem fP103 : fetch h (hPushT.drop 103 ++ r) = some (.ret, 1) := rfl
end fetches

theorem lPush : hPushT.length = 104 := rfl

theorem addL8 (n : Nat) : UInt64.ofNat n + 8 = UInt64.ofNat (n + 8) := by rw [UInt64.ofNat_add]; rfl
theorem addL16 (n : Nat) : UInt64.ofNat n + 16 = UInt64.ofNat (n + 16) := by rw [UInt64.ofNat_add]; rfl
theorem addL24 (n : Nat) : UInt64.ofNat n + 24 = UInt64.ofNat (n + 24) := by rw [UInt64.ofNat_add]; rfl
theorem ofNat_succ' (d : Nat) : UInt64.ofNat d + 1 = UInt64.ofNat (d + 1) := by rw [UInt64.ofNat_add]; rfl
theorem hArmed8 : hArmed + 8 = UInt64.ofNat (0x10000180 + 8) := rfl
theorem hArmed16 : hArmed + 16 = UInt64.ofNat (0x10000180 + 16) := rfl
theorem hArmed24 : hArmed + 24 = UInt64.ofNat (0x10000180 + 24) := rfl

theorem frameAddr (fs : UInt64) (d : Nat) (hd : d < 512) (o : UInt64) :
    fs + (UInt64.ofNat d * 32 + hFrames + o) = fs + (UInt64.ofNat (hFr + 32 * d) + o) := by
  rw [UInt64.ofNat_add, show (UInt64.ofNat (32 * d)) = UInt64.ofNat d * 32 by
    rw [UInt64.ofNat_mul, UInt64.mul_comm]; rfl, UInt64.add_comm (UInt64.ofNat hFr)]; rfl

theorem hFramesH (hB : bareM = false) : hFrames = 0x10001000 := by unfold hFrames; rw [(hFr_hosted hB).1]; rfl

theorem frameAddr0 (fs : UInt64) (d : Nat) (hd : d < 512) :
    fs + (UInt64.ofNat d * 32 + hFrames) = fs + UInt64.ofNat (hFr + 32 * d) := by
  have := frameAddr fs d hd 0; simp only [UInt64.add_zero] at this; exact this

/-- Words of the window are not where the return address is. -/
def NoH (fs a : UInt64) : Prop := ∀ i : Nat, i < 8 → ¬ hByte (a + i.toUInt64 - fs).toNat

/-- A word not of the handler stack's does not meet one that is. -/
theorem NoH.dj {fs a : UInt64} (h : NoH fs a) {b : Nat} (hb : ∀ i, i < 8 → hByte (b + i)) (hb' : b < 2 ^ 40) :
    Dj a (fs + UInt64.ofNat b) := by
  have eb : (UInt64.ofNat b).toNat = b := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · refine Nat.le_of_not_lt fun hc => h _ hc ?_
    rw [show (fs + UInt64.ofNat b - a).toNat.toUInt64 = fs + UInt64.ofNat b - a from UInt64.ofNat_toNat,
      UInt64.add_comm a, UInt64.sub_add_cancel, add_sub_left', eb]
    exact hb 0 (by decide)
  · refine Nat.le_of_not_lt fun hc => h 0 (by decide) ?_
    have ea : a = fs + UInt64.ofNat (b + (a - (fs + UInt64.ofNat b)).toNat) := by
      rw [UInt64.ofNat_add, UInt64.ofNat_toNat, ← UInt64.add_assoc, UInt64.add_comm _ (a - _), UInt64.sub_add_cancel]
    rw [show ((0 : Nat).toUInt64) = 0 from rfl, UInt64.add_zero, ea, add_sub_left', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega)]
    exact hb _ hc

theorem NoH.read {fs a : UInt64} (h : NoH fs a) {lo hi : Nat} {M M' : Nat → UInt8} (hc : Chg fs lo hi M M')
    (hr : ∀ i : Nat, i < 8 → (a + i.toUInt64).toNat < lo ∨ hi ≤ (a + i.toUInt64).toNat) : read64 M' a = read64 M a :=
  read64_agree fun i hi => hc _ (h i hi) (hr i hi)

theorem exec_cmpImm {next d : Nat} {imm : UInt64} {m m' : X} (h : Exec next (.aluImm .cmp d imm) m m') :
    m' = { m with rip := next }.setFlags (Alu.flags .cmp (m.reg d) imm) := by
  cases h with
  | aluImm h => exact absurd rfl h
  | cmpImm => rfl

set_option maxHeartbeats 1000000 in
/-- `__handler_push` at depth `d` under 512: back at the return address, RAX, R10, R11 and the
flags changed, the memory `pushM`. -/
theorem push_run (hB : bareM = false) {code rest : List UInt8} {base e : Nat} (hd : code.drop (e - base) = hPushT ++ rest)
    (hb : base ≤ e) {m : X} (hm : m.rip = e) {d : Nat} (hdp : read64 m.mem (m.fs + hDepth) = UInt64.ofNat d)
    (h5 : d < 512) (hr : NoH m.fs (m.reg 4)) :
    Reaches code base (fun m' => m'.rip = (read64 m.mem (m.reg 4)).toNat ∧ m'.reg 4 = m.reg 4 + 8 ∧
      (∀ p, p ≠ 0 → p ≠ 4 → p ≠ 10 → p ≠ 11 → m'.reg p = m.reg p) ∧ m'.mem = pushM m.fs m.mem d ∧
      m'.fs = m.fs) m := by
  refine stepH hd hb (by rw [lPush]; omega) (fP0 _ _) hm ⟨_, .loadFsAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPush]; omega) (fP9 _ _) rfl ⟨_, .cmpImm⟩ fun m1 hx => ?_
  obtain rfl := exec_cmpImm hx
  clear hx
  refine stepH hd hb (by rw [lPush]; omega) (fP16 _ _) rfl ⟨_, .jcc⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPush]; omega) (fP22 _ _) (by
    show (if _ then _ else _) = _
    rw [if_neg]
    simp only [Cc.holds, X.setFlags, Alu.flags, upd_eq, hdp, Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_false,
      decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.reducePow]
    simp [Nat.mod_eq_of_lt (show d < 18446744073709551616 by omega), h5]) ⟨_, .imulImm (zf := false) (sf := false)⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPush]; omega) (fP26 _ _) rfl ⟨_, .aluImm (by decide)⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPush]; omega) (fP33 _ _) rfl ⟨_, .loadFsAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPush]; omega) (fP42 _ _) rfl ⟨_, .storeRFs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPush]; omega) (fP46 _ _) rfl ⟨_, .loadFsAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPush]; omega) (fP55 _ _) rfl ⟨_, .storeRFs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPush]; omega) (fP60 _ _) rfl ⟨_, .loadFsAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPush]; omega) (fP69 _ _) rfl ⟨_, .storeRFs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPush]; omega) (fP74 _ _) rfl ⟨_, .loadFsAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPush]; omega) (fP83 _ _) rfl ⟨_, .storeRFs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPush]; omega) (fP88 _ _) rfl ⟨_, .inc⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPush]; omega) (fP91 _ _) rfl ⟨_, .storeFsAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPush]; omega) (fP100 _ _) rfl ⟨_, .alu (by decide)⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPush]; omega) (fP103 _ _) rfl ⟨_, .ret⟩ fun m1 hx => ?_
  cases hx
  refine .done ((fun hM => ⟨?_, ?_, fun p p0 p4 p10 p11 => ?_, hM, rfl⟩) ?_)
  · show write64 _ _ _ = _
    simp only [upd, ↓reduceIte, Nat.reduceEqDiff, X.setFlags, Alu.val, hdp]
    simp only [← hFramesH hB, frameAddr _ _ h5, UInt64.add_zero, frameAddr0 _ _ h5, addL8, addL16, addL24, hArmed8, hArmed16, hArmed24,
      hArmed_eq, hDepth_eq, pushM, ofNat_succ']
  · dsimp only; rw [hM]; simp only [upd, ↓reduceIte, Nat.reduceEqDiff, X.setFlags]
    rw [NoH.read hr (pushM_chg _ 0 0 _ h5) (fun _ _ => .inr (Nat.zero_le _))]
  · simp only [upd, ↓reduceIte, Nat.reduceEqDiff, X.setFlags]
  · simp only [upd, p0, p4, p10, p11, ↓reduceIte, Nat.reduceEqDiff, X.setFlags]

/-! ## The pop -/

/-- The memory `__handler_pop` leaves at depth `j + 1` (after its pushes): depth `j`, frame `j` armed. -/
def popM (fs : UInt64) (M : Nat → UInt8) (j : Nat) : Nat → UInt8 :=
  let M1 := write64 M (fs + UInt64.ofNat 0x10000400) (UInt64.ofNat j)
  let M2 := write64 M1 (fs + UInt64.ofNat 0x10000180) (read64 M1 (fs + UInt64.ofNat (hFr + 32 * j)))
  let M3 := write64 M2 (fs + UInt64.ofNat (0x10000180 + 8)) (read64 M2 (fs + UInt64.ofNat (hFr + 32 * j + 8)))
  let M4 := write64 M3 (fs + UInt64.ofNat (0x10000180 + 16)) (read64 M3 (fs + UInt64.ofNat (hFr + 32 * j + 16)))
  write64 M4 (fs + UInt64.ofNat (0x10000180 + 24)) (read64 M4 (fs + UInt64.ofNat (hFr + 32 * j + 24)))

theorem popM_chg (fs : UInt64) (lo hi : Nat) (M : Nat → UInt8) (j : Nat) : Chg fs lo hi M (popM fs M j) := by
  have hor := hFr_or
  unfold popM
  refine ((((Chg.h _ _ _ _ _ ?_ ?_).trans (Chg.h _ _ _ _ _ ?_ ?_)).trans (Chg.h _ _ _ _ _ ?_ ?_)).trans
    (Chg.h _ _ _ _ _ ?_ ?_)).trans (Chg.h _ _ _ _ _ ?_ ?_) <;>
    first | (intro i hi; unfold hByte; omega) | omega

theorem popM_win {fs : UInt64} {M : Nat → UInt8} {j : Nat} {L : List Hfr} (hj : j < 512)
    (hL : L.length = j + 2) (hW : Win fs L M) : Win fs L.dropLast (popM fs M j) := by
  obtain ⟨h1, h2, h3, h4⟩ := hW
  have hor := hFr_or
  unfold popM
  refine ⟨?_, fun i hi => ?_, fun f hf => ?_, fun hB => ?_⟩
  · rw [hDepth_eq, rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega),
      rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega), read64_write64,
      List.length_dropLast, hL]; rfl
  · simp only [List.length_dropLast, hL] at hi
    rw [frames_eq, frameAt_w _ _ _ (by omega) (by omega) (by omega), frameAt_w _ _ _ (by omega) (by omega) (by omega),
      frameAt_w _ _ _ (by omega) (by omega) (by omega), frameAt_w _ _ _ (by omega) (by omega) (by omega),
      frameAt_w _ _ _ (by omega) (by omega) (by omega), List.getElem_dropLast, ← frames_eq]
    exact h2 i (by omega)
  · have lf : L[j]'(by omega) = f := by
      rw [List.getLast?_eq_getElem?] at hf; simp only [List.length_dropLast, hL] at hf
      rw [show j + 2 - 1 - 1 = j by omega] at hf
      rw [← List.getElem_dropLast (by simp [hL])]
      exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hf)
    have hfr := h2 j (by omega)
    rw [lf, frames_eq, frameAt_eq] at hfr
    rw [← hfr, hArmed_eq, frameAt_eq]
    simp only [rdw _ _ _ (a := 0x10000180 + 24) (b := 0x10000180) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000180 + 24) (b := 0x10000180 + 8) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000180 + 24) (b := 0x10000180 + 16) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000180 + 16) (b := 0x10000180) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000180 + 16) (b := 0x10000180 + 8) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000180 + 8) (b := 0x10000180) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000180 + 16) (b := hFr + 32 * j + 24) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000180 + 8) (b := hFr + 32 * j + 24) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000180) (b := hFr + 32 * j + 24) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000400) (b := hFr + 32 * j + 24) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000180 + 8) (b := hFr + 32 * j + 16) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000180) (b := hFr + 32 * j + 16) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000400) (b := hFr + 32 * j + 16) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000180) (b := hFr + 32 * j + 8) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000400) (b := hFr + 32 * j + 8) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000400) (b := hFr + 32 * j) (by omega) (by omega) (by omega),
      read64_write64]
  · have := hFr_bare hB
    rw [rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega)]
    exact h4 hB

section fetches
variable (h : Nat) (r : List UInt8)
set_option maxRecDepth 4000
theorem fQ0 : fetch h (hPopT.drop 0 ++ r) = some (.push 0, 1) := rfl
theorem fQ1 : fetch h (hPopT.drop 1 ++ r) = some (.push 10, 2) := rfl
theorem fQ3 : fetch h (hPopT.drop 3 ++ r) = some (.push 11, 2) := rfl
theorem fQ5 : fetch h (hPopT.drop 5 ++ r) = some (.loadFsAbs 10 hDepth, 9) := rfl
theorem fQ14 : fetch h (hPopT.drop 14 ++ r) = some (.test 10 10, 3) := rfl
theorem fQ17 : fetch h (hPopT.drop 17 ++ r) = some (.jcc .e (h + 6 + 177), 6) := rfl
theorem fQ23 : fetch h (hPopT.drop 23 ++ r) = some (.dec 10, 3) := rfl
theorem fQ26 : fetch h (hPopT.drop 26 ++ r) = some (.storeFsAbs hDepth 10, 9) := rfl
theorem fQ35 : fetch h (hPopT.drop 35 ++ r) = some (.aluImm .cmp 10 512, 7) := rfl
theorem fQ42 : fetch h (hPopT.drop 42 ++ r) = some (.jcc .ae (h + 6 + 71), 6) := rfl
theorem fQ48 : fetch h (hPopT.drop 48 ++ r) = some (.imulImm 11 10 32, 4) := rfl
theorem fQ52 : fetch h (hPopT.drop 52 ++ r) = some (.aluImm .add 11 0x10001000, 7) := rfl
theorem fQ59 : fetch h (hPopT.drop 59 ++ r) = some (.loadFs 10 11 0, 4) := rfl
theorem fQ63 : fetch h (hPopT.drop 63 ++ r) = some (.storeFsAbs hArmed 10, 9) := rfl
theorem fQ72 : fetch h (hPopT.drop 72 ++ r) = some (.loadFs 10 11 8, 5) := rfl
theorem fQ77 : fetch h (hPopT.drop 77 ++ r) = some (.storeFsAbs (hArmed + 8) 10, 9) := rfl
theorem fQ86 : fetch h (hPopT.drop 86 ++ r) = some (.loadFs 10 11 16, 5) := rfl
theorem fQ91 : fetch h (hPopT.drop 91 ++ r) = some (.storeFsAbs (hArmed + 16) 10, 9) := rfl
theorem fQ100 : fetch h (hPopT.drop 100 ++ r) = some (.loadFs 10 11 24, 5) := rfl
theorem fQ105 : fetch h (hPopT.drop 105 ++ r) = some (.storeFsAbs (hArmed + 24) 10, 9) := rfl
theorem fQ114 : fetch h (hPopT.drop 114 ++ r) = some (.jmp (h + 5 + 94), 5) := rfl
theorem fQ213 : fetch h (hPopT.drop 213 ++ r) = some (.pop 11, 2) := rfl
theorem fQ215 : fetch h (hPopT.drop 215 ++ r) = some (.pop 10, 2) := rfl
theorem fQ217 : fetch h (hPopT.drop 217 ++ r) = some (.pop 0, 1) := rfl
theorem fQ218 : fetch h (hPopT.drop 218 ++ r) = some (.ret, 1) := rfl
end fetches

set_option maxRecDepth 4000 in
theorem lPop : hPopT.length = 219 := rfl

theorem u_s8 (a : UInt64) : a - 8 - 8 = a - 16 := by rw [sub_sub']; rfl
theorem u_s16 (a : UInt64) : a - 16 - 8 = a - 24 := by rw [sub_sub']; rfl
theorem u_a24 (a : UInt64) : a - 24 + 8 = a - 16 :=
  UInt64.toNat_inj.mp (by simp only [UInt64.toNat_add, UInt64.toNat_sub, UInt64.reduceToNat]; have := toNat_lt64 a; omega)
theorem u_a16 (a : UInt64) : a - 16 + 8 = a - 8 :=
  UInt64.toNat_inj.mp (by simp only [UInt64.toNat_add, UInt64.toNat_sub, UInt64.reduceToNat]; have := toNat_lt64 a; omega)
theorem u_a8 (a : UInt64) : a - 8 + 8 = a := UInt64.sub_add_cancel a 8

theorem ofNat_pred' (j : Nat) : UInt64.ofNat (j + 1) - 1 = UInt64.ofNat j := by rw [UInt64.ofNat_add]; simp

/-- The pop's last four: the three words back, the return. -/
theorem pop_tail {code rest : List UInt8} {base e : Nat} (hd : code.drop (e - base) = hPopT ++ rest)
    (hb : base ≤ e) {m1 : X} {rsp : UInt64} {Mf : Nat → UInt8} {r0 r10 r11 : UInt64}
    (hm : m1.rip = e + 213) (r4 : m1.reg 4 = rsp - 24) (hM : m1.mem = Mf)
    (h0 : read64 Mf (rsp - 8) = r0) (h10 : read64 Mf (rsp - 16) = r10) (h11 : read64 Mf (rsp - 24) = r11) :
    Reaches code base (fun m' => m'.rip = (read64 Mf rsp).toNat ∧ m'.reg 4 = rsp + 8 ∧ m'.reg 0 = r0 ∧
      m'.reg 10 = r10 ∧ m'.reg 11 = r11 ∧ (∀ p, p ≠ 0 → p ≠ 4 → p ≠ 10 → p ≠ 11 → m'.reg p = m1.reg p) ∧
      m'.mem = Mf ∧ m'.fs = m1.fs) m1 := by
  refine stepH hd hb (by rw [lPop]; omega) (fQ213 _ _) hm ⟨_, .pop (by decide)⟩ fun m2 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ215 _ _) rfl ⟨_, .pop (by decide)⟩ fun m2 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ217 _ _) rfl ⟨_, .pop (by decide)⟩ fun m2 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ218 _ _) rfl ⟨_, .ret⟩ fun m2 hx => ?_
  cases hx
  refine .done ⟨?_, ?_, ?_, ?_, ?_, fun p p0 p4 p10 p11 => ?_, hM, rfl⟩
  all_goals first
    | simp only [upd, ↓reduceIte, Nat.reduceEqDiff, r4, u_a24, u_a16, u_a8, hM, h0, h10, h11]; done
    | simp only [upd, ↓reduceIte, p0, p4, p10, p11]

set_option maxHeartbeats 400000 in
/-- `__handler_pop` at depth `j + 1`, `j` under 512: back at the return address, every register
kept, the memory `popM` after the pushes of RAX, R10 and R11. -/
theorem pop_run (hB : bareM = false) {code rest : List UInt8} {base e : Nat} (hd : code.drop (e - base) = hPopT ++ rest)
    (hb : base ≤ e) {m : X} (hm : m.rip = e) {j : Nat} (hdp : read64 m.mem (m.fs + hDepth) = UInt64.ofNat (j + 1))
    (h5 : j < 512) (h24 : 24 ≤ (m.reg 4).toNat) (htop : (m.reg 4).toNat + 8 ≤ 2 ^ 64) (hr : NoH m.fs (m.reg 4)) (hr8 : NoH m.fs (m.reg 4 - 8))
    (hr16 : NoH m.fs (m.reg 4 - 16)) (hr24 : NoH m.fs (m.reg 4 - 24)) :
    Reaches code base (fun m' => m'.rip = (read64 m.mem (m.reg 4)).toNat ∧ m'.reg 4 = m.reg 4 + 8 ∧
      (∀ p, p ≠ 4 → m'.reg p = m.reg p) ∧
      m'.mem = popM m.fs (write64 (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 0)) (m.reg 4 - 16) (m.reg 10))
        (m.reg 4 - 24) (m.reg 11)) j ∧ m'.fs = m.fs) m := by
  refine stepH hd hb (by rw [lPop]; omega) (fQ0 _ _) hm ⟨_, .push⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ1 _ _) rfl ⟨_, .push⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ3 _ _) rfl ⟨_, .push⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ5 _ _) rfl ⟨_, .loadFsAbs⟩ fun m1 hx => ?_
  cases hx
  have hdp' : ∀ v1 v2 v3, read64 (write64 (write64 (write64 m.mem (m.reg 4 - 8) v1) (m.reg 4 - 16) v2)
      (m.reg 4 - 24) v3) (m.fs + hDepth) = UInt64.ofNat (j + 1) := by
    intro v1 v2 v3
    have hh : ∀ i, i < 8 → hByte (0x10000400 + i) := fun i hi => by unfold hByte; omega
    rw [hDepth_eq, read64_write64_dj _ _ (hr24.dj hh (by omega)), read64_write64_dj _ _ (hr16.dj hh (by omega)),
      read64_write64_dj _ _ (hr8.dj hh (by omega)), ← hDepth_eq, hdp]
  refine stepH hd hb (by rw [lPop]; omega) (fQ14 _ _) rfl ⟨_, .test⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ17 _ _) rfl ⟨_, .jcc⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ23 _ _) (by
    dsimp only
    rw [if_neg]
    simp only [Cc.holds, X.setFlags, Alu.flags, Alu.val, upd, ↓reduceIte, Nat.reduceEqDiff, UInt64.and_self, u_s8, u_s16, hdp']
    simp [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j + 1 < 18446744073709551616 by omega)]) ⟨_, .dec⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ26 _ _) rfl ⟨_, .storeFsAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ35 _ _) rfl ⟨_, .cmpImm⟩ fun m1 hx => ?_
  obtain rfl := exec_cmpImm hx
  clear hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ42 _ _) rfl ⟨_, .jcc⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ48 _ _) (by
    dsimp only
    rw [if_neg]
    simp only [Cc.holds, X.setFlags, Alu.flags, Alu.val, upd, ↓reduceIte, Nat.reduceEqDiff, u_s8, u_s16, hdp', ofNat_pred']
    simp [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j < 18446744073709551616 by omega), h5]) ⟨_, .imulImm (zf := false) (sf := false)⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ52 _ _) rfl ⟨_, .aluImm (by decide)⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ59 _ _) rfl ⟨_, .loadFs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ63 _ _) rfl ⟨_, .storeFsAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ72 _ _) rfl ⟨_, .loadFs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ77 _ _) rfl ⟨_, .storeFsAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ86 _ _) rfl ⟨_, .loadFs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ91 _ _) rfl ⟨_, .storeFsAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ100 _ _) rfl ⟨_, .loadFs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ105 _ _) rfl ⟨_, .storeFsAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPop]; omega) (fQ114 _ _) rfl ⟨_, .jmp⟩ fun m1 hx => ?_
  cases hx
  have e8 := sub8_toNat (r := m.reg 4) (by omega)
  have e16 : (m.reg 4 - 16).toNat = (m.reg 4).toNat - 16 := by
    simp only [UInt64.toNat_sub, UInt64.reduceToNat]; omega
  have e24 : (m.reg 4 - 24).toNat = (m.reg 4).toNat - 24 := by
    simp only [UInt64.toNat_sub, UInt64.reduceToNat]; omega
  refine (pop_tail hd hb (rsp := m.reg 4) (r0 := m.reg 0) (r10 := m.reg 10) (r11 := m.reg 11)
    (Mf := popM m.fs (write64 (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 0)) (m.reg 4 - 16) (m.reg 10))
        (m.reg 4 - 24) (m.reg 11)) j) rfl ?_ ?_ ?_ ?_ ?_).trans fun m' h' => ?_
  · simp only [upd, ↓reduceIte, Nat.reduceEqDiff, X.setFlags, u_s8, u_s16]
  · show write64 _ _ _ = _
    simp only [upd, ↓reduceIte, Nat.reduceEqDiff, X.setFlags, Alu.val, u_s8, u_s16, hdp', ofNat_pred']
    simp only [← hFramesH hB, frameAddr _ _ h5, UInt64.add_zero, frameAddr0 _ _ h5, addL8, addL16, addL24, hArmed8, hArmed16,
      hArmed24, hArmed_eq, hDepth_eq, popM]
  · rw [NoH.read hr8 (popM_chg _ 0 0 _ _) (fun _ _ => .inr (Nat.zero_le _)),
      rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · rw [NoH.read hr16 (popM_chg _ 0 0 _ _) (fun _ _ => .inr (Nat.zero_le _)),
      rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · rw [NoH.read hr24 (popM_chg _ 0 0 _ _) (fun _ _ => .inr (Nat.zero_le _)), read64_write64]
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h'
    refine .done ⟨?_, a2, fun p p4 => ?_, a7, a8⟩
    · rw [a1, NoH.read hr (popM_chg _ 0 0 _ _) (fun _ _ => .inr (Nat.zero_le _)),
        rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega),
        rd_other _ _ (by omega) (by omega) (by omega)]
    · by_cases p0 : p = 0
      · subst p0; exact a3
      by_cases p10 : p = 10
      · subst p10; exact a4
      by_cases p11 : p = 11
      · subst p11; exact a5
      rw [a6 p p0 p4 p10 p11]
      simp only [upd, p0, p4, p10, p11, ↓reduceIte, X.setFlags]

/-! ## Window words past stack writes, the armed frame, the scratch -/

theorem rdn {fs a : UInt64} (h : NoH fs a) (M : Nat → UInt8) (v : UInt64) {b : Nat} (hb : ∀ i, i < 8 → hByte (b + i))
    (hb' : b < 2 ^ 40) : read64 (write64 M a v) (fs + UInt64.ofNat b) = read64 M (fs + UInt64.ofNat b) :=
  read64_write64_dj _ _ (h.dj hb hb')

theorem frameAt_noh {fs a : UInt64} (h : NoH fs a) (M : Nat → UInt8) (v : UInt64) {b : Nat}
    (hb : ∀ i, i < 32 → hByte (b + i)) (hb' : b + 32 < 2 ^ 40) :
    frameAt (write64 M a v) (fs + UInt64.ofNat b) = frameAt M (fs + UInt64.ofNat b) := by
  rw [frameAt_eq, frameAt_eq, rdn h _ _ (fun i hi => hb i (by omega)) (by omega),
    rdn h _ _ (fun i hi => by rw [Nat.add_assoc]; exact hb _ (by omega)) (by omega),
    rdn h _ _ (fun i hi => by rw [Nat.add_assoc]; exact hb _ (by omega)) (by omega)]

/-- A stack write keeps the handler stack. -/
theorem Win.noh {fs a : UInt64} (h : NoH fs a) {L : List Hfr} {M : Nat → UInt8} (v : UInt64) (hL : L.length ≤ 513)
    (hW : Win fs L M) : Win fs L (write64 M a v) := by
  obtain ⟨h1, h2, h3, h4⟩ := hW
  have hor := hFr_or
  refine ⟨?_, fun i hi => ?_, fun f hf => ?_, fun hB => ?_⟩
  · rw [hDepth_eq, rdn h _ _ (fun i hi => by unfold hByte; omega) (by omega), ← hDepth_eq]; exact h1
  · rw [frames_eq, frameAt_noh h _ _ (fun j hj => by unfold hByte; omega) (by omega), ← frames_eq]; exact h2 i hi
  · rw [hArmed_eq, frameAt_noh h _ _ (fun j hj => by unfold hByte; omega) (by omega), ← hArmed_eq]; exact h3 f hf
  · have := hFr_bare hB
    rw [rdn h _ _ (fun i hi => by unfold hByte; omega) (by omega)]; exact h4 hB

/-- The armed frame `setjmp` writes: RSP, RBP, RBX, then the resume point. -/
def armM (fs : UInt64) (M : Nat → UInt8) (r b x i : UInt64) : Nat → UInt8 :=
  write64 (write64 (write64 (write64 M (fs + UInt64.ofNat 0x10000180) r) (fs + UInt64.ofNat (0x10000180 + 8)) b)
    (fs + UInt64.ofNat (0x10000180 + 24)) x) (fs + UInt64.ofNat (0x10000180 + 16)) i

theorem armM_chg (fs : UInt64) (lo hi : Nat) (M : Nat → UInt8) (r b x i : UInt64) :
    Chg fs lo hi M (armM fs M r b x i) := by
  unfold armM
  refine (((Chg.h _ _ _ _ _ ?_ ?_).trans (Chg.h _ _ _ _ _ ?_ ?_)).trans (Chg.h _ _ _ _ _ ?_ ?_)).trans
    (Chg.h _ _ _ _ _ ?_ ?_) <;>
    first | (intro i hi; unfold hByte; omega) | omega

theorem Win.arm {fs : UInt64} {M : Nat → UInt8} {L : List Hfr} {f : Hfr} (hL : L.length ≤ 512)
    (hW : Win fs (L ++ [f]) M) (r b x i : UInt64) : Win fs (L ++ [⟨r, b, i⟩]) (armM fs M r b x i) := by
  obtain ⟨h1, h2, h3, h4⟩ := hW
  have hor := hFr_or
  unfold armM
  refine ⟨?_, fun j hj => ?_, fun f' hf' => ?_, fun hB => ?_⟩
  · rw [hDepth_eq, rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega),
      rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega), ← hDepth_eq]
    simpa using h1
  · simp only [List.length_append, List.length_singleton] at hj
    rw [frames_eq, frameAt_w _ _ _ (by omega) (by omega) (by omega), frameAt_w _ _ _ (by omega) (by omega) (by omega),
      frameAt_w _ _ _ (by omega) (by omega) (by omega), frameAt_w _ _ _ (by omega) (by omega) (by omega), ← frames_eq,
      h2 j (by simp; omega), List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
  · have : f' = ⟨r, b, i⟩ := by simp at hf'; exact hf'.symm
    subst this
    rw [hArmed_eq, frameAt_eq]
    simp only [rdw _ _ _ (a := 0x10000180 + 16) (b := 0x10000180) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000180 + 16) (b := 0x10000180 + 8) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000180 + 16) (b := 0x10000180 + 24) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000180 + 24) (b := 0x10000180) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000180 + 24) (b := 0x10000180 + 8) (by omega) (by omega) (by omega),
      rdw _ _ _ (a := 0x10000180 + 8) (b := 0x10000180) (by omega) (by omega) (by omega),
      read64_write64]
  · have := hFr_bare hB
    rw [rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega)]
    exact h4 hB

/-- The armed frame to the scratch words (`longjmp`'s first part). -/
def saveM (fs : UInt64) (M : Nat → UInt8) : Nat → UInt8 :=
  let M1 := write64 M (fs + UInt64.ofNat 0x10000C10) (read64 M (fs + UInt64.ofNat 0x10000180))
  let M2 := write64 M1 (fs + UInt64.ofNat (0x10000C10 + 8)) (read64 M1 (fs + UInt64.ofNat (0x10000180 + 8)))
  let M3 := write64 M2 (fs + UInt64.ofNat (0x10000C10 + 16)) (read64 M2 (fs + UInt64.ofNat (0x10000180 + 16)))
  write64 M3 (fs + UInt64.ofNat (0x10000C10 + 24)) (read64 M3 (fs + UInt64.ofNat (0x10000180 + 24)))

theorem saveM_chg (fs : UInt64) (lo hi : Nat) (M : Nat → UInt8) : Chg fs lo hi M (saveM fs M) := by
  unfold saveM
  refine (((Chg.h _ _ _ _ _ ?_ ?_).trans (Chg.h _ _ _ _ _ ?_ ?_)).trans (Chg.h _ _ _ _ _ ?_ ?_)).trans
    (Chg.h _ _ _ _ _ ?_ ?_) <;>
    first | (intro i hi; unfold hByte; omega) | omega

theorem Win.save {fs : UInt64} {M : Nat → UInt8} {L : List Hfr} (hL : L.length ≤ 513) (hW : Win fs L M) :
    Win fs L (saveM fs M) := by
  obtain ⟨h1, h2, h3, h4⟩ := hW
  have hor := hFr_or
  unfold saveM
  refine ⟨?_, fun j hj => ?_, fun f hf => ?_, fun hB => ?_⟩
  · rw [hDepth_eq, rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega),
      rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega), ← hDepth_eq]; exact h1
  · rw [frames_eq, frameAt_w _ _ _ (by omega) (by omega) (by omega), frameAt_w _ _ _ (by omega) (by omega) (by omega),
      frameAt_w _ _ _ (by omega) (by omega) (by omega), frameAt_w _ _ _ (by omega) (by omega) (by omega), ← frames_eq]
    exact h2 j hj
  · rw [hArmed_eq, frameAt_w _ _ _ (by omega) (by omega) (by omega), frameAt_w _ _ _ (by omega) (by omega) (by omega),
      frameAt_w _ _ _ (by omega) (by omega) (by omega), frameAt_w _ _ _ (by omega) (by omega) (by omega), ← hArmed_eq]
    exact h3 f hf
  · have := hFr_bare hB
    rw [rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega), rdw _ _ _ (by omega) (by omega) (by omega)]
    exact h4 hB

theorem saveM_frame (fs : UInt64) (M : Nat → UInt8) :
    frameAt (saveM fs M) (fs + UInt64.ofNat 0x10000C10) = frameAt M (fs + UInt64.ofNat 0x10000180) := by
  unfold saveM
  rw [frameAt_eq, frameAt_eq]
  simp only [rdw _ _ _ (a := 0x10000C10 + 24) (b := 0x10000C10) (by omega) (by omega) (by omega),
    rdw _ _ _ (a := 0x10000C10 + 24) (b := 0x10000C10 + 8) (by omega) (by omega) (by omega),
    rdw _ _ _ (a := 0x10000C10 + 24) (b := 0x10000C10 + 16) (by omega) (by omega) (by omega),
    rdw _ _ _ (a := 0x10000C10 + 16) (b := 0x10000C10) (by omega) (by omega) (by omega),
    rdw _ _ _ (a := 0x10000C10 + 16) (b := 0x10000C10 + 8) (by omega) (by omega) (by omega),
    rdw _ _ _ (a := 0x10000C10 + 8) (b := 0x10000C10) (by omega) (by omega) (by omega),
    rdw _ _ _ (a := 0x10000C10 + 16) (b := 0x10000180 + 24) (by omega) (by omega) (by omega),
    rdw _ _ _ (a := 0x10000C10 + 8) (b := 0x10000180 + 24) (by omega) (by omega) (by omega),
    rdw _ _ _ (a := 0x10000C10) (b := 0x10000180 + 24) (by omega) (by omega) (by omega),
    rdw _ _ _ (a := 0x10000C10 + 8) (b := 0x10000180 + 16) (by omega) (by omega) (by omega),
    rdw _ _ _ (a := 0x10000C10) (b := 0x10000180 + 16) (by omega) (by omega) (by omega),
    rdw _ _ _ (a := 0x10000C10) (b := 0x10000180 + 8) (by omega) (by omega) (by omega),
    read64_write64]

theorem popM_frame (fs : UInt64) (M : Nat → UInt8) (j : Nat) :
    frameAt (popM fs M j) (fs + UInt64.ofNat 0x10000C10) = frameAt M (fs + UInt64.ofNat 0x10000C10) := by
  have hor := hFr_or
  unfold popM
  rw [frameAt_w _ _ _ (by omega) (by omega) (by omega), frameAt_w _ _ _ (by omega) (by omega) (by omega),
    frameAt_w _ _ _ (by omega) (by omega) (by omega), frameAt_w _ _ _ (by omega) (by omega) (by omega),
    frameAt_w _ _ _ (by omega) (by omega) (by omega)]

/-! ## The traps -/

theorem Chg.w4 (fs : UInt64) (M : Nat → UInt8) {r : UInt64} (h32 : 32 ≤ r.toNat) (v1 v2 v3 v4 : UInt64) :
    Chg fs (r.toNat - 32) r.toNat M
      (write64 (write64 (write64 (write64 M (r - 8) v1) (r - 16) v2) (r - 24) v3) (r - 32) v4) := by
  have := toNat_lt64 r
  have e8 := sub8_toNat (r := r) (by omega)
  have e16 : (r - 16).toNat = r.toNat - 16 := by simp only [UInt64.toNat_sub, UInt64.reduceToNat]; omega
  have e24 : (r - 24).toNat = r.toNat - 24 := by simp only [UInt64.toNat_sub, UInt64.reduceToNat]; omega
  have e32 : (r - 32).toNat = r.toNat - 32 := by simp only [UInt64.toNat_sub, UInt64.reduceToNat]; omega
  have := toNat_lt64 r
  exact (((Chg.w _ _ _ (by omega) (by omega) (by omega)).trans (Chg.w _ _ _ (by omega) (by omega) (by omega))).trans
    (Chg.w _ _ _ (by omega) (by omega) (by omega))).trans (Chg.w _ _ _ (by omega) (by omega) (by omega))

theorem exec_call' {next : Nat} {t : Int} {m m' : X} (h : Exec next (.call t) m m') :
    m'.rip = t.toNat ∧ m'.reg = upd m.reg 4 (m.reg 4 - 8) ∧ m'.mem = write64 m.mem (m.reg 4 - 8) (UInt64.ofNat next) ∧
      m'.fs = m.fs := by
  cases h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem u_s24 (a : UInt64) : a - 24 - 8 = a - 32 := by rw [sub_sub']; rfl
theorem u_a32 (a : UInt64) : a - 32 + 8 = a - 24 :=
  UInt64.toNat_inj.mp (by simp only [UInt64.toNat_add, UInt64.toNat_sub, UInt64.reduceToNat]; have := toNat_lt64 a; omega)

set_option maxHeartbeats 1000000 in
/-- `clear-handler` at depth `j + 1`: the pop, back after the call with every register kept. -/
theorem clear_run (hB : bareM = false) {code rest rest' : List UInt8} {base a e : Nat} {k : Int} (hk : rel32 k) (hne : e ≠ gcA)
    (hd : code.drop (a - base) = clearT k ++ rest) (hb : base ≤ a) (ha : a + 5 < 2 ^ 64)
    (he : code.drop (e - base) = hPopT ++ rest') (hbe : base ≤ e) (hek : (((a + 5 : Nat) : Int) + k).toNat = e)
    {m : X} (hm : m.rip = a) {j : Nat} (hdp : read64 m.mem (m.fs + hDepth) = UInt64.ofNat (j + 1)) (h5 : j < 512)
    (h32 : 32 ≤ (m.reg 4).toNat) (hr8 : NoH m.fs (m.reg 4 - 8)) (hr16 : NoH m.fs (m.reg 4 - 16))
    (hr24 : NoH m.fs (m.reg 4 - 24)) (hr32 : NoH m.fs (m.reg 4 - 32)) :
    Reaches code base (fun m' => m'.rip = a + 5 ∧ m'.reg = m.reg ∧ m'.fs = m.fs ∧
      Chg m.fs ((m.reg 4).toNat - 32) (m.reg 4).toNat m.mem m'.mem ∧
      (∀ L : List Hfr, L.length = j + 2 → Win m.fs L m.mem → Win m.fs L.dropLast m'.mem)) m := by
  have e8 := sub8_toNat (r := m.reg 4) (by omega)
  have lt := toNat_lt64 (m.reg 4)
  have hf0 : fetch (a + 0) ((clearT k).drop 0 ++ rest) = some (.call (((a + 0 + 5 : Nat) : Int) + k), 5) :=
    fetch_call _ _ hk.1 hk.2
  refine stepH hd hb (o := 0) (by simp [clearT]) hf0 hm ⟨_, .call (hek ▸ hne)⟩ fun m1 hx => ?_
  obtain ⟨c1, c2, c3, c4⟩ := exec_call' hx
  have r4 : m1.reg 4 = m.reg 4 - 8 := by rw [c2, upd_eq]
  have u1 : m.reg 4 - 8 - 16 = m.reg 4 - 24 := by rw [sub_sub']; rfl
  have u2 : m.reg 4 - 8 - 24 = m.reg 4 - 32 := by rw [sub_sub']; rfl
  have g : ∀ p, p ≠ 4 → m1.reg p = m.reg p := fun p hp => by rw [c2, upd_ne hp]
  refine (pop_run hB (m := m1) he hbe (by rw [c1, ← hek])
    (by rw [c3, c4, hDepth_eq, rdn hr8 _ _ (fun i hi => by unfold hByte; omega) (by omega), ← hDepth_eq, hdp]) h5
    (by rw [r4]; omega) (by rw [r4]; omega) (by rw [r4, c4]; exact hr8)
    (by rw [r4, c4, u_s8]; exact hr16) (by rw [r4, c4, u1]; exact hr24)
    (by rw [r4, c4, u2]; exact hr32)).mono fun m' ⟨a1, a2, a3, a4, a5⟩ => ?_
  rw [r4, u_a8] at a2
  rw [c3, r4, read64_write64] at a1
  rw [c3, c4, r4, u_s8, u1, u2, g 0 (by decide), g 10 (by decide), g 11 (by decide)] at a4
  refine ⟨?_, funext fun p => ?_, a5.trans c4, ?_, fun L hL hW => ?_⟩
  · rw [a1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha]
  · by_cases p4 : p = 4
    · subst p4; exact a2
    · rw [a3 p p4, g p p4]
  · rw [a4]
    exact (Chg.w4 _ _ h32 _ _ _ _).trans (popM_chg _ _ _ _ _)
  · rw [a4]
    refine popM_win h5 hL ?_
    exact Win.noh hr32 _ (by omega) (Win.noh hr24 _ (by omega) (Win.noh hr16 _ (by omega) (Win.noh hr8 _ (by omega) hW)))

def ljPre : List UInt8 := [0x48, 0xB9] ++ le64 hArmed ++ ljSaveT 0 ++ ljSaveT 8 ++ ljSaveT 16 ++ ljSaveT 24
def ljPost : List UInt8 :=
  [0x64, 0x48, 0x8B, 0x14, 0x25] ++ le32 (hScratch.toNat + 16) ++
  [0x64, 0x48, 0x8B, 0x2C, 0x25] ++ le32 (hScratch.toNat + 8) ++
  [0x64, 0x48, 0x8B, 0x1C, 0x25] ++ le32 (hScratch.toNat + 24) ++
  [0x64, 0x48, 0x8B, 0x24, 0x25] ++ le32 hScratch.toNat ++
  [0xB8, 0x09, 0x10, 0xAD, 0xDE, 0xFF, 0xE2]
theorem longjmpT_eq (k : Int) : longjmpT k = ljPre ++ eCallTo k ++ ljPost := by
  simp only [longjmpT, ljPre, ljPost, eCallTo, List.append_assoc]
theorem lPre : ljPre.length = 65 := rfl
theorem lPost : ljPost.length = 43 := rfl

section fetches
variable (h : Nat) (r : List UInt8) (k : Int)
set_option maxHeartbeats 1000000
theorem fL0 : fetch h ((longjmpT k).drop 0 ++ r) = some (.movImm 1 hArmed, 10) := rfl
theorem fL10 : fetch h ((longjmpT k).drop 10 ++ r) = some (.loadFs 2 1 0, 4) := rfl
theorem fL14 : fetch h ((longjmpT k).drop 14 ++ r) = some (.storeFsAbs hScratch 2, 9) := rfl
theorem fL23 : fetch h ((longjmpT k).drop 23 ++ r) = some (.loadFs 2 1 8, 5) := rfl
theorem fL28 : fetch h ((longjmpT k).drop 28 ++ r) = some (.storeFsAbs (hScratch + 8) 2, 9) := rfl
theorem fL37 : fetch h ((longjmpT k).drop 37 ++ r) = some (.loadFs 2 1 16, 5) := rfl
theorem fL42 : fetch h ((longjmpT k).drop 42 ++ r) = some (.storeFsAbs (hScratch + 16) 2, 9) := rfl
theorem fL51 : fetch h ((longjmpT k).drop 51 ++ r) = some (.loadFs 2 1 24, 5) := rfl
theorem fL56 : fetch h ((longjmpT k).drop 56 ++ r) = some (.storeFsAbs (hScratch + 24) 2, 9) := rfl
theorem fJ0 : fetch h (ljPost.drop 0 ++ r) = some (.loadFsAbs 2 (hScratch + 16), 9) := rfl
theorem fJ9 : fetch h (ljPost.drop 9 ++ r) = some (.loadFsAbs 5 (hScratch + 8), 9) := rfl
theorem fJ18 : fetch h (ljPost.drop 18 ++ r) = some (.loadFsAbs 3 (hScratch + 24), 9) := rfl
theorem fJ27 : fetch h (ljPost.drop 27 ++ r) = some (.loadFsAbs 4 hScratch, 9) := rfl
theorem fJ36 : fetch h (ljPost.drop 36 ++ r) = some (.movImmZ 0 0xDEAD1009, 5) := rfl
theorem fJ41 : fetch h (ljPost.drop 41 ++ r) = some (.jmpReg 2, 2) := rfl
end fetches

theorem lLj (k : Int) : (longjmpT k).length = 113 := by rw [longjmpT_eq]; rfl
theorem hScratch_eq : hScratch = UInt64.ofNat 0x10000C10 := rfl
theorem hScratch8 : hScratch + 8 = UInt64.ofNat (0x10000C10 + 8) := rfl
theorem hScratch16 : hScratch + 16 = UInt64.ofNat (0x10000C10 + 16) := rfl
theorem hScratch24 : hScratch + 24 = UInt64.ofNat (0x10000C10 + 24) := rfl

set_option maxHeartbeats 1000000 in
/-- `longjmp` with `L` (`j + 2` frames) in the handler stack: at the last frame, VR (RAX) T, RBX, RCX
and RDX changed, the handler stack without it. -/
theorem longjmp_run (hB : bareM = false) {code rest rest' : List UInt8} {base a e : Nat} {k : Int} (hk : rel32 k) (hne : e ≠ gcA)
    (hd : code.drop (a - base) = longjmpT k ++ rest) (hb : base ≤ a) (ha : a + 70 < 2 ^ 64)
    (he : code.drop (e - base) = hPopT ++ rest') (hbe : base ≤ e) (hek : (((a + 70 : Nat) : Int) + k).toNat = e)
    {m : X} (hm : m.rip = a) {j : Nat} {L : List Hfr} {f : Hfr} (hL : L.length = j + 2) (h5 : j < 512)
    (hW : Win m.fs L m.mem) (hf : L.getLast? = some f)
    (h32 : 32 ≤ (m.reg 4).toNat) (hr8 : NoH m.fs (m.reg 4 - 8)) (hr16 : NoH m.fs (m.reg 4 - 16))
    (hr24 : NoH m.fs (m.reg 4 - 24)) (hr32 : NoH m.fs (m.reg 4 - 32)) :
    Reaches code base (fun m' => m'.rip = f.ip.toNat ∧ m'.reg 4 = f.rsp ∧ m'.reg 5 = f.rbp ∧
      m'.reg 0 = tWord ∧ (∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 3 → p ≠ 4 → p ≠ 5 → m'.reg p = m.reg p) ∧ m'.fs = m.fs ∧
      Chg m.fs ((m.reg 4).toNat - 32) (m.reg 4).toNat m.mem m'.mem ∧ Win m.fs L.dropLast m'.mem) m := by
  have e8 := sub8_toNat (r := m.reg 4) (by omega)
  have lt := toNat_lt64 (m.reg 4)
  have hdp : read64 m.mem (m.fs + hDepth) = UInt64.ofNat (j + 1) := by rw [hW.1, hL]; rfl
  refine stepH hd hb (by rw [lLj]; omega) (fL0 _ _ _) hm ⟨_, .movImm⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLj]; omega) (fL10 _ _ _) rfl ⟨_, .loadFs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLj]; omega) (fL14 _ _ _) rfl ⟨_, .storeFsAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLj]; omega) (fL23 _ _ _) rfl ⟨_, .loadFs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLj]; omega) (fL28 _ _ _) rfl ⟨_, .storeFsAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLj]; omega) (fL37 _ _ _) rfl ⟨_, .loadFs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLj]; omega) (fL42 _ _ _) rfl ⟨_, .storeFsAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLj]; omega) (fL51 _ _ _) rfl ⟨_, .loadFs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLj]; omega) (fL56 _ _ _) rfl ⟨_, .storeFsAbs⟩ fun m1 hx => ?_
  cases hx
  have hf65 : fetch (a + 65) ((longjmpT k).drop 65 ++ rest) = some (.call (((a + 65 + 5 : Nat) : Int) + k), 5) := by
    rw [longjmpT_eq, List.append_assoc, List.drop_left' lPre, List.append_assoc]; exact fetch_call _ _ hk.1 hk.2
  refine stepH hd hb (by rw [lLj]; omega) hf65 rfl ⟨_, .call (hek ▸ hne)⟩ fun m1 hx => ?_
  obtain ⟨c1, c2, c3, c4⟩ := exec_call' hx
  clear hx
  have hS : m1.mem = write64 (saveM m.fs m.mem) (m.reg 4 - 8) (UInt64.ofNat (a + 70)) := by
    rw [c3]
    simp only [upd, ↓reduceIte, Nat.reduceEqDiff, UInt64.add_zero, hArmed_eq, hArmed8, hArmed16, hArmed24,
      hScratch_eq, hScratch8, hScratch16, hScratch24, saveM, addL8, addL16, addL24, Nat.add_assoc, Nat.reduceAdd]
  have r4 : m1.reg 4 = m.reg 4 - 8 := by rw [c2]; simp only [upd, ↓reduceIte, Nat.reduceEqDiff]
  have g : ∀ p, p ≠ 1 → p ≠ 2 → p ≠ 4 → m1.reg p = m.reg p := by
    intro p h1 h2 h4; rw [c2]; simp only [upd, h1, h2, h4, ↓reduceIte]
  have f1 : m1.fs = m.fs := c4
  have u1 : m.reg 4 - 8 - 16 = m.reg 4 - 24 := by rw [sub_sub']; rfl
  have u2 : m.reg 4 - 8 - 24 = m.reg 4 - 32 := by rw [sub_sub']; rfl
  have W1 := Win.save (by omega) hW
  refine (pop_run hB (m := m1) he hbe (by rw [c1, ← hek]) (by
      rw [hS, f1, hDepth_eq, rdn hr8 _ _ (fun i hi => by unfold hByte; omega) (by omega), ← hDepth_eq, W1.1, hL]; rfl) h5
    (by rw [r4]; omega) (by rw [r4]; omega) (by rw [r4, f1]; exact hr8)
    (by rw [r4, f1, u_s8]; exact hr16) (by rw [r4, f1, u1]; exact hr24)
    (by rw [r4, f1, u2]; exact hr32)).trans fun m2 ⟨a1, a2, a3, a4, a5⟩ => ?_
  rw [r4, u_a8] at a2
  rw [hS, r4, read64_write64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha] at a1
  rw [hS, f1, r4, u_s8, u1, u2] at a4
  rw [f1] at a5
  have hd70 : code.drop (a + 70 - base) = ljPost ++ rest := by
    have := drop_at (pre := ljPre ++ eCallTo k) (tl := ljPost ++ rest) hb
      (by rw [hd, longjmpT_eq]; simp only [List.append_assoc])
    rwa [List.length_append, lPre, show (eCallTo k).length = 5 from rfl] at this
  have hScr : frameAt m2.mem (m.fs + UInt64.ofNat 0x10000C10) = f := by
    rw [a4, popM_frame, frameAt_noh hr32 _ _ (fun i hi => by unfold hByte; omega) (by omega),
      frameAt_noh hr24 _ _ (fun i hi => by unfold hByte; omega) (by omega),
      frameAt_noh hr16 _ _ (fun i hi => by unfold hByte; omega) (by omega),
      frameAt_noh hr8 _ _ (fun i hi => by unfold hByte; omega) (by omega), saveM_frame, ← hArmed_eq]
    exact hW.2.2.1 f hf
  have i16 : read64 m2.mem (m2.fs + (hScratch + 16)) = f.ip := by
    rw [a5, ← UInt64.add_assoc, hScratch_eq]; exact congrArg Hfr.ip hScr
  have i8 : read64 m2.mem (m2.fs + (hScratch + 8)) = f.rbp := by
    rw [a5, ← UInt64.add_assoc, hScratch_eq]; exact congrArg Hfr.rbp hScr
  have i0 : read64 m2.mem (m2.fs + hScratch) = f.rsp := by
    rw [a5, hScratch_eq]; exact congrArg Hfr.rsp hScr
  refine stepH hd70 (by omega) (o := 0) (by rw [lPost]; omega) (fJ0 _ _) a1 ⟨_, .loadFsAbs⟩ fun m3 hx => ?_
  cases hx
  refine stepH hd70 (by omega) (by rw [lPost]; omega) (fJ9 _ _) rfl ⟨_, .loadFsAbs⟩ fun m3 hx => ?_
  cases hx
  refine stepH hd70 (by omega) (by rw [lPost]; omega) (fJ18 _ _) rfl ⟨_, .loadFsAbs⟩ fun m3 hx => ?_
  cases hx
  refine stepH hd70 (by omega) (by rw [lPost]; omega) (fJ27 _ _) rfl ⟨_, .loadFsAbs⟩ fun m3 hx => ?_
  cases hx
  refine stepH hd70 (by omega) (by rw [lPost]; omega) (fJ36 _ _) rfl ⟨_, .movImmZ⟩ fun m3 hx => ?_
  cases hx
  refine stepH hd70 (by omega) (by rw [lPost]; omega) (fJ41 _ _) rfl ⟨_, .jmpReg (by decide)⟩ fun m3 hx => ?_
  cases hx
  refine .done ⟨?_, ?_, ?_, rfl, fun p p0 p1 p2 p3 p4 p5 => ?_, a5, ?_, ?_⟩
  · simp only [upd, ↓reduceIte, Nat.reduceEqDiff, i16]
  · simp only [upd, ↓reduceIte, Nat.reduceEqDiff, i0]
  · simp only [upd, ↓reduceIte, Nat.reduceEqDiff, i8]
  · simp only [upd, p0, p2, p3, p4, p5, ↓reduceIte]; rw [a3 p p4, g p p1 p2 p4]
  · show Chg _ _ _ _ m2.mem
    rw [a4]; exact (saveM_chg _ _ _ _).trans ((Chg.w4 _ _ h32 _ _ _ _).trans (popM_chg _ _ _ _ _))
  · show Win _ _ m2.mem
    rw [a4]
    exact popM_win h5 hL (Win.noh hr32 _ (by omega) (Win.noh hr24 _ (by omega) (Win.noh hr16 _ (by omega)
      (Win.noh hr8 _ (by omega) (Win.save (by omega) hW)))))

section fetches
variable (h : Nat) (r : List UInt8) (k : Int)
theorem fS0 : fetch h ((setjmpT k).drop 0 ++ r) = some (.push 1, 1) := rfl
theorem fS1 : fetch h ((setjmpT k).drop 1 ++ r) = some (.push 10, 2) := rfl
theorem fS3 : fetch h ((setjmpT k).drop 3 ++ r) = some (.push 11, 2) := rfl
theorem fS10 : fetch h ((setjmpT k).drop 10 ++ r) = some (.movImm 1 hArmed, 10) := rfl
theorem fS20 : fetch h ((setjmpT k).drop 20 ++ r) = some (.storeRFs 1 0 4, 4) := rfl
theorem fS24 : fetch h ((setjmpT k).drop 24 ++ r) = some (.storeRFs 1 8 5, 5) := rfl
theorem fS29 : fetch h ((setjmpT k).drop 29 ++ r) = some (.storeRFs 1 24 3, 5) := rfl
theorem fS34 : fetch h ((setjmpT k).drop 34 ++ r) = some (.leaRip 0 (h + 7 + 15), 7) := rfl
theorem fS41 : fetch h ((setjmpT k).drop 41 ++ r) = some (.storeRFs 1 16 0, 5) := rfl
theorem fS46 : fetch h ((setjmpT k).drop 46 ++ r) = some (.movImm 0 nilWord, 10) := rfl
theorem fS56 : fetch h ((setjmpT k).drop 56 ++ r) = some (.pop 11, 2) := rfl
theorem fS58 : fetch h ((setjmpT k).drop 58 ++ r) = some (.pop 10, 2) := rfl
theorem fS60 : fetch h ((setjmpT k).drop 60 ++ r) = some (.pop 1, 1) := rfl
theorem fS5 (hk : rel32 k) : fetch h ((setjmpT k).drop 5 ++ r) = some (.call (((h + 5 : Nat) : Int) + k), 5) := by
  rw [show (setjmpT k).drop 5 ++ r = eCallTo k ++ ((setjmpT k).drop 10 ++ r) from rfl]; exact fetch_call _ _ hk.1 hk.2
end fetches

theorem lSj (k : Int) : (setjmpT k).length = 61 := rfl

/-- The resume point: R11, R10, RCX popped. -/
theorem sj_tail {code rest : List UInt8} {base a : Nat} {k : Int} (hd : code.drop (a - base) = setjmpT k ++ rest)
    (hb : base ≤ a) {m3 : X} (hm : m3.rip = a + 56) :
    Reaches code base (fun m' => m'.rip = a + 61 ∧ m'.reg 4 = m3.reg 4 + 8 + 8 + 8 ∧
      m'.reg 11 = read64 m'.mem (m3.reg 4) ∧ m'.reg 10 = read64 m'.mem (m3.reg 4 + 8) ∧
      m'.reg 1 = read64 m'.mem (m3.reg 4 + 8 + 8) ∧
      (∀ p, p ≠ 1 → p ≠ 4 → p ≠ 10 → p ≠ 11 → m'.reg p = m3.reg p) ∧ m'.mem = m3.mem ∧ m'.fs = m3.fs) m3 := by
  refine stepH hd hb (by rw [lSj]; omega) (fS56 _ _ _) hm ⟨_, .pop (by decide)⟩ fun m4 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSj]; omega) (fS58 _ _ _) rfl ⟨_, .pop (by decide)⟩ fun m4 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSj]; omega) (fS60 _ _ _) rfl ⟨_, .pop (by decide)⟩ fun m4 hx => ?_
  cases hx
  refine .done ⟨rfl, ?_, ?_, ?_, ?_, fun p p1 p4 p10 p11 => ?_, rfl, rfl⟩
  all_goals first
    | simp only [upd, ↓reduceIte, Nat.reduceEqDiff]; done
    | simp only [upd, ↓reduceIte, p1, p4, p10, p11]

theorem getLast_of_len {L : List Hfr} {d : Nat} (hL : L.length = d + 1) : ∃ f, L.getLast? = some f := by
  cases h : L.getLast? with
  | none => rw [List.getLast?_eq_none_iff] at h; subst h; simp at hL
  | some f => exact ⟨f, rfl⟩

set_option maxHeartbeats 4000000 in
/-- `setjmp` with `L` (`d + 1` frames, `d` under 512) in the handler stack, on the way in: after
it, VR (RAX) NIL and the flags lost, the handler stack `L` and the frame of the resume point. -/
theorem setjmp_run (hB : bareM = false) {code rest rest' : List UInt8} {base a e : Nat} {k : Int} (hk : rel32 k) (hne : e ≠ gcA)
    (hd : code.drop (a - base) = setjmpT k ++ rest) (hb : base ≤ a) (ha : a + 61 < 2 ^ 64)
    (he : code.drop (e - base) = hPushT ++ rest') (hbe : base ≤ e) (hek : (((a + 10 : Nat) : Int) + k).toNat = e)
    {m : X} (hm : m.rip = a) {d : Nat} {L : List Hfr} (hL : L.length = d + 1) (h5 : d < 512)
    (hW : Win m.fs L m.mem)
    (h32 : 32 ≤ (m.reg 4).toNat) (hr8 : NoH m.fs (m.reg 4 - 8)) (hr16 : NoH m.fs (m.reg 4 - 16))
    (hr24 : NoH m.fs (m.reg 4 - 24)) (hr32 : NoH m.fs (m.reg 4 - 32)) :
    Reaches code base (fun m' => m'.rip = a + 61 ∧ m'.reg = upd m.reg 0 nilWord ∧ m'.fs = m.fs ∧
      Chg m.fs ((m.reg 4).toNat - 32) (m.reg 4).toNat m.mem m'.mem ∧
      Win m.fs (L ++ [⟨m.reg 4 - 24, m.reg 5, UInt64.ofNat (a + 56)⟩]) m'.mem) m := by
  have lt := toNat_lt64 (m.reg 4)
  have e8 := sub8_toNat (r := m.reg 4) (by omega)
  have e16 : (m.reg 4 - 16).toNat = (m.reg 4).toNat - 16 := by simp only [UInt64.toNat_sub, UInt64.reduceToNat]; omega
  have e24 : (m.reg 4 - 24).toNat = (m.reg 4).toNat - 24 := by simp only [UInt64.toNat_sub, UInt64.reduceToNat]; omega
  have e32 : (m.reg 4 - 32).toNat = (m.reg 4).toNat - 32 := by simp only [UInt64.toNat_sub, UInt64.reduceToNat]; omega
  have hdp : read64 m.mem (m.fs + hDepth) = UInt64.ofNat d := by rw [hW.1, hL]; rfl
  refine stepH hd hb (by rw [lSj]; omega) (fS0 _ _ _) hm ⟨_, .push⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSj]; omega) (fS1 _ _ _) rfl ⟨_, .push⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSj]; omega) (fS3 _ _ _) rfl ⟨_, .push⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSj]; omega) (fS5 _ _ _ hk) rfl ⟨_, .call (hek ▸ hne)⟩ fun m1 hx => ?_
  obtain ⟨c1, c2, c3, c4⟩ := exec_call' hx
  clear hx
  have hS : m1.mem = write64 (write64 (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 1)) (m.reg 4 - 16) (m.reg 10))
      (m.reg 4 - 24) (m.reg 11)) (m.reg 4 - 32) (UInt64.ofNat (a + 10)) := by
    rw [c3]; simp only [upd, ↓reduceIte, Nat.reduceEqDiff, u_s8, u_s16, u_s24, Nat.add_assoc, Nat.reduceAdd]
  have r4 : m1.reg 4 = m.reg 4 - 32 := by rw [c2]; simp only [upd, ↓reduceIte, u_s8, u_s16, u_s24]
  have g : ∀ p, p ≠ 4 → m1.reg p = m.reg p := by intro p h4; rw [c2]; simp only [upd, h4, ↓reduceIte]
  have f1 : m1.fs = m.fs := c4
  refine (push_run hB (m := m1) he hbe (by rw [c1, ← hek]) (by
      rw [hS, f1, hDepth_eq, rdn hr32 _ _ (fun i hi => by unfold hByte; omega) (by omega),
        rdn hr24 _ _ (fun i hi => by unfold hByte; omega) (by omega),
        rdn hr16 _ _ (fun i hi => by unfold hByte; omega) (by omega),
        rdn hr8 _ _ (fun i hi => by unfold hByte; omega) (by omega), ← hDepth_eq, hdp]) h5
    (by rw [r4, f1]; exact hr32)).trans fun m2 ⟨a1, a2, a3, a4, a5⟩ => ?_
  rw [hS, r4, read64_write64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at a1
  rw [r4, u_a32] at a2
  rw [f1, hS] at a4
  rw [f1] at a5
  have g2 : ∀ p, p ≠ 0 → p ≠ 4 → p ≠ 10 → p ≠ 11 → m2.reg p = m.reg p := fun p p0 p4 p10 p11 => by
    rw [a3 p p0 p4 p10 p11, g p p4]
  refine stepH hd hb (o := 10) (by rw [lSj]; omega) (fS10 _ _ _) a1 ⟨_, .movImm⟩ fun m3 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSj]; omega) (fS20 _ _ _) rfl ⟨_, .storeRFs⟩ fun m3 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSj]; omega) (fS24 _ _ _) rfl ⟨_, .storeRFs⟩ fun m3 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSj]; omega) (fS29 _ _ _) rfl ⟨_, .storeRFs⟩ fun m3 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSj]; omega) (fS34 _ _ _) rfl ⟨_, .leaRip⟩ fun m3 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSj]; omega) (fS41 _ _ _) rfl ⟨_, .storeRFs⟩ fun m3 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSj]; omega) (fS46 _ _ _) rfl ⟨_, .movImm⟩ fun m3 hx => ?_
  cases hx
  have hl : ((((a + 34 : Nat) : Int) + 7 + 15)).toNat = a + 56 := by omega
  refine (sj_tail hd hb ?_).trans fun m' h' => ?_
  · rfl
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h'
  have hMf : m'.mem = armM m.fs (pushM m.fs (write64 (write64 (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 1))
      (m.reg 4 - 16) (m.reg 10)) (m.reg 4 - 24) (m.reg 11)) (m.reg 4 - 32) (UInt64.ofNat (a + 10))) d)
      (m.reg 4 - 24) (m.reg 5) (m.reg 3) (UInt64.ofNat (a + 56)) := by
    rw [b7]; show write64 _ _ _ = _
    simp only [upd, ↓reduceIte, Nat.reduceEqDiff, UInt64.add_zero, a2, a4, a5, hl,
      g2 5 (by decide) (by decide) (by decide) (by decide), g2 3 (by decide) (by decide) (by decide) (by decide)]
    simp only [hArmed8, hArmed16, hArmed24, hArmed_eq, armM]
    rfl
  simp only [upd, ↓reduceIte, Nat.reduceEqDiff, a2, u_a24, u_a16, u_a8] at b2 b3 b4 b5
  have Cm : Chg m.fs 0 0 (write64 (write64 (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 1))
      (m.reg 4 - 16) (m.reg 10)) (m.reg 4 - 24) (m.reg 11)) (m.reg 4 - 32) (UInt64.ofNat (a + 10))) m'.mem := by
    rw [hMf]; exact (pushM_chg _ _ _ _ h5).trans (armM_chg _ _ _ _ _ _ _ _)
  refine .done ⟨b1, funext fun p => ?_, b8.trans a5, ?_, ?_⟩
  · by_cases p0 : p = 0
    · subst p0; rw [b6 0 (by decide) (by decide) (by decide) (by decide)]; simp [upd]
    by_cases p1 : p = 1
    · subst p1; rw [b5, NoH.read hr8 Cm (fun _ _ => .inr (Nat.zero_le _)),
        rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega),
        rd_other _ _ (by omega) (by omega) (by omega), read64_write64]; simp [upd]
    by_cases p10 : p = 10
    · subst p10; rw [b4, NoH.read hr16 Cm (fun _ _ => .inr (Nat.zero_le _)),
        rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega),
        read64_write64]; simp [upd]
    by_cases p11 : p = 11
    · subst p11; rw [b3, NoH.read hr24 Cm (fun _ _ => .inr (Nat.zero_le _)),
        rd_other _ _ (by omega) (by omega) (by omega), read64_write64]; simp [upd]
    by_cases p4 : p = 4
    · subst p4; rw [b2]; simp [upd]
    rw [b6 p p1 p4 p10 p11]
    simp only [upd, p0, p1, ↓reduceIte]
    rw [g2 p p0 p4 p10 p11]
  · rw [hMf]
    exact (Chg.w4 _ _ h32 _ _ _ _).trans ((pushM_chg _ _ _ _ h5).trans (armM_chg _ _ _ _ _ _ _ _))
  · obtain ⟨f, hf⟩ := getLast_of_len hL
    rw [hMf]
    exact Win.arm (by omega) (pushM_win h5 hL (Win.noh hr32 _ (by omega) (Win.noh hr24 _ (by omega)
      (Win.noh hr16 _ (by omega) (Win.noh hr8 _ (by omega) hW)))) hf) _ _ _ _

end Mvmproof
