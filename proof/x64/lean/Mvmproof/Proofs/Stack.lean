import Mvmproof.Frame
import Mvmproof.Proofs.Gc

/-!
# The activation in the machine

A stack is the bytes `[lo, hi)`.  An activation whose frame has `n` slots and whose RBP is
`c.bp` lies in it like this, downward from `bp`:

    bp+16 ...   the caller's pushed words (`up`)
    bp+8        the return address
    bp          the caller's RBP
    bp-8        the caller's RBX
    bp-40 ...   V9-V15
    bp-96-8i    frame slot i
    rsp ...     the pushed words, the top one at RSP

`ARep c k A m`: `m` represents `A`, but for the vregs in `k`.  The heap of the spec is the
machine's memory outside `[lo, hi)` and `c.T` (the collector's tables, if any); everything from `bp` up is as it was in `c.M0`.
The handler stack's bytes in the thread's window (`Env.H`, among `c.T`) are as in `c.HM`.
-/
namespace Mvmproof
variable [Gca]

/-- Where the stack is, and the bytes of the collector's tables (if any). -/
structure Env where
  lo : Nat
  hi : Nat
  T : UInt64 → Prop
  /-- the window this stack's handler frames are in: FS when it began, and whenever it runs a handler
  instruction -/
  fs : UInt64 := 0
  /-- the kernel's answers, `kern i` the `i`-th call's -/
  kern : Nat → Ans := fun _ => { ret := 0 }
  /-- which of `T` the collector's tables may be in: it writes there without the program's asking -/
  tab : UInt64 → Prop := fun _ => True
  /-- what more the program is promised of the answer to a collection, the event being this: what became of its heap -/
  col : Ev → Ans → Prop := fun _ _ => True
  /-- words above the outermost frame, or its return address, that are watched: each stays one of `ra`, which a collection leaves alone -/
  tw : UInt64 → Prop := fun _ => False
  ra : UInt64 → Prop := fun _ => False

structure Ctx extends Env where
  n : Nat
  bp : UInt64
  rbx : UInt64
  M0 : Nat → UInt8
  /-- the handler stack's bytes, since the last `setjmp`, `clear-handler`, call or landing -/
  HM : Nat → UInt8

/-- Where the frames are, in the window; in the bare build (FS 0) at a fixed address of their own, for 1,024. -/
def hFr : Nat := if bareM then 0x0FD00000 else 0x10001000
def hFrames : UInt64 := UInt64.ofNat hFr
/-- The bare build's own words from `#x10000D08` on: the deepest the stack was, the pops to leave out, the in-transition mark. -/
def hXt : Nat := if bareM then 0x28 else 0

theorem hFr_or : (hFr = 0x10001000 ∧ hXt = 0) ∨ (hFr = 0x0FD00000 ∧ hXt = 0x28) := by
  unfold hFr hXt; cases bareM <;> simp
theorem hFr_hosted (h : bareM = false) : hFr = 0x10001000 ∧ hXt = 0 := by unfold hFr hXt; simp [h]
theorem hFr_bare (h : bareM = true) : hFr = 0x0FD00000 ∧ hXt = 0x28 := by unfold hFr hXt; simp [h]

/-- Offsets in the window of the handler stack's bytes: the armed frame, the depth, the
longjmp's scratch words, the 512 frames, the bare build's own words. -/
def hByte (o : Nat) : Prop :=
  (0x10000180 ≤ o ∧ o < 0x100001A0) ∨ (0x10000400 ≤ o ∧ o < 0x10000408) ∨
  (0x10000C10 ≤ o ∧ o < 0x10000C30) ∨ (hFr ≤ o ∧ o < hFr + 0x4000) ∨ (0x10000D08 ≤ o ∧ o < 0x10000D08 + hXt)

/-- The watched words are as they should be; and all are at `b` or above it, on the stack. -/
def Env.V (E : Env) (M : Nat → UInt8) : Prop := ∀ a, E.tw a → E.ra (read64 M a)
def Env.Tws (E : Env) (b : Nat) (M : Nat → UInt8) : Prop := (∀ a, E.tw a → a.toNat % 8 = 0 ∧ b ≤ a.toNat ∧ a.toNat + 8 ≤ E.hi) ∧ E.V M
/-- They are above the frame's saved RBP, and it knows them. -/
def Ctx.Tw (c : Ctx) : Prop := c.toEnv.Tws (c.bp.toNat + 8) c.M0

/-- An address on the stack. -/
def Env.Sk (c : Env) (x : UInt64) : Prop := c.lo ≤ x.toNat ∧ x.toNat < c.hi

/-- A byte of the handler stack: in the tables (not the program's), outside the stack. -/
def Env.H (c : Env) (x : UInt64) : Prop :=
  c.T x ∧ hByte (x - c.fs).toNat ∧ (x.toNat < c.lo ∨ c.hi ≤ x.toNat)

/-- Offsets of the handler frames' saved RBX words: a collection rewrites those of a stack that waits. -/
def hRbx (o : Nat) : Prop := (0x10000198 ≤ o ∧ o < 0x100001A0) ∨ (hFr ≤ o ∧ o < hFr + 0x4000 ∧ 24 ≤ (o - hFr) % 32)

/-- A byte of the handler stack but for the saved RBX words. -/
def Env.Hk (c : Env) (x : UInt64) : Prop := c.H x ∧ ¬ hRbx (x - c.fs).toNat

structure ARep (c : Ctx) (k : Nat → Bool) (A : Act) (m : X) : Prop where
  regs : VRep k A.s m
  flags : FlagsOk A.s m
  bp : m.reg 5 = c.bp
  geo : (m.reg 4).toNat + frameBytes c.n + 8 * A.stack.length = c.bp.toNat
  low : c.lo ≤ (m.reg 4).toNat
  top : c.bp.toNat + 16 + 8 * A.up.length ≤ c.hi
  hi : c.hi < 2 ^ 64
  heap : ∀ x : UInt64, x.toNat < c.lo ∨ c.hi ≤ x.toNat → ¬ c.T x → m.mem x.toNat = A.s.mem x.toNat
  stk : ∀ j w, A.stack[j]? = some (some w) → ∀ a : UInt64, a.toNat = (m.reg 4).toNat + 8 * j → read64 m.mem a = w
  slots : ∀ i w, i < c.n → A.slot i = some w → ∀ a : UInt64, a.toNat + 96 + 8 * i = c.bp.toNat →
    read64 m.mem a = w
  rbx : ∀ a : UInt64, a.toNat + 8 = c.bp.toNat → read64 m.mem a = c.rbx
  up : ∀ x : Nat, c.bp.toNat ≤ x → x < c.hi → m.mem x = c.M0 x
  args : ∀ j w, A.up[j]? = some (some w) → ∀ a : UInt64, a.toNat = c.bp.toNat + 16 + 8 * j → read64 c.M0 a = w
  cenv : ∀ w, A.cenv = some w → m.reg 13 = w
  hw : ∀ x : UInt64, c.H x → m.mem x.toNat = c.HM x.toNat

/-- Bytes free below the pushed words. -/
def Env.room (c : Env) (m : X) (z : Nat) : Prop := c.lo + z ≤ (m.reg 4).toNat

/-! ## Words at natural addresses -/

theorem wr_byte (M : Nat → UInt8) {a : UInt64} (v : UInt64) {x : Nat} (ha : a.toNat + 8 ≤ 2 ^ 64)
    (h : x < a.toNat ∨ a.toNat + 8 ≤ x) : write64 M a v x = M x := by
  unfold write64
  rw [if_neg]
  rintro ⟨h1, h2⟩
  simp only [UInt64.toNat_sub, UInt64.toNat_ofNat', Nat.reducePow] at h1 h2 ha
  omega

theorem dj_nat {a b : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) : Dj a b := by
  unfold Dj; simp only [UInt64.toNat_sub, Nat.reducePow] at *; omega

theorem rd_other (M : Nat → UInt8) {a b : UInt64} (v : UInt64) (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hb : b.toNat + 8 ≤ 2 ^ 64) (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    read64 (write64 M a v) b = read64 M b := read64_write64_dj _ _ (dj_nat ha hb h)

theorem rd_congr {M M' : Nat → UInt8} {a : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x, a.toNat ≤ x → x < a.toNat + 8 → M x = M' x) : read64 M a = read64 M' a :=
  read64_agree fun i hi => h _ (by rw [UInt64.toNat_add, toU hi]; omega) (by rw [UInt64.toNat_add, toU hi]; omega)

/-- The watched words are what they are in memory that agrees from the lowest one up. -/
theorem Env.Tws.of {E : Env} {b b' : Nat} {M M' : Nat → UInt8} (h : E.Tws b M) (hh : E.hi < 2 ^ 64) (hb : b' ≤ b) (e : ∀ x, b ≤ x → x < E.hi → M' x = M x) : E.Tws b' M' :=
  ⟨fun a ha => by have := h.1 a ha; omega, fun a ha => by
    have := h.1 a ha
    rw [rd_congr (M' := M) (by omega) fun x h1 h2 => e x (by omega) (by omega)]; exact h.2 a ha⟩

/-- A word written back over itself changes nothing. -/
theorem write64_same (M : Nat → UInt8) (a : UInt64) : write64 M a (read64 M a) = M := by
  funext x
  unfold write64
  split
  · next h =>
    obtain ⟨h1, h2⟩ := h
    have hx : (a + (UInt64.ofNat x - a)).toNat = x := by
      rw [show a + (UInt64.ofNat x - a) = UInt64.ofNat x by rw [UInt64.add_comm, UInt64.sub_add_cancel], UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt h2]
    generalize UInt64.ofNat x - a = i at h1 hx
    rw [← hx]
    have hb : ∀ j : UInt64, (M (a + j).toNat).toNat < 256 := fun j => (M _).toNat_lt
    have h0 := hb 0; have h1' := hb 1; have h2' := hb 2; have h3 := hb 3
    have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
      simp only [← UInt64.toNat_inj, UInt64.reduceToNat]; omega
    apply UInt8.toNat_inj.mp
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [read64, UInt64.reduceMul, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
        Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, Nat.reducePow, Nat.reduceMod, Nat.pow_zero, Nat.div_one] <;> omega
  · rfl

theorem u64_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b := UInt64.toNat_inj.mp h

theorem sub8_toNat {r : UInt64} (h : 8 ≤ r.toNat) : (r - 8).toNat = r.toNat - 8 := by
  have := toNat_lt64 r
  simp only [UInt64.toNat_sub, UInt64.reduceToNat, Nat.reducePow]; omega

theorem add8_toNat {r : UInt64} (h : r.toNat + 8 < 2 ^ 64) : (r + 8).toNat = r.toNat + 8 := by
  simp only [UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow] at *; omega

theorem wOfInt_toNat (i : Int) : ((wOfInt i).toNat : Int) = i % 18446744073709551616 := by
  unfold wOfInt
  rw [UInt64.toNat_ofNat']
  omega

theorem off_toNat {b : UInt64} {i : Int} (h0 : 0 ≤ (b.toNat : Int) + i) (h1 : (b.toNat : Int) + i < 2 ^ 64) :
    ((b + wOfInt i).toNat : Int) = b.toNat + i := by
  have := wOfInt_toNat i
  have := toNat_lt64 b
  rw [UInt64.toNat_add]; omega

theorem slot_toNat {m : X} {v : Nat} (hv : spilled v = true) (h : 96 ≤ (m.reg 5).toNat) :
    (vslot m v).toNat + (8 * (v - 8) + 32) = (m.reg 5).toNat := by
  unfold spilled at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have := toNat_lt64 (m.reg 5)
  unfold vslot
  obtain ⟨h1, h2⟩ := hv
  rcases (show v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [spillDisp, sx8, UInt8.reduceOfNat, UInt8.reduceToNat, Nat.reduceLT, ↓reduceIte,
        UInt64.toNat_add, UInt8.toNat_toUInt64, UInt64.reduceToNat, Nat.reduceSub,
        Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] <;> omega

theorem spilled_range {v : Nat} (hv : spilled v = true) : 9 ≤ v ∧ v ≤ 15 := by
  unfold spilled at hv; simpa only [Bool.and_eq_true, decide_eq_true_eq] using hv

/-! ## How an activation changes, one machine effect at a time -/

section
variable {c : Ctx} {k : Nat → Bool} {A : Act} {m m' : X}

theorem ARep.mono {k' : Nat → Bool} (h : ARep c k A m) (hk : ∀ v, okReg v → k' v = false → k v = false) : ARep c k' A m :=
  { h with regs := fun v hv hv' => h.regs v hv (hk v hv hv') }

/-- RIP is not part of it. -/
theorem ARep.same (h : ARep c k A m) (hr : m'.reg = m.reg) (hm : m'.mem = m.mem) (hf : Fl m' = Fl m) :
    ARep c k A m' := by
  simp only [Fl, Prod.mk.injEq] at hf
  refine ⟨fun v hv hk => ?_, h.flags.same rfl rfl hf.1 hf.2.1 hf.2.2.2, by rw [hr]; exact h.bp, by rw [hr]; exact h.geo,
    by rw [hr]; exact h.low, h.top, h.hi, by rw [hm]; exact h.heap, by rw [hr, hm]; exact h.stk, by rw [hm]; exact h.slots,
    by rw [hm]; exact h.rbx, by rw [hm]; exact h.up, h.args, fun w hw => by rw [hr]; exact h.cenv w hw, by rw [hm]; exact h.hw⟩
  rw [← h.regs v hv hk]; unfold vget vslot; rw [hr, hm]

/-- A write to register `p`, not RSP or RBP: the vregs are the caller's business. -/
theorem ARep.regw {k' : Nat → Bool} {s' : S} {p : Nat} {w : UInt64} (h : ARep c k A m)
    (hp : p ≠ 4 ∧ p ≠ 5 ∧ p ≠ 13) (hr : m'.reg = upd m.reg p w) (hm : m'.mem = m.mem)
    (hv : VRep k' s' m') (hf : FlagsOk s' m') (hs : s'.mem = A.s.mem) : ARep c k' { A with s := s' } m' := by
  have r4 : m'.reg 4 = m.reg 4 := by rw [hr, upd_ne (Ne.symm hp.1)]
  have r5 : m'.reg 5 = m.reg 5 := by rw [hr, upd_ne (Ne.symm hp.2.1)]
  exact ⟨hv, hf, r5 ▸ h.bp, r4 ▸ h.geo, r4 ▸ h.low, h.top, h.hi, fun x hx ht => by rw [hm, hs]; exact h.heap x hx ht,
    by rw [r4, hm]; exact h.stk, by rw [hm]; exact h.slots, by rw [hm]; exact h.rbx, by rw [hm]; exact h.up, h.args,
    fun w' hw => by rw [hr, upd_ne (Ne.symm hp.2.2)]; exact h.cenv w' hw, by rw [hm]; exact h.hw⟩

/-- The register of vreg `d` gets `w`. -/
theorem ARep.setReg {d p : Nat} {w : UInt64} (h : ARep c k A m) (hp : phys d = some p)
    (hr : m'.reg = upd m.reg p w) (hm : m'.mem = m.mem) (hf : Fl m' = Fl m) :
    ARep c (fun v => k v && v != d) (A.set d w) m' := by
  simp only [Fl, Prod.mk.injEq] at hf
  refine h.regw (phys_ne hp) hr hm (fun v hv hk => ?_) (h.flags.same rfl rfl hf.1 hf.2.1 hf.2.2.2) rfl
  simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hk
  rw [vget_of_reg (phys_ne hp).2.1 hr hm v]
  simp only [S.set, upd]
  by_cases hvd : v = d
  · subst hvd; simp [hp]
  · have : phys v ≠ some p := fun h' => hvd (phys_inj h' hp)
    simp only [this, hvd, ↓reduceIte]; exact h.regs v hv (hk.resolve_right hvd)

/-- RAX gets anything: VR is lost. -/
theorem ARep.rax {w : UInt64} (h : ARep c k A m) (hr : m'.reg = upd m.reg 0 w) (hm : m'.mem = m.mem)
    (hf : Fl m' = Fl m) : ARep c (fun v => k v || v == 16) A m' := by
  simp only [Fl, Prod.mk.injEq] at hf
  exact h.regw (s' := A.s) (by decide) hr hm (vrep_clob h.regs rfl hr hm)
    (h.flags.same rfl rfl hf.1 hf.2.1 hf.2.2.2) rfl

theorem ARep.bp_big (h : ARep c k A m) : frameBytes c.n ≤ c.bp.toNat := by have := h.geo; omega

/-- Spilled vreg `d` gets `w`. -/
theorem ARep.setSlot {d : Nat} {w : UInt64} (h : ARep c k A m) (hd : spilled d = true) (hr : m'.reg = m.reg)
    (hm : m'.mem = write64 m.mem (vslot m d) w) (hf : Fl m' = Fl m) :
    ARep c (fun v => k v && v != d) (A.set d w) m' := by
  simp only [Fl, Prod.mk.injEq] at hf
  have hg := h.geo; have hb := h.bp_big; have ht := h.top; have hl := h.low; have hh := h.hi
  unfold frameBytes at hg hb
  have hd' := spilled_range hd
  have sl := slot_toNat (m := m) hd (by rw [h.bp]; omega)
  rw [h.bp] at sl
  have far : ∀ a : UInt64, a.toNat + 8 ≤ 2 ^ 64 → a.toNat + 96 ≤ c.bp.toNat ∨ c.bp.toNat ≤ a.toNat + 8 →
      read64 m'.mem a = read64 m.mem a := fun a ha hx => by
    rw [hm]; exact rd_other _ _ (by omega) ha (by omega)
  refine ⟨fun v hv hk => ?_, h.flags.same rfl rfl hf.1 hf.2.1 hf.2.2.2, by rw [hr]; exact h.bp, by rw [hr]; exact h.geo,
    by rw [hr]; exact h.low, h.top, h.hi, fun x hx hT => ?_, fun j w' hj a ha => ?_, fun i w' hi hw a ha => ?_,
    fun a ha => ?_, fun x h1 h2 => ?_, h.args, fun w' hw => by rw [hr]; exact h.cenv w' hw,
    fun x hx => by have := hx.2.2; rw [hm, wr_byte _ _ (by omega) (by omega)]; exact h.hw x hx⟩
  · simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hk
    rw [vget_of_slot hd hr hm hv]
    simp only [Act.set, S.set, upd]
    by_cases hvd : v = d
    · simp [hvd]
    · simp only [hvd, ↓reduceIte]; exact h.regs v hv (hk.resolve_right hvd)
  · rw [hm, wr_byte _ _ (by omega) (by omega)]; exact h.heap x hx hT
  · have hj' := (List.getElem?_eq_some_iff.mp hj).1
    simp only [Act.set] at hj'
    rw [hr] at ha
    rw [far a (by omega) (by omega)]; exact h.stk j w' hj a ha
  · rw [far a (by omega) (by omega)]; exact h.slots i w' hi hw a ha
  · rw [far a (by omega) (by omega)]; exact h.rbx a ha
  · rw [hm, wr_byte _ _ (by omega) (by omega)]; exact h.up x h1 h2

/-- A word pushed. -/
theorem ARep.push {w : UInt64} {o : Option UInt64} (ho : ∀ x, o = some x → x = w) (h : ARep c k A m) (hz : c.room m 8) (hr : m'.reg = upd m.reg 4 (m.reg 4 - 8))
    (hm : m'.mem = write64 m.mem (m.reg 4 - 8) w) (hf : Fl m' = Fl m) :
    ARep c k { A with stack := o :: A.stack } m' := by
  simp only [Fl, Prod.mk.injEq] at hf
  have hg := h.geo; have hb := h.bp_big; have ht := h.top; have hh := h.hi
  unfold frameBytes at hg hb; unfold Env.room at hz
  have e8 := sub8_toNat (r := m.reg 4) (by omega)
  have r4 : m'.reg 4 = m.reg 4 - 8 := by rw [hr, upd_eq]
  have r5 : m'.reg 5 = m.reg 5 := by rw [hr, upd_ne (by decide)]
  have far : ∀ a : UInt64, a.toNat + 8 ≤ 2 ^ 64 → (m.reg 4).toNat ≤ a.toNat →
      read64 m'.mem a = read64 m.mem a := fun a ha hx => by
    rw [hm]; exact rd_other _ _ (by omega) ha (by omega)
  refine ⟨fun v hv hk => ?_, h.flags.same rfl rfl hf.1 hf.2.1 hf.2.2.2, by rw [r5]; exact h.bp, ?_,
    by rw [r4]; omega, h.top, h.hi, fun x hx hT => ?_, fun j w' hj a ha => ?_, fun i w' hi hw a ha => ?_,
    fun a ha => ?_, fun x h1 h2 => ?_, h.args, fun w' hw => by rw [hr, upd_ne (by decide)]; exact h.cenv w' hw,
    fun x hx => by have := hx.2.2; rw [hm, wr_byte _ _ (by omega) (by omega)]; exact h.hw x hx⟩
  · rw [← h.regs v hv hk]
    cases hp : phys v with
    | some p => rw [vget_phys hp, vget_phys hp, hr, upd_ne (phys_ne hp).1]
    | none =>
      have hs := phys_none hv hp
      have := spilled_range hs
      have sl := slot_toNat (m := m) hs (by rw [h.bp]; omega)
      rw [h.bp] at sl
      rw [vget_spill hp, vget_spill hp, vslot_regs r5, far _ (by omega) (by omega)]
  · rw [r4]; simp only [List.length_cons, frameBytes]; omega
  · rw [hm, wr_byte _ _ (by omega) (by omega)]; exact h.heap x hx hT
  · rw [r4] at ha
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      rw [ho _ hj, show a = m.reg 4 - 8 from u64_eq (by omega), hm, read64_write64]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      have hj' := (List.getElem?_eq_some_iff.mp hj).1
      rw [far a (by omega) (by omega)]; exact h.stk j w' hj a (by omega)
  · rw [far a (by omega) (by omega)]; exact h.slots i w' hi hw a ha
  · rw [far a (by omega) (by omega)]; exact h.rbx a ha
  · rw [hm, wr_byte _ _ (by omega) (by omega)]; exact h.up x h1 h2

/-- The top word, at RSP. -/
theorem ARep.peek {w : UInt64} {st : List (Option UInt64)} (h : ARep c k A m) (hs : A.stack = some w :: st) :
    read64 m.mem (m.reg 4) = w := h.stk 0 w (by rw [hs]; rfl) _ rfl

/-- RSP moved past the top word. -/
theorem ARep.drop {w : Option UInt64} {st : List (Option UInt64)} (h : ARep c k A m) (hs : A.stack = w :: st)
    (hr : m'.reg = upd m.reg 4 (m.reg 4 + 8)) (hm : m'.mem = m.mem) (hf : Fl m' = Fl m) :
    ARep c k { A with stack := st } m' := by
  simp only [Fl, Prod.mk.injEq] at hf
  have hg := h.geo; have ht := h.top; have hh := h.hi; have hl := h.low
  rw [hs, List.length_cons] at hg
  have e8 := add8_toNat (r := m.reg 4) (by omega)
  have r4 : m'.reg 4 = m.reg 4 + 8 := by rw [hr, upd_eq]
  have r5 : m'.reg 5 = m.reg 5 := by rw [hr, upd_ne (by decide)]
  refine ⟨fun v hv hk => ?_, h.flags.same rfl rfl hf.1 hf.2.1 hf.2.2.2, by rw [r5]; exact h.bp, ?_,
    by rw [r4]; omega, h.top, h.hi, by rw [hm]; exact h.heap, fun j w' hj a ha => ?_, by rw [hm]; exact h.slots,
    by rw [hm]; exact h.rbx, by rw [hm]; exact h.up, h.args, fun w' hw => by rw [hr, upd_ne (by decide)]; exact h.cenv w' hw,
    by rw [hm]; exact h.hw⟩
  · rw [← h.regs v hv hk]
    cases hp : phys v with
    | some p => rw [vget_phys hp, vget_phys hp, hr, upd_ne (phys_ne hp).1]
    | none => rw [vget_spill hp, vget_spill hp, vslot_regs r5, hm]
  · rw [r4]; show _ + frameBytes c.n + 8 * st.length = _; omega
  · rw [r4] at ha; rw [hm]
    exact h.stk (j + 1) w' (by rw [hs]; exact hj) a (by omega)

/-- Vreg `d` holds something; forget what. -/
theorem ARep.forget {d : Nat} {w : UInt64} (h : ARep c k (A.set d w) m) : ARep c (fun v => k v || v == d) A m :=
  { h with
    regs := fun v hv hk => by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk
      rw [h.regs v hv hk.1]; simp [Act.set, S.set, upd, hk.2]
    flags := h.flags }

/-- Frame slot `i` gets `w`, of which the program knows `o`. -/
theorem ARep.setFrame {i : Nat} {w : UInt64} {o : Option UInt64} (ho : ∀ x, o = some x → x = w) (h : ARep c k A m) (hi : i < c.n) {a : UInt64}
    (ha : a.toNat + 96 + 8 * i = c.bp.toNat) (hr : m'.reg = m.reg) (hm : m'.mem = write64 m.mem a w)
    (hf : Fl m' = Fl m) : ARep c k { A with slot := fun j => if j = i then o else A.slot j } m' := by
  simp only [Fl, Prod.mk.injEq] at hf
  have hg := h.geo; have hb := h.bp_big; have ht := h.top; have hl := h.low; have hh := h.hi
  unfold frameBytes at hg hb
  have far : ∀ b : UInt64, b.toNat + 8 ≤ 2 ^ 64 → b.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ b.toNat →
      read64 m'.mem b = read64 m.mem b := fun b hb hx => by
    rw [hm]; exact rd_other _ _ (by omega) hb (by omega)
  refine ⟨fun v hv hk => ?_, h.flags.same rfl rfl hf.1 hf.2.1 hf.2.2.2, by rw [hr]; exact h.bp, by rw [hr]; exact h.geo,
    by rw [hr]; exact h.low, h.top, h.hi, fun x hx hT => ?_, fun j w' hj b hb' => ?_, fun j w' hj hw b hb' => ?_,
    fun b hb' => ?_, fun x h1 h2 => ?_, h.args, fun w' hw => by rw [hr]; exact h.cenv w' hw,
    fun x hx => by have := hx.2.2; rw [hm, wr_byte _ _ (by omega) (by omega)]; exact h.hw x hx⟩
  · rw [← h.regs v hv hk]
    cases hp : phys v with
    | some p => rw [vget_phys hp, vget_phys hp, hr]
    | none =>
      have hs := phys_none hv hp
      have := spilled_range hs
      have sl := slot_toNat (m := m) hs (by rw [h.bp]; omega)
      rw [h.bp] at sl
      rw [vget_spill hp, vget_spill hp, vslot_regs (m := m) (m' := m') (by rw [hr]), far _ (by omega) (by omega)]
  · rw [hm, wr_byte _ _ (by omega) (by omega)]; exact h.heap x hx hT
  · have hj' := (List.getElem?_eq_some_iff.mp hj).1
    simp only at hj'
    rw [hr] at hb'
    rw [far b (by omega) (by omega)]; exact h.stk j w' hj b hb'
  · simp only at hw
    split at hw
    · rename_i e; subst e
      rw [ho _ hw, show b = a from u64_eq (by omega), hm, read64_write64]
    · rw [far b (by omega) (by omega)]; exact h.slots j w' hj hw b hb'
  · rw [far b (by omega) (by omega)]; exact h.rbx b hb'
  · rw [hm, wr_byte _ _ (by omega) (by omega)]; exact h.up x h1 h2

theorem ARep.slotAddr (h : ARep c k A m) {i : Nat} (hi : i < c.n) :
    (m.reg 5 + wOfInt (slotDisp i)).toNat + 96 + 8 * i = c.bp.toNat := by
  have hb := h.bp_big; unfold frameBytes at hb
  have := toNat_lt64 c.bp
  have := off_toNat (b := m.reg 5) (i := slotDisp i) (by rw [h.bp]; unfold slotDisp; omega)
    (by rw [h.bp]; unfold slotDisp; omega)
  rw [h.bp] at this ⊢; unfold slotDisp at *; omega

theorem ARep.room_of (h : ARep c k A m) (hr4 : m'.reg 4 = m.reg 4) {z : Nat} (hz : c.room m z) : c.room m' z := by
  have := h.geo; unfold Env.room; rw [hr4]; exact hz
end

/-! ## The templates -/

/-- The vregs not known after `o`, from those before. -/
def kF (k : Nat → Bool) (A : Act) : FOp → Nat → Bool
  | .push r => fun v => k v || (spilled r && v == 16)
  | .pop d => fun v => (k v || (spilled d && v == 16)) && v != d || (A.stack.head? == some none && v == d)
  | .slotRef d _ => fun v => (k v || (spilled d && v == 16)) && v != d
  | .slotSet _ _ => k
  | .slotAref d _ => fun v => (k v || v == 16) && v != d
  | .enter np => fun v => k v || (decide (4 < np) && v == 16)
  | .frameAddr d => fun v => k v || v == d

/-- The vregs `o` must know. -/
def usesF : FOp → List Nat
  | .slotAref _ r => [r]
  | _ => []

/-- `emitF o` implements `stepF`, with five words of room. -/
def ImplF (o : FOp) : Prop :=
  Seg (emitF o) (fun m m' => ∀ c k A A', ARep c k A m → c.room m 40 → stepF c.n k A o = some A' →
    (∀ v ∈ usesF o, k v = false) → ARep c (kF k A o) A' m')

theorem notSpilled {d p : Nat} (h : phys d = some p) (v : Nat) : (spilled d && v == 16) = false := by
  rw [phys_some_not_spilled h]; rfl

theorem known_eq {c : Ctx} {k : Nat → Bool} {A : Act} {m : X} (hA : ARep c k A m) {r : Nat} (hr : okReg r) :
    ∀ x, known k A.s r = some x → x = vget m r := fun x hx => by
  unfold known at hx; split at hx
  · cases hx
  · rename_i hk; cases hx; exact (hA.regs r hr (Bool.eq_false_iff.mpr hk)).symm

theorem push_impl {r : Nat} (hr : okReg r) : ImplF (.push r) := by
  unfold ImplF
  simp only [emitF]
  cases hp : phys r with
  | some p =>
    refine (seg_push (phys_lt hp)).mono fun m m' h c k A A' hA hz hs hk => ?_
    simp only [stepF, Option.some.injEq] at hs; subst hs
    refine (hA.push (known_eq hA hr) (by unfold Env.room at *; omega) (by rw [h]) (by rw [h, vget_phys hp]) (by rw [h]; rfl)).mono
      fun v _ hv => ?_
    simp only [kF, Bool.or_eq_false_iff] at hv; exact hv.1
  | none =>
    simp only [loadV, hp]
    refine ((seg_load (by decide : R16 0) _).seq (seg_push (by decide : R16 0))).mono
      fun m m2 ⟨m1, h1, h2⟩ c k A A' hA hz hs hk => ?_
    simp only [stepF, Option.some.injEq] at hs; subst hs
    have r1 : m1.reg = upd m.reg 0 (vget m r) := by rw [h1, vget_spill hp]; rfl
    have a1 := hA.rax (m' := m1) r1 (by rw [h1]) (by rw [h1]; rfl)
    refine (a1.push (known_eq hA hr) ?_ (by rw [h2]) (by rw [h2, r1]; simp [upd]) (by rw [h2]; rfl)).mono
      fun v _ hv => ?_
    · have := hA.room_of (m' := m1) (by rw [r1]; simp [upd]) hz
      unfold Env.room at *; omega
    · simpa [kF, phys_none hr hp] using hv

theorem seg_storeScratch_spilled {d : Nat} (hd : okReg d) (hp : phys d = none) :
    Seg (storeV d 0) (fun m m' => m' = { m with rip := m'.rip, mem := write64 m.mem (vslot m d) (m.reg 0) }) := by
  simp only [storeV, hp]; exact seg_store (by decide) _

/-- RAX holding `w` goes to spilled `d`. -/
theorem ARep.spill {c : Ctx} {k : Nat → Bool} {A : Act} {m m1 m2 : X} {d : Nat} {w : UInt64} (hA : ARep c k A m)
    (hd : spilled d = true) (hr : m1.reg = upd m.reg 0 w) (hm : m1.mem = m.mem) (hf : Fl m1 = Fl m)
    (h2 : m2 = { m1 with rip := m2.rip, mem := write64 m1.mem (vslot m1 d) (m1.reg 0) }) :
    ARep c (fun v => (k v || v == 16) && v != d) (A.set d w) m2 :=
  (hA.rax hr hm hf).setSlot hd (by rw [h2]) (by rw [h2, hr]; simp [upd]) (by rw [h2]; rfl)

theorem pop_impl {d : Nat} (hd : okReg d) : ImplF (.pop d) := by
  unfold ImplF
  simp only [emitF]
  -- the popped word `w` is in `d`: what the program knows follows
  have fin : ∀ {c k A A' m m'}, ARep c k A m → stepF c.n k A (.pop d) = some A' →
      (∀ o st, A.stack = o :: st → ARep c (fun v => (k v || (spilled d && v == 16)) && v != d)
        { A.set d (read64 m.mem (m.reg 4)) with stack := st } m') → ARep c (kF k A (.pop d)) A' m' := by
    intro c k A A' m m' hA hs H
    simp only [stepF] at hs
    split at hs
    · rename_i w st hst; cases hs
      have := H _ _ hst
      rw [hA.peek hst] at this
      exact this.mono fun v _ hv => by simpa [kF, hst] using hv
    · rename_i st hst; cases hs
      refine (ARep.forget (A := { A with stack := st }) (H _ _ hst)).mono fun v _ hv => ?_
      simpa [kF, hst] using hv
    · cases hs
  cases hp : phys d with
  | some p =>
    refine (seg_pop (phys_lt hp) (phys_ne hp).1).mono fun m m' h c k A A' hA _ hs _ => ?_
    refine fin hA hs fun o st hst => ?_
    have a1 := hA.drop (m' := { m with reg := upd m.reg 4 (m.reg 4 + 8) }) hst rfl rfl rfl
    refine (a1.setReg (m' := m') hp (by rw [h]) (by rw [h]) (by rw [h]; rfl)).mono
      fun v _ hv => ?_
    simpa [notSpilled hp] using hv
  | none =>
    refine ((seg_pop (by decide : R16 0) (by decide)).seq (seg_storeScratch_spilled hd hp)).mono
      fun m m2 ⟨m1, h1, h2⟩ c k A A' hA _ hs _ => ?_
    refine fin hA hs fun o st hst => ?_
    have a1 := hA.drop (m' := { m with reg := upd m.reg 4 (m.reg 4 + 8) }) hst rfl rfl rfl
    refine (a1.spill (phys_none hd hp) (m1 := m1) (by rw [h1]) (by rw [h1]) (by rw [h1]; rfl) h2).mono
      fun v _ hv => ?_
    simpa [phys_none hd hp] using hv

theorem slotDisp_range {n i : Nat} (hi : i < n) (hn : n ≤ 504) : -2^31 ≤ slotDisp i ∧ slotDisp i < 2^31 := by
  unfold slotDisp; omega

/-- A word loaded to `d`'s working register, then stored if `d` is spilled. -/
theorem load_dest {d base : Nat} {off : Int} (hd : okReg d) (hb : base < 16) (h1 : -2^31 ≤ off) (h2 : off < 2^31) :
    Seg (eLoadM (dest d) base off ++ storeScratch d) (fun m m' => ∀ c k A w, ARep c k A m →
      read64 m.mem (m.reg base + wOfInt off) = w →
      ARep c (fun v => (k v || (spilled d && v == 16)) && v != d) (A.set d w) m') := by
  cases hp : phys d with
  | some p =>
    simp only [dest, storeScratch, hp, phys_some_not_spilled hp, Option.getD_some, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
    refine (seg_loadM (phys_lt hp) hb h1 h2).mono fun m m' h c k A w hA hw => ?_
    exact (hA.setReg hp (w := w) (by rw [h, ← hw]) (by rw [h]) (by rw [h]; rfl)).mono fun v _ hv => by simpa using hv
  | none =>
    have hs := phys_none hd hp
    simp only [dest, storeScratch, hp, hs, Option.getD_none, ↓reduceIte]
    refine ((seg_loadM (by decide) hb h1 h2).seq (seg_storeScratch_spilled hd hp)).mono
      fun m m2 ⟨m1, e1, e2⟩ c k A w hA hw => ?_
    exact (hA.spill hs (w := w) (m1 := m1) (by rw [e1, ← hw]) (by rw [e1]) (by rw [e1]; rfl) e2).mono
      fun v _ hv => by simpa using hv

theorem slotRef_impl {d i : Nat} (hd : okReg d) (hi : i < 504) : ImplF (.slotRef d i) := by
  have hr := slotDisp_range hi (Nat.le_refl _)
  refine (load_dest hd (by decide : 5 < 16) hr.1 hr.2).mono fun m m' h c k A A' hA _ hs _ => ?_
  simp only [stepF] at hs
  split at hs
  · rename_i hin
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact h c k A w hA (hA.slots i w hin hw _ (hA.slotAddr hin))
  · cases hs

theorem slotSet_impl {i r : Nat} (hr : okReg r) (hi : i < 504) : ImplF (.slotSet i r) := by
  have hd := slotDisp_range hi (Nat.le_refl _)
  unfold ImplF
  simp only [emitF]
  have inv : ∀ {n : Nat} {k} {A A' : Act}, stepF n k A (.slotSet i r) = some A' →
      i < n ∧ A' = { A with slot := fun j => if j = i then known k A.s r else A.slot j } := by
    intro n k A A' h
    simp only [stepF] at h
    split at h
    · exact ⟨by assumption, by cases h; rfl⟩
    · cases h
  cases hp : phys r with
  | some p =>
    refine (seg_storeM (by decide : 5 < 16) (phys_lt hp) hd.1 hd.2).mono fun m m' h c k A A' hA _ hs hk => ?_
    obtain ⟨hin, rfl⟩ := inv hs
    exact hA.setFrame (known_eq hA hr) hin (hA.slotAddr hin) h.1 (by rw [h.2.2, vget_phys hp]; rfl) h.2.1
  | none =>
    simp only [loadV, hp]
    refine ((((seg_push (by decide : R16 0)).seq (seg_load (by decide : R16 0) _)).seq
      (seg_storeM (by decide : 5 < 16) (by decide : 0 < 16) hd.1 hd.2)).seq (seg_pop (by decide : R16 0) (by decide))).mono
      fun m m4 ⟨m3, ⟨m2, ⟨m1, h1, h2⟩, h3⟩, h4⟩ c k A A' hA hz hs hk => ?_
    obtain ⟨hin, rfl⟩ := inv hs
    have a1 := hA.push (m' := m1) (w := m.reg 0) (o := some (m.reg 0)) (fun _ h => by cases h; rfl) (by unfold Env.room at *; omega) (by rw [h1]) (by rw [h1]) (by rw [h1]; rfl)
    have r2 : m2.reg = upd m1.reg 0 (vget m1 r) := by rw [h2, vget_spill hp]; rfl
    have a2 := a1.rax (m' := m2) r2 (by rw [h2]) (by rw [h2]; rfl)
    have a3 := a2.setFrame (known_eq a1 hr) hin (a2.slotAddr hin) h3.1
      (by rw [h3.2.2, show m2.reg 0 = vget m1 r by rw [r2, upd_eq]]; rfl) h3.2.1
    have a4 := a3.drop (m' := { m3 with reg := upd m3.reg 4 (m3.reg 4 + 8) }) rfl rfl rfl rfl
    have r4 : m4.reg = upd (upd m3.reg 4 (m3.reg 4 + 8)) 0 (m.reg 0) := by rw [h4, ← a3.peek rfl]
    -- RAX is back
    refine (a4.regw (s' := A.s) (k' := k) (by decide) r4 (by rw [h4]) (fun v hv hkv => ?_) ?_ rfl)
    · by_cases h16 : v = 16
      · subst h16
        rw [vget_phys (show phys 16 = some 0 from rfl), r4, upd_eq, ← hA.regs 16 hv hkv]; rfl
      · rw [vget_of_reg (m := { m3 with reg := upd m3.reg 4 (m3.reg 4 + 8) }) (by decide) r4 (by rw [h4]) v,
          if_neg fun h => h16 (phys_zero h)]
        exact a4.regs v hv (by simp [hkv, h16])
    · exact a4.flags.same rfl rfl (by rw [h4]) (by rw [h4]) (by rw [h4])

/-! ## `aref` on VFP -/

theorem clobbered (s : S) (m : X) : FlagsOk s.clobber m :=
  ⟨fun _ h => by simp [S.clobber] at h, fun _ h => by simp [S.clobber] at h⟩

theorem seg_toRax {i : Nat} :
    Seg (match phys i with | some p => eMovRR 0 p | none => loadV i 0)
      (fun m m' => m'.reg = upd m.reg 0 (vget m i) ∧ m'.mem = m.mem) := by
  cases hp : phys i with
  | some p => exact (seg_movRR (by decide) (phys_lt hp)).mono fun m m' h => by rw [vget_phys hp, h]; exact ⟨rfl, rfl⟩
  | none =>
    simp only [loadV, hp]
    exact (seg_load (by decide) _).mono fun m m' h => by rw [vget_spill hp, h]; exact ⟨rfl, rfl⟩

theorem slotAddrV {x b : UInt64} {n : Nat} (h2 : x.toNat % 2 = 0) (hn : x.toNat / 2 < n) (hb : frameBytes n ≤ b.toNat) :
    ((0 : UInt64) - (x <<< 2) + b + wOfInt (-96)).toNat + 96 + 8 * (x.toNat / 2) = b.toNat := by
  unfold frameBytes at hb
  have := toNat_lt64 b
  have e : (x <<< 2).toNat = 8 * (x.toNat / 2) := by
    rw [UInt64.toNat_shiftLeft]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, Nat.reducePow]; omega
  have w : (wOfInt (-96)).toNat = 18446744073709551520 := by decide
  simp only [UInt64.toNat_add, UInt64.toNat_sub, e, w, UInt64.reduceToNat, Nat.reducePow]
  omega

theorem slotAref_impl {d i : Nat} (hd : okReg d) (hi : okReg i) : ImplF (.slotAref d i) := by
  unfold ImplF
  refine (((((seg_toRax (i := i)).seq (seg_shImm .shl (by decide : R16 0) (n := 2) (by decide))).seq
    (seg_neg (by decide : R16 0))).seq (seg_alu (op := .add) (by decide) (by decide : R16 0) (by decide : R16 5))).seq
    (load_dest hd (by decide : 0 < 16) (off := -96) (by decide) (by decide))).cast (by
      simp only [emitF, List.append_assoc]; rfl) |>.mono
    fun m m5 ⟨m4, ⟨m3, ⟨m2, ⟨m1, h1, h2⟩, h3⟩, h4⟩, h5⟩ c k A A' hA hz hs hk => ?_
  simp only [stepF] at hs
  split at hs
  · rename_i hc
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hs
    have e : vget m i = A.s.reg i := hA.regs i hi (hk i (by simp [usesF]))
    have r4 : m4.reg = upd m.reg 0 ((0 : UInt64) - (A.s.reg i <<< 2) + c.bp) := by
      have r3 : m3.reg = upd m.reg 0 ((0 : UInt64) - (A.s.reg i <<< 2)) := by
        rw [h3]; show upd m2.reg 0 ((0 : UInt64) - m2.reg 0) = _
        rw [h2.1, h1.1, upd_upd, upd_upd, upd_eq, upd_eq, e]; rfl
      rw [h4]; show upd m3.reg 0 (m3.reg 0 + m3.reg 5) = _
      rw [r3, upd_upd, upd_eq, upd_ne (by decide), hA.bp]
    have mm : m4.mem = m.mem := by
      rw [h4]; show m3.mem = _; rw [h3]; show m2.mem = _; rw [h2.2, h1.2]
    have a4 := hA.regw (m' := m4) (s' := A.s.clobber) (k' := fun v => k v || v == 16) (by decide) r4 mm
      (vrep_clob (s := A.s.clobber) hA.regs (show phys 16 = some 0 from rfl) r4 mm) (clobbered _ _) rfl
    have := h5 c _ _ w a4 (by
      rw [r4, upd_eq]
      refine a4.slots _ w hc.2 hw _ (slotAddrV hc.1 hc.2 hA.bp_big))
    exact this.mono fun v _ hv => by
      simp only [kF] at hv; revert hv; cases k v <;> cases (v == 16) <;> simp
  · cases hs

/-! ## FRAME-ENTER -/

theorem enterT_ok : ∀ k', 4 + k' ≤ 504 → Seg (enterT k') (fun m m' => ∀ c k A, ARep c k A m →
    k' ≤ A.up.length → (k' ≠ 0 → 4 + k' ≤ c.n) →
    ARep c (fun v => k v || (decide (0 < k') && v == 16)) { A with slot := enterSlots A.up A.slot k' } m')
  | 0, _ => Seg.nil.mono fun m m' h c k A hA _ _ => by
      subst h; exact hA.mono fun v _ hv => by simpa using hv
  | j + 1, hj => by
    have hd := slotDisp_range (i := 4 + j) (n := 504) (by omega) (Nat.le_refl _)
    refine ((enterT_ok j (by omega)).seq ((seg_loadM (by decide : 0 < 16) (by decide : 5 < 16)
      (off := 16 + 8 * (j : Int)) (by omega) (by omega)).seq
      (seg_storeM (by decide : 5 < 16) (by decide : 0 < 16) hd.1 hd.2))).mono
      fun m m3 ⟨m1, h1, m2, h2, h3⟩ c k A hA hl hn => ?_
    have hn := hn (by omega)
    have a1 := h1 c k A hA (by omega) (fun _ => by omega)
    obtain ⟨w, hw⟩ : ∃ w, A.up[j]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have ht := hA.top; have hh := hA.hi
    have ea : (m1.reg 5 + wOfInt (16 + 8 * (j : Int))).toNat = c.bp.toNat + 16 + 8 * j := by
      have := off_toNat (b := m1.reg 5) (i := 16 + 8 * (j : Int)) (by omega) (by rw [a1.bp]; omega)
      rw [a1.bp] at this ⊢; omega
    have e : ∀ x, w = some x → x = read64 m1.mem (m1.reg 5 + wOfInt (16 + 8 * (j : Int))) := fun x hx => by
      rw [← hA.args j x (hx ▸ hw) _ ea]
      refine Eq.symm ?_
      exact rd_congr (by rw [ea]; omega) fun x hx1 hx2 => a1.up x (by omega) (by omega)
    have r2 : m2.reg = upd m1.reg 0 (read64 m1.mem (m1.reg 5 + wOfInt (16 + 8 * (j : Int)))) := by rw [h2]
    have a2 := a1.rax (m' := m2) r2 (by rw [h2]) (by rw [h2]; rfl)
    have a3 := a2.setFrame (i := 4 + j) e (by omega) (a2.slotAddr (by omega)) h3.1
      (by rw [h3.2.2, r2, upd_eq]; rfl) h3.2.1
    have es : (fun i => if i = 4 + j then w else enterSlots A.up A.slot j i) = enterSlots A.up A.slot (j + 1) := by
      funext i; simp only [enterSlots, hw, Option.join_some]
    rw [← es]
    exact a3.mono fun v _ hv => by revert hv; cases k v <;> cases (v == 16) <;> simp

theorem enter_impl {np : Nat} (hn : np ≤ 504) : ImplF (.enter np) := by
  by_cases h4 : np ≤ 4
  · unfold ImplF; simp only [emitF, Nat.sub_eq_zero_of_le h4]
    refine Seg.nil.mono fun m m' h c k A A' hA _ hs _ => ?_
    subst h
    simp only [stepF, Nat.sub_eq_zero_of_le h4, enterSlots] at hs
    split at hs
    · cases hs; exact hA.mono fun v _ hv => by simp only [kF, Bool.or_eq_false_iff] at hv; exact hv.1
    · cases hs
  · refine (enterT_ok (np - 4) (by omega)).mono fun m m' h c k A A' hA _ hs _ => ?_
    simp only [stepF] at hs
    split at hs
    · rename_i hc
      cases hs
      refine (h c k A hA hc.1 (fun _ => by omega)).mono fun v _ hv => ?_
      have h1 : 4 < np := by omega
      have h2 : 0 < np - 4 := by omega
      simp only [kF, h1, h2] at hv ⊢; exact hv
    · cases hs

theorem frameAddr_impl {d : Nat} (hd : okReg d) (hs : spilled d = false) : ImplF (.frameAddr d) := by
  unfold ImplF
  obtain ⟨p, hp⟩ : ∃ p, phys d = some p := by
    cases h : phys d with
    | some p => exact ⟨p, rfl⟩
    | none => rw [phys_none hd h] at hs; cases hs
  have hdp : dest d = p := by simp [dest, hp]
  refine (seg_movRR (dest_lt d) (by decide : R16 5)).mono fun m m' h c k A A' hA _ hst _ => ?_
  cases hst
  have r' : m'.reg = upd m.reg p (m.reg 5) := by rw [h, hdp]
  have hm : m'.mem = m.mem := by rw [h]
  refine hA.regw (s' := A.s) (phys_ne hp) r' hm (fun v hv hk => ?_) (hA.flags.same rfl rfl (by rw [h]) (by rw [h]) (by rw [h])) rfl
  simp only [kF, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk
  rw [vget_of_reg (phys_ne hp).2.1 r' hm v, if_neg fun h' => hk.2 (phys_inj h' hp)]
  exact hA.regs v hv hk.1

theorem emitF_impl {o : FOp} (ho : o.ok) (hi : match o with
    | .slotRef _ i | .slotSet i _ => i < 504 | .enter np => np ≤ 504 | _ => True) : ImplF o := by
  cases o with
  | push => exact push_impl ho
  | pop => exact pop_impl ho
  | slotRef => exact slotRef_impl ho hi
  | slotSet => exact slotSet_impl ho hi
  | slotAref => exact slotAref_impl ho.1 ho.2
  | enter => exact enter_impl hi
  | frameAddr => exact frameAddr_impl ho.1 ho.2

/-! ## Into a function and out -/

/-- What the caller left at a function's first instruction, for a callee of `n` slots: the
return address at RSP, its pushed words above, the heap outside the stack, and room. -/
structure Entry (E : Env) (n : Nat) (k : Nat → Bool) (s : S) (up : List (Option UInt64)) (b : Bases) (m : X) : Prop where
  regs : VRep k s m
  kspill : ∀ v, spilled v = true → k v = true
  /-- with 24 bytes for the clearing of the frame -/
  room : E.lo + 32 + frameBytes n ≤ (m.reg 4).toNat
  top : (m.reg 4).toNat + 8 + 8 * up.length ≤ E.hi
  big : E.hi < 2 ^ 64
  heap : ∀ x : UInt64, x.toNat < E.lo ∨ E.hi ≤ x.toNat → ¬ E.T x → m.mem x.toNat = s.mem x.toNat
  args : ∀ j w, up[j]? = some (some w) → ∀ a : UInt64, a.toNat = (m.reg 4).toNat + 8 + 8 * j → read64 m.mem a = w
  fs : m.fs = b.fs
  gs : m.gs = b.gs

/-- The callee's frame, as the prologue makes it. -/
def entryCtx (E : Env) (n : Nat) (m : X) : Ctx :=
  ⟨E, n, m.reg 4 - 8, m.reg 3, write64 m.mem (m.reg 4 - 8) (m.reg 5), m.mem⟩

theorem prologue_ok {n : Nat} (hn : n ≤ 504) : Seg (prologueT n) (fun m m' => ∀ E k s up cv h h0 lg fp b,
    Entry E n k s up b m → (∀ w, cv = some w → m.reg 13 = w) →
    ARep (entryCtx E n m) k ⟨s.clobber, [], fun _ => none, up, cv, h, h0, lg, fp, b⟩ m') := by
  unfold prologueT
  refine ((((seg_push (by decide : R16 5)).seq (seg_movRR (by decide : R16 5) (by decide : R16 4))).seq
    (seg_aluImm (op := .sub) (by decide) (by decide : R16 4) (imm := (frameBytes n : Int))
      (by unfold frameBytes; omega) (by unfold frameBytes; omega))).seq (seg_store (by decide : R16 3) 0xF8)).mono
    fun m m4 ⟨m3, ⟨m2, ⟨m1, h1, h2⟩, h3⟩, h4⟩ E k s up cv _ _ _ _ _ hE hcv => ?_
  have hr := hE.room; have ht := hE.top; have hh := hE.big
  unfold frameBytes at hr
  have e8 := sub8_toNat (r := m.reg 4) (by omega)
  have r2 : m2.reg = upd (upd m.reg 4 (m.reg 4 - 8)) 5 (m.reg 4 - 8) := by
    rw [h2]; show upd m1.reg 5 (m1.reg 4) = _
    rw [show m1.reg = upd m.reg 4 (m.reg 4 - 8) by rw [h1], upd_eq]
  have r3 : m3.reg = upd m2.reg 4 (m.reg 4 - 8 - wOfInt (frameBytes n)) := by
    rw [h3.1, r2, upd_ne (p := 5) (q := 4) (by decide), upd_eq]; rfl
  have rr : m4.reg = m3.reg := by rw [h4]
  have r4 : m4.reg 4 = m.reg 4 - 8 - wOfInt (frameBytes n) := by rw [rr, r3, upd_eq]
  have r5 : m4.reg 5 = m.reg 4 - 8 := by rw [rr, r3, upd_ne (by decide), r2, upd_eq]
  have m2m : m2.mem = write64 m.mem (m.reg 4 - 8) (m.reg 5) := by rw [h2]; show m1.mem = _; rw [h1]
  have r33 : m3.reg 3 = m.reg 3 := by
    rw [r3, upd_ne (by decide), r2, upd_ne (by decide), upd_ne (by decide)]
  have mm : m4.mem = write64 (write64 m.mem (m.reg 4 - 8) (m.reg 5)) (m.reg 4 - 8 - 8) (m.reg 3) := by
    rw [h4]; show write64 m3.mem (m3.reg 5 + sx8 0xF8) (m3.reg 3) = _
    rw [h3.2, m2m, r33, show m3.reg 5 = m.reg 4 - 8 by rw [← rr, r5],
      show (sx8 0xF8 : UInt64) = -8 from by decide, ← UInt64.sub_eq_add_neg]
  have e16 := sub8_toNat (r := m.reg 4 - 8) (by omega)
  have esp : (m4.reg 4).toNat + frameBytes n + 8 = (m.reg 4).toNat := by
    have : (wOfInt (frameBytes n : Int)).toNat = frameBytes n := by
      have := wOfInt_toNat (frameBytes n); unfold frameBytes at *; omega
    have hl := toNat_lt64 (m.reg 4)
    rw [r4, UInt64.toNat_sub, this, e8]; unfold frameBytes; omega
  refine ⟨fun v hv hk => ?_, clobbered _ _, r5, ?_, by unfold frameBytes at esp; show E.lo ≤ _; omega, ?_, hh, fun x hx hT => ?_,
    fun j w hj => by simp at hj, fun i w _ hw => by simp at hw, fun a ha => ?_, fun x hx1 hx2 => ?_, fun j w hj a ha => ?_,
    fun w hw => by rw [rr, r3, upd_ne (by decide), r2, upd_ne (by decide), upd_ne (by decide)]; exact hcv w hw,
    fun x hx => ?_⟩
  · show vget m4 v = s.reg v
    rw [← hE.regs v hv hk]
    cases hp : phys v with
    | some p =>
      have := phys_ne hp
      rw [vget_phys hp, vget_phys hp, rr, r3, upd_ne this.1, r2, upd_ne this.2.1, upd_ne this.1]
    | none => rw [hE.kspill v (phys_none hv hp)] at hk; cases hk
  · show _ + frameBytes n + 8 * 0 = (m.reg 4 - 8).toNat; omega
  · show (m.reg 4 - 8).toNat + 16 + 8 * up.length ≤ E.hi; omega
  · have hx : x.toNat < E.lo ∨ E.hi ≤ x.toNat := hx
    rw [mm, wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega)]; exact hE.heap x hx hT
  · have ha : a.toNat + 8 = (m.reg 4 - 8).toNat := ha
    rw [show a = m.reg 4 - 8 - 8 from u64_eq (by omega), mm, read64_write64]; rfl
  · have hx1 : (m.reg 4 - 8).toNat ≤ x := hx1
    rw [mm, wr_byte _ _ (by omega) (by omega)]; rfl
  · have ha : a.toNat = (m.reg 4 - 8).toNat + 16 + 8 * j := ha
    have hj' : j < up.length := (List.getElem?_eq_some_iff.mp hj).1
    show read64 (write64 m.mem (m.reg 4 - 8) (m.reg 5)) a = w
    rw [rd_other _ _ (by omega) (by omega) (by omega)]; exact hE.args j w hj a (by omega)
  · have hx : x.toNat < E.lo ∨ E.hi ≤ x.toNat := hx.2.2
    rw [mm, wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega)]; rfl

/-- The frame is gone: RSP at the return address, the caller's RBP and RBX back. -/
structure Down (c : Ctx) (m m' : X) : Prop where
  rsp : (m'.reg 4).toNat = c.bp.toNat + 8
  rbp : m'.reg 5 = read64 c.M0 c.bp
  rbx : m'.reg 3 = c.rbx
  regs : ∀ q, q ≠ 3 → q ≠ 4 → q ≠ 5 → m'.reg q = m.reg q
  mem : m'.mem = m.mem
  fl : Fl m' = Fl m

theorem teardown_ok : Seg teardownT (fun m m' => ∀ c k A, ARep c k A m → Down c m m') := by
  unfold teardownT
  refine (((seg_load (by decide : R16 3) 0xF8).seq (seg_movRR (by decide : R16 4) (by decide : R16 5))).seq
    (seg_pop (by decide : R16 5) (by decide))).mono fun m m3 ⟨m2, ⟨m1, h1, h2⟩, h3⟩ c k A hA => ?_
  have hb := hA.bp_big; have ht := hA.top; have hh := hA.hi
  unfold frameBytes at hb
  have r1 : m1.reg = upd m.reg 3 c.rbx := by
    rw [h1]; show upd m.reg 3 (read64 m.mem (m.reg 5 + sx8 0xF8)) = _
    rw [hA.rbx _ ?_]
    rw [hA.bp, show (sx8 0xF8 : UInt64) = -8 from by decide, ← UInt64.sub_eq_add_neg, sub8_toNat (by omega)]; omega
  have r2 : m2.reg = upd (upd m.reg 3 c.rbx) 4 c.bp := by
    rw [h2]; show upd m1.reg 4 (m1.reg 5) = _; rw [r1, upd_ne (p := 3) (q := 5) (by decide), hA.bp]
  have mm2 : m2.mem = m.mem := by rw [h2]; show m1.mem = _; rw [h1]
  have r3 : m3.reg = upd (upd m2.reg 4 (c.bp + 8)) 5 (read64 m.mem c.bp) := by
    rw [h3]; show upd (upd m2.reg 4 (m2.reg 4 + 8)) 5 (read64 m2.mem (m2.reg 4)) = _
    rw [mm2, r2, upd_eq]
  refine ⟨?_, ?_, ?_, fun q q3 q4 q5 => ?_, by rw [h3]; exact mm2, ?_⟩
  · rw [r3, upd_ne (by decide), upd_eq, add8_toNat (by omega)]
  · rw [r3, upd_eq]; exact rd_congr (by omega) fun x h1 h2 => hA.up x h1 (by omega)
  · rw [r3, upd_ne (by decide), upd_ne (by decide), r2, upd_ne (by decide), upd_eq]
  · rw [r3, upd_ne q5, upd_ne q4, r2, upd_ne q4, upd_ne q3]
  · rw [h3]; show Fl m2 = _; rw [h2]; show Fl m1 = _; rw [h1]; rfl

/-- After `:ret`: at the return address, the return address popped. -/
structure Returned (c : Ctx) (m m' : X) : Prop where
  rip : ∀ a : UInt64, a.toNat = c.bp.toNat + 8 → m'.rip = (read64 c.M0 a).toNat
  rsp : (m'.reg 4).toNat = c.bp.toNat + 16
  rbp : m'.reg 5 = read64 c.M0 c.bp
  rbx : m'.reg 3 = c.rbx
  regs : ∀ q, q ≠ 3 → q ≠ 4 → q ≠ 5 → m'.reg q = m.reg q
  mem : m'.mem = m.mem
  fl : Fl m' = Fl m

theorem ret_ok {code rest : List UInt8} {base a : Nat} (hb : base ≤ a) (hd : code.drop (a - base) = retT ++ rest)
    {m : X} (hm : m.rip = a) {c : Ctx} {k : Nat → Bool} {A : Act} (hA : ARep c k A m) :
    Reaches code base (Returned c m) m := by
  unfold retT at hd
  rw [List.append_assoc] at hd
  refine (teardown_ok code _ base a hb hd m hm).trans fun m1 ⟨e1, h1⟩ => ?_
  have D := h1 c k A hA
  have ht := hA.top; have hh := hA.hi
  refine Reaches.atF e1 (by omega) (by rw [drop_at hb hd]; exact fetch_ret _ rest) ⟨_, .ret⟩ fun m2 hx => ?_
  cases hx
  refine .done ⟨fun x hx => ?_, ?_, ?_, ?_, fun q q3 q4 q5 => ?_, D.mem, D.fl⟩
  · show (read64 m1.mem (m1.reg 4)).toNat = (read64 c.M0 x).toNat
    rw [show m1.reg 4 = x from u64_eq (by rw [D.rsp, hx]), D.mem,
      rd_congr (a := x) (M := m.mem) (M' := c.M0) (by omega) fun y h1 h2 => hA.up y (by omega) (by omega)]
  · show (upd m1.reg 4 (m1.reg 4 + 8) 4).toNat = _
    rw [upd_eq, add8_toNat (by rw [D.rsp]; omega), D.rsp]
  · show upd m1.reg 4 (m1.reg 4 + 8) 5 = _; rw [upd_ne (by decide)]; exact D.rbp
  · show upd m1.reg 4 (m1.reg 4 + 8) 3 = _; rw [upd_ne (by decide)]; exact D.rbx
  · show upd m1.reg 4 (m1.reg 4 + 8) q = _; rw [upd_ne q4]; exact D.regs q q3 q4 q5

/-! ## What the program knows of the stack -/

theorem Act.ups_len (A : Act) (n : Nat) : (A.ups n).length = A.stack.length + n + 14 + A.up.length := by
  unfold Act.ups; rw [List.length_append, List.length_map, List.length_range]

theorem Act.ups_push {A A1 : Act} {n : Nat} {o : Option UInt64} (h1 : A1.stack = o :: A.stack) (h2 : A1.slot = A.slot) (h3 : A1.up = A.up) :
    A1.ups n = o :: A.ups n := by
  refine List.ext_getElem? fun j => ?_
  cases j with
  | zero =>
    unfold Act.ups
    rw [List.getElem?_append_left (by rw [List.length_map, List.length_range]; omega), List.getElem?_map, List.getElem?_range (by omega), h1]; rfl
  | succ j =>
    rw [List.getElem?_cons_succ]
    unfold Act.ups
    rw [h1, h2, h3, List.length_cons]
    by_cases h : j < A.stack.length + n + 14
    · rw [List.getElem?_append_left (by rw [List.length_map, List.length_range]; omega), List.getElem?_append_left (by rw [List.length_map, List.length_range]; omega),
        List.getElem?_map, List.getElem?_map, List.getElem?_range (by omega), List.getElem?_range h, Option.map_some, Option.map_some, List.getElem?_cons_succ]
      rw [show A.stack.length + 1 + n - (j + 1) = A.stack.length + n - j by omega]
      congr 1
      by_cases h4 : j < A.stack.length
      · rw [if_pos (by omega), if_pos h4]
      · rw [if_neg (by omega), if_neg h4]
        by_cases h5 : j = A.stack.length ∨ A.stack.length + n < j
        · rw [if_pos (by omega), if_pos h5]
        · rw [if_neg (by omega), if_neg h5]
    · rw [List.getElem?_append_right (by rw [List.length_map, List.length_range]; omega), List.getElem?_append_right (by rw [List.length_map, List.length_range]; omega),
        List.length_map, List.length_range, List.length_map, List.length_range]
      congr 1; omega

/-- They are there, from RSP up. -/
theorem ARep.ups {c : Ctx} {k : Nat → Bool} {A : Act} {m : X} (h : ARep c k A m) {j : Nat} {w : UInt64} (hj : (A.ups c.n)[j]? = some (some w)) {a : UInt64}
    (ha : a.toNat = (m.reg 4).toNat + 8 * j) : read64 m.mem a = w := by
  have hg := h.geo; have ht := h.top; have hh := h.hi
  unfold frameBytes at hg
  unfold Act.ups at hj
  by_cases h1 : j < A.stack.length + c.n + 14
  · rw [List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact h1), List.getElem?_map, List.getElem?_range h1, Option.map_some, Option.some.injEq] at hj
    split at hj
    · rename_i h2
      refine h.stk j w ?_ a ha
      rw [List.getElem?_eq_getElem h2, Option.join_some] at hj
      rw [List.getElem?_eq_getElem h2, hj]
    split at hj
    · cases hj
    · exact h.slots _ w (by omega) hj a (by omega)
  · rw [List.getElem?_append_right (by rw [List.length_map, List.length_range]; omega), List.length_map, List.length_range] at hj
    have hl := (List.getElem?_eq_some_iff.mp hj).1
    rw [rd_congr (M' := c.M0) (by omega) fun x h1 h2 => h.up x (by omega) (by omega)]
    exact h.args _ w hj a (by omega)

theorem ARep.ups_top {c : Ctx} {k : Nat → Bool} {A : Act} {m : X} (h : ARep c k A m) : (m.reg 4).toNat + 8 * (A.ups c.n).length ≤ c.hi := by
  have hg := h.geo; have ht := h.top
  unfold frameBytes at hg
  rw [Act.ups_len]; omega

end Mvmproof
