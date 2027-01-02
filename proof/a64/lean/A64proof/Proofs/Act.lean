import A64proof.Proofs.SpCode
import A64proof.Ans

/-!
# Slice 6: the activation in the machine

`ARep c K B m`: the machine `m` represents the activation `B` (mvmproof's `Act`: the registers and
the heap, the pushed words, the frame slots, the caller's pushed words), but for the vregs in `K`,
which are unknown.  `c.e` is the machine as it was when the function was entered: from it come the
registers the epilogue brings back, the return address among them, and the caller's stack.

A stack is the bytes `[lo, hi)`; the frame lies in it as in `Frame.lean`.  `c.T` is every address
that is the system's and not the program's: the config words, the card table, the bitmaps.  The
config words never change, so what the write barriers and the allocators ask of the process
(`BarOk`, `GcOk`) follows from facts about their contents `c.g` (`Env.Ok`).
-/

namespace A64proof
open Mvmproof

variable [Loc]

/-- The words the barriers and the allocators read: the card table's three, the thread gate, the bitmaps' three. -/
def Cfg (x : UInt64) : Prop := (x - hdr).toNat < 24 ∨ (x - thr).toNat < 4 ∨ ¬ NotCfg x

/-- The handler stack's bytes, in the window of the thread whose base is `fs`: the armed frame's three words, the
number of frames stored, and 170 frames of 24 bytes. -/
def Hw (fs x : UInt64) : Prop := (x - (fs + UInt64.ofNat 0x10000180)).toNat < 24 ∨ (x - (fs + UInt64.ofNat 0x10010000)).toNat < 4088
/-- The words the handler traps use in passing: x30's, and the longjmp's three. -/
def Hs (fs x : UInt64) : Prop := (x - (fs + UInt64.ofNat 0x1000FFF0)).toNat < 8 ∨ (x - (fs + UInt64.ofNat 0x10000C10)).toNat < 24

/-- **What a collection does**, settled beforehand like the kernel's answers: a word `w` becomes `ρ w`, the program's memory `mem`, VA and VL `va` and `vl`.  `n1` and `n2` are the
memory when it asks for the time, which it does twice.  `pre M va tp` is what the program must have brought about when it calls, its memory `M`, VA `va` and the thread's window at `tp`: the heap well formed, say.
With no other word there is no collection. -/
structure Gc where
  ρ : UInt64 → UInt64 := id
  mem : Nat → UInt8 := fun _ => 0
  va : UInt64 := 0
  vl : UInt64 := 0
  n1 : Nat → UInt8 := fun _ => 0
  n2 : Nat → UInt8 := fun _ => 0
  pre : (Nat → UInt8) → UInt64 → UInt64 → Prop := fun _ _ _ => False
  /-- a trap into a safe region or out of it comes back, and that is what it leaves (`Runs.trap`); `n1` is the memory of its entry in the log -/
  tr : Prop := False
  /-- the flag by which another thread asks this one to stop, as a poll finds it (`Runs.look0`, `lookS`) -/
  lk : Option UInt64 := none
  /-- a call of the collector with the limit 0 comes back: the thread has waited for another's collection (`Runs.gcW`) -/
  stp : Prop := False
  /-- a trap out of a safe region comes back, the words having moved meanwhile (`Runs.wake`) -/
  tm : Prop := False

/-- Nothing of it is of other threads' making. -/
def Gc.Own (g : Gc) : Prop := ¬ g.tr ∧ g.lk = none ∧ ¬ g.stp ∧ ¬ g.tm
omit [Loc] in
theorem Gc.own : ({} : Gc).Own := ⟨id, rfl, id, id⟩

/-- The vregs after it. -/
def Gc.reg (g : Gc) (r : Nat → UInt64) : Nat → UInt64 := fun v => if v = 17 then g.va else if v = 18 then g.vl else g.ρ (r v)

/-- An activation after it: every word is what has become of it, and the flags are lost. -/
def _root_.Mvmproof.Act.mv (B : Act) (g : Gc) : Act :=
  { B with s := ⟨g.reg B.s.reg, none, none, g.mem⟩, stack := B.stack.map (·.map g.ρ), slot := fun i => (B.slot i).map g.ρ,
           up := B.up.map (·.map g.ρ), cenv := B.cenv.map g.ρ }

structure Env where
  lo : Nat
  hi : Nat
  /-- the system's addresses; among them the bitmaps' bytes `C` -/
  T : UInt64 → Prop
  C : UInt64 → Prop
  /-- where an object may start -/
  H : UInt64 → Prop
  /-- the thread's window: what TPIDR_EL0 holds -/
  fs : UInt64
  /-- what the config words hold -/
  g : Nat → UInt8
  /-- the kernel's answers to the system calls, in order -/
  kern : Nat → Ans
  /-- what a collection does, by the number of the kernel's answers before it -/
  gc : Nat → Gc := fun _ => {}

/-- What no template writes, but the handler traps. -/
def Env.Fix (c : Env) (x : UInt64) : Prop := Cfg x ∨ Hw c.fs x

/-- A byte of the program's own memory. -/
def Env.O (c : Env) (x : UInt64) : Prop := (x.toNat < c.lo ∨ c.hi ≤ x.toNat) ∧ ¬ c.T x

structure Env.Ok (c : Env) : Prop where
  hi : c.hi < 2 ^ 64
  cfg : ∀ x, Cfg x → c.T x
  apart : ∀ x, c.T x → x.toNat < c.lo ∨ c.hi ≤ x.toNat
  tab : tbl c.g ≠ 0 → (ncard c.g).toNat < 2 ^ 62 ∧ ∀ x : UInt64, (x - tbl c.g).toNat < (ncard c.g).toNat → c.T x ∧ ¬ c.Fix x
  bitsT : ∀ x, c.C x → c.T x ∧ ¬ c.Fix x
  hT : ∀ x, Hw c.fs x ∨ Hs c.fs x → c.T x ∧ ¬ Cfg x
  bits : ∀ cfg, cfg = 0xE18 ∨ cfg = 0xE40 → cw c.g cfg ≠ 0 → ∀ a, c.H a → c.C (bitAt c.g cfg a)

/-- The shared-store guard lets the word `v` go into the object `t`, in memory `M`, in the thread whose TPIDR_EL0 is `tp`: `Pass`, the words it reads
being the program's. -/
def Env.Lets (c : Env) (tp : UInt64) (M : Nat → UInt8) (v t : UInt64) : Prop :=
  readZ c.g thr 4 = 0 ∨ v &&& 5 ≠ 1 ∨ tp = 0 ∨ ((∀ i : Nat, i < 24 → c.O (gwin tp + i.toUInt64)) ∧ (¬ Mine M tp v ∨ Mine M tp t))

/-- It refuses to. -/
def Env.Refuses (c : Env) (tp : UInt64) (M : Nat → UInt8) (v t : UInt64) : Prop :=
  (∀ i : Nat, i < 40 → c.O (gwin tp + i.toUInt64)) ∧ readZ c.g thr 4 ≠ 0 ∧ v &&& 5 = 1 ∧ tp ≠ 0 ∧ Mine M tp v ∧ ¬ Mine M tp t

theorem Env.Ok.fixT {c : Env} (h : c.Ok) {x : UInt64} (hx : c.Fix x) : c.T x := hx.elim (h.cfg x) fun h' => (h.hT x (.inl h')).1

/-- `e`: the machine as the function was entered.  `w`: what the handler stack holds now. -/
structure Ctx extends Env where
  e : A
  w : Nat → UInt8

/-- The slots of the frame. -/
def nslots : Nat := (Loc.L - 80) / 8

structure ARep (c : Ctx) (K : Nat → Bool) (B : Act) (m : A) : Prop where
  env : c.toEnv.Ok
  regs : VRep K B.s m
  flags : FlagsOk B.s m
  r18 : m.reg 18 = 0x10000000
  r28 : m.reg 28 = c.e.reg 28
  fp : (m.reg 29).toNat + Loc.L + 112 = c.e.sp.toNat
  geo : m.sp.toNat + 16 * B.stack.length = (m.reg 29).toNat
  low : c.lo ≤ m.sp.toNat
  top : c.e.sp.toNat + 16 * B.up.length ≤ c.hi
  heap : ∀ x : UInt64, c.O x → m.mem x.toNat = B.s.mem x.toNat
  cfg : ∀ x : UInt64, Cfg x → m.mem x.toNat = c.g x.toNat
  stk : ∀ j w, B.stack[j]? = some (some w) → ∀ a : UInt64, a.toNat = m.sp.toNat + 16 * j → read64 m.mem a = w
  slots : ∀ i w, i < nslots → B.slot i = some w → ∀ a : UInt64, a.toNat + 64 + 8 * i = (m.reg 29).toNat + Loc.L →
    read64 m.mem a = w
  save : ∀ p ∈ saves, ∀ a : UInt64, a.toNat = (m.reg 29).toNat + Loc.L + p.1 → read64 m.mem a = c.e.reg p.2
  up : ∀ x : Nat, c.e.sp.toNat ≤ x → x < c.hi → m.mem x = c.e.mem x
  args : ∀ j w, B.up[j]? = some (some w) → ∀ a : UInt64, a.toNat = c.e.sp.toNat + 16 * j → read64 c.e.mem a = w
  /-- the closure environment, when known -/
  cenv : ∀ w, B.cenv = some w → m.reg 27 = w
  win : ∀ x : UInt64, Hw c.fs x → m.mem x.toNat = c.w x.toNat
  /-- V9-V13 as the last `setjmp` of this activation parked them: `B.slot (256 + v)` -/
  park : ∀ v w, 9 ≤ v → v ≤ 13 → B.slot (256 + v) = some w → ∀ a : UInt64, a.toNat + 8 + 8 * (v - 9) = (m.reg 29).toNat + Loc.L →
    read64 m.mem a = w

variable {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A}

/-! ## The spill slots -/

theorem vslot_nat (h : (m.reg 29).toNat + Loc.L < 2 ^ 64) {v : Nat} (hv : v = 14 ∨ v = 15) :
    (vslot m v).toNat + 8 + 8 * (v - 9) = (m.reg 29).toNat + Loc.L := by
  have := Loc.lo
  unfold vslot slotOff
  rw [off_nat (by omega)]; omega

theorem out_iff (h : (m.reg 29).toNat + Loc.L < 2 ^ 64) (x : UInt64) :
    Out m x ↔ x.toNat + 56 < (m.reg 29).toNat + Loc.L ∨ (m.reg 29).toNat + Loc.L ≤ x.toNat + 40 := by
  have h1 := vslot_nat h (.inl rfl); have h2 := vslot_nat h (.inr rfl)
  have := x.toNat_lt
  unfold Out; rw [toNat_sub, toNat_sub]; omega

theorem ARep.big (h : ARep c K B m) : (m.reg 29).toNat + Loc.L < 2 ^ 64 := by
  have := h.fp; have := h.top; have := h.env.hi; omega

theorem ARep.outO (h : ARep c K B m) {x : UInt64} (hx : x.toNat < c.lo ∨ c.hi ≤ x.toNat) : Out m x := by
  rw [out_iff h.big]
  have := h.fp; have := h.top; have := h.geo; have := h.low; have := Loc.lo; omega

/-! ## How an activation changes -/

/-- An instruction whose effect outside the vregs is on the program's memory, and on the handler stack. -/
theorem ARep.finishW (h : ARep c K B m) {s' : S} {K' : Nat → Bool} {w' : Nat → UInt8} (hv : VRep K' s' m') (hf : FlagsOk s' m')
    (hr : ∀ r, r = 18 ∨ 27 ≤ r ∧ r ≤ 29 → m'.reg r = m.reg r) (hsp : m'.sp = m.sp)
    (hO : ∀ x : UInt64, c.O x → m'.mem x.toNat = s'.mem x.toNat)
    (hH : ∀ x : UInt64, m.sp.toNat ≤ x.toNat → x.toNat < c.hi → Out m x → m'.mem x.toNat = m.mem x.toNat)
    (hC : ∀ x : UInt64, Cfg x → m'.mem x.toNat = m.mem x.toNat) (hW : ∀ x : UInt64, Hw c.fs x → m'.mem x.toNat = w' x.toNat) :
    ARep { c with w := w' } K' { B with s := s' } m' := by
  have r29 := hr 29 (by decide)
  have h1 := h.fp; have h2 := h.top; have h3 := h.geo; have h4 := h.env.hi; have h5 := Loc.lo
  have rd : ∀ a : UInt64, m.sp.toNat ≤ a.toNat → a.toNat + 8 ≤ c.hi →
      a.toNat + 64 ≤ (m.reg 29).toNat + Loc.L ∨ (m.reg 29).toNat + Loc.L ≤ a.toNat + 40 → read64 m'.mem a = read64 m.mem a := by
    intro a a1 a2 a3
    refine rd_congr (by omega) fun x x1 x2 => ?_
    have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
    have := hH (UInt64.ofNat x) (by omega) (by omega) ((out_iff h.big _).mpr (by omega))
    rwa [e] at this
  refine ⟨h.env, hv, hf, by rw [hr 18 (by decide)]; exact h.r18, by rw [hr 28 (by decide)]; exact h.r28, by rw [r29]; exact h.fp,
    by rw [r29, hsp]; exact h.geo, by rw [hsp]; exact h.low, h.top, hO, fun x hx => (hC x hx).trans (h.cfg x hx),
    fun j w hj a e => ?_, fun i w hi hw a e => ?_, fun p hp a e => ?_, fun x x1 x2 => ?_, h.args,
    fun w hw => by rw [hr 27 (by decide)]; exact h.cenv w hw, hW, fun v w v1 v2 hw a e => ?_⟩
  · have hj' : j < B.stack.length := (List.getElem?_eq_some_iff.mp hj).1
    rw [hsp] at e
    rw [rd a (by omega) (by omega) (by omega)]; exact h.stk j w hj a e
  · rw [r29] at e
    have : 8 * i + 80 < Loc.L := by unfold nslots at hi; omega
    rw [rd a (by omega) (by omega) (by omega)]; exact h.slots i w hi hw a e
  · rw [r29] at e
    have := saves_le p hp
    rw [rd a (by omega) (by omega) (by omega)]; exact h.save p hp a e
  · have x1 : c.e.sp.toNat ≤ x := x1
    have x2 : x < c.hi := x2
    have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
    have := hH (UInt64.ofNat x) (by omega) (by omega) ((out_iff h.big _).mpr (by omega))
    rw [e] at this; rw [this]; exact h.up x x1 x2
  · rw [r29] at e
    rw [rd a (by omega) (by omega) (by omega)]; exact h.park v w v1 v2 hw a e

/-- An instruction whose effect outside the vregs is on the program's memory only. -/
theorem ARep.finish (h : ARep c K B m) {s' : S} {K' : Nat → Bool} (hv : VRep K' s' m') (hf : FlagsOk s' m')
    (hr : ∀ r, r = 18 ∨ 27 ≤ r ∧ r ≤ 29 → m'.reg r = m.reg r) (hsp : m'.sp = m.sp)
    (hO : ∀ x : UInt64, c.O x → m'.mem x.toNat = s'.mem x.toNat)
    (hH : ∀ x : UInt64, m.sp.toNat ≤ x.toNat → x.toNat < c.hi → Out m x → m'.mem x.toNat = m.mem x.toNat)
    (hC : ∀ x : UInt64, c.Fix x → m'.mem x.toNat = m.mem x.toNat) : ARep c K' { B with s := s' } m' :=
  h.finishW (w' := c.w) hv hf hr hsp hO hH (fun x hx => hC x (.inl hx)) fun x hx => (hC x (.inr hx)).trans (h.win x hx)

/-- Vd gets `w`. -/
theorem ARep.wrh (h : ARep c K B m) {d : Nat} {w : UInt64} {s' : S} (hd : okReg d) (hW : WrH d w m m')
    (hf : FlagsOk s' m') (e1 : s'.reg = (B.s.set d w).reg) (e2 : s'.mem = B.s.mem) :
    ARep c (kill K d) { B with s := s' } m' := by
  obtain ⟨V, F, -⟩ := hW.rep (s := { B.s with mem := m.mem }) (s' := { s' with mem := m.mem }) hd h.regs (fun _ _ => rfl) e1 rfl
  refine h.finish V hf (fun r hr => F.1 r (by unfold keep; omega) (by unfold free; omega)) F.2.1 (fun x hx => ?_)
    (fun x _ _ hx => F.2.2 x hx) (fun x hx => F.2.2 x (h.outO (h.env.apart x (h.env.fixT hx))))
  rw [F.2.2 x (h.outO hx.1), e2]; exact h.heap x hx

/-- A word written below the spill slots: a pushed one, or a frame slot. -/
theorem ARep.put8 (h : ARep c K B m) {a w : UInt64} {st : List (Option UInt64)} {sl : Nat → Option UInt64}
    (hr : ∀ q, q ≠ 16 → q ≠ 17 → m'.reg q = m.reg q) (hf : m'.fl = m.fl) (hm : m'.mem = write64 m.mem a w)
    (h1 : m'.sp.toNat ≤ a.toNat) (h2 : a.toNat + 64 ≤ (m.reg 29).toNat + Loc.L)
    (hsp : m'.sp.toNat + 16 * st.length = (m.reg 29).toNat) (hl : c.lo ≤ m'.sp.toNat)
    (hst : ∀ j w', st[j]? = some (some w') → ∀ b : UInt64, b.toNat = m'.sp.toNat + 16 * j → read64 m'.mem b = w')
    (hsl : ∀ i w', i < nslots → sl i = some w' → ∀ b : UInt64, b.toNat + 64 + 8 * i = (m.reg 29).toNat + Loc.L →
      read64 m'.mem b = w') (hpk : ∀ v, 9 ≤ v → sl (256 + v) = B.slot (256 + v) := by intros; rfl) :
    ARep c K { B with stack := st, slot := sl } m' := by
  have r29 := hr 29 (by decide) (by decide)
  have f1 := h.fp; have f2 := h.top; have f4 := h.env.hi; have f5 := Loc.lo
  have out : ∀ x : UInt64, x.toNat < c.lo ∨ c.hi ≤ x.toNat → m'.mem x.toNat = m.mem x.toNat := fun x hx => by
    rw [hm]; exact wr_byte _ _ (by omega) (by omega)
  have far : ∀ b : UInt64, b.toNat + 8 ≤ 2 ^ 64 → a.toNat + 8 ≤ b.toNat → read64 m'.mem b = read64 m.mem b := fun b b1 b2 => by
    rw [hm]; exact rd_other _ _ (by omega) b1 (.inl b2)
  refine ⟨h.env, fun v hv hk => ?_, flagsOk_keep rfl rfl hf h.flags, by rw [hr 18 (by decide) (by decide)]; exact h.r18,
    by rw [hr 28 (by decide) (by decide)]; exact h.r28, by rw [r29]; exact h.fp, by rw [r29]; exact hsp, hl, h.top,
    fun x hx => (out x hx.1).trans (h.heap x hx), fun x hx => (out x (h.env.apart x (h.env.cfg x hx))).trans (h.cfg x hx),
    hst, by rw [r29]; exact hsl, fun p hp b e => ?_, fun x x1 x2 => ?_, h.args,
    fun w hw => by rw [hr 27 (by decide) (by decide)]; exact h.cenv w hw,
    fun x hx => (out x (h.env.apart x (h.env.fixT (.inr hx)))).trans (h.win x hx), fun v w v1 v2 hw b e => ?_⟩
  · rw [← h.regs v hv hk]
    unfold vget
    cases hp : phys v with
    | some p => exact hr p (phys_ok hp).2.1 (phys_ok hp).2.2.1
    | none =>
      have hv' := phys_none hv hp
      have := vslot_nat h.big hv'
      simp only
      rw [vslot_eq r29, far _ (by omega) (by omega)]
  · rw [r29] at e
    have := saves_le p hp
    rw [far b (by omega) (by omega)]; exact h.save p hp b e
  · rw [hm, wr_byte _ _ (by omega) (by omega)]; exact h.up x x1 x2
  · rw [r29] at e
    rw [far b (by omega) (by omega)]; exact h.park v w v1 v2 (by rw [← hpk v v1]; exact hw) b e

/-- The top word gone. -/
theorem ARep.drop (h : ARep c K B m) {w : Option UInt64} {st : List (Option UInt64)} (hs : B.stack = w :: st) {pc : UInt64} :
    ARep c K { B with stack := st } { m with pc := pc, sp := m.sp + 16 } := by
  have f1 := h.fp; have f2 := h.top; have f3 := h.geo; have f4 := h.env.hi; have f5 := Loc.lo; have f6 := h.low
  rw [hs, List.length_cons] at f3
  have e : (m.sp + 16).toNat = m.sp.toNat + 16 := off_nat (o := 16) (by omega)
  refine ⟨h.env, h.regs, h.flags, h.r18, h.r28, h.fp, ?_, ?_, h.top, h.heap, h.cfg, fun j w' hj a ha => ?_, h.slots, h.save, h.up, h.args, h.cenv, h.win, h.park⟩
  · show (m.sp + 16).toNat + 16 * st.length = (m.reg 29).toNat; omega
  · show c.lo ≤ (m.sp + 16).toNat; omega
  · have ha : a.toNat = (m.sp + 16).toNat + 16 * j := ha
    exact h.stk (j + 1) w' (by rw [hs]; exact hj) a (by omega)

theorem ARep.mono {K' : Nat → Bool} (h : ARep c K B m) (hk : ∀ v, okReg v → K' v = false → K v = false) : ARep c K' B m :=
  { h with regs := fun v hv hv' => h.regs v hv (hk v hv hv') }

/-- `K`, and Vd's register lost. -/
def kU (K : Nat → Bool) (d : Nat) : Nat → Bool := fun v => v == d || v == other d || K v

/-- A register that got a word the program does not know. -/
theorem ARep.forget {d : Nat} {w : UInt64} (h : ARep c (kill K d) (B.set d w) m) : ARep c (kU K d) B m :=
  { h with
    regs := fun v hv hk => by
      simp only [kU, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk
      have := h.regs v hv (by unfold kill; rw [if_neg hk.1.1, if_neg hk.1.2]; exact hk.2)
      rw [this]; simp [Act.set, S.set, upd, hk.1.1]
    flags := h.flags
    heap := h.heap
    stk := h.stk
    slots := h.slots
    args := h.args }

/-! ## The frame instructions -/

/-- The vregs not known after `o`. -/
def kF (K : Nat → Bool) (B : Act) : FOp → Nat → Bool
  | .pop d => if B.stack.head? = some none then kU K d else kill K d
  | .slotRef d _ | .slotAref d _ => kill K d
  | _ => K

/-- `emitF o` implements `stepF`, with room for one more pushed word. -/
def ImplF (o : FOp) : Prop :=
  Seg (emitF o) (fun m m' => ∀ c K B B', ARep c K B m → c.lo + 16 ≤ m.sp.toNat → stepF nslots K B o = some B' →
    (∀ v ∈ usesF o, K v = false) → ARep c (kF K B o) B' m')

theorem ARep.known (h : ARep c K B m) {r : Nat} (hr : okReg r) : ∀ x, known K B.s r = some x → x = vget m r := fun x hx => by
  unfold Mvmproof.known at hx; split at hx
  · cases hx
  · rename_i hk; cases hx; exact (h.regs r hr (Bool.eq_false_iff.mpr hk)).symm

theorem push_impl {r : Nat} (hr : okReg r) : ImplF (.push r) := by
  have hp := ens_lt r (Or.inl rfl)
  refine ((seg_ensure hr (Or.inl rfl)).seq (seg_cons (dec_subImm (d := 31) (n := 31) (i := 16) (by decide) (by decide) (by decide))
    (seg_w (dec_str (t := (ensureSrc r 16).2) (n := 31) (off := 0) (by omega) (by decide) (by decide) (by decide))))).mono ?_
  rintro m m' ⟨m1, ⟨a1, a2, a3, a4, a5⟩, h⟩ c K B B' hA hz hs -
  rw [ex_subSpSp, ex_strSp hp] at h
  cases hs
  have f1 := hA.fp; have f2 := hA.top; have f3 := hA.geo; have f4 := hA.env.hi; have f5 := Loc.lo; have f6 := hA.low
  have e0 : (m.sp - 16).toNat = m.sp.toNat - 16 := by rw [toNat_sub]; have := m.sp.toNat_lt; simp; omega
  have hsp : m'.sp = m.sp - 16 := by rw [h]; show m1.sp - _ = _; rw [a4]; rfl
  have hm : m'.mem = write64 m.mem (m.sp - 16) (vget m r) := by
    rw [h]; show write64 m1.mem (m1.sp - UInt64.ofNat 16 + UInt64.ofNat 0) (m1.reg _) = _
    rw [a1, a3, a4, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; rfl
  refine hA.put8 (st := Mvmproof.known K B.s r :: B.stack) (sl := B.slot) (fun q h1 _ => by rw [h]; exact a2 q h1) (by rw [h]; exact a5) hm
    (by rw [hsp]; exact Nat.le_refl _) (by omega) (by rw [hsp, List.length_cons]; omega) (by rw [hsp]; omega)
    (fun j w' hj b hb => ?_) (fun i w' hi hw b hb => ?_)
  · rw [hsp, e0] at hb
    cases j with
    | zero =>
      have : b = m.sp - 16 := u64_eq (by omega)
      rw [hm, this, read64_write64]
      exact (hA.known hr w' (by simpa using hj)).symm
    | succ j =>
      have hj : B.stack[j]? = some (some w') := by simpa using hj
      have hj' := (List.getElem?_eq_some_iff.mp hj).1
      rw [hm, rd_other _ _ (by omega) (by omega) (by omega)]; exact hA.stk j w' hj b (by omega)
  · have : 8 * i + 80 < Loc.L := by unfold nslots at hi; omega
    rw [hm, rd_other _ _ (by omega) (by omega) (by omega)]; exact hA.slots i w' hi hw b hb

/-- The spill store, after `w` came to Vd's register. -/
theorem seg_stored {sc d : Nat} (hsc : sc = 16 ∨ sc = 17) (hd : okReg d) :
    Seg (if (phys d).isNone then storeDst sc d else []) (fun m m' => ∀ (m0 : A) (w : UInt64), m.reg (dregS sc d) = w →
      (∀ q, ¬ free q → q ≠ dregS sc d → m.reg q = m0.reg q) → m.mem = m0.mem → m.sp = m0.sp →
      WrH d w m0 m' ∧ m'.fl = m.fl) := by
  have fsc : free sc := by unfold free; omega
  cases hp : phys d with
  | some p =>
    refine seg_nil.mono fun m m' h m0 w h1 h2 h3 h4 => ?_
    subst h
    have e : dregS sc d = p := by simp [dregS, hp]
    rw [e] at h1 h2
    refine ⟨⟨fun q hq hdq => h2 q hq fun e => hdq (by rw [hp, e]), h4, fun q hq => ?_, fun h => ?_⟩, rfl⟩
    · rw [hp] at hq; cases hq; exact ⟨h1, h3⟩
    · rw [hp] at h; cases h
  | none =>
    simp only [Option.isNone_none, if_true, storeDst, hp]
    have hoff := Loc.off (phys_none hd hp)
    refine (seg_w (dec_str (by omega) (by decide) hoff.1 hoff.2)).mono fun m m' h m0 w h1 h2 h3 h4 => ?_
    rw [ex_str (by omega) (by decide)] at h; subst h
    have e : dregS sc d = sc := by simp [dregS, hp]
    rw [e] at h1 h2
    have e29 : m.reg 29 = m0.reg 29 := h2 29 (by unfold free; omega) (by omega)
    refine ⟨⟨fun q hq _ => h2 q hq fun e => hq (e ▸ fsc), h4, fun q hq => ?_, fun _ => ?_⟩, rfl⟩
    · rw [hp] at hq; cases hq
    · show write64 m.mem (m.reg 29 + UInt64.ofNat (slotOff d)) (m.reg sc) = _
      rw [h1, h3, e29]; rfl

theorem dregS_lt {sc : Nat} (hsc : sc = 16 ∨ sc = 17) (d : Nat) : dregS sc d < 31 := by have := (dst_ok hsc d).1; omega

theorem pop_impl {d : Nat} (hd : okReg d) : ImplF (.pop d) := by
  have hl := dregS_lt (Or.inl rfl) d
  have hS := (seg_cons (dec_ldr (t := dregS 16 d) (n := 31) (off := 0) (by omega) (by decide) (by decide) (by decide))
    (seg_cons (dec_addImm (d := 31) (n := 31) (i := 16) (by decide) (by decide) (by decide)) (seg_stored (Or.inl rfl) hd)))
  refine hS.mono fun m m' h c K B B' hA _ hs _ => ?_
  rw [ex_ldrSp hl, ex_addSpSp] at h
  obtain ⟨W, F⟩ := h { m with sp := m.sp + 16 } (read64 m.mem m.sp) (by simp [A.put, A.mvsp, upd])
    (fun q _ h2 => by simp [A.put, A.mvsp, upd, h2]) rfl rfl
  simp only [stepF] at hs
  cases hst : B.stack with
  | nil => rw [hst] at hs; cases hs
  | cons w st =>
    have D := hA.drop hst (pc := m.pc)
    have R := D.wrh (s' := B.s.set d (read64 m.mem m.sp)) hd W (flagsOk_keep rfl rfl F hA.flags) rfl rfl
    rw [hst] at hs
    cases w with
    | some w =>
      cases hs
      have : read64 m.mem m.sp = w := hA.stk 0 w (by rw [hst]; rfl) m.sp rfl
      rw [this] at R
      simp only [kF, hst, List.head?_cons]; rw [if_neg (by simp)]
      exact R
    | none =>
      cases hs
      simp only [kF, hst, List.head?_cons, if_true]
      exact ARep.forget (B := { B with stack := st }) R

theorem fslot_ok {i : Nat} (hi : i < nslots) : fslot i < 32768 ∧ fslot i % 8 = 0 ∧ fslot i + 64 + 8 * i = Loc.L := by
  have := Loc.hi; have := Loc.al
  unfold nslots at hi; unfold fslot; omega

theorem ARep.slotAddr (h : ARep c K B m) {i : Nat} (hi : i < nslots) :
    (m.reg 29 + UInt64.ofNat (fslot i)).toNat + 64 + 8 * i = (m.reg 29).toNat + Loc.L := by
  have := fslot_ok hi; have := h.big
  rw [off_nat (by omega)]; omega

theorem slotRef_impl {d i : Nat} (hd : okReg d) (hi : i < nslots) : ImplF (.slotRef d i) := by
  have hl := dregS_lt (Or.inr rfl) d
  have hf := fslot_ok hi
  refine (seg_cons (dec_ldr (t := dregS 17 d) (n := 29) (off := fslot i) (by omega) (by decide) hf.1 hf.2.1)
    (seg_stored (Or.inr rfl) hd)).mono fun m m' h c K B B' hA _ hs _ => ?_
  rw [ex_ldr hl (by decide)] at h
  obtain ⟨W, F⟩ := h m (read64 m.mem (m.reg 29 + UInt64.ofNat (fslot i))) (by simp [A.put, upd])
    (fun q _ h2 => by simp [A.put, upd, h2]) rfl rfl
  simp only [stepF, if_pos hi] at hs
  cases hsl : B.slot i with
  | none => rw [hsl] at hs; cases hs
  | some w =>
    rw [hsl] at hs; cases hs
    rw [hA.slots i w hi hsl _ (hA.slotAddr hi)] at W
    exact hA.wrh hd W (flagsOk_keep rfl rfl F hA.flags) rfl rfl

theorem slotSet_impl {i r : Nat} (hr : okReg r) (hi : i < nslots) : ImplF (.slotSet i r) := by
  have hp := ens_lt r (Or.inr rfl)
  have hf := fslot_ok hi
  refine ((seg_ensure hr (Or.inr rfl)).seq
    (seg_w (dec_str (t := (ensureSrc r 17).2) (n := 29) (off := fslot i) (by omega) (by decide) hf.1 hf.2.1))).mono ?_
  rintro m m' ⟨m1, ⟨a1, a2, a3, a4, a5⟩, h⟩ c K B B' hA _ hs -
  rw [ex_str' hp (by decide)] at h
  simp only [stepF, if_pos hi] at hs
  cases hs
  have f1 := hA.fp; have f2 := hA.top; have f3 := hA.geo; have f4 := hA.env.hi; have f5 := Loc.lo; have f6 := hA.low
  have ha := hA.slotAddr hi
  have hm : m'.mem = write64 m.mem (m.reg 29 + UInt64.ofNat (fslot i)) (vget m r) := by
    rw [h]; show write64 m1.mem (m1.reg 29 + _) (m1.reg _) = _; rw [a1, a3, a2 29 (by decide)]
  have hsp : m'.sp = m.sp := by rw [h]; exact a4
  refine hA.put8 (st := B.stack) (fun q _ h1 => by rw [h]; exact a2 q h1) (by rw [h]; exact a5) hm
    (by unfold nslots at hi; rw [hsp]; omega) (by omega) (by rw [hsp]; exact f3) (by rw [hsp]; exact f6)
    (fun j w' hj b hb => ?_) (fun i' w' hi' hw b hb => ?_) (fun v hv => ?_)
  · rw [hsp] at hb
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    have : 8 * i + 80 < Loc.L := by unfold nslots at hi; omega
    rw [hm, rd_other _ _ (by omega) (by omega) (by omega)]; exact hA.stk j w' hj b hb
  · by_cases e : i' = i
    · subst e
      have : b = m.reg 29 + UInt64.ofNat (fslot i') := u64_eq (by omega)
      rw [hm, this, read64_write64]
      exact (hA.known hr w' (by simpa using hw)).symm
    · have hw : B.slot i' = some w' := by simpa [e] using hw
      rw [hm, rd_other _ _ (by omega) (by omega) (by omega)]; exact hA.slots i' w' hi' hw b hb
  · have := Loc.hi; unfold nslots at hi; exact if_neg (by omega)

theorem slotAref_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : ImplF (.slotAref d r) := by
  have hl := dregS_lt (Or.inl rfl) d
  have hp := ens_lt r (Or.inr rfl)
  have hL := Loc.hi; have hL' := Loc.lo
  have f0 : fslot 0 < 4096 := by unfold fslot; omega
  have em : emitF (.slotAref d r) = (ensureSrc r 17).1 ++ (eLsl 16 (ensureSrc r 17).2 2 :: eAddImm 17 29 (fslot 0) ::
      eSubReg (dregS 16 d) 17 16 :: eLdur 3 (dregS 16 d) (dregS 16 d) 0 :: (if (phys d).isNone then storeDst 16 d else [])) := by
    simp [emitF, storeIfSpilled, dregS, dreg]
  unfold ImplF; rw [em]
  refine ((seg_ensure hr (Or.inr rfl)).seq
    (seg_cons (dec_lsl (d := 16) (n := (ensureSrc r 17).2) (k := 2) (by decide) (by omega) (by decide) (by decide)) <|
    seg_cons (dec_addImm (d := 17) (n := 29) (i := fslot 0) (by decide) (by decide) f0) <|
    seg_cons (dec_subReg (d := dregS 16 d) (n := 17) (m := 16) (by omega) (by decide) (by decide)) <|
    seg_cons (dec_ldur (sz := 3) (t := dregS 16 d) (n := dregS 16 d) (o := 0) (by decide) (by omega) (by omega) (by decide)) <|
    seg_stored (Or.inl rfl) hd)).mono ?_
  rintro m m' ⟨m1, ⟨a1, a2, a3, a4, a5⟩, h⟩ c K B B' hA _ hs hu
  rw [ex_lsl (by decide), ex_addI (by decide) (by decide), ex_subR hl, ex_ldur hl hl, rz_of hp, a1,
    hA.regs r hr (hu r (.head _))] at h
  simp only [stepF] at hs
  split at hs
  · rename_i hc
    obtain ⟨hc1, hc2⟩ := hc
    generalize hx : B.s.reg r = x at *
    have key : (m.reg 29 + UInt64.ofNat (fslot 0) - (x <<< (2 : Nat).toUInt64)).toNat + 64 + 8 * (x.toNat / 2) =
        (m.reg 29).toNat + Loc.L := by
      have := hA.big
      have : 8 * (x.toNat / 2) + 80 < Loc.L := by unfold nslots at hc2; omega
      have e1 : (x <<< (2 : Nat).toUInt64).toNat = 4 * x.toNat := by
        rw [UInt64.toNat_shiftLeft, show (2 : Nat).toUInt64.toNat % 64 = 2 from rfl, Nat.shiftLeft_eq]; omega
      have e2 : (m.reg 29 + UInt64.ofNat (fslot 0)).toNat = (m.reg 29).toNat + (Loc.L - 64) := by
        rw [off_nat (by unfold fslot; omega)]; unfold fslot; omega
      rw [toNat_sub, e1, e2]; omega
    have e29 : m1.reg 29 = m.reg 29 := a2 29 (by decide)
    have f16 : ∀ q, ¬ free q → q ≠ 16 ∧ q ≠ 17 := fun q hq => ⟨fun e => hq (by unfold free; omega), fun e => hq (by unfold free; omega)⟩
    obtain ⟨W, F⟩ := h m (read64 m.mem (m.reg 29 + UInt64.ofNat (fslot 0) - (x <<< (2 : Nat).toUInt64)))
      (by
        simp only [A.put, upd, A.rz, if_true, Nat.reduceEqDiff, if_false, e29, a3]
        rw [show UInt64.ofInt (sext 0 9) = 0 by decide, UInt64.add_zero]; exact readZ_8 _ _)
      (fun q h1 h2 => by simp [A.put, upd, h2, (f16 q h1).1, (f16 q h1).2]; exact a2 q (f16 q h1).2) a3 a4
    cases hsl : B.slot (x.toNat / 2) with
    | none => rw [hsl] at hs; cases hs
    | some w =>
      rw [hsl] at hs; cases hs
      rw [hA.slots _ w hc2 hsl _ key] at W
      exact hA.wrh hd W (flagsOk_none _ rfl rfl) rfl rfl
  · cases hs

omit [Loc] in
theorem enter_park (up : List (Option UInt64)) (sl : Nat → Option UInt64) {i : Nat} : ∀ {k : Nat}, 4 + k ≤ i → enterSlots up sl k i = sl i
  | 0, _ => rfl
  | k + 1, h => by simp only [enterSlots]; rw [if_neg (by omega)]; exact enter_park up sl (by omega)

/-- Argument `4 + k` in its slot.  When the caller pushed no such word, the slot holds one the program does not know. -/
theorem ARep.argG {k : Nat} (h : ARep c K B m) (hk : 4 + k < nslots) {a : UInt64}
    (ha : k < B.up.length → a.toNat = c.e.sp.toNat + 16 * k) (hr : ∀ q, q ≠ 16 → q ≠ 17 → m'.reg q = m.reg q) (hf : m'.fl = m.fl) (hsp : m'.sp = m.sp)
    (hm : m'.mem = write64 m.mem (m.reg 29 + UInt64.ofNat (fslot (4 + k))) (read64 m.mem a)) :
    ARep c K { B with slot := fun i => if i = 4 + k then B.up[k]?.join else B.slot i } m' := by
  have f1 := h.fp; have f2 := h.top; have f3 := h.geo; have f4 := h.env.hi; have f6 := h.low
  have f2 : c.e.sp.toNat + 16 * B.up.length ≤ c.hi := f2
  have f3 : m.sp.toNat + 16 * B.stack.length = (m.reg 29).toNat := f3
  have hd := h.slotAddr hk
  have hL : 8 * (4 + k) + 80 < Loc.L := by unfold nslots at hk; omega
  have := h.put8 (st := B.stack) (sl := fun i => if i = 4 + k then B.up[k]?.join else B.slot i) hr hf hm (by rw [hsp]; omega) (by omega) (by rw [hsp]; exact f3)
    (by rw [hsp]; exact f6)
    (fun j w' hj b hb => by
      rw [hsp] at hb
      have hj' := (List.getElem?_eq_some_iff.mp hj).1
      rw [hm, rd_other _ _ (by omega) (by omega) (by omega)]; exact h.stk j w' hj b hb)
    (fun i' w' hi' hw b hb => by
      by_cases e : i' = 4 + k
      · subst e
        have : b = m.reg 29 + UInt64.ofNat (fslot (4 + k)) := u64_eq (by omega)
        rw [hm, this, read64_write64]
        have hw : B.up[k]? = some (some w') := by
          simp only [if_true] at hw
          cases hq : B.up[k]? with
          | none => rw [hq] at hw; cases hw
          | some o => rw [hq] at hw; exact congrArg some hw
        have hlt := (List.getElem?_eq_some_iff.mp hw).1
        have ha := ha hlt
        rw [rd_congr (M' := c.e.mem) (by omega) fun x x1 x2 => h.up x (by omega) (by omega)]
        exact h.args k w' hw _ ha
      · have hw : B.slot i' = some w' := by simpa [e] using hw
        have : 8 * i' + 80 < Loc.L := by unfold nslots at hi'; omega
        rw [hm, rd_other _ _ (by omega) (by omega) (by omega)]; exact h.slots i' w' hi' hw b hb)
    (fun v hv => by
      have := Loc.hi; unfold nslots at hk
      exact if_neg (by omega))
  exact this

theorem ARep.arg {k : Nat} (h : ARep c K { B with slot := enterSlots B.up B.slot k } m) (hk : 4 + k < nslots) {a : UInt64}
    (ha : k < B.up.length → a.toNat = c.e.sp.toNat + 16 * k) (hr : ∀ q, q ≠ 16 → q ≠ 17 → m'.reg q = m.reg q) (hf : m'.fl = m.fl) (hsp : m'.sp = m.sp)
    (hm : m'.mem = write64 m.mem (m.reg 29 + UInt64.ofNat (fslot (4 + k))) (read64 m.mem a)) :
    ARep c K { B with slot := enterSlots B.up B.slot (k + 1) } m' := h.argG hk ha hr hf hsp hm

theorem enterT_ok : ∀ k, 4 + k ≤ nslots → Seg (enterT k) (fun m m' => ∀ c K B, ARep c K B m → k ≤ B.up.length →
    ARep c K { B with slot := enterSlots B.up B.slot k } m')
  | 0, _ => seg_nil.mono fun m m' h c K B hA _ => by subst h; exact hA
  | k + 1, hk => by
    have hi : 4 + k < nslots := by omega
    have hf := fslot_ok hi
    have hL := Loc.hi; have hL' := Loc.lo; have hal := Loc.al
    have hk' : k < 256 := by unfold nslots at hi; omega
    refine ((enterT_ok k (by omega)).seq (seg_cons (dec_ldr (t := 16) (n := 29) (off := Loc.L + 112 + 16 * k) (by decide) (by decide)
      (by omega) (by omega)) (seg_w (dec_str (t := 16) (n := 29) (off := fslot (4 + k)) (by decide) (by decide) hf.1 hf.2.1)))).mono ?_
    rintro m0 m' ⟨m, h0, h⟩ c K B hA0 hku
    have hA := h0 c K B hA0 (by omega)
    rw [ex_ldr (by decide) (by decide), ex_str' (by decide) (by decide)] at h
    have hm : m'.mem = write64 m.mem (m.reg 29 + UInt64.ofNat (fslot (4 + k))) (read64 m.mem (m.reg 29 + UInt64.ofNat (Loc.L + 112 + 16 * k))) := by
      rw [h]; simp [A.st, A.put, upd]
    refine hA.arg hi (fun _ => ?_) (fun q h1 _ => by rw [h]; simp [A.st, A.put, upd, h1]) (by rw [h]; rfl) (by rw [h]; rfl) hm
    have f1 := hA.fp; have f2 := hA.top; have f4 := hA.env.hi
    have f2 : c.e.sp.toNat + 16 * B.up.length ≤ c.hi := f2
    rw [off_nat (by omega)]; omega

theorem enter_impl {np : Nat} (hn : np ≤ nslots) : ImplF (.enter np) := by
  by_cases h4 : 4 ≤ np
  · refine (enterT_ok (np - 4) (by omega)).mono fun m m' h c K B B' hA _ hs _ => ?_
    simp only [stepF] at hs; split at hs
    · rename_i hc; cases hs; exact h c K B hA hc.1
    · cases hs
  · have e : np - 4 = 0 := by omega
    refine (show Seg (enterT (np - 4)) (fun m m' => m' = m) by rw [e]; exact seg_nil).mono fun m m' h c K B B' hA _ hs _ => ?_
    subst h
    simp only [stepF, e] at hs; split at hs
    · cases hs; exact hA
    · cases hs

theorem emitF_impl {o : FOp} (ho : o.ok) {K : Nat → Bool} {B B' : Act} (hs : stepF nslots K B o = some B') : ImplF o := by
  cases o with
  | push r => exact push_impl ho
  | pop d => exact pop_impl ho
  | slotAref d i => exact slotAref_impl ho.1 ho.2
  | slotRef d i => simp only [stepF] at hs; split at hs; exact slotRef_impl ho (by assumption); cases hs
  | slotSet i r => simp only [stepF] at hs; split at hs; exact slotSet_impl ho (by assumption); cases hs
  | enter np => simp only [stepF] at hs; split at hs; exact enter_impl (by rename_i h; exact h.2); cases hs

end A64proof
