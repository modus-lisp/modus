import A64proof.Program
import A64proof.Proofs.Jump
import A64proof.Proofs.Kernel
import A64proof.Proofs.Cache

/-!
# A run that goes on after a collection

What a collection does with the words is settled beforehand, as the kernel's answers are (`Gc`, `Env.gc`).  Here: the machine that it leaves (`Gc.mach`), of which an activation says what it said
before, each word being what has become of it (`ARep.mach`); and runs in which a call of the collector is one step (`GoesG`), and a trap into a safe region or out of one too, where others know of the thread (`AtTr`, `Gc.DidT`).  They are the machine's runs when the collector does what is
said of it (`Colls`, `GoesG.k`).
-/

namespace A64proof
open Mvmproof

/-! ## The words of a stack -/

def stkM (ρ : UInt64 → UInt64) (sp hi : Nat) (M : Nat → UInt8) : Nat → UInt8 := fun x =>
  if sp ≤ x ∧ sp + 8 * ((x - sp) / 8) + 8 ≤ hi then
    write64 M (UInt64.ofNat (sp + 8 * ((x - sp) / 8))) (ρ (read64 M (UInt64.ofNat (sp + 8 * ((x - sp) / 8))))) x
  else M x

variable {ρ : UInt64 → UInt64} {sp sp' hi : Nat} {M M' : Nat → UInt8}

theorem stkM_rd {a : UInt64} (h1 : sp ≤ a.toNat) (h2 : (a.toNat - sp) % 8 = 0) (h3 : a.toNat + 8 ≤ hi) (h4 : hi < 2 ^ 64) :
    read64 (stkM ρ sp hi M) a = ρ (read64 M a) := by
  rw [← Mvmproof.read64_write64 M a (ρ (read64 M a))]
  refine rd_congr (by omega) fun x x1 x2 => ?_
  have e : sp + 8 * ((x - sp) / 8) = a.toNat := by omega
  unfold stkM; rw [e, ite_eq_left ⟨by omega, h3⟩, UInt64.ofNat_toNat]

theorem stkM_at (h : ∃ k, sp' = sp + 8 * k) {x : Nat} (hx : sp' ≤ x) : stkM ρ sp hi M x = stkM ρ sp' hi M x := by
  obtain ⟨k, rfl⟩ := h
  have e : sp + 8 * ((x - sp) / 8) = sp + 8 * k + 8 * ((x - (sp + 8 * k)) / 8) := by omega
  unfold stkM; rw [e]
  by_cases h : sp + 8 * k + 8 * ((x - (sp + 8 * k)) / 8) + 8 ≤ hi
  · rw [ite_eq_left ⟨by omega, h⟩, ite_eq_left ⟨hx, h⟩]
  · rw [ite_eq_right (fun q => h q.2), ite_eq_right (fun q => h q.2)]

theorem stkM_congr (h4 : hi < 2 ^ 64) (h : ∀ x, sp ≤ x → x < hi → M' x = M x) {x : Nat} (h1 : sp ≤ x) (h2 : x < hi) : stkM ρ sp hi M' x = stkM ρ sp hi M x := by
  unfold stkM
  split
  · rename_i q
    have e : (UInt64.ofNat (sp + 8 * ((x - sp) / 8))).toNat = sp + 8 * ((x - sp) / 8) := by rw [UInt64.toNat_ofNat']; omega
    have r : read64 M' (UInt64.ofNat (sp + 8 * ((x - sp) / 8))) = read64 M (UInt64.ofNat (sp + 8 * ((x - sp) / 8))) :=
      rd_congr (by omega) fun y y1 y2 => h y (by omega) (by omega)
    rw [r]; unfold write64
    split
    · rfl
    · rename_i n
      exact absurd ⟨by rw [toNat_sub, e, UInt64.toNat_ofNat']; omega, by omega⟩ n
  · exact h x h1 h2

/-! ## A machine after a collection -/

section
open Classical

/-- The machine `m` as a collection leaves it: the registers and the stack's words are what they have become, the program's memory is new. -/
noncomputable def Gc.mach (g : Gc) (E : Env) (m : A) : A :=
  { m with
    reg := fun r => if r = 18 ∨ r = 28 then m.reg r else if r = 24 then g.va else if r = 25 then g.vl else g.ρ (m.reg r)
    mem := fun x => if E.lo ≤ x ∧ x < E.hi then stkM g.ρ m.sp.toNat E.hi m.mem x else if E.O (UInt64.ofNat x) then g.mem x else m.mem x }
end

section
variable [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m' e : A} {g : Gc} {E : Env}

omit [Loc] in
theorem Gc.mach_in {x : Nat} (h1 : E.lo ≤ x) (h2 : x < E.hi) : (g.mach E m).mem x = stkM g.ρ m.sp.toNat E.hi m.mem x := ite_eq_left ⟨h1, h2⟩

open Classical in
omit [Loc] in
theorem Gc.mach_O {x : UInt64} (h : E.O x) : (g.mach E m).mem x.toNat = g.mem x.toNat := by
  unfold Gc.mach; dsimp only
  rw [ite_eq_right (fun q => by have := h.1; omega), ite_eq_left (by rw [UInt64.ofNat_toNat]; exact h)]

open Classical in
omit [Loc] in
theorem Gc.mach_T {x : UInt64} (h : E.Ok) (hx : E.T x) : (g.mach E m).mem x.toNat = m.mem x.toNat := by
  unfold Gc.mach; dsimp only
  rw [ite_eq_right (fun q => by have := h.apart x hx; omega), ite_eq_right (by rw [UInt64.ofNat_toNat]; exact fun q => q.2 hx)]

/-- A word of the stack. -/
theorem ARep.gcRd (h : ARep c K B m) {a : UInt64} (h1 : m.sp.toNat ≤ a.toNat) (h2 : (a.toNat - m.sp.toNat) % 8 = 0) (h3 : a.toNat + 8 ≤ c.hi) :
    read64 (g.mach c.toEnv m).mem a = g.ρ (read64 m.mem a) := by
  have := h.env.hi; have := h.low
  rw [← stkM_rd (ρ := g.ρ) (M := m.mem) (hi := c.hi) h1 h2 h3 h.env.hi]
  exact rd_congr (by omega) fun x x1 x2 => Gc.mach_in (by omega) (by omega)

/-- **An activation through a collection**: the machine it was entered in becomes, for what is said of it, what the collection made of its words. -/
theorem ARep.mach (h : ARep c K B m) (hf : ∀ w : UInt64, c.lo ≤ w.toNat → w.toNat ≤ c.hi → g.ρ w = w) :
    ARep { c with e := g.mach c.toEnv c.e } K (B.mv g) (g.mach c.toEnv m) := by
  have f1 := h.fp; have f2 := h.top; have f3 := h.geo; have f4 := h.env.hi; have f5 := Loc.lo; have f6 := h.low; have f7 := Loc.al
  have r29 : (g.mach c.toEnv m).reg 29 = m.reg 29 := hf _ (by omega) (by omega)
  have esp : ∃ k, c.e.sp.toNat = m.sp.toNat + 8 * k := ⟨2 * B.stack.length + (Loc.L + 112) / 8, by omega⟩
  refine ⟨h.env, fun v hv hk => ?_, flagsOk_none _ rfl rfl, h.r18, h.r28, by rw [r29]; exact f1, ?_, f6, ?_, fun x hx => Gc.mach_O hx,
    fun x hx => (Gc.mach_T h.env (h.env.cfg x hx)).trans (h.cfg x hx), fun j w hj a e => ?_, fun i w hi hw a e => ?_, fun p hp a e => ?_, fun x x1 x2 => ?_,
    fun j w hj a e => ?_, fun w hw => ?_, fun x hx => (Gc.mach_T h.env (h.env.fixT (.inr hx))).trans (h.win x hx), fun v w v1 v2 hw a e => ?_⟩
  · show _ = g.reg B.s.reg v
    have r := h.regs v hv hk
    unfold vget at r ⊢
    unfold Gc.reg
    cases hp : phys v with
    | some p =>
      rw [hp] at r
      have q := phys_cases hp
      show (if _ then _ else if _ then _ else if _ then _ else _) = _
      rw [ite_eq_right (by omega)]
      by_cases q1 : v = 17
      · rw [ite_eq_left (by omega), ite_eq_left q1]
      by_cases q2 : v = 18
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right q1, ite_eq_left q2]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right q1, ite_eq_right q2]; exact congrArg g.ρ r
    | none =>
      rw [hp] at r
      have hv' := phys_none hv hp
      have := vslot_nat h.big hv'
      simp only
      rw [vslot_eq r29, h.gcRd (by omega) (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact congrArg g.ρ r
  · rw [r29]; show m.sp.toNat + 16 * (B.stack.map _).length = _; rw [List.length_map]; exact f3
  · show c.e.sp.toNat + 16 * (B.up.map _).length ≤ _; rw [List.length_map]; exact f2
  · change (B.stack.map _)[j]? = _ at hj
    rw [List.getElem?_map] at hj
    obtain ⟨o, ho, e'⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨w', rfl, rfl⟩ := Option.map_eq_some_iff.mp e'
    have hj' : j < B.stack.length := (List.getElem?_eq_some_iff.mp ho).1
    change a.toNat = m.sp.toNat + 16 * j at e
    rw [h.gcRd (by omega) (by omega) (by omega), h.stk j w' ho a e]
  · obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hw
    rw [r29] at e
    have : 8 * i + 80 < Loc.L := by unfold nslots at hi; omega
    rw [h.gcRd (by omega) (by omega) (by omega), h.slots i w' hi hw' a e]
  · rw [r29] at e
    have := saves_le p hp
    have q : p.1 % 8 = 0 ∧ p.2 ≠ 18 ∧ p.2 ≠ 28 ∧ p.2 ≠ 24 ∧ p.2 ≠ 25 := (by decide : ∀ p ∈ saves, p.1 % 8 = 0 ∧ p.2 ≠ 18 ∧ p.2 ≠ 28 ∧ p.2 ≠ 24 ∧ p.2 ≠ 25) p hp
    rw [h.gcRd (by omega) (by omega) (by omega), h.save p hp a e]
    show _ = if _ then _ else if _ then _ else if _ then _ else _
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · change c.e.sp.toNat ≤ x at x1
    change x < c.hi at x2
    show _ = (g.mach c.toEnv c.e).mem x
    rw [Gc.mach_in (by omega) x2, Gc.mach_in (by omega) x2, stkM_at esp x1]
    exact stkM_congr f4 (fun y y1 y2 => h.up y y1 y2) x1 x2
  · change (B.up.map _)[j]? = _ at hj
    rw [List.getElem?_map] at hj
    obtain ⟨o, ho, e'⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨w', rfl, rfl⟩ := Option.map_eq_some_iff.mp e'
    have hj' : j < B.up.length := (List.getElem?_eq_some_iff.mp ho).1
    change a.toNat = c.e.sp.toNat + 16 * j at e
    rw [← h.args j w' ho a e, ← stkM_rd (ρ := g.ρ) (M := c.e.mem) (sp := c.e.sp.toNat) (hi := c.hi) (by omega) (by omega) (by omega) f4]
    exact rd_congr (by omega) fun x x1 x2 => Gc.mach_in (by omega) (by omega)
  · obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hw
    exact congrArg g.ρ (h.cenv w' hw')
  · obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hw
    rw [r29] at e
    rw [h.gcRd (by omega) (by omega) (by omega), h.park v w' v1 v2 hw' a e]

/-- What of a machine an activation speaks of. -/
structure Seen (E : Env) (m m' : A) : Prop where
  reg : ∀ r, r ≠ 16 → r ≠ 17 → r ≠ 30 → r < 31 → m'.reg r = m.reg r
  sp : m'.sp = m.sp
  mem : ∀ x : UInt64, (m.sp.toNat ≤ x.toNat ∧ x.toNat < E.hi) ∨ E.O x ∨ Cfg x ∨ Hw E.fs x → m'.mem x.toNat = m.mem x.toNat

theorem ARep.seen (h : ARep c K B m) (s : Seen c.toEnv m m') (h1 : B.s.cc = none) (h2 : B.s.v = none) : ARep c K B m' := by
  have f1 := h.fp; have f2 := h.top; have f3 := h.geo; have f4 := h.env.hi; have f5 := Loc.lo; have f6 := h.low
  have r29 := s.reg 29 (by decide) (by decide) (by decide) (by decide)
  have st : ∀ x : Nat, m.sp.toNat ≤ x → x < c.hi → m'.mem x = m.mem x := fun x x1 x2 => by
    have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
    have := s.mem (UInt64.ofNat x) (.inl (by rw [e]; exact ⟨x1, x2⟩))
    rwa [e] at this
  have rd : ∀ a : UInt64, m.sp.toNat ≤ a.toNat → a.toNat + 8 ≤ c.hi → read64 m'.mem a = read64 m.mem a := fun a a1 a2 =>
    rd_congr (by omega) fun x x1 x2 => st x (by omega) (by omega)
  refine ⟨h.env, fun v hv hk => ?_, flagsOk_none _ h1 h2, (s.reg 18 (by decide) (by decide) (by decide) (by decide)).trans h.r18, (s.reg 28 (by decide) (by decide) (by decide) (by decide)).trans h.r28,
    by rw [r29]; exact f1, by rw [r29, s.sp]; exact f3, by rw [s.sp]; exact f6, f2, fun x hx => (s.mem x (.inr (.inl hx))).trans (h.heap x hx),
    fun x hx => (s.mem x (.inr (.inr (.inl hx)))).trans (h.cfg x hx), fun j w hj a e => ?_, fun i w hi hw a e => ?_, fun p hp a e => ?_, fun x x1 x2 => ?_,
    h.args, fun w hw => (s.reg 27 (by decide) (by decide) (by decide) (by decide)).trans (h.cenv w hw), fun x hx => (s.mem x (.inr (.inr (.inr hx)))).trans (h.win x hx), fun v w v1 v2 hw a e => ?_⟩
  · rw [← h.regs v hv hk]; unfold vget
    cases hp : phys v with
    | some p => have := phys_ok hp; exact s.reg p (by omega) (by omega) (by omega) (by omega)
    | none =>
      have hv' := phys_none hv hp
      have := vslot_nat h.big hv'
      simp only
      rw [vslot_eq r29, rd _ (by omega) (by omega)]
  · have hj' : j < B.stack.length := (List.getElem?_eq_some_iff.mp hj).1
    rw [s.sp] at e
    rw [rd a (by omega) (by omega)]; exact h.stk j w hj a e
  · rw [r29] at e
    have : 8 * i + 80 < Loc.L := by unfold nslots at hi; omega
    rw [rd a (by omega) (by omega)]; exact h.slots i w hi hw a e
  · rw [r29] at e
    have := saves_le p hp
    rw [rd a (by omega) (by omega)]; exact h.save p hp a e
  · have x1 : c.e.sp.toNat ≤ x := x1
    rw [st x (by omega) x2]; exact h.up x x1 x2
  · rw [r29] at e
    rw [rd a (by omega) (by omega)]; exact h.park v w v1 v2 hw a e

end

/-! ## A run in which the collector is one step -/

section
variable {E : Env} {m m1 : A} {κ : Nat → Ans} {code : List UInt32} {base : Nat}

/-- What `g` says that a collection does, it did: called at `m` it came back at `m'`.  It asked for the time twice. -/
structure Gc.Did (g : Gc) (E : Env) (m : A) (l : List KEv) (m' : A) (l' : List KEv) : Prop where
  pc : m'.pc = m.reg 30
  tq : m'.tp = m.tp ∧ m'.q = m.q
  seen : Seen E (g.mach E m) m'
  log : ∃ N1 N2, l' = ⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l ∧ ∀ x : UInt64, E.O x → N1 x.toNat = g.n1 x.toNat ∧ N2 x.toNat = g.n2 x.toNat

/-- The machine is at the call of the collector, whose address is `a`: with the thread's window, on its stack, the program's memory `M`, VA `va` and the window at `tp`. -/
structure AtGc (E : Env) (base : Nat) (a : UInt64) (M : Nat → UInt8) (va tp : UInt64) (m : A) : Prop where
  pc : m.pc = a
  r28 : m.reg 28 = a
  r18 : m.reg 18 = 0x10000000
  low : E.lo ≤ m.sp.toNat
  top : m.sp.toNat ≤ E.hi
  r24 : m.reg 24 = va
  heap : ∀ x : UInt64, E.O x → m.mem x.toNat = M x.toNat
  cfg : ∀ x : UInt64, Cfg x → m.mem x.toNat = E.g x.toNat
  al : m.sp.toNat % 8 = 0
  tp : m.tp = tp
  /-- it is to come back to the code -/
  r30 : ∃ b, (m.reg 30).toNat = base + 4 * b
  /-- the limit: 0 would say that this thread has been asked to stop, and wants no collection -/
  r25 : m.reg 25 ≠ 0

/-- The machine is at the first word of a trap that is one step. -/
structure AtTr (E : Env) (code : List UInt32) (base : Nat) (out : Bool) (m : A) : Prop where
  at_ : ∃ i, m.pc.toNat = base + 4 * i ∧ trapT out <+: code.drop i ∧ base + 4 * (i + (trapT out).length) < 2 ^ 64
  low : E.lo ≤ m.sp.toNat

/-- What `g` says that such a trap does, it did: from `m` it came to `m'`, past its words.  x9 to x17 are its own; x0 has NIL. -/
structure Gc.DidT (g : Gc) (E : Env) (out : Bool) (m : A) (l : List KEv) (m' : A) (l' : List KEv) : Prop where
  pc : m'.pc.toNat = m.pc.toNat + 4 * (trapT out).length
  tq : m'.tp = m.tp ∧ m'.q = m.q
  reg : ∀ r, 1 ≤ r → r ≤ 29 → r ≤ 8 ∨ 18 ≤ r → m'.reg r = (g.mach E m).reg r
  x0 : m'.reg 0 = (g.mach E m).reg 26
  sp : m'.sp = m.sp
  mem : ∀ x : UInt64, (m.sp.toNat ≤ x.toNat ∧ x.toNat < E.hi) ∨ E.O x ∨ Cfg x ∨ Hw E.fs x → m'.mem x.toNat = (g.mach E m).mem x.toNat
  log : ∃ N, l' = ⟨clkCall false, N⟩ :: l ∧ ∀ x : UInt64, E.O x → N x.toNat = g.n1 x.toNat

/-- **An activation through such a trap**, `m` and `B` being what the others made of its words. -/
theorem ARep.trapd [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A} (h : ARep c K B m) (k : K 19 = false) (h1 : B.s.cc = none) (h2 : B.s.v = none)
    (reg : ∀ r, 1 ≤ r → r ≤ 29 → r ≤ 8 ∨ 18 ≤ r → m'.reg r = m.reg r) (x0 : m'.reg 0 = m.reg 26) (sp : m'.sp = m.sp)
    (mem : ∀ x : UInt64, (m.sp.toNat ≤ x.toNat ∧ x.toNat < c.hi) ∨ c.O x ∨ Cfg x ∨ Hw c.fs x → m'.mem x.toNat = m.mem x.toNat) :
    ARep c (kill K 16) { B with s := (B.s.set 16 (B.s.reg 19)).clobber } m' := by
  have h' : ARep c K B { m' with reg := fun r => if r = 0 ∨ 9 ≤ r ∧ r ≤ 17 then m.reg r else m'.reg r } := h.seen ⟨fun r a b e d => by
    show (if _ then _ else _) = _
    split
    · rfl
    · exact reg r (by omega) (by omega) (by omega), sp, mem⟩ h1 h2
  have rr : ∀ r, 1 ≤ r → r ≤ 29 → r ≤ 8 ∨ 18 ≤ r → m'.reg r = (if r = 0 ∨ 9 ≤ r ∧ r ≤ 17 then m.reg r else m'.reg r) := fun r a b e => by rw [ite_eq_right (by omega)]
  have r29 : m'.reg 29 = (if 29 = 0 ∨ 9 ≤ 29 ∧ 29 ≤ 17 then m.reg 29 else m'.reg 29) := rr 29 (by decide) (by decide) (by decide)
  refine h'.finish (fun v hv hk => ?_) (flagsOk_none _ rfl rfl) (fun r hr => rr r (by omega) (by omega) (by omega)) rfl (fun x hx => (h'.heap x hx)) (fun _ _ _ _ => rfl) fun _ _ => rfl
  by_cases v16 : v = 16
  · subst v16
    show m'.reg 0 = upd B.s.reg 16 (B.s.reg 19) 16
    rw [x0]; simp only [upd, ite_true]; exact h.regs 19 (by decide) k
  have k0 : v ≠ 0 ∧ K v = false := by
    unfold kill at hk
    refine ⟨fun e => ?_, ?_⟩
    · subst e; simp [other] at hk
    · rw [ite_eq_right v16] at hk; split at hk
      · cases hk
      · exact hk
  have q := h'.regs v hv k0.2
  show _ = upd B.s.reg 16 (B.s.reg 19) v
  simp only [upd, ite_eq_right v16]
  rw [← q]; unfold vget
  cases hp : phys v with
  | some p =>
    have := phys_cases hp
    exact rr p (by omega) (by omega) (by omega)
  | none => exact congrArg (read64 m'.mem) (vslot_eq (m := { m' with reg := fun r => if r = 0 ∨ 9 ≤ r ∧ r ≤ 17 then m.reg r else m'.reg r }) r29 v)

/-- At a call of the collector in a thread that is asked to stop: as `AtGc`, and the limit in x25 may be 0. -/
def AtGw (E : Env) (base : Nat) (a : UInt64) (M : Nat → UInt8) (va tp : UInt64) (m : A) : Prop := AtGc E base a M va tp { m with reg := upd m.reg 25 1 }

/-- What `g` says that a trap out of a safe region leaves of a thread whose words were moved meanwhile: as `DidT`, but of the registers only the frame's, VA, VL and VN are known. -/
structure Gc.DidM (g : Gc) (E : Env) (m : A) (l : List KEv) (m' : A) (l' : List KEv) : Prop where
  pc : m'.pc.toNat = m.pc.toNat + 4 * (trapT true).length
  tq : m'.tp = m.tp ∧ m'.q = m.q
  reg : ∀ r, r = 18 ∨ 24 ≤ r ∧ r ≤ 26 ∨ r = 28 ∨ r = 29 → m'.reg r = (g.mach E m).reg r
  x0 : m'.reg 0 = (g.mach E m).reg 26
  sp : m'.sp = m.sp
  mem : ∀ x : UInt64, (m.sp.toNat ≤ x.toNat ∧ x.toNat < E.hi) ∨ E.O x ∨ Cfg x ∨ Hw E.fs x → m'.mem x.toNat = (g.mach E m).mem x.toNat
  log : ∃ N, l' = ⟨clkCall false, N⟩ :: l ∧ ∀ x : UInt64, E.O x → N x.toNat = g.n1 x.toNat

/-- **An activation through such a trap**: what is in memory is known, the registers are old. -/
theorem ARep.waked [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A} (h : ARep c K B m) (k : K 19 = false) (h1 : B.s.cc = none) (h2 : B.s.v = none)
    (reg : ∀ r, r = 18 ∨ 24 ≤ r ∧ r ≤ 26 ∨ r = 28 ∨ r = 29 → m'.reg r = m.reg r) (x0 : m'.reg 0 = m.reg 26) (sp : m'.sp = m.sp)
    (mem : ∀ x : UInt64, (m.sp.toNat ≤ x.toNat ∧ x.toNat < c.hi) ∨ c.O x ∨ Cfg x ∨ Hw c.fs x → m'.mem x.toNat = m.mem x.toNat) :
    ARep c (kWake K) { B with s := (B.s.set 16 (B.s.reg 19)).clobber, cenv := none } m' := by
  have a : ARep c K B { m' with reg := m.reg } := h.seen ⟨fun _ _ _ _ _ => rfl, sp, mem⟩ h1 h2
  have r29 := reg 29 (by omega)
  refine ⟨a.env, fun v hv hk => ?_, flagsOk_none _ rfl rfl, (reg 18 (by omega)).trans a.r18, (reg 28 (by omega)).trans a.r28, by rw [r29]; exact a.fp, by rw [r29]; exact a.geo,
    a.low, a.top, a.heap, a.cfg, a.stk, fun i w hi hw x e => a.slots i w hi hw x (by rw [r29] at e; exact e), fun p hp x e => a.save p hp x (by rw [r29] at e; exact e), a.up, a.args, nofun, a.win,
    fun v w v1 v2 hw x e => a.park v w v1 v2 hw x (by rw [r29] at e; exact e)⟩
  have q : v = 16 ∨ (v = 17 ∨ v = 18 ∨ v = 19) ∧ K v = false := by
    unfold kWake at hk
    by_cases c16 : v = 16
    · exact .inl c16
    · rw [ite_eq_right c16] at hk
      split at hk
      · exact .inr ⟨by omega, hk⟩
      · cases hk
  show vget m' v = upd B.s.reg 16 (B.s.reg 19) v
  rcases q with rfl | ⟨e, kv⟩
  · show m'.reg 0 = _; rw [x0]; simp only [upd, ite_true]; exact h.regs 19 (by decide) k
  · simp only [upd, ite_eq_right (show v ≠ 16 by omega)]
    rcases e with rfl | rfl | rfl
    · exact (reg 24 (by omega)).trans (h.regs 17 hv kv)
    · exact (reg 25 (by omega)).trans (h.regs 18 hv kv)
    · exact (reg 26 (by omega)).trans (h.regs 19 hv kv)

/-- The machine is at the load of the flag in a poll (`lookT`). -/
structure AtLk (code : List UInt32) (base : Nat) (m : A) : Prop where
  at_ : ∃ i, m.pc.toNat = base + 4 * i ∧ [0, eSubsImm 31 16 0] <+: code.drop i ∧ base + 4 * (i + 2) < 2 ^ 64
  x16 : m.reg 16 = stopFlag
/-- It has loaded `v`. -/
def _root_.A64proof.A.looked (m : A) (v : UInt64) : A := { m with pc := m.pc + 4, reg := upd m.reg 16 v }

/-- `Q` holds after some steps, a call of the collector being one, whatever it leaves of what the answer does not say. -/
inductive GoesG (gc : Nat → Gc) (E : Env) (κ : Nat → Ans) (code : List UInt32) (base : Nat) (a : UInt64) (Q : A → List KEv → Prop) : A → List KEv → Prop
  | here {m l} : Q m l → GoesG gc E κ code base a Q m l
  | step {m l m1 l1} : stepK κ code base (m, l) = some (m1, l1) → GoesG gc E κ code base a Q m1 l1 → GoesG gc E κ code base a Q m l
  | coll {m l M va tp} : AtGc E base a M va tp m → (gc l.length).pre M va tp → (∀ m1 l1, (gc l.length).Did E m l m1 l1 → GoesG gc E κ code base a Q m1 l1) → GoesG gc E κ code base a Q m l
  | trap {m l out} : AtTr E code base out m → (gc l.length).tr → (∀ m1 l1, (gc l.length).DidT E out m l m1 l1 → GoesG gc E κ code base a Q m1 l1) → GoesG gc E κ code base a Q m l
  | wake {m l} : AtTr E code base true m → (gc l.length).tm → (∀ m1 l1, (gc l.length).DidM E m l m1 l1 → GoesG gc E κ code base a Q m1 l1) → GoesG gc E κ code base a Q m l
  | wait {m l M va tp} : AtGw E base a M va tp m → (gc l.length).stp → (∀ m1 l1, (gc l.length).Did E m l m1 l1 → GoesG gc E κ code base a Q m1 l1) → GoesG gc E κ code base a Q m l
  | look {m l v} : AtLk code base m → (gc l.length).lk = some v →
      (∀ N, (∀ x : UInt64, E.O x → N x.toNat = (gc l.length).n1 x.toNat) → GoesG gc E κ code base a Q (m.looked v) (⟨clkCall false, N⟩ :: l)) → GoesG gc E κ code base a Q m l

variable {gc : Nat → Gc} {a : UInt64} {Q Q' : A → List KEv → Prop} {l : List KEv}

theorem GoesG.bind (h : GoesG gc E κ code base a Q m l) (h' : ∀ m1 l1, Q m1 l1 → GoesG gc E κ code base a Q' m1 l1) : GoesG gc E κ code base a Q' m l := by
  induction h with
  | here q => exact h' _ _ q
  | step s _ ih => exact .step s ih
  | coll x y _ ih => exact .coll x y ih
  | trap x y _ ih => exact .trap x y ih
  | wake x y _ ih => exact .wake x y ih
  | wait x y _ ih => exact .wait x y ih
  | look x y _ ih => exact .look x y ih

theorem GoesG.mono (h : GoesG gc E κ code base a Q m l) (h' : ∀ m1 l1, Q m1 l1 → Q' m1 l1) : GoesG gc E κ code base a Q' m l := h.bind fun m1 l1 q => .here (h' m1 l1 q)

theorem GoesK.toG (h : GoesK κ code base m l Q) : GoesG gc E κ code base a Q m l := by
  obtain ⟨n, m', l', hr, hq⟩ := h
  induction n generalizing m l with
  | zero => simp only [runK, Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr; exact .here hq
  | succ n ih =>
    simp only [runK, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨m1, l1⟩, h1, h2⟩ := hr
    exact .step h1 (ih h2)

theorem GoesK.bindG (h : GoesK κ code base m l Q) (h' : ∀ m1 l1, Q m1 l1 → GoesG gc E κ code base a Q' m1 l1) : GoesG gc E κ code base a Q' m l := h.toG.bind h'

theorem Reach.goesG {j : Nat} {Q : A → Prop} {Q' : A → List KEv → Prop} (h : Reach code base j m Q)
    (h' : ∀ m1, m1.pc.toNat = base + 4 * j → Q m1 → GoesG gc E κ code base a Q' m1 l) : GoesG gc E κ code base a Q' m l := by
  obtain ⟨n1, m1, hr1, hp1, hq1⟩ := h
  exact GoesK.bindG (Q := fun m' l' => m' = m1 ∧ l' = l) ⟨n1, m1, l, run_k hr1, rfl, rfl⟩ fun m' l' ⟨e1, e2⟩ => by subst e1 e2; exact h' _ hp1 hq1

/-- **The collector does what `gc` says**, whenever a run from `m0`, with the log `l0`, comes to it as the program does.  No trap is one step here, and nothing else that others have a part in: there is no other thread. -/
structure Colls (gc : Nat → Gc) (E : Env) (κ : Nat → Ans) (code : List UInt32) (base : Nat) (a : UInt64) (m0 : A) (l0 : List KEv) : Prop where
  does : ∀ n m l M va tp, runK κ code base n (m0, l0) = some (m, l) → AtGc E base a M va tp m → (gc l.length).pre M va tp →
    GoesK κ code base m l ((gc l.length).Did E m l)
  tr : ∀ n, (gc n).Own

theorem Colls.on {m0 : A} {l0 : List KEv} (h : Colls gc E κ code base a m0 l0) {n : Nat} (hr : runK κ code base n (m0, l0) = some (m, l)) : Colls gc E κ code base a m l :=
  ⟨fun n' m' l' M va tp hr' => h.does (n + n') m' l' M va tp (by rw [runK_add, hr]; exact hr'), h.tr⟩

theorem GoesG.k (h : GoesG gc E κ code base a Q m l) (hc : Colls gc E κ code base a m l) : GoesK κ code base m l Q := by
  induction h with
  | here q => exact .here q
  | @step m l m1 l1 s _ ih =>
    have r : runK κ code base 1 (m, l) = some (m1, l1) := by simp only [runK, s, Option.bind_some]
    exact GoesK.bind (Q := fun m' l' => m' = m1 ∧ l' = l1) ⟨1, m1, l1, r, rfl, rfl⟩ fun _ _ ⟨e1, e2⟩ => by subst e1 e2; exact ih (hc.on r)
  | coll x y _ ih =>
    obtain ⟨n, m1, l1, r, d⟩ := hc.does 0 _ _ _ _ _ rfl x y
    obtain ⟨n2, m2, l2, r2, q⟩ := ih m1 l1 d (hc.on r)
    exact ⟨n + n2, m2, l2, by rw [runK_add, r]; exact r2, q⟩
  | trap _ y => exact absurd y (hc.tr _).1
  | wake _ y => exact absurd y (hc.tr _).2.2.2
  | wait _ y => exact absurd y (hc.tr _).2.2.1
  | look _ y => rw [(hc.tr _).2.1] at y; cases y

theorem Colls.none (h : ∀ n M va tp, ¬ (gc n).pre M va tp) (h' : ∀ n, (gc n).Own) {m0 : A} {l0 : List KEv} : Colls gc E κ code base a m0 l0 := ⟨fun _ _ _ _ _ _ _ _ p => (h _ _ _ _ p).elim, h'⟩

/-- The window stays known. -/
theorem GoesG.tpl {fs : UInt64} (h : GoesG gc E κ code base a Q m l) (ht : m.tp = tpL κ fs l) : GoesG gc E κ code base a (fun m' l' => Q m' l' ∧ m'.tp = tpL κ fs l') m l := by
  induction h with
  | here q => exact .here ⟨q, ht⟩
  | @step m l m1 l1 s _ ih =>
    have r1 : runK κ code base 1 (m, l) = some (m1, l1) := by simp only [runK, s, Option.bind_some]
    refine .step s (ih ?_)
    obtain ⟨n, m', l', r, q, t⟩ := (GoesK.tpl (Q := fun m' l' => m' = m1 ∧ l' = l1) ⟨1, m1, l1, r1, rfl, rfl⟩ ht)
    obtain ⟨rfl, rfl⟩ := q; exact t
  | coll x y _ ih =>
    refine .coll x y fun m1 l1 d => ih m1 l1 d ?_
    obtain ⟨N1, N2, rfl, _⟩ := d.log
    rw [d.tq.1, ht, tpL, tpL]; rfl
  | trap x y _ ih =>
    refine .trap x y fun m1 l1 d => ih m1 l1 d ?_
    obtain ⟨N, rfl, _⟩ := d.log
    rw [d.tq.1, ht, tpL]; rfl
  | wake x y _ ih =>
    refine .wake x y fun m1 l1 d => ih m1 l1 d ?_
    obtain ⟨N, rfl, _⟩ := d.log
    rw [d.tq.1, ht, tpL]; rfl
  | wait x y _ ih =>
    refine .wait x y fun m1 l1 d => ih m1 l1 d ?_
    obtain ⟨N1, N2, rfl, _⟩ := d.log
    rw [d.tq.1, ht, tpL, tpL]; rfl
  | look x y _ ih => exact .look x y fun N hN => ih N hN (by show _ = tpL _ _ _; rw [tpL]; exact ht)

theorem GoesG.tpw {O : UInt64 → Prop} {fs : UInt64} {w : List Ev} (h : GoesG gc E κ code base a Q m l) (ht : m.tp = tpW κ fs w) (hl : LogOkA O w l) :
    GoesG gc E κ code base a (fun m' l' => Q m' l' ∧ ∀ w', LogOkA O w' l' → m'.tp = tpW κ fs w') m l :=
  (h.tpl (ht.trans (tpL_eq hl).symm)).mono fun _ _ ⟨a, b⟩ => ⟨a, fun _ hl => b.trans (tpL_eq hl)⟩

/-- The words that a collection leaves alone: the addresses in a stack, and the code's. -/
structure Env.GcOk (E : Env) (base : Nat) : Prop where
  stk : ∀ n (w : UInt64), E.lo ≤ w.toNat → w.toNat ≤ E.hi → (E.gc n).ρ w = w
  cod : ∀ n (w : UInt64) b, w.toNat = base + 4 * b → (E.gc n).ρ w = w

/-- **What is asked of the collector**: from `m`, the kernel having been asked `l`, whenever a run comes to it, its address being in x28, it does what `E.gc` says; and that leaves addresses alone. -/
structure Env.Gcs (E : Env) (code : List UInt32) (base : Nat) (m : A) (l : List KEv) : Prop where
  ok : E.GcOk base
  runs : Colls E.gc E E.kern code base (m.reg 28) m l

/-- Nothing, of runs without a collection: then `E.gc` need not say any. -/
theorem Env.Gcs.none (h : E.gc = fun _ => {}) : E.Gcs code base m l :=
  ⟨⟨fun n w _ _ => by rw [h]; rfl, fun n w b _ => by rw [h]; rfl⟩, Colls.none (fun n M va tp => by rw [h]; exact id) fun n => by rw [h]; exact Gc.own⟩
end

/-! ## Several collections -/

/-- What has become of a word after the collections `gs`. -/
def Env.gcw (E : Env) : List Nat → UInt64 → UInt64
  | [], w => w
  | n :: gs, w => E.gcw gs ((E.gc n).ρ w)

/-- And of a machine. -/
noncomputable def Env.machs (E : Env) : List Nat → A → A
  | [], m => m
  | n :: gs, m => E.machs gs ((E.gc n).mach E m)

variable {E : Env} {m m1 : A} {base : Nat}

theorem Env.GcOk.gstk (h : E.GcOk base) {w : UInt64} (h1 : E.lo ≤ w.toNat) (h2 : w.toNat ≤ E.hi) : ∀ gs, E.gcw gs w = w
  | [] => rfl
  | n :: gs => by show E.gcw gs _ = _; rw [h.stk n w h1 h2]; exact h.gstk h1 h2 gs
theorem Env.GcOk.gcod (h : E.GcOk base) {w : UInt64} {b : Nat} (h1 : w.toNat = base + 4 * b) : ∀ gs, E.gcw gs w = w
  | [] => rfl
  | n :: gs => by show E.gcw gs _ = _; rw [h.cod n w b h1]; exact h.gcod h1 gs

theorem machs_sp : ∀ (gs : List Nat) (m : A), (E.machs gs m).sp = m.sp
  | [], _ => rfl
  | _ :: gs, _ => machs_sp gs _

theorem machs_reg {r : Nat} (h : r ≠ 18 ∧ r ≠ 28 ∧ r ≠ 24 ∧ r ≠ 25) : ∀ (gs : List Nat) (m : A), (E.machs gs m).reg r = E.gcw gs (m.reg r)
  | [], _ => rfl
  | n :: gs, m => by
    show (E.machs gs _).reg r = E.gcw gs _
    rw [machs_reg h gs]; congr 1
    show (if _ then _ else if _ then _ else if _ then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem machs_28 : ∀ (gs : List Nat) (m : A), (E.machs gs m).reg 28 = m.reg 28
  | [], _ => rfl
  | _ :: gs, _ => machs_28 gs _

/-- Two machines with the same stack have it afterwards, and the registers that they had the same. -/
theorem machs_cong : ∀ (gs : List Nat) {m m1 : A}, m1.sp = m.sp → m1.mem = m.mem →
    (E.machs gs m1).sp = (E.machs gs m).sp ∧ (E.machs gs m1).mem = (E.machs gs m).mem ∧ ∀ r, m1.reg r = m.reg r → (E.machs gs m1).reg r = (E.machs gs m).reg r
  | [], _, _, h1, h2 => ⟨h1, h2, fun _ h => h⟩
  | n :: gs, m, m1, h1, h2 => by
    obtain ⟨a, b, c⟩ := machs_cong gs (m := (E.gc n).mach E m) (m1 := (E.gc n).mach E m1) h1 (by unfold Gc.mach; dsimp only; rw [h1, h2])
    exact ⟨a, b, fun r h => c r (by unfold Gc.mach; dsimp only; rw [h])⟩

/-- **An activation through several collections.** -/
theorem ARep.machs [Loc] (hg : E.GcOk base) (gs : List Nat) {c : Ctx} {K : Nat → Bool} {B : Act} {m : A} (he : c.toEnv = E) (h : ARep c K B m) :
    ARep { c with e := E.machs gs c.e } K (B.mvs E.gc gs) (E.machs gs m) := by
  subst he
  induction gs generalizing c B m with
  | nil => exact h
  | cons n gs ih => exact ih (c := { c with e := (c.gc n).mach c.toEnv c.e }) (h.mach (hg.stk n)) hg

/-- A word of its stack. -/
theorem ARep.machsRd [Loc] (hg : E.GcOk base) (gs : List Nat) {c : Ctx} {K : Nat → Bool} {B : Act} {m : A} (he : c.toEnv = E) (h : ARep c K B m) {a : UInt64}
    (h1 : m.sp.toNat ≤ a.toNat) (h2 : (a.toNat - m.sp.toNat) % 8 = 0) (h3 : a.toNat + 8 ≤ E.hi) : read64 (E.machs gs m).mem a = E.gcw gs (read64 m.mem a) := by
  subst he
  induction gs generalizing c B m with
  | nil => rfl
  | cons n gs ih =>
    refine (ih (c := { c with e := (c.gc n).mach c.toEnv c.e }) (h.mach (hg.stk n)) h1 h2 hg h3).trans ?_
    exact congrArg (c.gcw gs) (h.gcRd h1 h2 h3)

/-- What becomes of an activation. -/
theorem mvs_eq {gc : Nat → Gc} : ∀ (gs : List Nat) (B : Act), (B.mvs gc gs).hd = B.hd ∧ (B.mvs gc gs).hd0 = B.hd0 ∧ (B.mvs gc gs).w = B.w ∧ (B.mvs gc gs).fp = B.fp ∧
    (B.mvs gc gs).stack.length = B.stack.length ∧ (B.mvs gc gs).up.length = B.up.length
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | n :: gs, B => by
    obtain ⟨a, b, c, d, e, f⟩ := mvs_eq (gc := gc) gs (B.mv (gc n))
    exact ⟨a, b, c, d, e.trans (List.length_map _), f.trans (List.length_map _)⟩

theorem mvs_words : ∀ (gs : List Nat) (B : Act), (B.mvs E.gc gs).stack = B.stack.map (·.map (E.gcw gs)) ∧ (B.mvs E.gc gs).slot = (fun i => (B.slot i).map (E.gcw gs)) ∧
    (B.mvs E.gc gs).up = B.up.map (·.map (E.gcw gs)) ∧ (B.mvs E.gc gs).cenv = B.cenv.map (E.gcw gs) ∧
    ∀ v, v ≠ 17 → v ≠ 18 → (B.mvs E.gc gs).s.reg v = E.gcw gs (B.s.reg v)
  | [], B => by
    have k : ∀ o : Option UInt64, o.map (E.gcw []) = o := fun o => by cases o <;> rfl
    have k' : ∀ l : List (Option UInt64), l.map (·.map (E.gcw [])) = l := fun l => by
      rw [show (fun o : Option UInt64 => o.map (E.gcw [])) = id from funext k, List.map_id]
    exact ⟨(k' _).symm, funext fun i => (k _).symm, (k' _).symm, (k _).symm, fun _ _ _ => rfl⟩
  | n :: gs, B => by
    obtain ⟨a, b, c, d, e⟩ := mvs_words gs (B.mv (E.gc n))
    have k : ∀ o : Option UInt64, (o.map (E.gc n).ρ).map (E.gcw gs) = o.map (E.gcw (n :: gs)) := fun o => Option.map_map ..
    refine ⟨a.trans ?_, b.trans (funext fun i => k _), c.trans ?_, d.trans (k _), fun v h1 h2 => (e v h1 h2).trans ?_⟩
    · show (B.stack.map _).map _ = _; rw [List.map_map]; exact List.map_congr_left fun o _ => k o
    · show (B.up.map _).map _ = _; rw [List.map_map]; exact List.map_congr_left fun o _ => k o
    · show E.gcw gs ((E.gc n).reg B.s.reg v) = _
      unfold Gc.reg; rw [ite_eq_right h1, ite_eq_right h2]; rfl

/-- After a call: the caller's activation is its own words, whatever there was besides at the call. -/
theorem backA_mvs {B B' : Act} (gs : List Nat) (s1 : S) (w : List Ev) (h1 : ∀ v, 4 ≤ v → v ≤ 15 → B'.s.reg v = B.s.reg v) (h2 : B'.slot = B.slot) (h3 : B'.up = B.up) (h4 : B'.cenv = B.cenv)
    (h5 : B'.hd = B.hd) (h6 : B'.hd0 = B.hd0) : backA (B'.mvs E.gc gs) s1 w = { backA (B.mvs E.gc gs) s1 w with stack := B'.stack.map (·.map (E.gcw gs)) } := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := mvs_words (E := E) gs B
  obtain ⟨b1, b2, b3, b4, b5⟩ := mvs_words (E := E) gs B'
  obtain ⟨c1, c2, _⟩ := mvs_eq (gc := E.gc) gs B
  obtain ⟨d1, d2, _⟩ := mvs_eq (gc := E.gc) gs B'
  unfold backA
  simp only [Act.mk.injEq, S.mk.injEq, and_true]
  refine ⟨funext fun v => ?_, b1, by rw [a2, b2, h2], by rw [a3, b3, h3], by rw [a4, b4, h4], by rw [c1, d1, h5], by rw [c2, d2, h6]⟩
  split
  · rename_i q; rw [a5 v (by omega) (by omega), b5 v (by omega) (by omega), h1 v q.1 q.2]
  · rfl

theorem backA_withM {B : Act} {N : Nat → UInt8} (gs : List Nat) (s1 : S) (w : List Ev) : backA ((B.withM N).mvs E.gc gs) s1 w = backA (B.mvs E.gc gs) s1 w := by
  refine (backA_mvs (E := E) (B := B) (B' := B.withM N) gs s1 w (fun _ _ _ => rfl) rfl rfl rfl rfl rfl).trans ?_
  show ({ backA (B.mvs E.gc gs) s1 w with stack := B.stack.map (·.map (E.gcw gs)) } : Act) = _
  rw [← (mvs_words gs B).1]; rfl

theorem CInv.mvs {C : Cache} {B : Act} {K : Nat → Bool} (h : CInv C B K) (h2 : ∀ e ∈ C, e.2 ≤ 16) (gs : List Nat) : CInv C (B.mvs E.gc gs) K := fun e he x hx => by
  obtain ⟨-, a2, -, -, a5⟩ := mvs_words (E := E) gs B
  rw [a2] at hx
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
  have := h2 e he
  obtain ⟨b1, b2⟩ := h e he w hw
  exact ⟨b1, by rw [a5 _ (by omega) (by omega), b2]⟩

theorem afts_w (gs : List Nat) (R : End) : (End.afts gs R).w = R.w ∧ (End.afts gs R).over = R.over := by
  induction gs with
  | nil => exact ⟨rfl, rfl⟩
  | cons n gs ih => rw [← ih.1, ← ih.2]; show (End.aft n _).w = _ ∧ (End.aft n _).over = _; cases End.afts gs R <;> exact ⟨rfl, rfl⟩
theorem under_w {gc : Nat → Gc} {n : Nat} {K : Nat → Bool} {B : Act} (R : End) : (R.under gc n K B).w = R.w ∧ (R.under gc n K B).over = R.over := by cases R <;> exact ⟨rfl, rfl⟩
end A64proof
