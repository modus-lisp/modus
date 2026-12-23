import A64proof.Proofs.Act

/-!
# Slice 6: into a function and out of it

`prologue_ok`: from a machine that was just called (`Entry`) the prologue makes the activation, with
an empty operand stack and nothing in the frame slots.  `ret_ok`: from any activation the epilogue
and its `ret` give the machine back as it was entered (`Ret`): the return address is x30's value at
entry, whatever the calls inside did to x30.
-/

namespace A64proof
open Mvmproof

variable [Loc]

/-- The machine is at a function that was just called with the registers and heap of `s` and the pushed words `up`. -/
structure Entry (E : Env) (K : Nat → Bool) (s : S) (up : List (Option UInt64)) (ce : Option UInt64) (m : A) : Prop where
  env : E.Ok
  regs : ∀ v p, phys v = some p → K v = false → m.reg p = s.reg v
  spill : K 14 = true ∧ K 15 = true
  r18 : m.reg 18 = 0x10000000
  room : E.lo + 112 + Loc.L ≤ m.sp.toNat
  top : m.sp.toNat + 16 * up.length ≤ E.hi
  heap : ∀ x : UInt64, E.O x → m.mem x.toNat = s.mem x.toNat
  cfg : ∀ x : UInt64, Cfg x → m.mem x.toNat = E.g x.toNat
  args : ∀ j w, up[j]? = some (some w) → ∀ a : UInt64, a.toNat = m.sp.toNat + 16 * j → read64 m.mem a = w
  /-- the closure environment, when known -/
  cenv : ∀ w, ce = some w → m.reg 27 = w

/-- The activation of a function just called. -/
def start (s : S) (up : List (Option UInt64)) (ce : Option UInt64 := none) (hd hd0 : Nat := 0) (w : List Ev := [])
    (fp : Nat → Option UInt64 := fun _ => none) : Act := ⟨s.clobber, [], fun _ => none, up, ce, hd, hd0, w, fp⟩

theorem prologue_ok : Seg prologueT (fun m m' => ∀ E K s up ce hd hd0 w fp, Entry E K s up ce m →
    ARep ⟨E, m, m.mem⟩ K (start s up ce hd hd0 w fp) m') := by
  refine seg_prologue.mono fun m m' ⟨h1, h2, h3, _, h5⟩ E K s up ce hd hd0 w fp hE => ?_
  have hr := hE.room; have ht := hE.top; have hh := hE.env.hi; have hL := Loc.lo; have hL' := Loc.hi
  have e1 : (m.sp - 112).toNat = m.sp.toNat - 112 := by
    rw [toNat_sub, show (112 : UInt64).toNat = 112 from rfl]; have := m.sp.toNat_lt; omega
  have e2 : m'.sp.toNat = m.sp.toNat - 112 - Loc.L := by
    rw [h1, toNat_sub, e1, UInt64.toNat_ofNat']; have := m.sp.toNat_lt; omega
  have e3 : (m'.sp + UInt64.ofNat 8).toNat = m'.sp.toNat + 8 := off_nat (by omega)
  have byt : ∀ x : Nat, x < E.lo ∨ m.sp.toNat ≤ x → m'.mem x = m.mem x := fun x hx => by
    rw [h5, wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega)]
    exact wAll_byte _ fun p hp => by have := saveW_le p hp; omega
  have byo : ∀ x : UInt64, x.toNat < E.lo ∨ E.hi ≤ x.toNat → m'.mem x.toNat = m.mem x.toNat := fun x hx => byt _ (by omega)
  refine ⟨hE.env, fun v hv hk => ?_, flagsOk_none _ rfl rfl, by rw [h3 18 (by decide) (by decide)]; exact hE.r18,
    h3 28 (by decide) (by decide), ?_, ?_, ?_, ht, fun x hx => (byo x hx.1).trans (hE.heap x hx),
    fun x hx => (byo x (hE.env.apart x (hE.env.cfg x hx))).trans (hE.cfg x hx), fun j w hj => ?_, fun i w _ hs => ?_,
    fun p hp a ha => ?_, fun x x1 _ => byt x (.inr x1), hE.args,
    fun w hw => (h3 27 (by decide) (by decide)).trans (hE.cenv w hw),
    fun x hx => byo x (hE.env.apart x (hE.env.fixT (.inr hx))), fun v w _ _ hs => ?_⟩
  · show vget m' v = s.reg v
    unfold vget
    cases hp : phys v with
    | some p => exact (h3 p (phys_ok hp).2.1 (by have := (phys_ok hp).1; omega)).trans (hE.regs v p hp hk)
    | none =>
      rcases phys_none hv hp with rfl | rfl
      · rw [hE.spill.1] at hk; cases hk
      · rw [hE.spill.2] at hk; cases hk
  · show (m'.reg 29).toNat + Loc.L + 112 = m.sp.toNat; rw [h2]; omega
  · show m'.sp.toNat + 16 * 0 = _; rw [h2]; rfl
  · show E.lo ≤ _; omega
  · cases hj
  · cases hs
  · rw [h2] at ha
    have := saves_le p hp
    have ea : a = m.sp - 112 + UInt64.ofNat p.1 := u64_eq (by rw [off_nat (by omega)]; omega)
    rw [h5, rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), ea]
    exact saveW_read (by omega) p hp
  · cases hs

/-- The machine after the return, `e` being the one the function was entered in. -/
structure Ret (E : Env) (e : A) (r : S) (Kr : Nat → Bool) (m : A) : Prop where
  pc : m.pc = e.reg 30
  sp : m.sp = e.sp
  /-- x29, x30, V4-V13 and x27 -/
  saved : ∀ p ∈ saves, m.reg p.2 = e.reg p.2
  r18 : m.reg 18 = 0x10000000
  r28 : m.reg 28 = e.reg 28
  /-- the result: VR, and VA, VL, VN -/
  regs : ∀ v p, phys v = some p → 16 ≤ v → Kr v = false → m.reg p = r.reg v
  heap : ∀ x : UInt64, E.O x → m.mem x.toNat = r.mem x.toNat
  cfg : ∀ x : UInt64, Cfg x → m.mem x.toNat = E.g x.toNat
  /-- the caller's stack -/
  up : ∀ x : Nat, e.sp.toNat ≤ x → x < E.hi → m.mem x = e.mem x

/-- `Reach`, wherever it goes. -/
def Goes (code : List UInt32) (base : Nat) (m : A) (Q : A → Prop) : Prop := ∃ n m', run code base n m = some m' ∧ Q m'

theorem Reach.goes {code : List UInt32} {base j : Nat} {m : A} {Q Q' : A → Prop} (h : Reach code base j m Q)
    (h' : ∀ m1, m1.pc.toNat = base + 4 * j → Q m1 → Goes code base m1 Q') : Goes code base m Q' := by
  obtain ⟨n1, m1, hr1, hp1, hq1⟩ := h
  obtain ⟨n2, m2, hr2, hq2⟩ := h' m1 hp1 hq1
  exact ⟨n1 + n2, m2, by rw [run_add, hr1]; exact hr2, hq2⟩

theorem Goes.reach {code : List UInt32} {base j : Nat} {m : A} {Q Q' : A → Prop} (h : Goes code base m Q)
    (h' : ∀ m1, Q m1 → m1.pc.toNat = base + 4 * j ∧ Q' m1) : Reach code base j m Q' := by
  obtain ⟨n1, m1, hr1, hq1⟩ := h
  exact ⟨n1, m1, hr1, (h' m1 hq1).1, (h' m1 hq1).2⟩

theorem Goes.mono {code : List UInt32} {base : Nat} {m : A} {Q Q' : A → Prop} (h : Goes code base m Q)
    (h' : ∀ m1, Q m1 → Q' m1) : Goes code base m Q' := by
  obtain ⟨n1, m1, hr1, hq1⟩ := h; exact ⟨n1, m1, hr1, h' m1 hq1⟩

theorem high_regs {v p : Nat} (h : phys v = some p) (hv : 16 ≤ v) : p ≠ 18 ∧ ∀ q ∈ saves, p ≠ q.2 := by
  rcases phys_cases h with ⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|
    ⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩ <;>
    first | omega | decide

theorem ret_ok {code : List UInt32} {base i : Nat} {c : Ctx} {K : Nat → Bool} {B : Act} {m : A} (h : ARep c K B m)
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + retT.length) < 2 ^ 64) (hc : retT <+: code.drop i) :
    Goes code base m (fun m' => Ret c.toEnv c.e B.s K m' ∧ ∀ x : UInt64, Hw c.fs x → m'.mem x.toNat = c.w x.toNat) := by
  have hl : retT.length = teardownT.length + 1 := List.length_append
  refine (seg_teardown.reach hp (by omega) ((List.prefix_append _ _).trans hc)).goes fun m1 hp1 ⟨t1, t2, t3, t4⟩ => ?_
  refine ⟨1, _, jump_step dec_ret hp1 (prefix_right hc), ?_⟩
  have f := h.fp; have hh := h.big; have f2 := h.top; have f3 := h.env.hi
  have rs : ∀ p ∈ saves, m1.reg p.2 = c.e.reg p.2 := fun p hp => by
    rw [t3 p hp]
    have := saves_le p hp
    exact h.save p hp _ (by rw [off_nat (by rw [off_nat hh]; omega), off_nat hh])
  refine ⟨⟨rs (8, 30) (by decide), ?_, rs, ?_, ?_, fun v p hp hv hk => ?_, fun x hx => ?_, fun x hx => ?_, fun x x1 x2 => ?_⟩, fun x hx => by
    show m1.mem _ = _; rw [t2]; exact h.win x hx⟩
  · refine t1.trans (u64_eq ?_)
    rw [off_nat (by rw [off_nat hh]; omega), off_nat hh]; exact f
  · exact (t4 18 (by decide)).trans h.r18
  · exact (t4 28 (by decide)).trans h.r28
  · refine (t4 p (high_regs hp hv).2).trans ?_
    rw [← h.regs v (by unfold okReg; have := phys_cases hp; omega) hk, vget, hp]
  · show m1.mem _ = _; rw [t2]; exact h.heap x hx
  · show m1.mem _ = _; rw [t2]; exact h.cfg x hx
  · show m1.mem _ = _; rw [t2]; exact h.up x x1 x2

end A64proof
