import A64proof.Program
import A64proof.Proofs.Small

/-!
# The shared cold calls

The site of a cold call is `adr x15, back; b stub`.  The stub, one for all the places that have the
same instructions, pushes x15, has the instructions, pops x15 and goes there.  So the program's
pushed words have one more under them while the stub runs; the instructions do not see it (`Line.app`).
-/

namespace A64proof
open Mvmproof

/-- One run after another; no instruction writes the thread's base. -/
theorem Reach.trans' {code : List UInt32} {base i j : Nat} {m : A} {Q Q' : A → Prop} (h : Reach code base i m Q)
    (h' : ∀ m1, m1.pc.toNat = base + 4 * i → Q m1 → m1.tp = m.tp → Reach code base j m1 Q') : Reach code base j m Q' := by
  obtain ⟨n, m1, hr, hp, hq⟩ := h
  obtain ⟨n2, m2, hr2, hp2, hq2⟩ := h' m1 hp hq (run_tp hr)
  exact ⟨n + n2, m2, by rw [run_add, hr]; exact hr2, hp2, hq2⟩

/-! ## The new words -/

theorem dec_str15 : decode eStr15.toNat = some (.strPre 15 (-16)) := by decide
theorem dec_ldr15 : decode eLdr15.toNat = some (.ldrPost 15 16) := by decide

theorem dec_adr {off : Int} (h1 : -2 ^ 18 ≤ off) (h2 : off < 2 ^ 18) : decode (eAdr 15 off).toNat = some (.adr 15 (4 * off)) := by
  unfold eAdr
  have h3 : (off % 2 ^ 19).toNat < 2 ^ 19 := by omega
  have h4 : ((off % 2 ^ 19).toNat : Int) = off % 2 ^ 19 := by omega
  generalize (off % 2 ^ 19).toNat = k at *
  dec1
  rw [show fld (0x10000000 + k * 32 + 15) 5 19 = k by simp only [fld_def]; omega,
    show fld (0x10000000 + k * 32 + 15) 29 2 = 0 by simp only [fld_def]; omega,
    show fld (0x10000000 + k * 32 + 15) 0 5 = 15 by simp only [fld_def]; omega]
  congr 2; unfold sext; split <;> omega

theorem dec_adrp {off : Int} (h1 : -2 ^ 20 ≤ off) (h2 : off < 2 ^ 20) : decode (eAdrp 16 off).toNat = some (.adrp 16 off) := by
  unfold eAdrp
  have h3 : (off % 2 ^ 21).toNat < 2 ^ 21 := by omega
  have h4 : ((off % 2 ^ 21).toNat : Int) = off % 2 ^ 21 := by omega
  generalize (off % 2 ^ 21).toNat = k at *
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ k = 4 * q + r := ⟨k / 4, k % 4, by omega, by omega⟩
  rw [show (4 * q + r) % 4 = r by omega, show (4 * q + r) / 4 = q by omega]
  have hq : q < 2 ^ 19 := by omega
  have fin : ∀ r < 4, ((4 * q + r : Nat) : Int) = off % 2 ^ 21 → sext (q * 4 + r) 21 = off := fun r _ h => by unfold sext; split <;> omega
  match r, hr with
  | 0, _ =>
    dec1
    rw [show fld (0x90000000 + 0 * 0x20000000 + q * 32 + 16) 5 19 = q by simp only [fld_def]; omega, show fld (0x90000000 + 0 * 0x20000000 + q * 32 + 16) 29 2 = 0 by simp only [fld_def]; omega,
      show fld (0x90000000 + 0 * 0x20000000 + q * 32 + 16) 0 5 = 16 by simp only [fld_def]; omega, fin 0 (by omega) h4]
  | 1, _ =>
    dec1
    rw [show fld (0x90000000 + 1 * 0x20000000 + q * 32 + 16) 5 19 = q by simp only [fld_def]; omega, show fld (0x90000000 + 1 * 0x20000000 + q * 32 + 16) 29 2 = 1 by simp only [fld_def]; omega,
      show fld (0x90000000 + 1 * 0x20000000 + q * 32 + 16) 0 5 = 16 by simp only [fld_def]; omega, fin 1 (by omega) h4]
  | 2, _ =>
    dec1
    rw [show fld (0x90000000 + 2 * 0x20000000 + q * 32 + 16) 5 19 = q by simp only [fld_def]; omega, show fld (0x90000000 + 2 * 0x20000000 + q * 32 + 16) 29 2 = 2 by simp only [fld_def]; omega,
      show fld (0x90000000 + 2 * 0x20000000 + q * 32 + 16) 0 5 = 16 by simp only [fld_def]; omega, fin 2 (by omega) h4]
  | 3, _ =>
    dec1
    rw [show fld (0x90000000 + 3 * 0x20000000 + q * 32 + 16) 5 19 = q by simp only [fld_def]; omega, show fld (0x90000000 + 3 * 0x20000000 + q * 32 + 16) 29 2 = 3 by simp only [fld_def]; omega,
      show fld (0x90000000 + 3 * 0x20000000 + q * 32 + 16) 0 5 = 16 by simp only [fld_def]; omega, fin 3 (by omega) h4]

/-! ## The instructions around the call -/

section
variable {E : Env} {D : Nat}

theorem pop_stk {n : Nat} {K : Nat → Bool} {B B1 : Act} {d : Nat} (h : stepF n K B (.pop d) = some B1) : ∃ w, B.stack = w :: B1.stack := by
  obtain ⟨_, st, _, _, _, _, _, _, _⟩ := B
  cases st with
  | nil => cases h
  | cons w st => cases w <;> cases h <;> exact ⟨_, rfl⟩

theorem pop_w {n : Nat} {K : Nat → Bool} {B B1 : Act} {d : Nat} (h : stepF n K B (.pop d) = some B1) : B1.w = B.w := by
  obtain ⟨_, st, _, _, _, _, _, _, _⟩ := B
  cases st with
  | nil => cases h
  | cons w st => cases w <;> cases h <;> rfl

theorem pop_app {n : Nat} {K : Nat → Bool} {B B1 : Act} {d : Nat} (h : stepF n K B (.pop d) = some B1) (q : List (Option UInt64)) :
    stepF n K { B with stack := B.stack ++ q } (.pop d) = some { B1 with stack := B1.stack ++ q } ∧
      kF K { B with stack := B.stack ++ q } (.pop d) = kF K B (.pop d) := by
  obtain ⟨_, st, _, _, _, _, _, _, _⟩ := B
  cases st with
  | nil => cases h
  | cons w st => cases w <;> cases h <;> exact ⟨rfl, rfl⟩

theorem Line.le {l : List SIns} {B B' : Act} {K K' : Nat → Bool} (h : Line E D l B K B' K') (h0 : B.stack.length ≤ D) :
    B'.stack.length ≤ D := by
  induction h with
  | nil => exact h0
  | push _ h1 _ ih => exact ih h1
  | @pop B K d l B1 B' K' _ hs _ ih =>
    obtain ⟨w, e⟩ := pop_stk hs
    rw [e, List.length_cons] at h0; exact ih (by omega)
  | mov _ _ _ _ ih => exact ih h0
  | movU _ _ _ _ ih => exact ih h0
  | nargs _ _ _ _ ih => exact ih h0

/-- Words under its own change nothing. -/
theorem Line.app {l : List SIns} {B B' : Act} {K K' : Nat → Bool} (h : Line E D l B K B' K') (q : List (Option UInt64)) :
    Line E (D + q.length) l { B with stack := B.stack ++ q } K { B' with stack := B'.stack ++ q } K' := by
  induction h with
  | nil => exact .nil
  | push h1 h2 _ ih => exact .push h1 (by simp only [List.length_append]; omega) ih
  | @pop B K d l B1 B' K' h1 hs _ ih =>
    have e := pop_app hs q
    refine .pop h1 e.1 ?_
    rw [e.2]; exact ih
  | mov h1 h2 h3 _ ih => exact .mov h1 h2 h3 ih
  | movU h1 h2 h3 _ ih => exact .movU h1 h2 h3 ih
  | nargs h1 h2 h3 _ ih => exact .nargs h1 h2 h3 ih
end

section
variable [Loc] {code : List UInt32} {base : Nat} {c : Ctx} {K K' : Nat → Bool} {B B' : Act} {m : A} {D : Nat}

theorem can_mov {d s : Nat} (hd : okReg d) (hs : okReg s) (hk : K s = false) : Can c.toEnv K B.s (.mov d s) where
  ok := ⟨hd, hs⟩
  cov := rfl
  uses := fun v hv => by simp only [Mvmproof.uses, List.mem_singleton] at hv; subst hv; exact hk
  rd := fun p hp => by cases hp
  wr := fun p hp => by cases hp
  new := fun h => by cases h
  chk := fun h => by cases h

/-! ### A move of an unknown vreg

The machine has some word there.  Of the state that knows it the move's theorem speaks; then both are forgotten. -/

/-- `K`, but Vs known. -/
def know (K : Nat → Bool) (s : Nat) : Nat → Bool := fun v => K v && v != s

theorem ARep.guess (h : ARep c K B m) (s : Nat) : ARep c (know K s) (B.set s (vget m s)) m :=
  { h with
    regs := fun v hv hk => by
      show vget m v = upd B.s.reg s (vget m s) v
      unfold upd
      by_cases e : v = s
      · rw [if_pos e, e]
      · rw [if_neg e]; exact h.regs v hv (by simpa [know, e] using hk)
    flags := h.flags
    heap := h.heap }

theorem ARep.unmov {d s : Nat} {w x : UInt64} (hk : K s = true) (h : ARep c (kAfter (.mov d s) (know K s)) ((B.set s w).set d x) m) :
    ARep c (kU K d) B m :=
  { h with
    regs := fun v hv hu => by
      have e1 : v ≠ d := fun e => by simp [kU, e] at hu
      have e2 : v ≠ other d := fun e => by simp [kU, e] at hu
      have e3 : K v = false := by simpa [kU, e1, e2] using hu
      have e4 : v ≠ s := fun e => by rw [e, hk] at e3; cases e3
      have := h.regs v hv (by
        unfold kAfter kO kdef
        simp only [Mvmproof.defs]
        split <;> simp [know, A64proof.kill, e1, e2, e3])
      rw [this]
      show upd (upd B.s.reg s w) d x v = _
      simp [upd, e1, e4]
    flags := h.flags
    heap := h.heap }

theorem ARep.room (h : ARep c K B m) (hD : B.stack.length ≤ D) (hz : c.lo + 16 * (D + 1) + Loc.L + 112 ≤ c.e.sp.toNat) :
    c.lo + 16 ≤ m.sp.toNat := by
  have := h.fp; have := h.geo; omega

/-- The instructions, wherever they are. -/
theorem line_ok {l : List SIns} (h : Line c.toEnv D l B K B' K') (hz : c.lo + 16 * (D + 1) + Loc.L + 112 ≤ c.e.sp.toNat) :
    ∀ {i : Nat} {m : A}, B.stack.length ≤ D → ARep c K B m → m.tp = tpOf c.toEnv B.w → lineT l <+: code.drop i → base + 4 * (i + (lineT l).length) < 2 ^ 64 →
      m.pc.toNat = base + 4 * i → Reach code base (i + (lineT l).length) m (fun m' => ARep c K' B' m' ∧ m'.tp = tpOf c.toEnv B'.w) := by
  induction h with
  | nil => intro i m _ hA ht _ _ hp; exact ⟨0, m, rfl, hp, hA, ht⟩
  | @push B K r l B' K' h1 h2 _ ih =>
    intro i m hD hA ht hI hb hp
    have hl : lineT (.push r :: l) = emitF (.push r) ++ lineT l := rfl
    rw [hl] at hI hb ⊢
    rw [List.length_append, ← Nat.add_assoc] at hb ⊢
    refine ((push_impl h1).reach hp (by omega) ((List.prefix_append _ _).trans hI)).trans' fun m1 hp1 h t1 => ?_
    exact ih h2 (h c K B _ hA (hA.room hD hz) rfl (by simp [usesF])) (t1.trans ht) (prefix_right hI) hb hp1
  | @pop B K d l B1 B' K' h1 hs hL ih =>
    intro i m hD hA ht hI hb hp
    have hl : lineT (.pop d :: l) = emitF (.pop d) ++ lineT l := rfl
    rw [hl] at hI hb ⊢
    rw [List.length_append, ← Nat.add_assoc] at hb ⊢
    refine ((pop_impl h1).reach hp (by omega) ((List.prefix_append _ _).trans hI)).trans' fun m1 hp1 h t1 => ?_
    refine ih ?_ (h c K B _ hA (hA.room hD hz) hs (by simp [usesF])) (t1.trans (ht.trans (by rw [pop_w hs]))) (prefix_right hI) hb hp1
    obtain ⟨w, e⟩ := pop_stk hs
    rw [e, List.length_cons] at hD; omega
  | @mov B K d s l B' K' h1 h2 h3 _ ih =>
    intro i m hD hA ht hI hb hp
    have hl : lineT (.mov d s :: l) = emit (.mov d s) ++ lineT l := rfl
    rw [hl] at hI hb ⊢
    rw [List.length_append, ← Nat.add_assoc] at hb ⊢
    refine (plain_ok (o := .mov d s) rfl hA (can_mov h1 h2 h3) rfl ⟨rfl, (List.prefix_append _ _).trans hI⟩ (by omega) hp).trans' fun m1 hp1 h t1 => ?_
    exact ih hD h (t1.trans ht) (prefix_right hI) hb hp1
  | @movU B K d s l B' K' h1 h2 h3 _ ih =>
    intro i m hD hA ht hI hb hp
    have hl : lineT (.mov d s :: l) = emit (.mov d s) ++ lineT l := rfl
    rw [hl] at hI hb ⊢
    rw [List.length_append, ← Nat.add_assoc] at hb ⊢
    refine (plain_ok (o := .mov d s) rfl (hA.guess s) (can_mov h1 h2 (by simp [know])) rfl ⟨rfl, (List.prefix_append _ _).trans hI⟩ (by omega) hp).trans' fun m1 hp1 h t1 => ?_
    exact ih hD (ARep.unmov h3 h) (t1.trans ht) (prefix_right hI) hb hp1
  | @nargs B K n l B' K' h1 hw h2 _ ih =>
    intro i m hD hA ht hI hb hp
    have hl : lineT (.nargs n :: l) = emitX (.tls (.setNargs n)) ++ lineT l := rfl
    rw [hl] at hI hb ⊢
    rw [List.length_append, ← Nat.add_assoc] at hb ⊢
    refine (setNargs_ok h1 ⟨hA, fun _ => ht.trans hw, h1, (fun v hv => by cases hv), h2, fun _ h => absurd h (Nat.not_lt_zero _), trivial⟩ hp (by omega) ((List.prefix_append _ _).trans hI)).trans'
      fun m1 hp1 h t1 => ?_
    exact ih hD h (t1.trans ht) (prefix_right hI) hb hp1

/-! ## The way back -/

/-- `adr x15, back; b stub` -/
theorem site_ok {i j s t : Nat} {off so : Int} (h1 : -2 ^ 18 ≤ off ∧ off < 2 ^ 18) (h2 : -2 ^ 25 ≤ so ∧ so < 2 ^ 25)
    (e1 : (i : Int) + off = t) (e2 : (i : Int) + 1 + so = s) (hI : HasAt code i [eAdr 15 off, eB26 so] j) (hj : base + 4 * j < 2 ^ 64)
    (ht : base + 4 * t < 2 ^ 64) (hs : base + 4 * s < 2 ^ 64) (hA : ARep c K B m) (hp : m.pc.toNat = base + 4 * i) :
    Reach code base s m (fun m' => ARep c K B m' ∧ (m'.reg 15).toNat = base + 4 * t) := by
  obtain ⟨rfl, hI⟩ := hI
  simp only [List.length_cons, List.length_nil] at hj
  refine (reach_1 (j := i + 1) (dec_adr h1.1 h1.2) hp hI (by simp only [exec, A.wz]; exact pc_next hp (by omega))).trans fun m1 hp1 e => ?_
  have r1 : ∀ r, r ≠ 15 → m1.reg r = m.reg r := fun r hr => by rw [e]; simp [exec, A.wz, upd, hr]
  have r15 : (m1.reg 15).toNat = base + 4 * t := by
    have : m1.reg 15 = m.pc + UInt64.ofInt (4 * off) := by rw [e]; simp [exec, A.wz, upd]
    rw [this]; exact pc_off hp e1 ht
  have A1 : ARep c K B m1 := hA.same (s' := B.s) (fun r hr => r1 r (by unfold Live at hr; omega)) (by rw [e]; rfl) (by rw [e]; rfl)
    (flagsOk_keep rfl rfl (by rw [e]; rfl) hA.flags) rfl rfl
  refine (reach_1 (j := s) (dec_b26 h2.1 h2.2) hp1 (prefix_right (t := [eAdr 15 off]) hI) (pc_off hp1 (by omega) hs)).mono fun m2 e => ?_
  rw [e]; exact ⟨A1.pc _, r15⟩

theorem strPre_seg {wd : UInt32} {r : Nat} (hr : r < 31) (hd : decode wd.toNat = some (.strPre r (-16))) : Seg [wd] (fun m m' =>
    (∀ (c : Ctx) K B, ARep c K B m → c.lo + 16 ≤ m.sp.toNat → ARep c K { B with stack := some (m.reg r) :: B.stack } m') ∧ m'.reg = m.reg) := by
  refine (seg_w hd).mono fun m m' h => ?_
  have ex : exec (.strPre r (-16)) m = { m with pc := m.pc + 4, mem := write64 m.mem (m.sp - 16) (m.reg r), sp := m.sp - 16 } := by
    have e : m.sp + UInt64.ofInt (-16) = m.sp - 16 := by rw [show UInt64.ofInt (-16) = -16 by decide, UInt64.sub_eq_add_neg]
    simp only [exec, rz_of (hr), e]
  rw [ex] at h
  refine ⟨fun c K B hA hz => ?_, by rw [h]⟩
  have f1 := hA.fp; have f2 := hA.top; have f3 := hA.geo; have f4 := hA.env.hi; have f5 := Loc.lo; have f6 := hA.low
  have e0 : (m.sp - 16).toNat = m.sp.toNat - 16 := by rw [toNat_sub]; have := m.sp.toNat_lt; simp; omega
  have hsp : m'.sp = m.sp - 16 := by rw [h]
  have hm : m'.mem = write64 m.mem (m.sp - 16) (m.reg r) := by rw [h]
  refine hA.put8 (st := some (m.reg r) :: B.stack) (sl := B.slot) (fun q _ _ => by rw [h]) (by rw [h]; rfl) hm
    (by rw [hsp]; exact Nat.le_refl _) (by omega) (by rw [hsp, List.length_cons]; omega) (by rw [hsp]; omega)
    (fun j w' hj b hb => ?_) (fun i w' hi hw b hb => ?_)
  · rw [hsp, e0] at hb
    cases j with
    | zero =>
      have : b = m.sp - 16 := u64_eq (by omega)
      rw [hm, this, read64_write64]
      simpa using hj
    | succ j =>
      have hj : B.stack[j]? = some (some w') := by simpa using hj
      have hj' := (List.getElem?_eq_some_iff.mp hj).1
      rw [hm, rd_other _ _ (by omega) (by omega) (by omega)]; exact hA.stk j w' hj b (by omega)
  · have : 8 * i + 80 < Loc.L := by unfold nslots at hi; omega
    rw [hm, rd_other _ _ (by omega) (by omega) (by omega)]; exact hA.slots i w' hi hw b hb

theorem str15_seg : Seg [eStr15] (fun m m' => ∀ (c : Ctx) K B, ARep c K B m → c.lo + 16 ≤ m.sp.toNat →
    ARep c K { B with stack := some (m.reg 15) :: B.stack } m') := (strPre_seg (by decide) dec_str15).mono fun _ _ h => h.1
theorem str30_seg : Seg [eStr30] (fun m m' => (∀ (c : Ctx) K B, ARep c K B m → c.lo + 16 ≤ m.sp.toNat →
    ARep c K { B with stack := some (m.reg 30) :: B.stack } m') ∧ m'.reg = m.reg) := strPre_seg (by decide) (by decide)

theorem ldrPost_seg {wd : UInt32} {r : Nat} (hr : r < 31) (hl : ¬ Live r) (hd : decode wd.toNat = some (.ldrPost r 16)) : Seg [wd] (fun m m' => ∀ (c : Ctx) K B w st, ARep c K B m → B.stack = some w :: st →
    ARep c K { B with stack := st } m' ∧ m'.reg r = w) := by
  refine (seg_w hd).mono fun m m' h c K B w st hA hst => ?_
  have ex : exec (.ldrPost r 16) m = { m with pc := m.pc + 4, reg := upd m.reg r (read64 m.mem m.sp), sp := m.sp + 16 } := by
    simp only [exec, A.wz, if_neg (show ¬ r = 31 by omega)]; rfl
  rw [ex] at h
  have h15 : m'.reg r = w := by
    rw [h]; simp only [upd, if_true]; exact hA.stk 0 w (by rw [hst]; rfl) m.sp rfl
  refine ⟨?_, h15⟩
  have D := hA.drop hst (pc := m.pc)
  refine D.same (s' := B.s) (fun q hq => ?_) (by rw [h]) (by rw [h]) (flagsOk_keep rfl rfl (by rw [h]; rfl) D.flags) rfl rfl
  have h1 : q ≠ r := fun h => hl (h ▸ hq)
  rw [h]; simp [upd, h1]

theorem ldr15_seg : Seg [eLdr15] (fun m m' => ∀ (c : Ctx) K B w st, ARep c K B m → B.stack = some w :: st →
    ARep c K { B with stack := st } m' ∧ m'.reg 15 = w) := ldrPost_seg (by decide) (by unfold Live; omega) dec_ldr15
theorem ldr30_seg : Seg [eLdr30] (fun m m' => ∀ (c : Ctx) K B w st, ARep c K B m → B.stack = some w :: st →
    ARep c K { B with stack := st } m' ∧ m'.reg 30 = w) := ldrPost_seg (by decide) (by unfold Live; omega) (by decide)
end

end A64proof
