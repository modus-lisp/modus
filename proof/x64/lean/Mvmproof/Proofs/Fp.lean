import Mvmproof.Proofs.Syscall
import Mvmproof.Proofs.Tls
import Mvmproof.Proofs.U8
import Mvmproof.Program

/-!
# Segments with float instructions

`FSeg` is `Seg` for code with float instructions: a triple over `ReachesK`, the kernel not
called.  What an ordinary segment does keeps the FP registers (`Seg.toF`).
-/
namespace Mvmproof

/-- An FP register's low 64 bits are what is known: all of a double's, the low half of a single's. -/
def FV.In : FV → UInt64 → Prop
  | .d w, x => x = w
  | .s w, x => x.toUInt32 = w

/-- The FP registers hold what the spec knows. -/
def FRep (fp : Nat → Option FV) (m : X) : Prop := ∀ f w, fp f = some w → w.In (m.xmm (xp f)).lo

theorem FRep.dbl {A : Act} {m : X} (h : FRep A.fp m) {f : Nat} {w : UInt64} (hf : A.dbl f = some w) : (m.xmm (xp f)).lo = w := by
  unfold Act.dbl at hf; split at hf <;> cases hf
  exact h f (.d w) (by assumption)
theorem FRep.sgl {A : Act} {m : X} (h : FRep A.fp m) {f : Nat} {w : UInt32} (hf : A.sgl f = some w) : (m.xmm (xp f)).lo.toUInt32 = w := by
  unfold Act.sgl at hf; split at hf <;> cases hf
  exact h f (.s w) (by assumption)

theorem FRep.lost (m : X) : FRep (fun _ => none) m := fun _ _ h => nomatch h

theorem FRep.same {fp : Nat → Option FV} {m m' : X} (h : FRep fp m) (e : m'.xmm = m.xmm) : FRep fp m' :=
  fun f w hf => by rw [e]; exact h f w hf

/-- FP vreg `d` written (xmm0 may be too: it is no vreg's). -/
theorem FRep.set {fp : Nat → Option FV} {m m' : X} (h : FRep fp m) {d : Nat} {o : Option FV}
    (hd : ∀ w, o = some w → w.In (m'.xmm (xp d)).lo) (hq : ∀ q, q ≠ xp d → q ≠ 0 → m'.xmm q = m.xmm q) :
    FRep (setF fp d o) m' := fun f w hf => by
  unfold setF at hf
  split at hf
  · rename_i e; subst e; exact hd w hf
  · rename_i e
    rw [hq _ (by unfold xp; omega) (by unfold xp; omega)]; exact h f w hf

/-! ## Segments with float instructions -/

def FSeg (c : List UInt8) (R : X → X → Prop) : Prop :=
  ∀ (κ : Nat → Ans) (code rest : List UInt8) (base a : Nat), base ≤ a → code.drop (a - base) = c ++ rest →
    ∀ (m : X) (l : List KEv), m.rip = a →
      ReachesK κ code base (fun m' l' => l' = l ∧ m'.rip = a + c.length ∧ m'.fs = m.fs ∧ R m m') m l

theorem FSeg.mono {c : List UInt8} {R R' : X → X → Prop} (h : FSeg c R) (hr : ∀ m m', R m m' → R' m m') : FSeg c R' :=
  fun κ code rest base a hb hd m l hm => (h κ code rest base a hb hd m l hm).mono
    fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, hr _ _ h4⟩

theorem Seg.toF {c : List UInt8} {R : X → X → Prop} (h : Seg c R) : FSeg c (fun m m' => R m m' ∧ m'.xmm = m.xmm) :=
  fun _ code rest base a hb hd m _ hm => (h code rest base a hb hd m hm).keepX.monoK
    fun _ ⟨⟨r, h⟩, s⟩ => ⟨rfl, r, s.1, h, s.2.1⟩

theorem FSeg.seq {c1 c2 : List UInt8} {R1 R2 : X → X → Prop} (h1 : FSeg c1 R1) (h2 : FSeg c2 R2) :
    FSeg (c1 ++ c2) (fun m m'' => ∃ m', R1 m m' ∧ R2 m' m'') := by
  intro κ code rest base a hb hd m l hm
  rw [List.append_assoc] at hd
  refine (h1 κ code _ base a hb hd m l hm).trans ?_
  rintro m' l' ⟨rfl, hr', hf, hR1⟩
  refine (h2 κ code rest base (a + c1.length) (by omega) (drop_at hb hd) m' _ hr').mono ?_
  rintro m'' l'' ⟨el, hr'', hf', hR2⟩
  exact ⟨el, by rw [hr'', List.length_append, Nat.add_assoc], hf'.trans hf, m', hR1, hR2⟩

theorem FI.rip_eq (next : Nat) (i : FI) (m : X) : (i.exec next m).rip = next := by cases i <;> rfl

theorem FSeg.sse {c : List UInt8} {i : FI} (hd : ∀ here rest, fetch here (c ++ rest) = some (.sse i, c.length)) :
    FSeg c (fun m m' => ∃ n, m' = i.exec n m) := by
  intro κ code rest base a hb hdrop m l hm
  subst hm
  exact .sse (i := i) (len := c.length) ⟨hb, by rw [hdrop]; exact hd _ rest⟩
    (.done ⟨rfl, FI.rip_eq _ _ _, FI.fs_eq _ _ _, _, rfl⟩)

theorem FSeg.at {c : List UInt8} {R : X → X → Prop} (h : FSeg c R) {κ : Nat → Ans} {code : List UInt8} {base a b : Nat}
    (hh : HasAt code base a c b) {m : X} {l : List KEv} (hm : m.rip = a) :
    ReachesK κ code base (fun m' l' => l' = l ∧ m'.rip = b ∧ m'.fs = m.fs ∧ R m m') m l := by
  obtain ⟨hb, rfl, rest, hd⟩ := hh
  exact h κ code rest base a hb hd m l hm

/-! ## Decoding -/

/-- All of an FP register's numbers. -/
macro "xregs " h:ident : tactic => `(tactic| (
  have : _ = 0 ∨ _ = 1 ∨ _ = 2 ∨ _ = 3 ∨ _ = 4 ∨ _ = 5 ∨ _ = 6 ∨ _ = 7 ∨ _ = 8 ∨ _ = 9 ∨ _ = 10 ∨ _ = 11 :=
    (show ∀ x : Nat, x < 12 → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11
      by intro x hx; omega) _ $h
  rcases this with e | e | e | e | e | e | e | e | e | e | e | e <;> subst e))

theorem f_movaps {d s : Nat} (hd : d < 12) (hs : s < 12) (here : Nat) (rest : List UInt8) :
    fetch here (eSse [] false 0x28 (xp d) (xp s) ++ rest) = some (.sse (.movaps (xp d) (xp s)), (eSse [] false 0x28 (xp d) (xp s)).length) := by
  xregs hd <;> xregs hs <;> rfl
theorem f_movaps0 {s : Nat} (hs : s < 12) (here : Nat) (rest : List UInt8) :
    fetch here (eSse [] false 0x28 0 (xp s) ++ rest) = some (.sse (.movaps 0 (xp s)), (eSse [] false 0x28 0 (xp s)).length) := by
  xregs hs <;> rfl
theorem f_movqX {d r : Nat} (hd : d < 12) (hr : r = 0 ∨ r = 1) (here : Nat) (rest : List UInt8) :
    fetch here (eSse [0x66] true 0x6E (xp d) r ++ rest) = some (.sse (.movqX (xp d) r), (eSse [0x66] true 0x6E (xp d) r).length) := by
  xregs hd <;> rcases hr with rfl | rfl <;> rfl
theorem f_ar (o : FAr) {d : Nat} (hd : d < 12) (here : Nat) (rest : List UInt8) :
    fetch here (eSse [0xF2] false o.opc (xp d) 0 ++ rest) = some (.sse (.ar o (xp d) 0), (eSse [0xF2] false o.opc (xp d) 0).length) := by
  cases o <;> xregs hd <;> rfl
theorem f_cvt {d : Nat} (hd : d < 12) (here : Nat) (rest : List UInt8) :
    fetch here (eSse [0xF2] true 0x2A (xp d) 0 ++ rest) = some (.sse (.cvtsi2sd (xp d) 0), (eSse [0xF2] true 0x2A (xp d) 0).length) := by
  xregs hd <;> rfl
theorem f_ucomi {a b : Nat} (ha : a < 12) (hb : b < 12) (here : Nat) (rest : List UInt8) :
    fetch here (eSse [0x66] false 0x2E (xp a) (xp b) ++ rest) = some (.sse (.ucomisd (xp a) (xp b)), (eSse [0x66] false 0x2E (xp a) (xp b)).length) := by
  xregs ha <;> xregs hb <;> rfl

/-! ## The activation -/

section
variable {c : Ctx} {K : Nat → Bool} {A : Act} {m m' : X}

theorem ARep.fpw (h : ARep c K A m) (fp : Nat → Option FV) : ARep c K { A with fp := fp } m :=
  ⟨h.regs, h.flags, h.bp, h.geo, h.low, h.top, h.hi, h.heap, h.stk, h.slots, h.rbx, h.up, h.args, h.cenv, h.hw⟩

/-- RAX, the flags and at most `n` bytes below RSP changed. -/
theorem ARep.scratch (h : ARep c K A m) {n : Nat} (hz : c.room m n) (hr : ∀ p, p ≠ 0 → m'.reg p = m.reg p)
    (hm : ∀ x, Below m n x → m'.mem x = m.mem x) :
    ARep c (fun v => K v || v == 16) { A with s := A.s.clobber } m' :=
  h.io hz (an := ⟨0, fun _ => none⟩) (w := A.w) (fp := A.fp) (fun _ h => absurd rfl h) (fun p h0 _ => hr p h0) hm
    (fun hk => by
      rw [hr 6 (by decide), ← vget_phys (m := m) (show phys 0 = some 6 from rfl)]
      exact h.regs 0 (by decide) (by simpa using hk))
    (fun hk => by simp at hk) fun v _ h16 hk => ⟨by simpa [h16] using hk, rfl⟩

theorem ARep.room0 (h : ARep c K A m) : c.room m 0 := h.low

/-- RAX goes to Vd. -/
theorem fromRax_seg {d : Nat} (hd : okReg d) : Seg (fromRax d) (fun m m' => ∀ c K A, ARep c K A m →
    ARep c (fun v => (K v || v == 16) && v != d) (A.set d (m.reg 0)) m') := by
  unfold fromRax
  cases hp : phys d with
  | some p =>
    have hdp : dest d = p := by simp [dest, hp]
    rw [hdp, show storeScratch d = [] by simp [storeScratch, phys_some_not_spilled hp], List.append_nil]
    have k1 : ∀ K : Nat → Bool, ∀ v, okReg v → ((K v || v == 16) && v != d) = false → (K v && v != d) = false := by
      intro K v _ h; revert h; cases K v <;> simp
    split
    · rename_i e0
      refine Seg.nil.mono fun m m' h c K A hA => ?_
      subst h
      exact (hA.setReg hp (w := m'.reg 0) (by rw [e0]; exact (upd_self _ _).symm) rfl rfl).mono (k1 K)
    · refine (seg_movRR (phys_lt hp) (by decide : R16 0)).mono fun m m' h c K A hA => ?_
      exact (hA.setReg hp ((congrArg X.reg h).trans rfl) ((congrArg X.mem h).trans rfl) ((congrArg Fl h).trans rfl)).mono (k1 K)
  | none =>
    have hs := phys_none hd hp
    rw [show dest d = 0 by simp [dest, hp], show storeScratch d = storeV d 0 by simp [storeScratch, hs]]
    exact (seg_storeScratch_spilled hd hp).mono fun m m' h c K A hA => hA.spill hs (upd_self _ _).symm rfl rfl h

end

/-! ## Compares -/

/-- A byte set in a register, zero-extended. -/
theorem or_and8 (z t : UInt64) (h : t.toNat < 2) : (z &&& 0xFFFFFFFFFFFFFF00 ||| t) &&& 0xFF = t := by
  apply UInt64.toBitVec_inj.mp
  have ht : t.toBitVec &&& 0xFF = t.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    show (t &&& 0xFF).toNat = t.toNat
    rw [UInt64.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (Nat.mod_eq_of_lt (by omega))
  show (z.toBitVec &&& 0xFFFFFFFFFFFFFF00 ||| t.toBitVec) &&& 0xFF = t.toBitVec
  rw [BitVec.and_or_distrib_right, ht, BitVec.and_assoc]
  simp

theorem ucomi_a (x y : UInt64) : (!(ucomi y x).2 && !(ucomi y x).1) = Ieee.lt x y := by
  unfold ucomi Ieee.lt
  cases Ieee.isNaN y <;> cases Ieee.isNaN x <;> simp
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, beq_eq_false_iff_ne]; omega

theorem ucomi_ae (x y : UInt64) : (!(ucomi y x).2) = Ieee.le x y := by
  unfold ucomi Ieee.le
  cases Ieee.isNaN y <;> cases Ieee.isNaN x <;> simp
  rw [Bool.eq_iff_iff]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega

/-! ## A box's bits -/

/-- One instruction on the registers and the memory. -/
def rlStep : Instr → (Nat → UInt64) × (Nat → UInt8) → Option ((Nat → UInt64) × (Nat → UInt8))
  | .load d b i, s => some (upd s.1 d (read64 s.2 (s.1 b + i)), s.2)
  | .store b i r, s => some (s.1, write64 s.2 (s.1 b + i) (s.1 r))
  | .movRR d r, s => some (upd s.1 d (s.1 r), s.2)
  | .movImm d i, s => some (upd s.1 d i, s.2)
  | .shImm k d n, s => some (upd s.1 d (k.val (s.1 d) n.toUInt64), s.2)
  | .alu .or d r, s => some (upd s.1 d (s.1 d ||| s.1 r), s.2)
  | .alu .add d r, s => some (upd s.1 d (s.1 d + s.1 r), s.2)
  | .aluImm .add d i, s => some (upd s.1 d (s.1 d + i), s.2)
  | .lea d b i, s => some (upd s.1 d (s.1 b + i), s.2)
  | .push r, s => some (upd s.1 4 (s.1 4 - 8), write64 s.2 (s.1 4 - 8) (s.1 r))
  | .pop r, s => if r ≠ 4 then some (upd (upd s.1 4 (s.1 4 + 8)) r (read64 s.2 (s.1 4)), s.2) else none
  | _, _ => none

def rlRun : List Instr → (Nat → UInt64) × (Nat → UInt8) → Option ((Nat → UInt64) × (Nat → UInt8))
  | [], s => some s
  | i :: is, s => (rlStep i s).bind (rlRun is)

theorem rl_run {code : List UInt8} {base : Nat} : ∀ {is : List Instr} {l : List UInt8} {s' : (Nat → UInt64) × (Nat → UInt8)} {m : X} {a : Nat}
    {rest : List UInt8}, Dec l is → rlRun is (m.reg, m.mem) = some s' → base ≤ a → code.drop (a - base) = l ++ rest → m.rip = a →
    Reaches code base (fun m' => m'.rip = a + l.length ∧ m'.reg = s'.1 ∧ m'.mem = s'.2) m
  | [], _, _, _, _, _, .nil, hx, _, _, hm => by cases hx; exact .done ⟨hm, rfl, rfl⟩
  | i :: is, l, s', m, a, rest, .cons n hn hf hd, hx, hb, hc', hm => by
    obtain ⟨s1, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
    have ln : (l.take n).length = n := by rw [List.length_take]; omega
    have hc2 : code.drop (a - base) = l.take n ++ (l.drop n ++ rest) := by
      rw [← List.append_assoc, List.take_append_drop]; exact hc'
    have st : (∃ m', Exec (a + n) i m m') ∧ ∀ m', Exec (a + n) i m m' → m'.rip = a + n ∧ m'.reg = s1.1 ∧ m'.mem = s1.2 := by
      cases i <;> simp only [rlStep] at hy <;> first | (cases hy; done) | skip
      case load => cases hy; exact ⟨⟨_, .load⟩, fun m' h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
      case store => cases hy; exact ⟨⟨_, .store⟩, fun m' h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
      case movRR => cases hy; exact ⟨⟨_, .movRR⟩, fun m' h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
      case movImm => cases hy; exact ⟨⟨_, .movImm⟩, fun m' h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
      case lea => cases hy; exact ⟨⟨_, .lea⟩, fun m' h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
      case push => cases hy; exact ⟨⟨_, .push⟩, fun m' h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
      case pop r =>
        split at hy <;> cases hy
        rename_i h4
        exact ⟨⟨_, .pop h4⟩, fun m' h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
      case shImm =>
        cases hy
        exact ⟨⟨_, .shImm (zf := false) (sf := false) (cf := false) (of := false)⟩, fun m' h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
      case alu op d s =>
        cases op <;> simp only at hy <;> first
          | (cases hy; done)
          | (cases hy; exact ⟨⟨_, .alu (by decide)⟩, fun m' h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩)
      case aluImm op d i =>
        cases op <;> simp only at hy <;> first | (cases hy; done) | skip
        cases hy
        exact ⟨⟨_, .aluImm (by decide)⟩, fun m' h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
    refine Reaches.atF hm hb (by rw [hc2]; exact hf _ _) st.1 fun m1 h1 => ?_
    obtain ⟨r1, e1, e2⟩ := st.2 m1 h1
    have := drop_at hb hc2
    rw [ln] at this
    refine (rl_run hd (by rw [e1, e2]; exact hx) (by omega) this r1).mono fun m' ⟨r', h⟩ => ⟨?_, h⟩
    rw [r', List.length_drop]; omega

/-- A line that always runs, and what is true of its ends. -/
theorem rl_seg {l : List UInt8} {is : List Instr} (hd : Dec l is) {Q : (Nat → UInt64) × (Nat → UInt8) → (Nat → UInt64) × (Nat → UInt8) → Prop}
    (h : ∀ s, ∃ s', rlRun is s = some s' ∧ Q s s') : Seg l (fun m m' => Q (m.reg, m.mem) (m'.reg, m'.mem)) := by
  intro code rest base a hb hdr m hm
  obtain ⟨s', e, q⟩ := h (m.reg, m.mem)
  exact (rl_run hd e hb hdr hm).mono fun m' ⟨r, h1, h2⟩ => ⟨r, by show Q _ (m'.reg, m'.mem); rw [h1, h2]; exact q⟩

def bitsI : List Instr := [.load 1 0 (sx8 0x07), .shImm .sar 1 1, .shImm .shl 1 48,
  .load 2 0 (sx8 0x0F), .shImm .sar 2 1, .shImm .shl 2 48, .shImm .shr 2 16, .alu .or 1 2,
  .load 2 0 (sx8 0x17), .shImm .sar 2 1, .shImm .shl 2 48, .shImm .shr 2 32, .alu .or 1 2,
  .load 2 0 (sx8 0x1F), .shImm .sar 2 1, .shImm .shl 2 48, .shImm .shr 2 48, .alu .or 1 2]
theorem bits_dec : Dec bitsT bitsI := by dec

theorem and16 (s : UInt64) : (s &&& 0xFFFF).toNat = s.toNat % 65536 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 16

theorem ch0 (s : UInt64) : s <<< (48 &&& 63) = (s &&& 0xFFFF) <<< 48 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftLeft, and16, Nat.shiftLeft_eq, UInt64.reduceToNat, UInt64.reduceAnd, Nat.reduceMod, Nat.reducePow]; omega
theorem ch1 (s : UInt64) : s <<< (48 &&& 63) >>> (16 &&& 63) = (s &&& 0xFFFF) <<< 32 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, and16, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, UInt64.reduceAnd, Nat.reduceMod, Nat.reducePow]; omega
theorem ch2 (s : UInt64) : s <<< (48 &&& 63) >>> (32 &&& 63) = (s &&& 0xFFFF) <<< 16 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, and16, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, UInt64.reduceAnd, Nat.reduceMod, Nat.reducePow]; omega
theorem ch3 (s : UInt64) : s <<< (48 &&& 63) >>> (48 &&& 63) = s &&& 0xFFFF := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, and16, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, UInt64.reduceAnd, Nat.reduceMod, Nat.reducePow]; omega

theorem bits_seg : Seg bitsT (fun m m' => m'.reg 1 = fbits m.mem (m.reg 0) ∧ (∀ p, p ≠ 1 → p ≠ 2 → m'.reg p = m.reg p) ∧
    m'.mem = m.mem) := by
  refine (rl_seg bits_dec (Q := fun s s' => s'.1 1 = fbits s.2 (s.1 0) ∧ (∀ p, p ≠ 1 → p ≠ 2 → s'.1 p = s.1 p) ∧ s'.2 = s.2)
    fun ⟨R, M⟩ => ⟨_, rfl, ?_, fun p h1 h2 => ?_, rfl⟩).mono fun _ _ h => h
  · show ((sarW (read64 M (R 0 + 7)) 1 <<< (48 &&& 63) ||| sarW (read64 M (R 0 + 15)) 1 <<< (48 &&& 63) >>> (16 &&& 63)) |||
      sarW (read64 M (R 0 + 23)) 1 <<< (48 &&& 63) >>> (32 &&& 63)) ||| sarW (read64 M (R 0 + 31)) 1 <<< (48 &&& 63) >>> (48 &&& 63) = _
    rw [ch0, ch1, ch2, ch3]; rfl
  · simp only [upd, h1, h2, ↓reduceIte]

/-- The box's bytes are the same in two memories. -/
theorem fbits_congr {M M' : Nat → UInt8} {p : UInt64} (h : ∀ i : Nat, i < 32 → M (p + 7 + i.toUInt64).toNat = M' (p + 7 + i.toUInt64).toNat) :
    fbits M p = fbits M' p := by
  have tn : ∀ n : Nat, n < 32 → n.toUInt64.toNat = n := fun n hn => by
    show (UInt64.ofNat n).toNat = n
    rw [UInt64.toNat_ofNat']; omega
  have k : ∀ (j : Nat) (q : UInt64), j + 8 ≤ 32 → q = p + 7 + j.toUInt64 → chunk M q = chunk M' q := by
    intro j q hj e
    unfold chunk
    rw [read64_agree fun i hi => ?_]
    subst e
    have := h (j + i) (by omega)
    rwa [show p + 7 + (j + i).toUInt64 = p + 7 + j.toUInt64 + i.toUInt64 by
      rw [UInt64.add_assoc (p + 7)]; congr 1
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, tn j (by omega), tn i (by omega), tn (j + i) (by omega)]; omega] at this
  unfold fbits
  rw [k 0 _ (by omega) (UInt64.add_zero _).symm, k 8 _ (by omega) (by rw [UInt64.add_assoc]; rfl),
    k 16 _ (by omega) (by rw [UInt64.add_assoc]; rfl), k 24 _ (by omega) (by rw [UInt64.add_assoc]; rfl)]

end Mvmproof
