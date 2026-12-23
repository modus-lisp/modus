import Mvmproof.Proofs.Syscall
import Mvmproof.Proofs.Tls
import Mvmproof.Proofs.MulDiv

/-!
# The float templates that make no box

`FSeg` is `Seg` for code with float instructions: a triple over `ReachesK`, the kernel not
called.  What an ordinary segment does keeps the FP registers (`Seg.toF`).
-/
namespace Mvmproof

/-- The FP registers hold the doubles the spec knows. -/
def FRep (fp : Nat → Option UInt64) (m : X) : Prop := ∀ f w, fp f = some w → (m.xmm (xp f)).lo = w

theorem FRep.lost (m : X) : FRep (fun _ => none) m := fun _ _ h => nomatch h

theorem FRep.same {fp : Nat → Option UInt64} {m m' : X} (h : FRep fp m) (e : m'.xmm = m.xmm) : FRep fp m' :=
  fun f w hf => by rw [e]; exact h f w hf

/-- FP vreg `d` written (xmm0 may be too: it is no vreg's). -/
theorem FRep.set {fp : Nat → Option UInt64} {m m' : X} (h : FRep fp m) {d : Nat} {o : Option UInt64}
    (hd : ∀ w, o = some w → (m'.xmm (xp d)).lo = w) (hq : ∀ q, q ≠ xp d → q ≠ 0 → m'.xmm q = m.xmm q) :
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
    fun _ ⟨⟨r, h⟩, s⟩ => ⟨rfl, r, s.1, h, s.2⟩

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

theorem ARep.fpw (h : ARep c K A m) (fp : Nat → Option UInt64) : ARep c K { A with fp := fp } m :=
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

/-- One instruction on the registers that may read `M`. -/
def rlStep (M : Nat → UInt8) : Instr → (Nat → UInt64) → Option (Nat → UInt64)
  | .load d b i, R => some (upd R d (read64 M (R b + i)))
  | .shImm k d n, R => some (upd R d (k.val (R d) n.toUInt64))
  | .alu .or d s, R => some (upd R d (R d ||| R s))
  | _, _ => none

def rlRun (M : Nat → UInt8) : List Instr → (Nat → UInt64) → Option (Nat → UInt64)
  | [], R => some R
  | i :: is, R => (rlStep M i R).bind (rlRun M is)

theorem rl_run {code : List UInt8} {base : Nat} : ∀ {is : List Instr} {l : List UInt8} {R' : Nat → UInt64} {m : X} {a : Nat}
    {rest : List UInt8}, Dec l is → rlRun m.mem is m.reg = some R' → base ≤ a → code.drop (a - base) = l ++ rest → m.rip = a →
    Reaches code base (fun m' => m'.rip = a + l.length ∧ m'.reg = R' ∧ m'.mem = m.mem) m
  | [], _, _, _, _, _, .nil, hx, _, _, hm => by cases hx; exact .done ⟨hm, rfl, rfl⟩
  | i :: is, l, R', m, a, rest, .cons n hn hf hd, hx, hb, hc', hm => by
    obtain ⟨R1, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
    have ln : (l.take n).length = n := by rw [List.length_take]; omega
    have hc2 : code.drop (a - base) = l.take n ++ (l.drop n ++ rest) := by
      rw [← List.append_assoc, List.take_append_drop]; exact hc'
    have st : (∃ m', Exec (a + n) i m m') ∧ ∀ m', Exec (a + n) i m m' → m'.rip = a + n ∧ m'.reg = R1 ∧ m'.mem = m.mem := by
      cases i <;> simp only [rlStep] at hy <;> first | (cases hy; done) | skip
      case load => cases hy; exact ⟨⟨_, .load⟩, fun m' h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
      case shImm =>
        cases hy
        exact ⟨⟨_, .shImm (zf := false) (sf := false) (cf := false) (of := false)⟩, fun m' h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
      case alu op d s =>
        cases op <;> simp only at hy <;> first | (cases hy; done) | skip
        cases hy
        exact ⟨⟨_, .alu (by decide)⟩, fun m' h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
    refine Reaches.atF hm hb (by rw [hc2]; exact hf _ _) st.1 fun m1 h1 => ?_
    obtain ⟨r1, e1, e2⟩ := st.2 m1 h1
    have := drop_at hb hc2
    rw [ln] at this
    refine (rl_run hd (by rw [e1, e2]; exact hx) (by omega) this r1).mono fun m' ⟨r', h1, h2⟩ => ⟨?_, h1, h2.trans e2⟩
    rw [r', List.length_drop]; omega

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

theorem bits_eval (M : Nat → UInt8) (R : Nat → UInt64) : ∃ R', rlRun M bitsI R = some R' ∧ R' 1 = fbits M (R 0) ∧
    ∀ p, p ≠ 1 → p ≠ 2 → R' p = R p := by
  refine ⟨_, rfl, ?_, fun p h1 h2 => ?_⟩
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

/-! ## The templates -/

/-- `movaps` between vregs. -/
theorem movaps_seg {d s : Nat} (hd : d < 12) (hs : s < 12) : FSeg (movaps d s) (fun m m' =>
    m'.reg = m.reg ∧ m'.mem = m.mem ∧ Fl m' = Fl m ∧ m'.xmm (xp d) = m.xmm (xp s) ∧ ∀ q, q ≠ xp d → m'.xmm q = m.xmm q) := by
  unfold movaps
  split
  · rename_i e; subst e
    exact Seg.nil.toF.mono fun m m' ⟨h, _⟩ => by subst h; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · refine (FSeg.sse (f_movaps hd hs)).mono fun m m' ⟨n, h⟩ => ?_
    subst h
    exact ⟨rfl, rfl, rfl, by simp [FI.exec, X.setX], fun q hq => by simp [FI.exec, X.setX, hq]⟩

theorem fp_seg {o : FpOp} (ho : o.ok) : FSeg (emitFp o) (fun m m' => ∀ c K A A', ARep c K A m → c.room m 40 → FRep A.fp m →
    (∀ v ∈ o.uses, K v = false) → (∀ i : Nat, i < (o.span A.s).2 → c.O ((o.span A.s).1 + i.toUInt64)) →
    stepFp A o = some A' → ARep c (kFp o K) A' m' ∧ FRep A'.fp m') := by
  cases o with
  | mov d s =>
    refine (movaps_seg ho.1 ho.2).mono fun m m' ⟨h1, h2, h3, h4, h5⟩ c K A A' hA _ hF _ _ hst => ?_
    simp only [stepFp, Option.some.injEq] at hst; subst hst
    exact ⟨(hA.same h1 h2 h3).fpw _, hF.set (fun w e => by rw [h4]; exact hF s w e) fun q hq _ => h5 q hq⟩
  | li d w =>
    refine ((seg_movImm (by decide : R16 0) w).toF.seq (.sse (f_movqX ho (.inl rfl)))).mono
      fun m m' ⟨m1, ⟨h1, x1⟩, n, h2⟩ c K A A' hA _ hF _ _ hst => ?_
    simp only [stepFp, Option.some.injEq] at hst; subst hst
    subst h2
    have r1 : m1.reg = upd m.reg 0 w := by rw [h1]
    have a1 := (hA.rax (m' := m1) r1 (by rw [h1]) (by rw [h1]; rfl)).same (m' := (FI.movqX (xp d) 0).exec n m1) rfl rfl rfl
    refine ⟨a1.fpw _, hF.set (fun w' e => ?_) fun q hq _ => ?_⟩
    · cases e; simp [FI.exec, X.setX, r1, upd]
    · simp [FI.exec, X.setX, hq, x1]
  | itof d v =>
    refine ((seg_loadV (v := v) (by decide : R16 0)).toF.seq ((seg_shImm .sar (by decide : R16 0) (n := 1) (by decide)).toF.seq
      (.sse (f_cvt ho.1)))).mono fun m m' ⟨m1, ⟨h1, x1⟩, m2, ⟨h2, x2⟩, n, h3⟩ c K A A' hA _ hF hu _ hst => ?_
    simp only [stepFp, Option.some.injEq] at hst; subst hst
    subst h3
    have va : vget m v = A.s.reg v := hA.regs v ho.2 (hu v (by simp [FpOp.uses]))
    have r2 : m2.reg = upd m.reg 0 (sarW (A.s.reg v) 1) := by rw [h2.1, h1.1, upd_eq, upd_upd, va]; rfl
    refine ⟨(hA.scratch hA.room0 (fun p hp => by show m2.reg p = _; rw [r2, upd_ne hp])
      fun x _ => by show m2.mem x = _; rw [h2.2, h1.2.1]).fpw _, hF.set (fun w' e => ?_) fun q hq _ => ?_⟩
    · cases e; simp [FI.exec, X.setX, r2, upd, untag]
    · simp [FI.exec, X.setX, hq, x2, x1]
  | ar o d a b =>
    refine ((FSeg.sse (f_movaps0 ho.2.2)).seq ((movaps_seg ho.1 ho.2.1).seq (.sse (f_ar o ho.1)))).mono
      fun m m' ⟨m1, ⟨n1, h1⟩, m2, ⟨r2, mm2, f2, d2, q2⟩, n, h3⟩ c K A A' hA _ hF _ _ hst => ?_
    subst h1; subst h3
    simp only [stepFp] at hst
    split at hst <;> cases hst
    rename_i x y hx hy
    have a1 := hA.same (m' := (FI.ar o (xp d) 0).exec n m2) r2 mm2 f2
    refine ⟨a1.fpw _, hF.set (fun w' e => ?_) fun q hq h0 => ?_⟩
    · cases e
      have e1 : (m2.xmm (xp d)).lo = x := by
        have ne : ¬ xp a = 0 := by unfold xp; omega
        rw [d2]; simp only [FI.exec, X.setX, ne, ↓reduceIte]; exact hF a x hx
      have e0 : (m2.xmm 0).lo = y := by
        rw [q2 0 (by unfold xp; omega)]; exact hF b y hy
      simp [FI.exec, X.setX, e1, e0]
    · exact (if_neg hq).trans ((q2 q hq).trans (if_neg h0))
  | cmp le v a b =>
    have hset : ∀ here rest, fetch here ([0x0F, if le then 0x93 else 0x97, 0xC0] ++ rest) =
        some (.sse (.setcc (if le then .ae else .a) 0), 3) := by intro here rest; cases le <;> rfl
    have hzx : ∀ here rest, fetch here ([0x0F, 0xB6, 0xC0] ++ rest) = some (.sse (.movzx8 0 0), 3) := fun _ _ => rfl
    refine ((FSeg.sse (f_ucomi ho.2.2 ho.2.1)).seq ((FSeg.sse hset).seq ((FSeg.sse hzx).seq
      ((seg_shImm .shl (by decide : R16 0) (n := 1) (by decide)).toF.seq (fromRax_seg ho.1).toF)))).mono
      fun m m' ⟨m1, ⟨n1, h1⟩, m2, ⟨n2, h2⟩, m3, ⟨n3, h3⟩, m4, ⟨h4, x4⟩, h5, x5⟩ c K A A' hA _ hF _ _ hst => ?_
    subst h1; subst h2; subst h3
    simp only [stepFp] at hst
    split at hst <;> cases hst
    rename_i x y hx hy
    have ex := hF a x hx
    have ey := hF b y hy
    have q4 : ∀ p, p ≠ 0 → m4.reg p = m.reg p := fun p hp => by
      rw [h4.1, upd_ne hp]; show upd (upd _ _ _) _ _ p = _; rw [upd_ne hp, upd_ne hp]; rfl
    have low : ∀ (t : Bool) (z : UInt64), ((z &&& 0xFFFFFFFFFFFFFF00 ||| if t then 1 else 0) &&& 0xFF) <<< (1 &&& 63) = if t then 2 else 0 := by
      intro t z
      rw [or_and8 _ _ (by cases t <;> decide)]; cases t <;> rfl
    have r0 : m4.reg 0 = if fcmp le x y then 2 else 0 := by
      rw [h4.1, upd_eq]
      refine (low _ _).trans ?_
      congr 2
      cases le
      · show (!(ucomi _ _).2 && !(ucomi _ _).1) = Ieee.lt x y
        rw [ex, ey]; exact ucomi_a x y
      · show (!(ucomi _ _).2) = Ieee.le x y
        rw [ex, ey]; exact ucomi_ae x y
    have hA4 := h5 c _ _ (hA.scratch (m' := m4) hA.room0 q4 fun x _ => by rw [h4.2]; rfl)
    rw [r0] at hA4
    refine ⟨hA4.mono fun v' _ hk => ?_, hF.same (x5.trans x4)⟩
    simpa only [kFp, Bool.or_assoc, Bool.or_self] using hk
  | unbox d v =>
    have hbits : Seg bitsT (fun m m' => m'.reg 1 = fbits m.mem (m.reg 0) ∧ (∀ p, p ≠ 1 → p ≠ 2 → m'.reg p = m.reg p) ∧
        m'.mem = m.mem) := by
      intro code rest base a hb hd m hm
      obtain ⟨R', e, e1, e2⟩ := bits_eval m.mem m.reg
      exact (rl_run bits_dec e hb hd hm).mono fun m' ⟨r, h1, h2⟩ => ⟨r, by rw [h1]; exact e1, fun p h h' => by rw [h1]; exact e2 p h h', h2⟩
    refine ((seg_loadV (v := v) (by decide : R16 0)).toF.seq ((seg_push (by decide : R16 1)).toF.seq ((seg_push (by decide : R16 2)).toF.seq
      (hbits.toF.seq ((FSeg.sse (f_movqX ho.1 (.inr rfl))).seq ((seg_pop (by decide : R16 2) (by decide)).toF.seq
        (seg_pop (by decide : R16 1) (by decide)).toF)))))).mono
      fun m m' ⟨m1, ⟨h1, x1⟩, m2, ⟨h2, x2⟩, m3, ⟨h3, x3⟩, m4, ⟨h4, x4⟩, m5, ⟨n5, h5⟩, m6, ⟨h6, x6⟩, h7, x7⟩ c K A A' hA hz hF hu hO hst => ?_
    simp only [stepFp, Option.some.injEq] at hst; subst hst
    subst h5
    have va : vget m v = A.s.reg v := hA.regs v ho.2 (hu v (by simp [FpOp.uses]))
    have hsp : 16 ≤ (m.reg 4).toNat := by unfold Env.room at hz; omega
    have r1 : m1.reg = upd m.reg 0 (A.s.reg v) := by rw [h1.1, va]
    have r14 : m1.reg 4 = m.reg 4 := by rw [r1, upd_ne (by decide)]
    have r2 : m2.reg = upd m1.reg 4 (m.reg 4 - 8) := by rw [h2, r14]
    have mm2 : m2.mem = write64 m.mem (m.reg 4 - 8) (m.reg 1) := by
      rw [h2]; show write64 m1.mem (m1.reg 4 - 8) (m1.reg 1) = _; rw [r14, h1.2.1, r1, upd_ne (by decide)]
    have r3 : m3.reg = upd m1.reg 4 (m.reg 4 - 8 - 8) := by rw [h3]; show upd m2.reg 4 (m2.reg 4 - 8) = _; rw [r2, upd_eq, upd_upd]
    have mm3 : m3.mem = write64 m2.mem (m.reg 4 - 8 - 8) (m.reg 2) := by
      rw [h3]; show write64 m2.mem (m2.reg 4 - 8) (m2.reg 2) = _
      rw [r2, upd_eq, upd_ne (by decide), r1, upd_ne (by decide)]
    have e8 := sub8_toNat (r := m.reg 4) (by omega)
    have e16 := sub8_toNat (r := m.reg 4 - 8) (by omega)
    have hlt := toNat_lt64 (m.reg 4)
    have r44 : m4.reg 4 = m.reg 4 - 8 - 8 := by rw [h4.2.1 4 (by decide) (by decide), r3, upd_eq]
    have r6 : m6.reg = upd (upd m4.reg 4 (m.reg 4 - 8)) 2 (m.reg 2) := by
      rw [h6]; show upd (upd m4.reg 4 (m4.reg 4 + 8)) 2 (read64 m4.mem (m4.reg 4)) = _
      rw [r44, h4.2.2, mm3, read64_write64, UInt64.sub_add_cancel]
    have mm6 : m6.mem = m3.mem := by rw [h6]; exact h4.2.2
    have r7 : m'.reg = upd (upd m6.reg 4 (m.reg 4)) 1 (m.reg 1) := by
      rw [h7]; show upd (upd m6.reg 4 (m6.reg 4 + 8)) 1 (read64 m6.mem (m6.reg 4)) = _
      have : m6.reg 4 = m.reg 4 - 8 := by rw [r6, upd_ne (by decide), upd_eq]
      rw [this, mm6, mm3, rd_other _ _ (by omega) (by omega) (by omega), mm2, read64_write64, UInt64.sub_add_cancel]
    have oth : ∀ x, Below m 40 x → m3.mem x = m.mem x := fun x hx => by
      unfold Below at hx
      rw [mm3, wr_byte _ _ (by omega) (by omega), mm2, wr_byte _ _ (by omega) (by omega)]
    have rr : ∀ p, p ≠ 0 → m'.reg p = m.reg p := fun p hp => by
      rw [r7]; simp only [upd]
      split
      · rename_i e; rw [e]
      split
      · rename_i e; rw [e]
      rename_i p1 p4
      rw [r6]; simp only [upd, p4, ↓reduceIte]
      split
      · rename_i e; rw [e]
      rename_i p2
      rw [h4.2.1 p p1 p2, r3, upd_ne p4, r1, upd_ne hp]
    have m7 : m'.mem = m3.mem := by rw [h7]; exact mm6
    have p0 : m3.reg 0 = A.s.reg v := by rw [r3, upd_ne (by decide), r1, upd_eq]
    have bits : fbits m3.mem (m3.reg 0) = fbits A.s.mem (A.s.reg v) := by
      rw [p0]
      refine fbits_congr fun i hi => ?_
      have h := hO i hi
      exact (oth _ (hA.sOut hz h.1)).trans (hA.heap _ h.1 h.2)
    have xx : ∀ q, m'.xmm q = if q = xp d then ⟨m4.reg 1, 0⟩ else m.xmm q := fun q => by
      rw [x7, x6]; show (if q = xp d then _ else m4.xmm q : XV) = _; rw [x4, x3, x2, x1]
    refine ⟨(hA.scratch hz rr fun x hx => by rw [m7]; exact oth x hx).fpw _, hF.set (fun w' e => ?_) fun q hq _ => ?_⟩
    · cases e; rw [xx, if_pos rfl]; exact h4.1.trans bits
    · rw [xx, if_neg hq]

end Mvmproof
