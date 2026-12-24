import A64proof.Proofs.ExtBase
import A64proof.Proofs.FpWords
import A64proof.Proofs.Cache
import A64proof.Proofs.Heap
import Mvmproof.Proofs.Fp

/-!
# The float templates

`emitFp_impl`: the words of each operation of `Fp.lean` do what `stepFpA` says.  `FpOk`: a V register holds what the spec
knows its FP vreg to hold.  Last, where ARM's arithmetic is x86's (`arA_eq`, `toIntA_eq`).
-/
namespace A64proof
open Mvmproof

/-- The FP vregs, in the low halves of their V registers. -/
def FpOk (fp : Nat → Option UInt64) (q : Nat → XV) : Prop := ∀ f x, f < 12 → fp f = some x → (q (vf f)).lo = x

theorem FpOk.none {q : Nat → XV} : FpOk (fun _ => .none) q := fun _ _ _ h => nomatch h

theorem vf_inj {f g : Nat} (h : vf f = vf g) (hf : f < 12) (hg : g < 12) : f = g := by
  unfold vf at h; split at h <;> split at h <;> omega

theorem FpOk.set {fp : Nat → Option UInt64} {q q' : Nat → XV} {d : Nat} {o : Option UInt64} (h : FpOk fp q) (hd : d < 12)
    (h1 : ∀ x, o = some x → (q' (vf d)).lo = x) (h2 : ∀ r, r ≠ vf d → q' r = q r) : FpOk (setF fp d o) q' := fun f x hf hx => by
  unfold setF at hx
  by_cases e : f = d
  · subst e; rw [if_pos rfl] at hx; exact h1 x hx
  · rw [if_neg e] at hx; rw [h2 _ fun h' => e (vf_inj h' hf hd)]; exact h f x hf hx

/-! ## The bits of a box -/

theorem shl48_sar (x : UInt64) : (x >>> 1) <<< 48 = sarW x 1 <<< (48 &&& 63) := by
  apply UInt64.toBitVec_inj.mp
  show (x.toBitVec >>> 1) <<< 48 = (x.toBitVec.sshiftRight 1) <<< 48
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight]
  by_cases h : i < 48
  · simp [h]
  · have h1 : 1 + (i - 48) < 64 := by omega
    have h2 : ¬ 64 ≤ i - 48 := by omega
    simp [h, h1, h2]

theorem fbits_eq (M : Nat → UInt8) (p : UInt64) :
    ((((read64 M (p + 7) >>> 1) <<< 48 ||| (read64 M (p + 15) >>> 1) <<< 48 >>> 16) ||| (read64 M (p + 23) >>> 1) <<< 48 >>> 32) |||
      (read64 M (p + 31) >>> 1) <<< 48 >>> 48) = fbits M p := by
  simp only [shl48_sar]
  rw [show (16 : UInt64) = 16 &&& 63 from rfl, show (32 : UInt64) = 32 &&& 63 from rfl]
  rw [ch0, ch1, ch2]
  rw [show ∀ s : UInt64, s <<< (48 &&& 63) >>> 48 = s <<< (48 &&& 63) >>> (48 &&& 63) from fun _ => rfl, ch3]
  rfl

variable [Loc]

/-- Nothing but x9, x10. -/
def Only (m m' : A) : Prop := (∀ r, r ≠ 9 → r ≠ 10 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp

theorem seg_first {p : Nat} (hp : p < 31) : Seg [eLdur 3 9 p 7, eLsr 9 9 1, eLsl 9 9 48] (fun m m' =>
    m'.reg 9 = (read64 m.mem (m.reg p + 7) >>> 1) <<< 48 ∧ Only m m') := by
  refine (seg_cons (dec_ldur (by decide) (by decide) (by omega) (by decide)) <|
    seg_cons (dec_lsr (by decide) (by decide) (by decide)) <| seg_w (dec_lsl (by decide) (by decide) (by decide) (by decide))).mono fun m m' h => ?_
  rw [ex_ldur (by decide) hp, ex_lsr (by decide), ex_lsl (by decide)] at h; subst h
  refine ⟨?_, fun r h9 _ => by simp [A.put, upd, h9], rfl, rfl⟩
  simp only [A.put, A.rz, upd, if_true, if_neg (show ¬ (9 : Nat) = 31 by decide)]
  rw [show (2 ^ 3 : Nat) = 8 from rfl, readZ_8]; rfl

theorem seg_next {p o k : Nat} {w : UInt64} (hp : p < 31) (ho : o < 512) (ho' : UInt64.ofInt (sext o 9) = w) (hk : k < 64) :
    Seg [eLdur 3 10 p o, eLsr 10 10 1, eLsl 10 10 48, eLsr 10 10 k, eOrrReg 9 9 10] (fun m m' =>
    m'.reg 9 = m.reg 9 ||| (read64 m.mem (m.reg p + w) >>> 1) <<< 48 >>> k.toUInt64 ∧ Only m m') := by
  refine (seg_cons (dec_ldur (by decide) (by decide) (by omega) ho) <|
    seg_cons (dec_lsr (by decide) (by decide) (by decide)) <| seg_cons (dec_lsl (by decide) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_lsr (by decide) (by decide) hk) <| seg_w (dec_orrReg (by decide) (by decide) (by decide))).mono fun m m' h => ?_
  rw [ex_ldur (by decide) hp, ex_lsr (by decide), ex_lsl (by decide), ex_lsr (by decide), ex_orrR (by decide), ho'] at h; subst h
  refine ⟨?_, fun r h9 h10 => by simp [A.put, upd, h9, h10], rfl, rfl⟩
  simp only [A.put, A.rz, upd, if_true, if_neg (show ¬ (9 : Nat) = 31 by decide), if_neg (show ¬ (10 : Nat) = 31 by decide), if_neg (show ¬ (9 : Nat) = 10 by decide)]
  rw [show (2 ^ 3 : Nat) = 8 from rfl, readZ_8]; rfl

theorem seg_bits {p : Nat} (hp : p < 31) (h9 : p ≠ 9) (h10 : p ≠ 10) : Seg (bitsT p) (fun m m' =>
    m'.reg 9 = fbits m.mem (m.reg p) ∧ Only m m') := by
  unfold bitsT
  refine (((seg_first hp).seq (seg_next (w := 15) (k := 16) hp (by decide) (by decide) (by decide))).seq
    (seg_next (w := 23) (k := 32) hp (by decide) (by decide) (by decide))).seq (seg_next (w := 31) (k := 48) hp (by decide) (by decide) (by decide)) |>.mono ?_
  rintro m m4 ⟨m3, ⟨m2, ⟨m1, ⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩, c1, c2, c3, c4⟩, d1, d2, d3, d4⟩
  refine ⟨?_, fun r h h' => ?_, by rw [d3, c3, b3, a3], by rw [d4, c4, b4, a4]⟩
  · rw [d1, c1, b1, a1, c2 p h9 h10, b2 p h9 h10, a2 p h9 h10, c3, b3, a3, ← fbits_eq]; rfl
  · rw [d2 r h h', c2 r h h', b2 r h h', a2 r h h']

section
variable {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A}

/-- What an operation's words do. -/
def FpI (o : FpOp) (m m' : A) : Prop := ∀ (c : Ctx) (K : Nat → Bool) (B B' : Act), ARep c K B m → FpOk B.fp m.q → (∀ v ∈ o.uses, K v = false) →
  (∀ p ∈ o.reads B.s, ∀ i : Nat, i < 32 → c.O (p + 7 + i.toUInt64)) → stepFpA B o = some B' → ARep c (kFp o K) B' m' ∧ FpOk B'.fp m'.q

/-- A vreg in its register or x16. -/
def Got (v : Nat) (m m' : A) : Prop := m'.reg (ensureSrc v 16).2 = vget m v ∧ (∀ r, r ≠ 16 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp
theorem seg_got {v : Nat} (hv : okReg v) : Seg (ensureSrc v 16).1 (Got v) := (seg_ensure hv (Or.inl rfl)).mono fun _ _ ⟨a, b, c, d, _⟩ => ⟨a, b, c, d⟩

theorem got_ne (v : Nat) : (ensureSrc v 16).2 < 31 ∧ (ensureSrc v 16).2 ≠ 9 ∧ (ensureSrc v 16).2 ≠ 10 := by
  rcases ensure_reg v 16 with h | h
  · rw [h]; decide
  · have := phys_live h; unfold Live at this; omega

/-- A double computed: only scratch registers and Vd's change. -/
def WrF (d : Nat) (w : UInt64) (m m' : A) : Prop :=
  (∀ r, Live r → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ (m'.q (vf d)).lo = w ∧ ∀ r, r ≠ vf d → r ≠ 0 → m'.q r = m.q r

theorem vf0 (f : Nat) : vf f ≠ 0 := by unfold vf; split <;> omega

theorem ARep.wrf (h : ARep c K B m) (hq : FpOk B.fp m.q) {d : Nat} {w : UInt64} (hd : d < 12) (hW : WrF d w m m') :
    ARep c K { B with s := B.s.clobber, fp := setF B.fp d (some w) } m' ∧ FpOk (setF B.fp d (some w)) m'.q := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hW
  refine ⟨(h.same (s' := B.s.clobber) a1 a2 a3 (flagsOk_none _ rfl rfl) rfl rfl).fpv _, fun f x hf hx => ?_⟩
  unfold setF at hx
  by_cases e : f = d
  · subst e; rw [if_pos rfl] at hx; cases hx; exact a4
  · rw [if_neg e] at hx; rw [a5 _ (fun h' => e (vf_inj h' hf hd)) (vf0 f)]; exact hq f x hf hx

/-- An integer computed: Vd gets it. -/
theorem ARep.wrg (h : ARep c K B m) (hq : FpOk B.fp m.q) {d : Nat} {w : UInt64} (hd : okReg d) (hW : WrH d w m m')
    (h5 : ∀ r, r ≠ 0 → m'.q r = m.q r) : ARep c (kill K d) { B with s := (B.s.set d w).clobber } m' ∧ FpOk B.fp m'.q :=
  ⟨h.wrh hd hW (flagsOk_none _ rfl rfl) rfl rfl, fun f x hf hx => by rw [h5 _ (vf0 f)]; exact hq f x hf hx⟩

/-- `x9 * 2` to Vd. -/
theorem seg_fix {d : Nat} (hd : okReg d) : Seg ([eLsl (dregS 16 d) 9 1] ++ stored 16 d) (fun m m' => ∀ m0 : A,
    (∀ q, ¬ free q → m.reg q = m0.reg q) → m.mem = m0.mem → m.sp = m0.sp → WrH d (fix (m.reg 9)) m0 m') := by
  have hl := dregS_lt (Or.inl rfl) d
  refine ((seg_w (dec_lsl (d := dregS 16 d) (n := 9) (k := 1) (by omega) (by decide) (by decide) (by decide))).seq (seg_stored (Or.inl rfl) hd)).mono
    fun m m' ⟨m1, e, h⟩ m0 h1 h2 h3 => ?_
  rw [ex_lsl hl] at e; subst e
  exact (h m0 _ (by simp only [A.put, A.rz, upd, if_true, if_neg (show ¬ (9 : Nat) = 31 by decide)]; rfl)
    (fun q hq hne => by simp only [A.put, upd, if_neg hne]; exact h1 q hq) h2 h3).1

theorem live_free {r : Nat} (h : Live r) : r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 16 ∧ r ≠ 17 := by unfold Live at h; omega
theorem nfree {r : Nat} (h : ¬ free r) : r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 16 ∧ r ≠ 17 := by unfold free at h; omega

/-! ## Each -/

theorem fp_mov {d s : Nat} (hd : d < 12) (hs : s < 12) : SegF (emitFp (.mov d s)) (FpI (.mov d s)) := by
  unfold emitFp; dsimp only
  split
  · rename_i e; subst e
    refine seg_nil.toF.mono fun m m' ⟨e, _⟩ c K B B' hA hq _ _ hst => ?_
    subst e; cases hst
    have : setF B.fp d (B.fp d) = B.fp := by funext f; unfold setF; split <;> simp_all
    rw [this]; exact ⟨hA, hq⟩
  · refine (segF_w (f_orrV d hd s hs)).mono fun m m' e c K B B' hA hq _ _ hst => ?_
    subst e; cases hst
    refine ⟨(hA.fpv _).pcq _ _, hq.set hd (fun x hx => ?_) fun r hr => ?_⟩
    · show (if vf d = vf d then _ else _ : XV).lo = x
      rw [if_pos rfl]; show (m.q (vf s)).lo ||| (m.q (vf s)).lo = x
      rw [UInt64.or_self]; exact hq s x hs hx
    · show (if r = vf d then _ else _ : XV) = _
      rw [if_neg hr]

theorem setV_at {m : A} {d : Nat} {v : XV} : (m.setV d v).q d = v := by simp [A.setV]
theorem setV_ne {m : A} {d r : Nat} {v : XV} (h : r ≠ d) : (m.setV d v).q r = m.q r := by simp [A.setV, h]

theorem fp_li {d : Nat} {w : UInt64} (hd : d < 12) : SegF (emitFp (.li d w)) (FpI (.li d w)) := by
  refine ((seg_loadImm (rd := 9) (by decide) w.toNat_lt).toF.seq (segF_w (f_movDX d hd))).mono
    fun m m' ⟨m1, ⟨⟨a1, a2, a3, a4⟩, aq⟩, e⟩ c K B B' hA hq _ _ hst => ?_
  subst e; cases hst
  refine hA.wrf hq hd ⟨fun r hr => by show m1.reg r = _; rw [a1]; simp only [upd, if_neg (live_free hr).1], a3, a2, ?_, fun r hr _ => (setV_ne hr).trans (by rw [aq])⟩
  show ((m1.setV (vf d) _).q (vf d)).lo = w
  rw [setV_at]; show m1.rz 9 = w; show m1.reg 9 = w; rw [a1]; simp [upd]

theorem fp_itof {d v : Nat} (hd : d < 12) (hv : okReg v) : SegF (emitFp (.itof d v)) (FpI (.itof d v)) := by
  have hl := got_ne v
  refine (((seg_got hv).seq (seg_w (dec_asr (d := 9) (k := 1) (by decide) (by omega) (by decide)))).toF.seq (segF_w (f_scvtf d hd))).mono
    fun m m' ⟨m2, ⟨⟨m1, ⟨a1, a2, a3, a4⟩, e⟩, aq⟩, e'⟩ c K B B' hA hq hu _ hst => ?_
  rw [ex_asr (by decide)] at e
  subst e'; cases hst
  have hr := hA.regs v hv (hu v (by simp [FpOp.uses]))
  refine hA.wrf hq hd ⟨fun r hr => ?_, by subst e; exact a4, by subst e; exact a3, ?_, fun r hr _ => (setV_ne hr).trans (by rw [aq])⟩
  · have := live_free hr
    show m2.reg r = _; subst e; simp only [A.put, upd, if_neg this.1]; exact a2 r this.2.2.1
  · show ((m2.setV (vf d) _).q (vf d)).lo = _
    rw [setV_at]; show Ieee.ofInt (ival (m2.reg 9)) = _
    subst e; simp only [A.put, upd, if_true, A.rz, if_neg (show ¬ (ensureSrc v 16).2 = 31 by omega)]
    rw [a1, hr]; rfl

theorem fp_ar {o : FAr} {d a b : Nat} (hd : d < 12) (ha : a < 12) (hb : b < 12) : SegF (emitFp (.ar o d a b)) (FpI (.ar o d a b)) := by
  refine (segF_w (f_ar o hd ha hb)).mono fun m m' e c K B B' hA hq _ _ hst => ?_
  subst e; simp only [stepFpA] at hst
  split at hst
  · rename_i x y hx hy
    cases hst
    refine ⟨(hA.fpv _).pcq _ _, hq.set hd (fun z hz => ?_) fun r hr => setV_ne hr⟩
    cases hz
    show ((m.setV (vf d) _).q (vf d)).lo = _
    rw [setV_at, hq a x ha hx, hq b y hb hy]
  · cases hst

theorem fp_abs {d s : Nat} (hd : d < 12) (hs : s < 12) : SegF (emitFp (.abs d s)) (FpI (.abs d s)) := by
  refine (segF_w (f_abs d hd s hs)).mono fun m m' e c K B B' hA hq _ _ hst => ?_
  subst e; obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hst
  refine hA.wrf hq hd ⟨fun _ _ => rfl, rfl, rfl, ?_, fun r hr _ => setV_ne hr⟩
  show ((m.setV (vf d) _).q (vf d)).lo = _
  rw [setV_at, hq s x hs hx]

theorem cmp_cond (le : Bool) (m : A) (x y : UInt64) : (m.setNZCV (cmpF x y)).cond (if le then 8 else 5) = !fcmp le x y := by
  unfold cmpF fcmp Ieee.le Ieee.lt
  cases hx : Ieee.isNaN x <;> cases hy : Ieee.isNaN y
  case false.false =>
    by_cases h1 : Ieee.key x = Ieee.key y
    · cases le <;> simp [h1, A.cond, A.setNZCV]
    · by_cases h2 : Ieee.key x < Ieee.key y
      · cases le <;> simp [h1, h2, A.cond, A.setNZCV]; omega
      · cases le <;> simp [h1, h2, A.cond, A.setNZCV]; omega
  all_goals cases le <;> simp [A.cond, A.setNZCV]

theorem fp_cmp {le : Bool} {v a b : Nat} (hv : okReg v) (ha : a < 12) (hb : b < 12) : SegF (emitFp (.cmp le v a b)) (FpI (.cmp le v a b)) := by
  have hT : Seg ([eCset9 le, eLsl (dregS 16 v) 9 1] ++ stored 16 v) _ := (seg_w (dec_cset9 le)).seq (seg_fix hv)
  refine ((segF_w (f_cmp a ha b hb)).seq hT.toF).mono fun m m' ⟨m1, e1, ⟨m2, e2, h⟩, aq⟩ c K B B' hA hq _ _ hst => ?_
  simp only [stepFpA] at hst
  split at hst
  · rename_i x y hx hy
    cases hst
    have e9 : fix (m2.reg 9) = if fcmp le x y then 2 else 0 := by
      have hc := cmp_cond le ({ m with pc := m.pc + 4 }) x y
      have : m2.reg 9 = if m1.cond (if le then 8 else 5) then 0 else 1 := by
        rw [e2]; simp only [exec, A.wz, A.rz, if_neg (show ¬ (9 : Nat) = 31 by decide), if_true, upd]; rfl
      have h2 : m1.cond (if le then 8 else 5) = !fcmp le x y := by
        rw [e1]; show (A.setNZCV _ (cmpF (m.q (vf a)).lo (m.q (vf b)).lo)).cond _ = _
        rw [hq a x ha hx, hq b y hb hy]; exact hc
      rw [this, h2]
      cases fcmp le x y <;> rfl
    have hW := h m (fun q hn => by
        rw [e2, e1]; simp only [exec, A.wz, if_neg (show ¬ (9 : Nat) = 31 by decide), upd, if_neg (nfree hn).1, execF]; rfl)
      (by rw [e2, e1]; rfl) (by rw [e2, e1]; rfl)
    rw [e9] at hW
    exact hA.wrg hq hv hW fun r _ => by rw [aq, e1]; rfl
  · cases hst

theorem fp_toi {d f : Nat} (hd : okReg d) (hf : f < 12) : SegF (emitFp (.toi d f)) (FpI (.toi d f)) := by
  refine ((segF_w (f_fcvtzs f hf)).seq (seg_fix hd).toF).mono fun m m' ⟨m1, e1, h, aq⟩ c K B B' hA hq _ _ hst => ?_
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hst
  have hW := h m (fun q hn => by rw [e1]; simp only [execF, A.wz, if_neg (show ¬ (9 : Nat) = 31 by decide), upd, if_neg (nfree hn).1])
    (by rw [e1]; rfl) (by rw [e1]; rfl)
  have e9 : m1.reg 9 = toIntA x := by
    rw [e1, ← hq f x hf hx]; simp [execF, A.wz, upd]
  rw [e9] at hW
  exact hA.wrg hq hd hW fun r _ => by rw [aq, e1]; rfl

/-- The double in the box at Vv, in x9. -/
theorem seg_box {v : Nat} (hv : okReg v) : Seg ((ensureSrc v 16).1 ++ bitsT (ensureSrc v 16).2) (fun m m' =>
    m'.reg 9 = fbits m.mem (vget m v) ∧ (∀ r, r ≠ 9 → r ≠ 10 → r ≠ 16 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp) := by
  obtain ⟨h1, h2, h3⟩ := got_ne v
  refine ((seg_got hv).seq (seg_bits h1 h2 h3)).mono fun m m' ⟨m1, ⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ => ?_
  exact ⟨by rw [b1, a1, a3], fun r h9 h10 h16 => (b2 r h9 h10).trans (a2 r h16), b3.trans a3, b4.trans a4⟩

theorem box_bits (hA : ARep c K B m) {v : Nat} (hv : okReg v) (hk : K v = false)
    (hO : ∀ i : Nat, i < 32 → c.O (B.s.reg v + 7 + i.toUInt64)) : fbits m.mem (vget m v) = fbits B.s.mem (B.s.reg v) := by
  rw [hA.regs v hv hk]; exact fbits_congr fun i hi => hA.heap _ (hO i hi)

theorem fp_unbox {d v : Nat} (hd : d < 12) (hv : okReg v) : SegF (emitFp (.unbox d v)) (FpI (.unbox d v)) := by
  refine ((seg_box hv).toF.seq (segF_w (f_movDX d hd))).mono fun m m' ⟨m1, ⟨⟨a1, a2, a3, a4⟩, aq⟩, e⟩ c K B B' hA hq hu hO hst => ?_
  subst e; cases hst
  refine hA.wrf hq hd ⟨fun r hr => a2 r (live_free hr).1 (live_free hr).2.1 (live_free hr).2.2.1, a4, a3, ?_, fun r hr _ => (setV_ne hr).trans (by rw [aq])⟩
  show ((m1.setV (vf d) _).q (vf d)).lo = _
  rw [setV_at]; show m1.reg 9 = _
  rw [a1]; exact box_bits hA hv (hu v (by simp [FpOp.uses])) (hO _ (by simp [FpOp.reads]))

theorem fp_ftoi {d v : Nat} (hd : okReg d) (hv : okReg v) : SegF (emitFp (.ftoi d v)) (FpI (.ftoi d v)) := by
  refine ((seg_box hv).toF.seq ((segF_w f_movDX0).seq ((segF_w f_fcvtzs0).seq (seg_fix hd).toF))).mono
    fun m m' ⟨m1, ⟨⟨a1, a2, a3, a4⟩, aq⟩, m2, e2, m3, e3, h, bq⟩ c K B B' hA hq hu hO hst => ?_
  cases hst
  have r2 : m2.reg = m1.reg := by rw [e2]; rfl
  have hW := h m (fun q hn => by
      have := nfree hn
      rw [e3]; simp only [execF, A.wz, if_neg (show ¬ (9 : Nat) = 31 by decide), upd, if_neg this.1]
      rw [r2]; exact a2 q this.1 this.2.1 this.2.2.1)
    (by rw [e3, e2]; exact a3) (by rw [e3, e2]; exact a4)
  have e9 : m3.reg 9 = toIntA (fbits B.s.mem (B.s.reg v)) := by
    rw [← box_bits hA hv (hu v (by simp [FpOp.uses])) (hO _ (by simp [FpOp.reads])), ← a1, e3]
    simp only [execF, A.wz, if_neg (show ¬ (9 : Nat) = 31 by decide), upd, if_true]
    rw [e2]; show toIntA ((m1.setV 0 _).q 0).lo = _; rw [setV_at]; rfl
  rw [e9] at hW
  refine hA.wrg hq hd hW fun r hr => ?_
  rw [bq, e3, e2, ← aq]; exact setV_ne hr

theorem fp_scale {d v : Nat} (hd : d < 12) (hv : okReg v) : SegF (emitFp (.scale d v)) (FpI (.scale d v)) := by
  have hl := got_ne v
  have hS := (seg_got hv).seq (seg_cons (dec_asr (d := 9) (n := (ensureSrc v 16).2) (k := 1) (by decide) (by omega) (by decide)) <|
    seg_cons (dec_addImm (d := 9) (n := 9) (i := 1023) (by decide) (by decide) (by decide)) <|
    seg_w (dec_lsl (d := 9) (n := 9) (k := 52) (by decide) (by decide) (by decide) (by decide)))
  refine (hS.toF.seq ((segF_w f_movDX0).seq (segF_w (f_mul0 d hd)))).mono
    fun m m' ⟨m2, ⟨⟨m1, ⟨a1, a2, a3, a4⟩, e⟩, aq⟩, m3, e3, e4⟩ c K B B' hA hq hu _ hst => ?_
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hst
  rw [ex_asr (by decide), ex_addI (by decide) (by decide), ex_lsl (by decide)] at e
  have hr := hA.regs v hv (hu v (by simp [FpOp.uses]))
  have e9 : m2.reg 9 = pow2 (B.s.reg v) := by
    rw [e]; simp only [A.put, upd, if_true, A.rz, if_neg (show ¬ (ensureSrc v 16).2 = 31 by omega), if_neg (show ¬ (9 : Nat) = 31 by decide)]
    rw [a1, hr]; rfl
  subst e4
  refine hA.wrf hq hd ⟨fun r hr => ?_, by rw [e3, e]; exact a4, by rw [e3, e]; exact a3, ?_, fun r hr h0 => ?_⟩
  · have := live_free hr
    show m3.reg r = _; rw [e3, e]; show upd _ 9 _ r = _
    simp only [A.put, upd, if_neg this.1]; exact a2 r this.2.2.1
  · show ((m3.setV (vf d) _).q (vf d)).lo = _
    rw [setV_at, e3]
    show arA .mul ((m2.setV 0 _).q (vf d)).lo ((m2.setV 0 _).q 0).lo = _
    rw [setV_at, setV_ne (vf0 d), aq, hq d x hd hx]
    show arA .mul x (m2.reg 9) = _; rw [e9]
  · rw [show (execF (.ar .mul (vf d) (vf d) 0) m3).q r = m3.q r from setV_ne hr, e3]
    exact (setV_ne h0).trans (by rw [aq])

/-- **Each float operation's words do what the operation says.** -/
theorem emitFp_impl {o : FpOp} (ho : okF o) : SegF (emitFp o) (FpI o) := by
  obtain ⟨h, hb⟩ := ho
  cases o with
  | mov d s => exact fp_mov h.1 h.2
  | li d w => exact fp_li h
  | itof d v => exact fp_itof h.1 h.2
  | ar o d a b => exact fp_ar h.1 h.2.1 h.2.2
  | cmp le v a b => exact fp_cmp h.1 h.2.1 h.2.2
  | unbox d v => exact fp_unbox h.1 h.2
  | ftoi d v => exact fp_ftoi h.1 h.2
  | toi d f => exact fp_toi h.1 h.2
  | abs d s => exact fp_abs h.1 h.2
  | scale d v => exact fp_scale h.1 h.2
  | box _ _ => cases hb
  | arB _ _ _ _ => cases hb
  | itofB _ _ => cases hb

theorem stepFpA_hd {B B' : Act} {o : FpOp} (h : stepFpA B o = some B') : B'.hd = B.hd ∧ B'.hd0 = B.hd0 ∧ B'.w = B.w := by
  cases o <;> simp only [stepFpA] at h
  case ar o d a b => split at h <;> cases h; exact ⟨rfl, rfl, rfl⟩
  case cmp le v a b => split at h <;> cases h; exact ⟨rfl, rfl, rfl⟩
  case toi d f => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨rfl, rfl, rfl⟩
  case abs d f => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨rfl, rfl, rfl⟩
  case scale d f => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨rfl, rfl, rfl⟩
  all_goals first | (cases h; done) | (cases h; exact ⟨rfl, rfl, rfl⟩)

theorem CInv.f {C : Cache} {B B' : Act} {K : Nat → Bool} {o : FpOp} (h : CInv C B K) (hs : stepFpA B o = some B') :
    CInv (match dstF o with | some d => C.kill d | none => C) B' (kFp o K) := by
  have key : (match dstF o with | some d => (∃ w, ∀ v, B'.s.reg v = (B.s.set d w).reg v) | none => B'.s.reg = B.s.reg) ∧ B'.slot = B.slot := by
    cases o <;> simp only [stepFpA] at hs
    case ar o d a b => split at hs <;> cases hs; exact ⟨rfl, rfl⟩
    case cmp le v a b => split at hs <;> cases hs; exact ⟨⟨_, fun _ => rfl⟩, rfl⟩
    case toi d f => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hs; exact ⟨⟨_, fun _ => rfl⟩, rfl⟩
    case abs d f => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hs; exact ⟨rfl, rfl⟩
    case scale d f => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hs; exact ⟨rfl, rfl⟩
    case ftoi d v => cases hs; exact ⟨⟨_, fun _ => rfl⟩, rfl⟩
    all_goals first | (cases hs; done) | (cases hs; exact ⟨rfl, rfl⟩)
  obtain ⟨k1, k2⟩ := key
  unfold kFp
  cases hd : dstF o with
  | none =>
    rw [hd] at k1
    intro e he x hx
    rw [k2] at hx
    obtain ⟨h1, h2⟩ := h e he x hx
    exact ⟨h1, by rw [k1]; exact h2⟩
  | some d =>
    rw [hd] at k1
    obtain ⟨w, k1⟩ := k1
    intro e he x hx
    rw [k2] at hx
    obtain ⟨h1, h2, h3⟩ := Cache.mem_kill.mp he
    obtain ⟨h4, h5⟩ := h e h1 x hx
    exact ⟨kill_keep h4 h2 h3, by rw [k1]; simp only [S.set, upd, if_neg h2]; exact h5⟩
end

/-! ## ARM's arithmetic and x86's -/

theorem quiet_nan (w : UInt64) (h : Ieee.isNaN w = true) : Ieee.isNaN (Ieee.quiet w) = true := by
  unfold Ieee.isNaN Ieee.mag Ieee.infMag Ieee.quiet at *
  simp only [decide_eq_true_eq] at *
  have h1 : (w ||| 0x0008000000000000).toNat % 2 ^ 63 = (w.toNat % 2 ^ 63) ||| 0x0008000000000000 := by
    rw [UInt64.toNat_or, Nat.or_mod_two_pow]; rfl
  rw [h1]; exact Nat.lt_of_lt_of_le h Nat.left_le_or

/-- With no NaN for a result, ARM's is x86's. -/
theorem arA_eq (o : FAr) (a b : UInt64) (h : Ieee.isNaN (o.val a b) = false) : arA o a b = o.val a b := by
  have key : ∀ k, Ieee.isNaN (Ieee.nan2 a b k) = false → Ieee.isNaN a = false ∧ Ieee.isNaN b = false := fun k hk => by
    unfold Ieee.nan2 at hk
    cases ha : Ieee.isNaN a
    · cases hb : Ieee.isNaN b
      · exact ⟨rfl, rfl⟩
      · simp only [ha, hb, if_true, Bool.false_eq_true, if_false, quiet_nan b hb] at hk; cases hk
    · simp only [ha, if_true, quiet_nan a ha] at hk; cases hk
  have hn : Ieee.isNaN a = false ∧ Ieee.isNaN b = false := by
    cases o <;> exact key _ h
  unfold arA nanA sNaN
  simp [hn.1, hn.2, h]

/-- A double whose integer part fits 64 bits signed goes to the same integer. -/
theorem toIntA_eq (w : UInt64) (h1 : Ieee.isNaN w = false) (h2 : Ieee.isInf w = false)
    (h3 : (if 0 ≤ Ieee.expo w then Ieee.mant w * 2 ^ (Ieee.expo w).toNat else Ieee.mant w / 2 ^ (-Ieee.expo w).toNat) < 2 ^ 63) :
    toIntA w = Ieee.toInt w := by
  unfold toIntA Ieee.toInt
  simp only [h1, h2, Bool.false_eq_true, if_false, false_or]
  rw [if_neg (Nat.not_le.mpr h3), if_pos h3]

end A64proof
