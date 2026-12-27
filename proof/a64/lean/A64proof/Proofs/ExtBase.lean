import A64proof.Ext
import A64proof.Proofs.Cache

/-!
# Slice 7: what the arms of `XOp` are made of

How the new words decode and what they do; an activation after a register or a store (`ARep.same`,
`ARep.store`); and `dst_arm`, a body that leaves a word for Vd, with its spill store.
-/

namespace A64proof
open Mvmproof

/-! ## Decoding -/

/-- `dec1`, for the words `decode` knows after the NOP. -/
macro "dec2" : tactic => `(tactic| (
  rw [enc_toNat (by omega)]
  unfold decode
  repeat (first | rw [if_pos (by simp only [fld_def]; omega)] | rw [if_neg (by simp only [fld_def]; omega)] | rw [if_neg (by omega)])))

theorem dec_mrsTp {t : Nat} (ht : t < 32) : decode (eMrsTp t).toNat = some (.mrsTp t) := by
  unfold eMrsTp; dec2; simp only [fld_def, Option.some.injEq, I.mrsTp.injEq]; omega

theorem dec_dmb : decode eDmb.toNat = some .dmb := by decide

theorem dec_addAsr {d n m k : Nat} (hd : d < 32) (hn : n < 32) (hm : m < 32) (hk : k < 64) :
    decode (eAddAsr d n m k).toNat = some (.addasr d n m k) := by
  unfold eAddAsr; dec2; simp only [fld_def, Option.some.injEq, I.addasr.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem dec_ldrbI {t n o : Nat} (ht : t < 32) (hn : n < 32) (ho : o < 4096) :
    decode (eLdrbI t n o).toNat = some (.ldrb t n o) := by
  unfold eLdrbI; dec1; simp only [fld_def, Option.some.injEq, I.ldrb.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem dec_strbI {t n o : Nat} (ht : t < 32) (hn : n < 32) (ho : o < 4096) :
    decode (eStrbI t n o).toNat = some (.strb t n o) := by
  unfold eStrbI; dec1; simp only [fld_def, Option.some.injEq, I.strb.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem dec_logi {k : LogK} {d n nb r s : Nat} {w : UInt64} (hd : d < 32) (hn : n < 32) (hb : nb < 2) (hr : r < 64) (hs : s < 64)
    (hw : decodeBitMasks nb s r = some w) : decode (eLogi k d n nb r s).toNat = some (.logic k.lop d n (.imm w)) := by
  unfold eLogi
  cases k <;> simp only [LogK.base, LogK.lop]
  all_goals
    dec1
    simp only [fld_def]
    first
      | rw [show (0x92000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 22 % 2 ^ 1 = nb by omega,
          show (0x92000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 10 % 2 ^ 6 = s by omega,
          show (0x92000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 16 % 2 ^ 6 = r by omega,
          show (0x92000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 29 % 2 ^ 2 = 0 by omega,
          show (0x92000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 0 % 2 ^ 5 = d by omega,
          show (0x92000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 5 % 2 ^ 5 = n by omega, hw]; rfl
      | rw [show (0xB2000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 22 % 2 ^ 1 = nb by omega,
          show (0xB2000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 10 % 2 ^ 6 = s by omega,
          show (0xB2000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 16 % 2 ^ 6 = r by omega,
          show (0xB2000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 29 % 2 ^ 2 = 1 by omega,
          show (0xB2000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 0 % 2 ^ 5 = d by omega,
          show (0xB2000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 5 % 2 ^ 5 = n by omega, hw]; rfl
      | rw [show (0xD2000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 22 % 2 ^ 1 = nb by omega,
          show (0xD2000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 10 % 2 ^ 6 = s by omega,
          show (0xD2000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 16 % 2 ^ 6 = r by omega,
          show (0xD2000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 29 % 2 ^ 2 = 2 by omega,
          show (0xD2000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 0 % 2 ^ 5 = d by omega,
          show (0xD2000000 + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d) / 2 ^ 5 % 2 ^ 5 = n by omega, hw]; rfl

theorem bmImm_ok {w : UInt64} {f : Nat × Nat × Nat} (h : bmImm w = some f) :
    f.1 < 2 ∧ f.2.1 < 64 ∧ f.2.2 < 64 ∧ decodeBitMasks f.1 f.2.2 f.2.1 = some w := by
  unfold bmImm at h
  exact of_decide_eq_true (Option.filter_eq_some_iff.mp h).2

/-! ## What the instructions do -/

variable [Loc]

section
variable {m : A} {d n r : Nat}

theorem ex_mrsTp (hd : d < 31) : exec (.mrsTp d) m = m.put d m.tp := by
  simp only [exec, A.wz]; rw [if_neg (by omega)]; rfl
theorem ex_dmb : exec .dmb m = m.next := rfl
theorem ex_addAsr {k : Nat} (hd : d < 31) (hn : n < 31) (hr : r < 31) :
    exec (.addasr d n r k) m = m.put d (m.reg n + sarW (m.reg r) k) := by
  simp only [exec, A.wz, rz_of hn, rz_of hr]; rw [if_neg (by omega)]; rfl
theorem ex_ldrb {o : Nat} (hd : d < 31) (hn : n < 31) :
    exec (.ldrb d n o) m = m.put d (readZ m.mem (m.reg n + UInt64.ofNat o) 1) := by
  simp only [exec, A.wz, rs_of hn]; rw [if_neg (by omega)]; rfl
theorem ex_strb {o : Nat} (hd : d < 31) (hn : n < 31) :
    exec (.strb d n o) m = m.st (writeN m.mem (m.reg n + UInt64.ofNat o) (m.reg d) 1) := by
  simp only [exec, rs_of hn, rz_of hd]; rfl
theorem ex_logI {k : LogK} {w : UInt64} (hd : d < 31) (hn : n < 31) :
    exec (.logic k.lop d n (.imm w)) m = m.put d (k.val (m.reg n) w) := by
  cases k <;> simp only [exec, LogK.lop, A.ws, Op2.val, LOp.val, rz_of hn] <;> rw [if_neg (by omega)] <;> rfl
theorem ex_logR {k : LogK} (hd : d < 31) (hn : n < 31) (hr : r < 31) :
    exec (.logic k.lop d n (.reg r)) m = m.put d (k.val (m.reg n) (m.reg r)) := by
  cases k <;> simp only [exec, LogK.lop, A.wz, Op2.val, LOp.val, rz_of hn, rz_of hr] <;> rw [if_neg (by omega)] <;> rfl
end

theorem dec_logR {k : LogK} {d n m : Nat} (hd : d < 32) (hn : n < 32) (hm : m < 32) :
    decode (k.eReg d n m).toNat = some (.logic k.lop d n (.reg m)) := by
  cases k
  · exact dec_andReg hd hn hm
  · exact dec_orrReg hd hn hm
  · exact dec_eorReg hd hn hm

variable {c : Ctx} {K : Nat → Bool} {B : Act} {m m' m1 : A}

/-! ## The activation, after a register or a store -/

/-- The registers an activation is made of. -/
def Live (r : Nat) : Prop := r < 9 ∨ (18 ≤ r ∧ r < 30)

theorem phys_live {v p : Nat} (h : phys v = some p) : Live p := by
  unfold Live; have := phys_cases h; omega

theorem ARep.readO (h : ARep c K B m) {a : UInt64} {w : Nat} (hO : ∀ i : Nat, i < w → c.O (a + i.toUInt64)) :
    readZ m.mem a w = readZ B.s.mem a w := by
  unfold Mvmproof.readZ; congr 1
  exact foldr_agree _ fun i hi => by rw [h.heap _ (hO i (List.mem_range.mp hi))]

/-- Nothing but scratch registers and the flags. -/
theorem ARep.same (h : ARep c K B m) {s' : S} (hr : ∀ r, Live r → m'.reg r = m.reg r) (hsp : m'.sp = m.sp) (hm : m'.mem = m.mem)
    (hf : FlagsOk s' m') (e1 : s'.reg = B.s.reg) (e2 : s'.mem = B.s.mem) : ARep c K { B with s := s' } m' := by
  have r29 := hr 29 (by unfold Live; omega)
  refine h.finish (fun v hv hk => ?_) hf (fun r hr' => hr r (by unfold Live; omega)) hsp (fun x hx => by rw [hm, e2]; exact h.heap x hx)
    (fun x _ _ _ => by rw [hm]) (fun x _ => by rw [hm])
  rw [e1, ← h.regs v hv hk]
  unfold vget
  cases hp : phys v with
  | some p => exact hr p (phys_live hp)
  | none => simp only; rw [vslot_eq r29, hm]

/-- `w` bytes of the program's memory written. -/
theorem ARep.store (h : ARep c K B m) {a v : UInt64} {w : Nat} {s' : S} (hO : ∀ i : Nat, i < w → c.O (a + i.toUInt64))
    (hr : ∀ r, Live r → m'.reg r = m.reg r) (hsp : m'.sp = m.sp) (hm : m'.mem = writeN m.mem a v w)
    (hf : FlagsOk s' m') (e1 : s'.reg = B.s.reg) (e2 : s'.mem = writeN B.s.mem a v w) : ARep c K { B with s := s' } m' := by
  have r29 := hr 29 (by unfold Live; omega)
  have ho : ∀ x : UInt64, ¬ c.O x → m'.mem x.toNat = m.mem x.toNat := fun x hx => by
    rw [hm]; exact writeN_out _ (outside fun i hi e => hx (e ▸ hO i hi))
  refine h.finish (fun v hv hk => ?_) hf (fun r hr' => hr r (by unfold Live; omega)) hsp
    (fun x hx => by rw [hm, e2]; exact writeN_agree _ _ _ (h.heap x hx))
    (fun x h1 h2 _ => ho x (h.stackNotO h1 h2)) (fun x hx => ho x (h.cfgNotO hx))
  rw [e1, ← h.regs v hv hk]
  unfold vget
  cases hp : phys v with
  | some p => exact hr p (phys_live hp)
  | none =>
    simp only
    rw [vslot_eq r29, hm]
    refine read64_agree fun i hi => writeN_out _ (slot_missed hi fun j hj => ?_)
    have := read_ok h hO j hj
    rcases phys_none hv hp with rfl | rfl
    · exact this.1
    · exact this.2

/-! ## Operands -/

theorem ens_ne (v : Nat) {sc : Nat} (h : sc = 16 ∨ sc = 17) :
    (ensureSrc v sc).2 < 31 ∧ (ensureSrc v sc).2 ≠ 9 ∧ (ensureSrc v sc).2 ≠ 10 := by
  rcases ensure_reg v sc with e | e
  · omega
  · have := phys_ok e; have := phys_live e; unfold Live at this; omega

theorem ens9_ne (v : Nat) : (ensureSrc v 9).2 < 31 ∧ (ensureSrc v 9).2 ≠ 10 := by
  rcases ensure_reg v 9 with e | e
  · omega
  · have := phys_ok e; have := phys_live e; unfold Live at this; omega

/-- A spilled vreg to x9. -/
theorem seg_ensure9 {v : Nat} (hv : okReg v) : Seg (ensureSrc v 9).1 (fun m m' => m'.reg (ensureSrc v 9).2 = vget m v ∧
    (∀ r, r ≠ 9 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp ∧ m'.fl = m.fl) := by
  unfold ensureSrc
  cases hp : phys v with
  | some p => simp only; exact seg_nil.mono fun m m' h => by subst h; simp [vget, hp]
  | none =>
    simp only
    have hoff : slotOff v < 32768 ∧ slotOff v % 8 = 0 := Loc.off (phys_none hv hp)
    refine (seg_w (dec_ldr (by omega) (by decide) hoff.1 hoff.2)).mono fun m m' h => ?_
    subst h; rw [ex_ldr (by omega) (by decide)]
    refine ⟨?_, ?_, rfl, rfl, rfl⟩
    · simp [A.put, upd, vget, hp, vslot]
    · intro r hr; simp [A.put, upd, hr]

/-- The convention word's address in x17. -/
theorem seg_win {off : Nat} (ho : off < 4096) : Seg (winT off) (fun m m' => m'.reg 17 = m.tp + (m.reg 18 + UInt64.ofNat off) ∧
    (∀ r, r ≠ 9 → r ≠ 17 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp ∧ m'.fl = m.fl) := by
  refine (seg_cons (dec_addImm (d := 17) (n := 18) (i := off) (by decide) (by decide) ho) <|
    seg_cons (dec_mrsTp (t := 9) (by decide)) <|
    seg_w (dec_addReg (d := 17) (n := 17) (m := 9) (by decide) (by decide) (by decide))).mono fun m m' h => ?_
  rw [ex_addI (by decide) (by decide), ex_mrsTp (by decide), ex_addR (by decide)] at h
  subst h
  refine ⟨?_, fun r h1 h2 => by simp [A.put, upd, h1, h2], rfl, rfl, rfl⟩
  simp only [A.put, A.rz, upd, if_true, Nat.reduceEqDiff, if_false]
  exact UInt64.add_comm _ _

theorem seg_ldurS {sz t n : Nat} (hs : sz < 4) (ht : t < 31) (hn : n < 31) :
    Seg [eLdur sz t n 0] (fun m m' => m' = m.put t (readZ m.mem (m.reg n) (2 ^ sz))) :=
  (seg_w (dec_ldur hs (by omega) (by omega) (by decide))).mono fun m m' h => by
    rw [ex_ldur ht hn, show UInt64.ofInt (sext 0 9) = 0 by decide, UInt64.add_zero] at h; exact h

theorem seg_sturS {sz t n : Nat} (hs : sz < 4) (ht : t < 31) (hn : n < 31) :
    Seg [eStur sz t n 0] (fun m m' => m' = m.st (writeN m.mem (m.reg n) (m.reg t) (2 ^ sz))) :=
  (seg_w (dec_stur hs (by omega) (by omega) (by decide))).mono fun m m' h => by
    rw [ex_stur ht hn, show UInt64.ofInt (sext 0 9) = 0 by decide, UInt64.add_zero] at h; exact h

/-! ## The arms -/

/-- What is asked of the state before. -/
structure Pre (c : Ctx) (K : Nat → Bool) (B : Act) (o : XOp) (m : A) : Prop where
  rep : ARep c K B m
  tp : o.win = true → m.tp = c.fs
  ok : o.ok
  uses : ∀ v ∈ o.uses, K v = false
  span : ∀ i : Nat, i < (o.span c.fs B.s).2 → c.O ((o.span c.fs B.s).1 + i.toUInt64)
  base : ∀ i : Nat, i < (o.base c.fs).2 → c.O ((o.base c.fs).1 + i.toUInt64)
  pre : o.pre B.s

/-- A body that leaves `w` in Vd's register or `sc`. -/
def Res (sc d : Nat) (w : UInt64) (m m1 : A) : Prop :=
  m1.reg (dregS sc d) = w ∧ (∀ q, ¬ free q → q ≠ dregS sc d → m1.reg q = m.reg q) ∧ m1.mem = m.mem ∧ m1.sp = m.sp

/-- Such a body, and its store. -/
theorem dst_arm {o : XOp} {sc d : Nat} {body : List UInt32} {R : A → A → Prop} (hsc : sc = 16 ∨ sc = 17) (hd : okReg d) (hk : o.dst = some d)
    (h : Seg body R) (hR : ∀ c K B m m1, Pre c K B o m → R m m1 → ∃ w, Res sc d w m m1 ∧
      (stepX c.fs B.s o).reg = (B.s.set d w).reg ∧ (stepX c.fs B.s o).mem = B.s.mem ∧
      ((stepX c.fs B.s o).cc = none ∧ (stepX c.fs B.s o).v = none ∨
        (stepX c.fs B.s o).cc = B.s.cc ∧ (stepX c.fs B.s o).v = B.s.v ∧ m1.fl = m.fl)) :
    Seg (body ++ stored sc d) (fun m m' => ∀ c K B, Pre c K B o m → ARep c (kX o K) { B with s := stepX c.fs B.s o } m') := by
  refine (h.seq (seg_stored hsc hd)).mono ?_
  rintro m m' ⟨m1, h1, h2⟩ c K B hp
  obtain ⟨w, ⟨r1, r2, r3, r4⟩, e1, e2, hf⟩ := hR c K B m m1 hp h1
  obtain ⟨W, F⟩ := h2 m w r1 r2 r3 r4
  have e : kX o K = kill K d := by unfold kX; rw [hk]
  rw [e]
  refine hp.rep.wrh hd W ?_ e1 e2
  rcases hf with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact flagsOk_none _ h1 h2
  · exact flagsOk_keep h1 h2 (F.trans h3) hp.rep.flags

theorem nf {q : Nat} (h : ¬ free q) : q ≠ 9 ∧ q ≠ 10 ∧ q ≠ 16 ∧ q ≠ 17 := by unfold free at h; omega
theorem lf {r : Nat} (h : Live r) : r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 16 ∧ r ≠ 17 := by unfold Live at h; omega

theorem win_addr (off : Nat) (tp : UInt64) : tp + (0x10000000 + UInt64.ofNat off) = tp + (0x10000000 + UInt64.ofNat off) := rfl

/-- The template's words, wherever they are. -/
def ImplX (o : XOp) : Prop := ∀ {code : List UInt32} {base i : Nat} {c : Ctx} {K : Nat → Bool} {B : Act} {m : A}, Pre c K B o m →
  m.pc.toNat = base + 4 * i → base + 4 * (i + (emitX o).length) < 2 ^ 64 → emitX o <+: code.drop i →
  Reach code base (i + (emitX o).length) m (ARep c (kX o K) { B with s := stepX c.fs B.s o })

theorem ImplX.of {o : XOp} (h : Seg (emitX o) (fun m m' => ∀ c K B, Pre c K B o m → ARep c (kX o K) { B with s := stepX c.fs B.s o } m')) :
    ImplX o := fun hp h1 h2 h3 => (h.reach h1 h2 h3).mono fun _ h => h _ _ _ hp

end A64proof
