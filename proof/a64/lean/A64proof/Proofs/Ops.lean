import A64proof.Proofs.Rep

/-!
# Instructions and operands

What each instruction form does (`ex_*`), as a register write `A.put` and, for the flag-setting
forms, the NZCV it leaves.  Then the operand pieces every arm is made of: `ensureSrc` (a vreg
into a register), the spill store, and `Wr d w m m'` (the vreg `d` now holds `w`, nothing else
a vreg can see changed), with `vrep_wr`: a write keeps the representation, with `d` live and
its other name dead.
-/

namespace A64proof
open Mvmproof

def A.put (m : A) (d : Nat) (w : UInt64) : A := { m with pc := m.pc + 4, reg := upd m.reg d w }
def A.fl (m : A) : Bool × Bool × Bool × Bool := (m.n, m.z, m.c, m.v)
def A.next (m : A) : A := { m with pc := m.pc + 4 }

/-- NZCV after SUBS / CMP of `x`, `y`. -/
def subF (x y : UInt64) : Bool × Bool × Bool × Bool := (addWithCarry x (~~~ y) true).2
/-- NZCV after ADDS / CMN. -/
def addF (x y : UInt64) : Bool × Bool × Bool × Bool := (addWithCarry x y false).2
/-- NZCV after ANDS / TST. -/
def andF (r : UInt64) : Bool × Bool × Bool × Bool := (sgn r, r == 0, false, false)

theorem rz_of {m : A} {r : Nat} (h : r < 31) : m.rz r = m.reg r := by simp [A.rz]; omega
theorem rs_of {m : A} {r : Nat} (h : r < 31) : m.rs r = m.reg r := by simp [A.rs]; omega

section
variable {m : A} {d n r : Nat}

theorem ex_addR (hd : d < 31) : exec (.addsub false false d n (.reg r)) m = m.put d (m.rz n + m.rz r) := by
  simp only [exec, A.wz, Op2.val, awc_add]; rw [if_neg (by omega)]; rfl
theorem ex_subR (hd : d < 31) : exec (.addsub true false d n (.reg r)) m = m.put d (m.rz n - m.rz r) := by
  simp only [exec, A.wz, Op2.val, awc_sub]; rw [if_neg (by omega)]; rfl
theorem ex_addsR (hd : d < 31) :
    exec (.addsub false true d n (.reg r)) m = (m.put d (m.rz n + m.rz r)).setNZCV (addF (m.rz n) (m.rz r)) := by
  simp only [exec, A.wz, Op2.val, addF, awc_add]; rw [if_neg (by omega)]; rfl
theorem ex_subsR (hd : d < 31) :
    exec (.addsub true true d n (.reg r)) m = (m.put d (m.rz n - m.rz r)).setNZCV (subF (m.rz n) (m.rz r)) := by
  simp only [exec, A.wz, Op2.val, subF, awc_sub]; rw [if_neg (by omega)]; rfl
theorem ex_cmpR : exec (.addsub true true 31 n (.reg r)) m = m.next.setNZCV (subF (m.rz n) (m.rz r)) := by
  simp only [exec, A.wz, Op2.val, subF, A.next]; rfl
theorem ex_tstR : exec (.logic .ands 31 n (.reg r)) m = m.next.setNZCV (andF (m.rz n &&& m.rz r)) := by
  simp only [exec, A.wz, Op2.val, andF, A.next, LOp.val]; rfl
theorem ex_andR (hd : d < 31) : exec (.logic .and d n (.reg r)) m = m.put d (m.rz n &&& m.rz r) := by
  simp only [exec, A.wz, Op2.val, LOp.val]; rw [if_neg (by omega)]; rfl
theorem ex_orrR (hd : d < 31) : exec (.logic .orr d n (.reg r)) m = m.put d (m.rz n ||| m.rz r) := by
  simp only [exec, A.wz, Op2.val, LOp.val]; rw [if_neg (by omega)]; rfl
theorem ex_eorR (hd : d < 31) : exec (.logic .eor d n (.reg r)) m = m.put d (m.rz n ^^^ m.rz r) := by
  simp only [exec, A.wz, Op2.val, LOp.val]; rw [if_neg (by omega)]; rfl

theorem ex_addI {w : UInt64} (hd : d < 31) (hn : n < 31) :
    exec (.addsub false false d n (.imm w)) m = m.put d (m.reg n + w) := by
  simp only [exec, A.ws, Op2.val, awc_add, rs_of hn]; rw [if_neg (by omega)]; rfl
theorem ex_subI {w : UInt64} (hd : d < 31) (hn : n < 31) :
    exec (.addsub true false d n (.imm w)) m = m.put d (m.reg n - w) := by
  simp only [exec, A.ws, Op2.val, awc_sub, rs_of hn]; rw [if_neg (by omega)]; rfl
theorem ex_cmpI {w : UInt64} (hn : n < 31) :
    exec (.addsub true true 31 n (.imm w)) m = m.next.setNZCV (subF (m.reg n) w) := by
  simp only [exec, A.wz, Op2.val, subF, A.next, rs_of hn]; rfl
theorem ex_cmnI {w : UInt64} (hn : n < 31) :
    exec (.addsub false true 31 n (.imm w)) m = m.next.setNZCV (addF (m.reg n) w) := by
  simp only [exec, A.wz, Op2.val, addF, A.next, rs_of hn]; rfl
theorem ex_tstI {w : UInt64} : exec (.logic .ands 31 n (.imm w)) m = m.next.setNZCV (andF (m.rz n &&& w)) := by
  simp only [exec, A.wz, Op2.val, andF, A.next, LOp.val]; rfl

theorem ex_lsl {k : Nat} (hd : d < 31) : exec (.lsl d n k) m = m.put d (m.rz n <<< k.toUInt64) := by
  simp only [exec, A.wz]; rw [if_neg (by omega)]; rfl
theorem ex_lsr {k : Nat} (hd : d < 31) : exec (.lsr d n k) m = m.put d (m.rz n >>> k.toUInt64) := by
  simp only [exec, A.wz]; rw [if_neg (by omega)]; rfl
theorem ex_asr {k : Nat} (hd : d < 31) : exec (.asr d n k) m = m.put d (sarW (m.rz n) k) := by
  simp only [exec, A.wz]; rw [if_neg (by omega)]; rfl
theorem ex_movz {i hw : Nat} (hd : d < 31) : exec (.movz d i hw) m = m.put d (UInt64.ofNat (i * 2 ^ (16 * hw))) := by
  simp only [exec, A.wz]; rw [if_neg (by omega)]; rfl
theorem ex_movn {i hw : Nat} (hd : d < 31) :
    exec (.movn d i hw) m = m.put d (UInt64.ofNat (2 ^ 64 - 1 - i * 2 ^ (16 * hw))) := by
  simp only [exec, A.wz]; rw [if_neg (by omega)]; rfl
theorem ex_movk {i hw : Nat} (hd : d < 31) : exec (.movk d i hw) m = m.put d (UInt64.ofNat
    ((m.reg d).toNat - (m.reg d).toNat / 2 ^ (16 * hw) % 65536 * 2 ^ (16 * hw) + i * 2 ^ (16 * hw))) := by
  simp only [exec, A.wz, rz_of hd]; rw [if_neg (by omega)]; rfl
theorem ex_ldr {t off : Nat} (ht : t < 31) (hn : n < 31) :
    exec (.ldr t n off) m = m.put t (read64 m.mem (m.reg n + UInt64.ofNat off)) := by
  simp only [exec, A.wz, rs_of hn]; rw [if_neg (by omega)]; rfl
theorem ex_str {t off : Nat} (ht : t < 31) (hn : n < 31) :
    exec (.str t n off) m = { m.next with mem := write64 m.mem (m.reg n + UInt64.ofNat off) (m.reg t) } := by
  simp only [exec, rs_of hn, rz_of ht]; rfl

end

/-! ## One-word segments -/

theorem nb_pc {i : I} (hb : ∀ off, i ≠ .b off) (hc : ∀ c off, i ≠ .bcond c off) :
    ∀ m, (exec i m).pc = m.pc + 4 := exec_pc_of hb hc

/-- A one-word segment from its decode lemma. -/
theorem seg_w {w : UInt32} {i : I} (hd : decode w.toNat = some i)
    (hb : ∀ off, i ≠ .b off := by intro _ h; cases h) (hc : ∀ c off, i ≠ .bcond c off := by intro _ _ h; cases h) :
    Seg [w] (fun m m' => m' = exec i m) := seg_one hd (nb_pc hb hc)

/-! ## Operands -/

/-- A vreg operand's register: its own, or the scratch. -/
theorem ensure_reg (v sc : Nat) : (ensureSrc v sc).2 = sc ∨ phys v = some (ensureSrc v sc).2 := by
  unfold ensureSrc; cases phys v <;> simp

/-- `ensureSrc v sc`: the vreg's value in its register; only the scratch changes. -/
theorem seg_ensure {v sc : Nat} (hv : okReg v) (hsc : sc = 16 ∨ sc = 17) :
    Seg (ensureSrc v sc).1 (fun m m' => m'.reg (ensureSrc v sc).2 = vget m v ∧
      (∀ r, r ≠ sc → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp ∧ m'.fl = m.fl) := by
  unfold ensureSrc
  cases hp : phys v with
  | some p =>
    simp only
    exact seg_nil.mono fun m m' h => by subst h; simp [vget, hp]
  | none =>
    simp only
    have h14 := phys_none hv hp
    have hoff : slotOff v < 32768 ∧ slotOff v % 8 = 0 := by rcases h14 with rfl | rfl <;> decide
    refine (seg_w (dec_ldr (by omega) (by decide) hoff.1 hoff.2)).mono fun m m' h => ?_
    subst h; rw [ex_ldr (by omega) (by decide)]
    refine ⟨?_, ?_, rfl, rfl, rfl⟩
    · simp [A.put, upd, vget, hp, vslot]
    · intro r hr; simp [A.put, upd, hr]

/-- `storeIfSpilled d`: a spilled `d` gets x16; registers and flags stay. -/
theorem seg_store {d : Nat} (hd : okReg d) :
    Seg (storeIfSpilled d) (fun m m' => m'.reg = m.reg ∧ m'.sp = m.sp ∧ m'.fl = m.fl ∧
      m'.mem = (if (phys d).isNone then write64 m.mem (vslot m d) (m.reg 16) else m.mem)) := by
  unfold storeIfSpilled
  cases hp : phys d with
  | some p => simp only [Option.isNone_some]; exact seg_nil.mono fun m m' h => by subst h; simp
  | none =>
    simp only [Option.isNone_none, if_true, storeDst, hp]
    have h14 := phys_none hd hp
    have hoff : slotOff d < 32768 ∧ slotOff d % 8 = 0 := by rcases h14 with rfl | rfl <;> decide
    refine (seg_w (dec_str (by omega) (by decide) hoff.1 hoff.2)).mono fun m m' h => ?_
    subst h; rw [ex_str (by omega) (by decide)]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Writes -/

/-- `m'` is `m` with vreg `d` holding `w`: registers other than scratch and `d`'s keep their
values, SP stays, and memory changes only in `d`'s slot (when it has one). -/
def Wr (d : Nat) (w : UInt64) (m m' : A) : Prop :=
  (∀ r, r ≠ 16 → r ≠ 17 → r ≠ dreg d → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
  (∀ p, phys d = some p → m'.reg p = w ∧ m'.mem = m.mem) ∧
  (phys d = none → m'.mem = write64 m.mem (vslot m d) w)

theorem vslot_eq {m m' : A} (h : m'.reg 29 = m.reg 29) (v : Nat) : vslot m' v = vslot m v := by
  simp [vslot, h]

theorem Wr.r29 {d : Nat} {w : UInt64} {m m' : A} (h : Wr d w m m') : m'.reg 29 = m.reg 29 :=
  h.1 29 (by decide) (by decide) (fun e => (dreg_ok d).2.2 (e ▸ by unfold keep; omega))

theorem vget_wr_same {d : Nat} {w : UInt64} {m m' : A} (h : Wr d w m m') : vget m' d = w := by
  unfold vget
  cases hp : phys d with
  | some p => exact (h.2.2.1 p hp).1
  | none => rw [h.2.2.2 hp, vslot_eq h.r29]; exact read64_write64 _ _ _

theorem vget_wr_other {d v : Nat} {w : UInt64} {m m' : A} (h : Wr d w m m') (hd : okReg d) (hv : okReg v)
    (hne : v ≠ d) (ho : v ≠ other d) : vget m' v = vget m v := by
  unfold vget
  cases hp : phys v with
  | some p =>
    simp only
    have hpo := phys_ok hp
    refine h.1 p hpo.2.1 hpo.2.2.1 fun e => ?_
    unfold dreg at e
    cases hq : phys d with
    | none => rw [hq] at e; exact hpo.2.1 e
    | some q =>
      rw [hq] at e; simp only [Option.getD_some] at e; subst e
      rcases phys_inj hq hp with h1 | h1
      · exact hne h1.symm
      · exact ho h1
  | none =>
    simp only
    rw [vslot_eq h.r29]
    have h14 := phys_none hv hp
    cases hq : phys d with
    | some q => rw [(h.2.2.1 q hq).2]
    | none =>
      rw [h.2.2.2 hq]
      have hd14 := phys_none hd hq
      apply read64_write64_dj
      rcases h14 with rfl | rfl <;> rcases hd14 with rfl | rfl
      · exact absurd rfl hne
      · exact (slot_dj m).symm
      · exact slot_dj m
      · exact absurd rfl hne

/-- A write keeps the representation of `s.set d w`, with `d` live and its other name dead. -/
theorem vrep_wr {k : Nat → Bool} {s : S} {d : Nat} {w : UInt64} {m m' : A} (hd : okReg d)
    (hr : VRep k s m) (h : Wr d w m m') : VRep (kill k d) (s.set d w) m' := by
  intro v hv hk
  unfold kill at hk
  by_cases e : v = d
  · subst e; rw [vget_wr_same h]; simp [S.set, upd]
  · rw [if_neg e] at hk
    by_cases eo : v = other d
    · rw [if_pos eo] at hk; cases hk
    · rw [if_neg eo] at hk
      rw [vget_wr_other h hd hv e eo, hr v hv hk]; simp [S.set, upd, e]

theorem Wr.frame {d : Nat} {w : UInt64} {m m' : A} (hd : okReg d) (h : Wr d w m m') : Frame m m' := by
  refine ⟨fun r hk => h.1 r (by unfold keep at hk; omega) (by unfold keep at hk; omega)
    (fun e => (dreg_ok d).2.2 (e ▸ hk)), h.2.1, fun x h14 h15 => ?_⟩
  cases hq : phys d with
  | some q => rw [(h.2.2.1 q hq).2]
  | none =>
    rw [h.2.2.2 hq]
    rcases phys_none hd hq with rfl | rfl
    · exact write64_other _ _ _ x h14
    · exact write64_other _ _ _ x h15

end A64proof
