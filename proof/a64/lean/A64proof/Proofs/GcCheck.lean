import A64proof.Proofs.AllocOps

/-!
# Slice 5: the GC checks

Room left: on to the next word.  No room: `BLR x28`, so the machine is at the collector's
trampoline, x30 is the word after the template and x16 the end asked for, with every vreg and all
of memory as they were.  What the trampoline then does is not part of this slice.
-/

namespace A64proof
open Mvmproof

variable [Loc]

variable {code : List UInt32} {base i j : Nat} {m : A}

def InCheck : Op → Bool
  | .gcCheck | .gcCheckN .. | .gcCheckR .. => true
  | _ => false
def srcsC : Op → List Nat
  | .gcCheckR r _ _ => [r]
  | _ => []
/-- Where the allocation asked about would end. -/
def endC (s : S) : Op → UInt64
  | .gcCheckN n _ => s.reg 17 + UInt64.ofNat n
  | .gcCheckR r kind _ => checkEnd (s.reg 17) (s.reg r) kind
  | _ => s.reg 17

theorem dec_blr28 : decode (eBlr 28).toNat = some (.blr 28) := by decide

/-- Registers but the scratch, memory and SP. -/
def SameR (m m' : A) : Prop := (∀ r, r ≠ 16 → r ≠ 17 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp

theorem slt_lt {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) : slt a b = decide (a.toNat < b.toNat) := by
  rw [slt_ival, ival_eq, ival_eq, if_pos ha, if_pos hb]
  apply decide_eq_decide.mpr; omega

/-- A count that is not negative: SAR and LSR agree. -/
theorem sar_shr {w : UInt64} (h : w.toNat < 2 ^ 63) : sarW w 1 = w >>> (1 : Nat).toUInt64 := by
  unfold sarW
  apply UInt64.toBitVec_inj.mp
  show BitVec.sshiftRight' w.toBitVec _ = w.toBitVec >>> _
  have hm : w.toBitVec.msb = false := by
    rw [BitVec.msb_eq_decide]; exact decide_eq_false (by show ¬ _ ≤ w.toNat; omega)
  rw [BitVec.sshiftRight', BitVec.sshiftRight_eq_of_msb_false hm]
  rfl

/-- The compare and the call. -/
theorem reach_checkT {p : Nat} (hp31 : p < 31) (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + 3) < 2 ^ 64)
    (hc : checkT p <+: code.drop i) :
    if (m.reg p).toNat < (m.reg 25).toNat then Reach code base (i + 3) m (fun m' => SameR m m' ∧ m'.reg 16 = m.reg 16)
    else ∃ n m', run code base n m = some m' ∧ m'.pc = m.reg 28 ∧ (m'.reg 30).toNat = base + 4 * (i + 3) ∧
      (∀ r, r ≠ 30 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp := by
  have c1 : [eBcondTo 3 2, eBlr 28] <+: code.drop (i + 1) := prefix_right (t := [eSubsReg 31 p 25]) hc
  have c2 : [eBlr 28] <+: code.drop (i + 1 + 1) := prefix_right (t := [eBcondTo 3 2]) c1
  have h1 := (seg_w (dec_subsReg (d := 31) (n := p) (m := 25) (by decide) (by omega) (by decide))).reach hp
    (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append [_] [_, _]).trans hc)
  change Reach code base (i + 1) m _ at h1
  have fl : ∀ m1, m1 = exec (.addsub true true 31 p (.reg 25)) m → (∀ r, m1.reg r = m.reg r) ∧ m1.mem = m.mem ∧ m1.sp = m.sp ∧
      m1.fl = subF (m.reg p) (m.reg 25) := fun m1 e => by
    rw [ex_cmpR, rz_of hp31, rz_of (by decide)] at e; subst e; exact ⟨fun _ => rfl, rfl, rfl, rfl⟩
  split
  · rename_i hlt
    refine h1.trans fun m1 hp1 e1 => ?_
    obtain ⟨a1, a2, a3, a4⟩ := fl m1 e1
    refine (reach_bcond (j := i + 3) (dec_bcondTo (by decide) (by decide)) hp1 c1
      (by rw [cond_3 a4, if_pos (by rw [decide_eq_false (by omega)]; rfl)]; omega) hb).mono fun m2 e2 => ?_
    rw [e2]; exact ⟨⟨fun r _ _ => a1 r, a2, a3⟩, a1 16⟩
  · rename_i hge
    have h2 := h1.trans (k := i + 1 + 1) (Q' := fun m2 => (∀ r, m2.reg r = m.reg r) ∧ m2.mem = m.mem ∧ m2.sp = m.sp) fun m1 hp1 e1 => by
      obtain ⟨a1, a2, a3, a4⟩ := fl m1 e1
      refine (reach_bcond (j := i + 1 + 1) (dec_bcondTo (by decide) (by decide)) hp1 c1
        (by rw [cond_3 a4, if_neg (by rw [decide_eq_true (by omega)]; decide)]; omega) (by omega)).mono fun m2 e2 => ?_
      rw [e2]; exact ⟨a1, a2, a3⟩
    obtain ⟨n, m2, hr, hp2, a1, a2, a3⟩ := h2
    refine ⟨n + 1, exec (.blr 28) m2, by rw [run_add, hr]; exact jump_step dec_blr28 hp2 c2, ?_, ?_, fun r hr30 => ?_, a2, a3⟩
    · simp only [exec]; rw [rz_of (by decide)]; exact a1 28
    · simp only [exec, upd, if_true]; exact pc_next hp2 hb
    · simp only [exec, upd, if_neg hr30]; exact a1 r

/-- The end, into x16. -/
theorem seg_endC {o : Op} (hin : InCheck o = true) (hok : o.ok) : ∃ pre p, emitC o = pre ++ checkT p ∧ p < 31 ∧
    Seg pre (fun m m' => ∀ (k : Nat → Bool) (s : S), VRep k s m → (∀ r ∈ srcsC o, k r = false) → k 17 = false →
      (∀ r ex, o = .gcCheckR r 1 ex → (s.reg r).toNat < 2 ^ 63) →
      (∀ r kind ex, o = .gcCheckR r kind ex → kind < 2) →
      SameR m m' ∧ m'.reg 16 = endC s o ∧ m'.reg p = endC s o) := by
  cases o with
  | gcCheck =>
    refine ⟨[eMovReg 16 24], 24, rfl, by decide, (seg_w (dec_orrReg (d := 16) (n := 31) (m := 24) (by decide) (by decide) (by decide))).mono ?_⟩
    intro m m' e k s hv _ h17 _ _
    rw [ex_mov (by decide) (by decide)] at e; subst e
    have e17 : m.reg 24 = s.reg 17 := hv 17 (by decide) h17
    exact ⟨⟨fun r h1 _ => by simp [A.put, upd, h1], rfl, rfl⟩, by simp [A.put, upd, e17, endC], by simp [A.put, upd, e17, endC]⟩
  | gcCheckN n ex =>
    refine ⟨_, 16, rfl, by decide, ?_⟩
    obtain ⟨hn0, hn⟩ := hok
    split
    · refine (seg_w (dec_addImm (by decide) (by decide) (by omega))).mono ?_
      intro m m' e k s hv _ h17 _ _
      rw [ex_addI (by decide) (by decide)] at e; subst e
      have e17 : m.reg 24 = s.reg 17 := hv 17 (by decide) h17
      exact ⟨⟨fun r h1 _ => by simp [A.put, upd, h1], rfl, rfl⟩, by simp [A.put, upd, e17, endC], by simp [A.put, upd, e17, endC]⟩
    · refine ((seg_loadImm (rd := 16) (by decide) (by omega)).seq (seg_w (dec_addReg (by decide) (by decide) (by decide)))).mono ?_
      rintro m m' ⟨m1, ⟨a1, a2, a3, -⟩, e⟩ k s hv _ h17 _ _
      rw [ex_addR (by decide)] at e; subst e
      have e17 : m.reg 24 = s.reg 17 := hv 17 (by decide) h17
      exact ⟨⟨fun r h1 _ => by simp [A.put, upd, h1, a1], a2, a3⟩, by simp [A.put, upd, A.rz, a1, e17, endC], by simp [A.put, upd, A.rz, a1, e17, endC]⟩
  | gcCheckR r kind ex =>
    have hr : okReg r := hok
    have pr := ens_lt r (Or.inl rfl)
    refine ⟨(ensureSrc r 16).1 ++ [if kind = 0 then eLsl 16 (ensureSrc r 16).2 3 else eLsr 16 (ensureSrc r 16).2 1,
      eAddImm 16 16 32, eAddReg 16 16 24], 16, by simp [emitC], by decide, ?_⟩
    have hsh : Seg [if kind = 0 then eLsl 16 (ensureSrc r 16).2 3 else eLsr 16 (ensureSrc r 16).2 1] (fun m m' =>
        m' = m.put 16 (if kind = 0 then m.reg (ensureSrc r 16).2 <<< (3 : Nat).toUInt64 else m.reg (ensureSrc r 16).2 >>> (1 : Nat).toUInt64)) := by
      split
      · refine (seg_w (dec_lsl (by decide) (by omega) (by decide) (by decide))).mono fun m m' e => ?_
        rw [ex_lsl (by decide), rz_of pr] at e; exact e
      · refine (seg_w (dec_lsr (by decide) (by omega) (by decide))).mono fun m m' e => ?_
        rw [ex_lsr (by decide), rz_of pr] at e; exact e
    refine ((seg_ensure hr (Or.inl rfl)).seq (hsh.seq (seg_cons (dec_addImm (i := 32) (by decide) (by decide) (by decide))
      (seg_w (dec_addReg (by decide) (by decide) (by decide)))))).mono ?_
    rintro m m' ⟨m1, ⟨a1, a2, a3, a4, -⟩, m2, rfl, e⟩ k s hv hk h17 hpos hkind
    rw [ex_addI (by decide) (by decide), ex_addR (by decide)] at e; subst e
    have e17 : m.reg 24 = s.reg 17 := hv 17 (by decide) h17
    have er : m1.reg (ensureSrc r 16).2 = s.reg r := by rw [a1]; exact hv r hr (hk r (by simp [srcsC]))
    have e24 : m1.reg 24 = s.reg 17 := by rw [a2 24 (by decide), e17]
    have key : (if kind = 0 then s.reg r <<< (3 : Nat).toUInt64 else s.reg r >>> (1 : Nat).toUInt64) + 32 + s.reg 17 = endC s (.gcCheckR r kind ex) := by
      have := hkind r kind ex rfl
      show _ = checkEnd (s.reg 17) (s.reg r) kind
      unfold checkEnd
      rcases (by omega : kind = 0 ∨ kind = 1) with rfl | rfl
      · rfl
      · have hp := hpos r ex rfl
        rw [if_neg (by decide), if_neg (by decide)]
        rw [sar_shr hp]
    refine ⟨⟨fun q h1 _ => by simp [A.put, upd, h1]; exact a2 q h1, a3, a4⟩, ?_, ?_⟩ <;>
      (rw [← key, ← er, ← e24]; simp [A.put, upd, A.rz])
  | _ => cases hin

theorem SameR.vrep {k : Nat → Bool} {s : S} {m' : A} (h : SameR m m') (hv : VRep k s m) : VRep k s m' := fun v hv' hk => by
  rw [← hv v hv' hk]
  exact vget_congr h.2.1 (h.1 29 (by decide) (by decide)) fun p hp => h.1 p (phys_ok hp).2.1 (phys_ok hp).2.2.1

/-- The slice's claim for one check, at word `i`.  The end and the limit are below 2^63, as addresses are. -/
theorem check_impl {o : Op} (hin : InCheck o = true) (hok : o.ok) {k : Nat → Bool} {s : S}
    (hk : ∀ r ∈ srcsC o, k r = false) (h17 : k 17 = false) (h18 : k 18 = false) (hv : VRep k s m)
    (he : (endC s o).toNat < 2 ^ 63) (hlim : (s.reg 18).toNat < 2 ^ 63)
    (hpos : ∀ r ex, o = .gcCheckR r 1 ex → (s.reg r).toNat < 2 ^ 63) (hkind : ∀ r kind ex, o = .gcCheckR r kind ex → kind < 2)
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (emitC o).length) < 2 ^ 64) (hc : emitC o <+: code.drop i) :
    (∃ s', Mvmproof.step s o = .next s' ∧ (endC s o).toNat < (s.reg 18).toNat ∧
      Reach code base (i + (emitC o).length) m (fun m' => VRep k s' m' ∧ FlagsOk s' m' ∧ s'.mem = s.mem ∧ SameR m m')) ∨
    (∃ s', Mvmproof.step s o = .gc s' ∧ (s.reg 18).toNat ≤ (endC s o).toNat ∧
      ∃ n m', run code base n m = some m' ∧ m'.pc = m.reg 28 ∧ (m'.reg 30).toNat = base + 4 * (i + (emitC o).length) ∧
        m'.reg 16 = endC s o ∧ VRep k s' m' ∧ FlagsOk s' m' ∧ s'.mem = s.mem ∧
        (∀ r, r ≠ 16 → r ≠ 17 → r ≠ 30 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp) := by
  have hstep : Mvmproof.step s o = if slt (endC s o) (s.reg 18) then .next s.clobber else .gc s.clobber := by
    cases o with
    | gcCheck => rfl
    | gcCheckN n ex => rfl
    | gcCheckR r kind ex => rfl
    | _ => cases hin
  rw [slt_lt he hlim] at hstep
  obtain ⟨pre, p, hform, hp31, hS⟩ := seg_endC hin hok
  rw [hform] at hb hc ⊢
  have hlen : (pre ++ checkT p).length = pre.length + 3 := by rw [List.length_append]; rfl
  rw [hlen, ← Nat.add_assoc] at hb ⊢
  have h1 := (hS.reach hp (by omega) ((List.prefix_append _ _).trans hc)).mono (Q' := fun m1 => SameR m m1 ∧ m1.reg 16 = endC s o ∧ m1.reg p = endC s o)
    fun m1 h => h k s hv hk h17 hpos hkind
  have e25 : m.reg 25 = s.reg 18 := hv 18 (by decide) h18
  obtain ⟨n1, m1, hr1, hp1, a1, a2, a3⟩ := h1
  have h2 := reach_checkT hp31 hp1 hb (prefix_right hc)
  rw [a3, a1.1 25 (by decide) (by decide), e25] at h2
  by_cases hlt : (endC s o).toNat < (s.reg 18).toNat
  · left
    rw [if_pos (by simpa using hlt)] at hstep
    rw [if_pos hlt] at h2
    obtain ⟨n2, m2, hr2, hp2, b1, b2⟩ := h2
    have hs : SameR m m2 := ⟨fun r r1 r2 => by rw [b1.1 r r1 r2, a1.1 r r1 r2], by rw [b1.2.1, a1.2.1], by rw [b1.2.2, a1.2.2]⟩
    exact ⟨_, hstep, hlt, n1 + n2, m2, by rw [run_add, hr1]; exact hr2, hp2, hs.vrep hv, flagsOk_none _ rfl rfl, rfl, hs⟩
  · right
    rw [if_neg (by simpa using hlt)] at hstep
    rw [if_neg hlt] at h2
    obtain ⟨n2, m2, hr2, hp2, b1, b2, b3, b4⟩ := h2
    refine ⟨_, hstep, by omega, n1 + n2, m2, by rw [run_add, hr1]; exact hr2, by rw [hp2, a1.1 28 (by decide) (by decide)], b1,
      by rw [b2 16 (by decide), a2], fun v hv' hkv => ?_, flagsOk_none _ rfl rfl, rfl,
      fun r r1 r2 r3 => by rw [b2 r r3, a1.1 r r1 r2], by rw [b3, a1.2.1], by rw [b4, a1.2.2]⟩
    show vget m2 v = s.reg v
    rw [← hv v hv' hkv]
    refine vget_congr (by rw [b3, a1.2.1]) (by rw [b2 29 (by decide), a1.1 29 (by decide) (by decide)]) fun q hq => ?_
    have hq' := phys_ok hq
    rw [b2 q (by omega), a1.1 q hq'.2.1 hq'.2.2.1]

end A64proof
