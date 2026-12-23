import A64proof.Proofs.CmpImm

/-!
# Heap reads and type tests: the pieces

**Memory.**  The MVM state's `mem` is the machine's memory outside the two spill slots (`Out`),
and `MemRep s m` says the two agree there.  A read is proved for an address whose bytes are
`Out` (`Readable`): a pointer into its own frame's spill slots is not a heap pointer.

**Jumps.**  `seg_bif` and `seg_skip` are the forward jumps inside a template; `seg_cons` is one
more straight-line instruction in front.

**Shape.**  Every arm here is `rrB sc body d r`: Vs into a register, a body that computes the
result in Vd's register (or `sc`), the spill store.  `BodyOut` is what a body does; `WrH` what
the arm does.  Bodies may use x9, x10, x14, x16 and x17 (`free`).
-/

namespace A64proof
open Mvmproof

/-! ## Decoding -/

theorem dec_tagBits {d n w : Nat} (hd : d < 32) (hn : n < 32) (h0 : 0 < w) (hw : w < 63) :
    decode (eTagBits d n w).toNat = some (.ubfiz d n 1 w) := by
  unfold eTagBits
  rw [dec_ubfm hd hn (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 2; omega

theorem dec_addLsl {d n m k : Nat} (hd : d < 32) (hn : n < 32) (hm : m < 32) (h0 : 0 < k) (hk : k < 64) :
    decode (eAddLsl d n m k).toNat = some (.addlsl d n m k) := by
  unfold eAddLsl
  rw [enc_toNat (by omega)]
  unfold decode
  repeat (first | rw [if_pos (by simp only [fld_def]; omega)] | rw [if_neg (by simp only [fld_def]; omega)])
  simp only [fld_def, Option.some.injEq, I.addlsl.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem dec_csel {d n m c : Nat} (hd : d < 32) (hn : n < 32) (hm : m < 32) (hc : c < 16) :
    decode (eCsel d n m c).toNat = some (.csel d n m c) := by
  unfold eCsel
  rw [enc_toNat (by omega)]
  unfold decode
  repeat (first | rw [if_pos (by simp only [fld_def]; omega)] | rw [if_neg (by simp only [fld_def]; omega)])
  simp only [fld_def, Option.some.injEq, I.csel.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem dec_ldur {sz t n o : Nat} (hs : sz < 4) (ht : t < 32) (hn : n < 32) (ho : o < 512) :
    decode (eLdur sz t n o).toNat = some (.ldur sz t n (sext o 9)) := by
  unfold eLdur
  rw [enc_toNat (by omega)]
  unfold decode
  repeat (first | rw [if_pos (by simp only [fld_def]; omega)] | rw [if_neg (by simp only [fld_def]; omega)])
  simp only [fld_def, Option.some.injEq, I.ldur.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · congr 1; omega

theorem dec_bTo {k : Nat} (hk : k < 1024) : decode (eBTo k).toNat = some (.b k) := by
  unfold eBTo
  rw [enc_toNat (by omega)]
  unfold decode
  repeat (first | rw [if_pos (by simp only [fld_def]; omega)] | rw [if_neg (by simp only [fld_def]; omega)])
  rw [show fld (0x14000000 + k) 0 26 = k by simp only [fld_def]; omega]
  unfold sext; rw [if_pos (by omega)]

theorem dec_bcondTo {c k : Nat} (hc : c < 16) (hk : k < 1024) : decode (eBcondTo c k).toNat = some (.bcond c k) := by
  unfold eBcondTo
  rw [enc_toNat (by omega)]
  unfold decode
  repeat (first | rw [if_pos (by simp only [fld_def]; omega)] | rw [if_neg (by simp only [fld_def]; omega)])
  rw [show fld (0x54000000 + k * 32 + c) 5 19 = k by simp only [fld_def]; omega,
    show fld (0x54000000 + k * 32 + c) 0 4 = c by simp only [fld_def]; omega]
  unfold sext; rw [if_pos (by omega)]

/-! ## What the new instructions do -/

section
variable {m : A} {d n r k : Nat}
theorem ex_ubfiz {lsb w : Nat} (hd : d < 31) (hn : n < 31) : exec (.ubfiz d n lsb w) m =
    m.put d (UInt64.ofNat ((m.reg n).toNat % 2 ^ w * 2 ^ lsb)) := by
  simp only [exec, A.wz, rz_of hn]; rw [if_neg (by omega)]; rfl
theorem ex_addlsl (hd : d < 31) (hn : n < 31) (hr : r < 31) : exec (.addlsl d n r k) m =
    m.put d (m.reg n + (m.reg r <<< k.toUInt64)) := by
  simp only [exec, A.wz, rz_of hn, rz_of hr]; rw [if_neg (by omega)]; rfl
theorem ex_csel {c : Nat} (hd : d < 31) : exec (.csel d n r c) m =
    m.put d (if m.cond c then m.rz n else m.rz r) := by
  simp only [exec, A.wz]; rw [if_neg (by omega)]; rfl
theorem ex_ldur {sz : Nat} {off : Int} (hd : d < 31) (hn : n < 31) : exec (.ldur sz d n off) m =
    m.put d (readZ m.mem (m.reg n + UInt64.ofInt off) (2 ^ sz)) := by
  simp only [exec, A.wz, rs_of hn]; rw [if_neg (by omega)]; rfl
end

/-! ## Jumps -/

/-- One more straight-line instruction in front. -/
theorem seg_cons {w : UInt32} {i : I} {c : List UInt32} {R : A → A → Prop} (hd : decode w.toNat = some i)
    (h : Seg c R) (hb : ∀ off, i ≠ .b off := by intro _ h; cases h)
    (hc : ∀ c off, i ≠ .bcond c off := by intro _ _ h; cases h) :
    Seg (w :: c) (fun m m' => R (exec i m) m') :=
  ((seg_w hd hb hc).seq h).mono fun _ _ ⟨_, e, hr⟩ => e ▸ hr

theorem ofInt_nat (n : Nat) : UInt64.ofInt (n : Int) = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.ofInt, UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega

theorem pc_jump {pc : UInt64} {base i k : Nat} (hp : pc.toNat = base + 4 * i) (hb : base + 4 * (i + k) < 2 ^ 64) :
    (pc + UInt64.ofInt (4 * (k : Int))).toNat = base + 4 * (i + k) := by
  have e : UInt64.ofInt (4 * (k : Int)) = UInt64.ofNat (4 * k) := by
    rw [show (4 * (k : Int)) = ((4 * k : Nat) : Int) by omega]; exact ofInt_nat _
  rw [e, toNat_add, UInt64.toNat_ofNat', hp]; omega

theorem jump_step {code : List UInt32} {base i : Nat} {m : A} {w : UInt32} {c : List UInt32} {ins : I}
    (hd : decode w.toNat = some ins) (hp : m.pc.toNat = base + 4 * i) (hc : (w :: c) <+: code.drop i) :
    run code base 1 m = some (exec ins m) := by
  have hw : code[i]? = some w := by
    obtain ⟨t, ht⟩ := hc
    have := congrArg (·[0]?) ht
    simp only [List.cons_append, List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at this
    exact this.symm
  have hf : fetch code base m.pc.toNat = some w := by
    unfold fetch; rw [if_pos (by omega)]
    rw [show (m.pc.toNat - base) / 4 = i by omega]; exact hw
  simp only [run, mstep, hf]; simp [hd]

theorem prefix_right {t e code : List UInt32} {i : Nat} (h : (t ++ e) <+: code.drop i) :
    e <+: code.drop (i + t.length) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, by rw [← List.drop_drop, ← hx, List.append_assoc, List.drop_left]⟩

/-- `b.c` over `t`: to `e` when `c` holds, else through `t ++ e`. -/
theorem seg_bif {w : UInt32} {c k : Nat} {t e : List UInt32} {R1 R2 : A → A → Prop}
    (hd : decode w.toNat = some (.bcond c k)) (hk : k = t.length + 1) (h1 : Seg (t ++ e) R1) (h2 : Seg e R2) :
    Seg (w :: (t ++ e)) (fun m m' => ∃ pc, if m.cond c then R2 { m with pc := pc } m' else R1 { m with pc := pc } m') := by
  intro code base i m hp hb hc
  have hs := jump_step hd hp hc
  have hc1 : (t ++ e) <+: code.drop (i + 1) := prefix_right (t := [w]) hc
  have hc2 : e <+: code.drop (i + k) := by
    have := prefix_right hc1; rw [hk]; rwa [show i + 1 + t.length = i + (t.length + 1) by omega] at this
  simp only [List.length_cons, List.length_append] at hb ⊢
  by_cases h : m.cond c = true
  · have hx : exec (.bcond c k) m = { m with pc := m.pc + UInt64.ofInt (4 * (k : Int)) } := by simp [exec, h]
    obtain ⟨n, m', hr, hp', hR⟩ := h2 code base (i + k) { m with pc := m.pc + UInt64.ofInt (4 * (k : Int)) }
      (pc_jump hp (by omega)) (by omega) hc2
    exact ⟨1 + n, m', by rw [run_add, hs, hx]; exact hr, by rw [hp']; omega, _, by rw [if_pos h]; exact hR⟩
  · have hx : exec (.bcond c k) m = { m with pc := m.pc + 4 } := by simp [exec, h]
    obtain ⟨n, m', hr, hp', hR⟩ := h1 code base (i + 1) { m with pc := m.pc + 4 }
      (by show (m.pc + 4).toNat = _; rw [toNat_add, hp]; simp; omega)
      (by simp only [List.length_append]; omega) hc1
    exact ⟨1 + n, m', by rw [run_add, hs, hx]; exact hr, by rw [hp']; simp only [List.length_append]; omega, _,
      by rw [if_neg h]; exact hR⟩

/-- `b` over `e`. -/
theorem seg_skip {w : UInt32} {k : Nat} {e : List UInt32} (hd : decode w.toNat = some (.b k))
    (hk : k = e.length + 1) : Seg (w :: e) (fun m m' => ∃ pc, m' = { m with pc := pc }) := by
  intro code base i m hp hb hc
  simp only [List.length_cons] at hb ⊢
  exact ⟨1, _, jump_step hd hp hc, by rw [← hk]; exact pc_jump hp (by omega), _, rfl⟩

/-! ## Memory -/

/-- `x` is in neither spill slot. -/
def Out (m : A) (x : UInt64) : Prop := 8 ≤ (x - vslot m 14).toNat ∧ 8 ≤ (x - vslot m 15).toNat

def MemRep (s : S) (m : A) : Prop := ∀ x : UInt64, Out m x → m.mem x.toNat = s.mem x.toNat

/-- The `w` bytes at `a` are outside the spill slots. -/
def Readable (m : A) (a : UInt64) (w : Nat) : Prop := ∀ i : Nat, i < w → Out m (a + i.toUInt64)

theorem foldr_agree {f g : Nat → Nat} : ∀ l : List Nat, (∀ i ∈ l, f i = g i) →
    l.foldr (fun i acc => f i + 256 * acc) 0 = l.foldr (fun i acc => g i + 256 * acc) 0
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.foldr]
    rw [h x (List.mem_cons_self), foldr_agree l fun i hi => h i (List.mem_cons_of_mem _ hi)]

theorem MemRep.readZ {s : S} {m : A} {a : UInt64} {w : Nat} (h : MemRep s m) (hr : Readable m a w) :
    readZ m.mem a w = readZ s.mem a w := by
  unfold Mvmproof.readZ
  congr 1
  exact foldr_agree _ fun i hi => by rw [h _ (hr i (List.mem_range.mp hi))]

theorem readZ_8 (m : Nat → UInt8) (a : UInt64) : readZ m a 8 = read64 m a := by
  simp only [readZ, read64, List.range, List.range.loop, List.foldr]
  have e : ∀ k : Nat, m (a + k.toUInt64).toNat = m (a + UInt64.ofNat k).toNat := fun _ => rfl
  rw [e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7]
  show UInt64.ofNat ((m (a + 0).toNat).toNat + 256 * ((m (a + 1).toNat).toNat + 256 * ((m (a + 2).toNat).toNat +
    256 * ((m (a + 3).toNat).toNat + 256 * ((m (a + 4).toNat).toNat + 256 * ((m (a + 5).toNat).toNat +
    256 * ((m (a + 6).toNat).toNat + 256 * ((m (a + 7).toNat).toNat + 256 * 0)))))))) = _
  congr 1
  omega

theorem MemRep.read {s : S} {m : A} {a : UInt64} (h : MemRep s m) (hr : Readable m a 8) :
    Mvmproof.readZ m.mem a 8 = read64 s.mem a := by rw [h.readZ hr, readZ_8]

/-! ## Writes -/

/-- What a body may use besides Vd's register. -/
def free (r : Nat) : Prop := r = 9 ∨ r = 10 ∨ r = 14 ∨ r = 16 ∨ r = 17

/-- `m'` is `m` with vreg `d` holding `w`; the free registers may have changed. -/
def WrH (d : Nat) (w : UInt64) (m m' : A) : Prop :=
  (∀ r, ¬ free r → phys d ≠ some r → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
  (∀ p, phys d = some p → m'.reg p = w ∧ m'.mem = m.mem) ∧
  (phys d = none → m'.mem = write64 m.mem (vslot m d) w)

/-- Registers outside the vregs and `free`, SP, and memory outside the spill slots, stay. -/
def FrameH (m m' : A) : Prop :=
  (∀ r, keep r → ¬ free r → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
  ∀ x : UInt64, Out m x → m'.mem x.toNat = m.mem x.toNat

theorem phys_nfree {v p : Nat} (h : phys v = some p) : ¬ free p := by
  have := phys_ok h; unfold keep at this; unfold free; omega

theorem WrH.r29 {d : Nat} {w : UInt64} {m m' : A} (h : WrH d w m m') : m'.reg 29 = m.reg 29 :=
  h.1 29 (by unfold free; omega) fun e => (phys_ok e).2.2.2 (by unfold keep; omega)

theorem vget_wrh_same {d : Nat} {w : UInt64} {m m' : A} (h : WrH d w m m') : vget m' d = w := by
  unfold vget
  cases hp : phys d with
  | some p => exact (h.2.2.1 p hp).1
  | none => rw [h.2.2.2 hp, vslot_eq h.r29]; exact read64_write64 _ _ _

theorem vget_wrh_other {d v : Nat} {w : UInt64} {m m' : A} (h : WrH d w m m') (hd : okReg d) (hv : okReg v)
    (hne : v ≠ d) (ho : v ≠ other d) : vget m' v = vget m v := by
  unfold vget
  cases hp : phys v with
  | some p =>
    simp only
    refine h.1 p (phys_nfree hp) fun e => ?_
    rcases phys_inj e hp with h1 | h1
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

theorem WrH.frame {d : Nat} {w : UInt64} {m m' : A} (hd : okReg d) (h : WrH d w m m') : FrameH m m' := by
  refine ⟨fun r hk hf => h.1 r hf fun e => (phys_ok e).2.2.2 hk, h.2.1, fun x ho => ?_⟩
  cases hq : phys d with
  | some q => rw [(h.2.2.1 q hq).2]
  | none =>
    rw [h.2.2.2 hq]
    rcases phys_none hd hq with rfl | rfl
    · exact write64_other _ _ _ x ho.1
    · exact write64_other _ _ _ x ho.2

/-- A write keeps the representation of `s.set d w`, registers and memory. -/
theorem WrH.rep {k : Nat → Bool} {s s' : S} {d : Nat} {w : UInt64} {m m' : A} (hd : okReg d) (h : WrH d w m m')
    (hr : VRep k s m) (hm : MemRep s m) (e1 : s'.reg = (s.set d w).reg) (e2 : s'.mem = s.mem) :
    VRep (kill k d) s' m' ∧ FrameH m m' ∧ MemRep s' m' := by
  refine ⟨fun v hv hk => ?_, h.frame hd, fun x ho => ?_⟩
  · rw [e1]
    unfold kill at hk
    by_cases e : v = d
    · subst e; rw [vget_wrh_same h]; simp [S.set, upd]
    · rw [if_neg e] at hk
      by_cases eo : v = other d
      · rw [if_pos eo] at hk; cases hk
      · rw [if_neg eo] at hk
        rw [vget_wrh_other h hd hv e eo, hr v hv hk]; simp [S.set, upd, e]
  · have ho' : Out m x := by unfold Out at ho ⊢; rwa [vslot_eq h.r29, vslot_eq h.r29] at ho
    rw [e2, (h.frame hd).2.2 x ho']; exact hm x ho'

/-! ## The arm around a body -/

/-- A body's operand register, and its destination register. -/
def Src (p : Nat) : Prop := p < 27 ∧ p ≠ 17 ∧ ¬ keep p
def Dst (pd : Nat) : Prop := pd < 27 ∧ ¬ keep pd

/-- A body computed `w` in `pd`. -/
def BodyOut (pd : Nat) (w : UInt64) (m m' : A) : Prop :=
  m'.reg pd = w ∧ (∀ r, ¬ free r → r ≠ pd → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp

theorem src_ok (r : Nat) : Src (ensureSrc r 16).2 := by
  rcases ensure_reg r 16 with h | h
  · rw [h]; unfold Src; decide
  · have := phys_ok h; exact ⟨this.1, this.2.2.1, this.2.2.2⟩

theorem dst_ok {sc : Nat} (hsc : sc = 16 ∨ sc = 17) (d : Nat) : Dst (dregS sc d) := by
  unfold dregS; cases h : phys d with
  | none => rcases hsc with rfl | rfl <;> (unfold Dst; decide)
  | some p => have := phys_ok h; exact ⟨this.1, this.2.2.2⟩

/-- `rrB`: `m1` is the state with Vs in its register; the body's value there lands in Vd. -/
theorem seg_rrB {sc : Nat} (hsc : sc = 16 ∨ sc = 17) {body : Nat → Nat → List UInt32} {w : Nat → A → UInt64}
    {F : A → A → Prop} {d r : Nat} (hd : okReg d) (hr : okReg r)
    (hF : ∀ m m1 m2 m', m1.fl = m.fl → m'.fl = m2.fl → F m1 m2 → F m m')
    (hb : ∀ pd p, Dst pd → Src p → Seg (body pd p) (fun m m' => BodyOut pd (w p m) m m' ∧ F m m')) :
    Seg (rrB sc body d r) (fun m m' => ∃ m1 p, m1.reg p = vget m r ∧ (∀ q, q ≠ 16 → m1.reg q = m.reg q) ∧
      m1.mem = m.mem ∧ WrH d (w p m1) m m' ∧ F m m') := by
  unfold rrB
  have hS : Seg (if (phys d).isNone then storeDst sc d else []) (fun m m' => m'.reg = m.reg ∧ m'.sp = m.sp ∧
      m'.fl = m.fl ∧ m'.mem = (if (phys d).isNone then write64 m.mem (vslot m d) (m.reg sc) else m.mem)) := by
    cases hp : phys d with
    | some p => exact seg_nil.mono fun m m' h => by subst h; simp
    | none =>
      simp only [Option.isNone_none, if_true, storeDst, hp]
      have h14 := phys_none hd hp
      have hoff : slotOff d < 32768 ∧ slotOff d % 8 = 0 := by rcases h14 with rfl | rfl <;> decide
      refine (seg_w (dec_str (by omega) (by decide) hoff.1 hoff.2)).mono fun m m' h => ?_
      subst h; rw [ex_str (by omega) (by decide)]
      exact ⟨rfl, rfl, rfl, rfl⟩
  refine (((seg_ensure hr (Or.inl rfl)).seq (hb _ _ (dst_ok hsc d) (src_ok r))).seq hS).mono ?_
  rintro m m' ⟨m2, ⟨m1, ⟨a1, a2, a3, a4, a5⟩, ⟨⟨b1, b2, b3, b4⟩, b5⟩⟩, s1, s2, s3, s4⟩
  have fsc : free sc := by unfold free; omega
  refine ⟨m1, _, a1, a2, a3, ⟨fun q hq hdq => ?_, by rw [s2, b4, a4], fun p hp => ?_, fun hp => ?_⟩, hF _ _ _ _ a5 s3 b5⟩
  · have hne : q ≠ dregS sc d := fun e => by
      unfold dregS at e; cases h : phys d with
      | none => rw [h] at e; exact hq (e ▸ fsc)
      | some x => rw [h] at e; exact hdq (by rw [h, e]; rfl)
    rw [s1, b2 q hq hne, a2 q fun e => hq (by unfold free; omega)]
  · have e : dregS sc d = p := by simp [dregS, hp]
    rw [e] at b1
    refine ⟨by rw [s1]; exact b1, ?_⟩
    rw [s4, hp]; simp [b3, a3]
  · have e : dregS sc d = sc := by simp [dregS, hp]
    have e29 : m2.reg 29 = m.reg 29 := by
      rw [b2 29 (by unfold free; omega) (by rw [e]; omega), a2 29 (by decide)]
    rw [e] at b1
    rw [s4, hp]; simp only [Option.isNone_none, if_true]
    rw [b1, b3, a3, vslot_eq e29]

end A64proof
