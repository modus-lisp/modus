import A64proof.Proofs.Reads

/-!
# Slice 3: `setcar setcdr obj-set aset store`

`ImplW o rd`: from a state that represents `s`, memory included, and in which every address the
op writes is outside the frame's spill slots (`Readable`), the template runs to a state that
represents `step s o`: every vreg as it was, the word (or its low bytes) stored, and nothing
else in memory changed.  These are the arms without the card mark and the shared-store guard,
which the translator puts around them in builds that have those (`docs/plan.md` 3).
-/

namespace A64proof
open Mvmproof

variable [Loc]

/-! ## The store instruction -/

theorem dec_stur {sz t n o : Nat} (hs : sz < 4) (ht : t < 32) (hn : n < 32) (ho : o < 512) :
    decode (eStur sz t n o).toNat = some (.stur sz t n (sext o 9)) := by
  unfold eStur
  rw [enc_toNat (by omega)]
  unfold decode
  repeat (first | rw [if_pos (by simp only [fld_def]; omega)] | rw [if_neg (by simp only [fld_def]; omega)])
  simp only [fld_def, Option.some.injEq, I.stur.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · congr 1; omega

theorem ex_stur {m : A} {sz t n : Nat} {off : Int} (ht : t < 31) (hn : n < 31) : exec (.stur sz t n off) m =
    { m with pc := m.pc + 4, mem := writeN m.mem (m.reg n + UInt64.ofInt off) (m.reg t) (2 ^ sz) } := by
  simp only [exec, rs_of hn, rz_of ht]

/-! ## Memory -/

theorem writeN_8 (m : Nat → UInt8) (a v : UInt64) : writeN m a v 8 = write64 m a v := rfl

theorem writeN_out (m : Nat → UInt8) {a v x : UInt64} {w : Nat} (h : w ≤ (x - a).toNat) :
    writeN m a v w x.toNat = m x.toNat := by
  unfold writeN; rw [UInt64.ofNat_toNat, if_neg (by omega)]

theorem writeN_agree {f g : Nat → UInt8} (a v : UInt64) (w : Nat) {x : UInt64} (h : f x.toNat = g x.toNat) :
    writeN f a v w x.toNat = writeN g a v w x.toNat := by
  unfold writeN; split
  · rfl
  · exact h

theorem read64_agree {f g : Nat → UInt8} {a : UInt64}
    (h : ∀ i : Nat, i < 8 → f (a + i.toUInt64).toNat = g (a + i.toUInt64).toNat) : read64 f a = read64 g a := by
  rw [← readZ_8, ← readZ_8]
  unfold Mvmproof.readZ
  congr 1
  exact foldr_agree _ fun i hi => by rw [h i (List.mem_range.mp hi)]

/-- A write of `Readable` bytes misses the byte `i` of a spill slot. -/
theorem slot_missed {a b : UInt64} {w i : Nat} (hi : i < 8)
    (h : ∀ j : Nat, j < w → 8 ≤ (a + j.toUInt64 - b).toNat) : w ≤ (b + i.toUInt64 - a).toNat := by
  refine Nat.le_of_not_lt fun hlt => ?_
  have h1 := h _ hlt
  have e : a + (b + i.toUInt64 - a).toNat.toUInt64 - b = i.toUInt64 := by
    rw [show (b + i.toUInt64 - a).toNat.toUInt64 = b + i.toUInt64 - a from UInt64.ofNat_toNat]
    apply UInt64.toNat_inj.mp
    simp only [toNat_sub, toNat_add]
    have := a.toNat_lt; have := b.toNat_lt; have := i.toUInt64.toNat_lt
    omega
  rw [e] at h1
  have : i.toUInt64.toNat = i := by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega
  omega

/-! ## What a store arm does -/

/-- `m'` is `m` with the low `w` bytes of `v` at `a`; the free registers may have changed. -/
def WrM (a v : UInt64) (w : Nat) (m m' : A) : Prop :=
  (∀ r, ¬ free r → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.fl = m.fl ∧ m'.mem = writeN m.mem a v w

theorem WrM.rep {k : Nat → Bool} {s s' : S} {a v : UInt64} {w : Nat} {m m' : A} (h : WrM a v w m m')
    (hr : VRep k s m) (hm : MemRep s m) (ho : Readable m a w) (e1 : s'.reg = s.reg)
    (e2 : s'.mem = writeN s.mem a v w) : VRep k s' m' ∧ MemRep s' m' := by
  have e29 : m'.reg 29 = m.reg 29 := h.1 29 (by unfold free; omega)
  refine ⟨fun r hrr hk => ?_, fun x hx => ?_⟩
  · rw [e1, ← hr r hrr hk]
    unfold vget
    cases hp : phys r with
    | some p => exact h.1 p (phys_nfree hp)
    | none =>
      simp only
      rw [vslot_eq e29, h.2.2.2]
      refine read64_agree fun i hi => writeN_out _ (slot_missed hi fun j hj => ?_)
      rcases phys_none hrr hp with rfl | rfl
      · exact (ho j hj).1
      · exact (ho j hj).2
  · have hx' : Out m x := by unfold Out at hx ⊢; rwa [vslot_eq e29, vslot_eq e29] at hx
    rw [e2, h.2.2.2]; exact writeN_agree _ _ _ (hm x hx')

/-- The addresses an instruction writes, with their widths in bytes. -/
def writes (s : S) : Op → List (UInt64 × Nat)
  | .setcar d _ => [(s.reg d - 1, 8)]
  | .setcdr d _ => [(s.reg d + 7, 8)]
  | .objSet o idx _ => [(s.reg o + UInt64.ofNat (8 * idx + 7), 8)]
  | .aset o i _ => [(s.reg o + (s.reg i <<< 2) + 7, 8)]
  | .store a _ w => [(s.reg a, 2 ^ w)]
  | _ => []

/-- Registers outside the vregs and `free`, SP, and memory outside what `o` writes, stay. -/
def FrameW (s : S) (o : Op) (m m' : A) : Prop :=
  (∀ r, keep r → ¬ free r → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
  ∀ x : UInt64, (∀ p ∈ writes s o, p.2 ≤ (x - p.1).toNat) → m'.mem x.toNat = m.mem x.toNat

def ImplW (o : Op) (rd : List Nat) : Prop :=
  ∀ (k : Nat → Bool) (s s' : S), Mvmproof.step s o = .next s' → (∀ r ∈ rd, k r = false) →
    Seg (emit o) (fun m m' => VRep k s m → MemRep s m → (∀ p ∈ writes s o, Readable m p.1 p.2) → FlagsOk s m →
      VRep k s' m' ∧ FlagsOk s' m' ∧ FrameW s o m m' ∧ MemRep s' m')

theorem arm_implW {o : Op} {rd : List Nat} {w : Nat} {a v : A → UInt64} {a' v' : S → UInt64}
    (hem : Seg (emit o) (fun m m' => WrM (a m) (v m) w m m'))
    (hw : ∀ s, writes s o = [(a' s, w)])
    (hs : ∀ s, ∃ s1, Mvmproof.step s o = .next s1 ∧ s1.reg = s.reg ∧ s1.mem = writeN s.mem (a' s) (v' s) w ∧
      ((s1.cc = s.cc ∧ s1.v = s.v) ∨ (s1.cc = none ∧ s1.v = none)))
    (hav : ∀ k s m, VRep k s m → (∀ r ∈ rd, k r = false) → a m = a' s ∧ v m = v' s) : ImplW o rd := by
  intro k s s' hst hk
  obtain ⟨s1, h1, h2, h3, h4⟩ := hs s
  rw [h1] at hst; cases hst
  refine hem.mono fun m m' h hv hm ho hf => ?_
  obtain ⟨ea, ev⟩ := hav k s m hv hk
  rw [ea, ev] at h
  have ho' := ho (a' s, w) (by rw [hw]; exact List.mem_singleton.mpr rfl)
  obtain ⟨r1, r2⟩ := h.rep hv hm ho' h2 h3
  refine ⟨r1, ?_, ⟨fun r _ hr => h.1 r hr, h.2.1, fun x hx => ?_⟩, r2⟩
  · rcases h4 with h4 | h4
    · exact flagsOk_keep h4.1 h4.2 h.2.2.1 hf
    · exact flagsOk_none _ h4.1 h4.2
  · rw [h.2.2.2]; exact writeN_out _ (hx (a' s, w) (by rw [hw]; exact List.mem_singleton.mpr rfl))

/-! ## Two operands -/

/-- Both operands in their registers; only the scratch registers changed. -/
def Two (a b : Nat) (pa pb : Nat) (m m' : A) : Prop :=
  m'.reg pa = vget m a ∧ m'.reg pb = vget m b ∧ (∀ r, r ≠ 16 → r ≠ 17 → m'.reg r = m.reg r) ∧
  m'.mem = m.mem ∧ m'.sp = m.sp ∧ m'.fl = m.fl

theorem seg_two {a b s1 s2 : Nat} (ha : okReg a) (hb : okReg b) (h : (s1 = 16 ∧ s2 = 17) ∨ (s1 = 17 ∧ s2 = 16)) :
    Seg ((ensureSrc a s1).1 ++ (ensureSrc b s2).1) (Two a b (ensureSrc a s1).2 (ensureSrc b s2).2) := by
  refine ((seg_ensure ha (by omega)).seq (seg_ensure hb (by omega))).mono ?_
  rintro m m2 ⟨m1, ⟨a1, a2, a3, a4, a5⟩, b1, b2, b3, b4, b5⟩
  have hne : (ensureSrc a s1).2 ≠ s2 := by
    rcases ensure_reg a s1 with e | e
    · rw [e]; omega
    · have := phys_ok e; omega
  refine ⟨by rw [b2 _ hne, a1], ?_, fun r h1 h2 => ?_, by rw [b3, a3], by rw [b4, a4], by rw [b5, a5]⟩
  · rw [b1]
    exact vget_congr a3 (a2 29 (by omega)) fun p hp => a2 p (by have := phys_ok hp; omega)
  · rw [b2 r (by omega), a2 r (by omega)]

theorem ens_lt (v : Nat) {sc : Nat} (h : sc = 16 ∨ sc = 17) : (ensureSrc v sc).2 < 31 := by
  rcases ensure_reg v sc with e | e
  · omega
  · have := phys_ok e; omega

/-! ## `setcar setcdr store` -/

/-- `stur` of Vr at `[Vd + off]`, `off` in the instruction. -/
theorem seg_st {d r sz o : Nat} {off : UInt64} (hd : okReg d) (hr : okReg r) (hs : sz < 4) (ho : o < 512)
    (e : UInt64.ofInt (sext o 9) = off) :
    Seg ((ensureSrc d 16).1 ++ (ensureSrc r 17).1 ++ [eStur sz (ensureSrc r 17).2 (ensureSrc d 16).2 o])
      (fun m m' => WrM (vget m d + off) (vget m r) (2 ^ sz) m m' ∧ m'.reg (ensureSrc d 16).2 = vget m d) := by
  have h1 := ens_lt d (Or.inl rfl); have h2 := ens_lt r (Or.inr rfl)
  refine ((seg_two hd hr (Or.inl ⟨rfl, rfl⟩)).seq (seg_w (dec_stur hs (by omega) (by omega) ho))).mono ?_
  rintro m m2 ⟨m1, ⟨a1, a2, a3, a4, a5, a6⟩, rfl⟩
  rw [ex_stur h2 h1, a1, a2, e, a4]
  exact ⟨⟨fun q hq => a3 q (fun e => hq (by unfold free; omega)) (fun e => hq (by unfold free; omega)), a5, a6, rfl⟩, rfl⟩

/-- `seg_st` without where the pointer is. -/
theorem seg_st1 {d r sz o : Nat} {off : UInt64} (hd : okReg d) (hr : okReg r) (hs : sz < 4) (ho : o < 512)
    (e : UInt64.ofInt (sext o 9) = off) :
    Seg ((ensureSrc d 16).1 ++ (ensureSrc r 17).1 ++ [eStur sz (ensureSrc r 17).2 (ensureSrc d 16).2 o])
      (fun m m' => WrM (vget m d + off) (vget m r) (2 ^ sz) m m') := (seg_st hd hr hs ho e).mono fun _ _ h => h.1

theorem setcar_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : ImplW (.setcar d r) [d, r] :=
  arm_implW (a' := fun s => s.reg d - 1) (v' := fun s => s.reg r)
    (seg_st1 (off := UInt64.ofInt (-1)) hd hr (sz := 3) (by decide) (by decide) (by decide)) (fun _ => rfl)
    (fun s => ⟨_, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩)
    fun k s m hv hk => by
      rw [hv d hd (hk d (by simp)), hv r hr (hk r (by simp)), show UInt64.ofInt (-1) = -1 by decide,
        ← UInt64.sub_eq_add_neg]
      exact ⟨rfl, rfl⟩

theorem setcdr_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : ImplW (.setcdr d r) [d, r] :=
  arm_implW (a' := fun s => s.reg d + 7) (v' := fun s => s.reg r)
    (seg_st1 (off := 7) hd hr (sz := 3) (by decide) (by decide) (by decide)) (fun _ => rfl)
    (fun s => ⟨_, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩)
    fun k s m hv hk => by
      rw [hv d hd (hk d (by simp)), hv r hr (hk r (by simp))]; exact ⟨rfl, rfl⟩

theorem store_impl {a r w : Nat} (ha : okReg a) (hr : okReg r) (hw : w < 4) : ImplW (.store a r w) [a, r] :=
  arm_implW (a' := fun s => s.reg a) (v' := fun s => s.reg r)
    (seg_st1 (off := 0) ha hr hw (by decide) (by decide)) (fun _ => rfl)
    (fun s => ⟨_, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩)
    fun k s m hv hk => by
      rw [hv a ha (hk a (by simp)), hv r hr (hk r (by simp)), UInt64.add_zero]; exact ⟨rfl, rfl⟩

/-! ## `obj-set` -/

theorem seg_objSetTail {idx ps po : Nat} (hi : idx < 256) (h1 : ps < 31) (h2 : po < 31) (h1' : ps ≠ 9) (h2' : po ≠ 9) :
    Seg (objSetTail idx ps po) (fun m m' =>
      WrM (m.reg po + UInt64.ofNat (8 * idx + 7)) (m.reg ps) 8 m m' ∧ (∀ q, q ≠ 9 → m'.reg q = m.reg q) ∧
      (¬ 8 * idx + 7 ≤ 255 → m'.reg 9 = m.reg po + UInt64.ofNat (8 * idx + 7))) := by
  unfold objSetTail
  split
  · refine (seg_w (dec_stur (sz := 3) (by decide) (by omega) (by omega) (by omega))).mono fun m m' h => ?_
    subst h
    rw [ex_stur h1 h2]
    have : UInt64.ofInt (sext (8 * idx + 7) 9) = UInt64.ofNat (8 * idx + 7) := by
      unfold sext; rw [if_pos (by omega)]; exact ofInt_nat _
    rw [this]
    exact ⟨⟨fun _ _ => rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun h => absurd (by assumption) h⟩
  · refine ((seg_loadImm (rd := 9) (v := 8 * idx + 7) (by decide) (by omega)).seq
      (seg_cons (dec_addReg (by decide) (by omega) (by decide))
        (seg_w (dec_stur (sz := 3) (by decide) (by omega) (by decide) (by decide))))).mono ?_
    rintro m m' ⟨m1, ⟨a1, a2, a3, a4⟩, rfl⟩
    rw [ex_addR (by decide), rz_of h2, rz_of (by decide), ex_stur h1 (by decide)]
    refine ⟨⟨fun q hq => ?_, a3, a4, ?_⟩, fun q hq => by simp [A.put, a1, upd, hq], fun _ => by simp [A.put, a1, upd, h2']⟩
    · have : q ≠ 9 := fun e => hq (by unfold free; omega)
      simp [A.put, a1, upd, this]
    · simp only [A.put, upd, a1, a2, h1', h2', if_true, if_false]
      rw [show UInt64.ofInt (sext 0 9) = 0 by decide, UInt64.add_zero]

theorem ens_ne9 (v : Nat) {sc : Nat} (h : sc = 16 ∨ sc = 17) : (ensureSrc v sc).2 ≠ 9 := by
  rcases ensure_reg v sc with e | e
  · omega
  · have := (phys_ok e).2.2.2; unfold keep at this; omega

theorem objSet_impl {o idx r : Nat} (ho : okReg o) (hr : okReg r) (hi : idx < 256) : ImplW (.objSet o idx r) [o, r] := by
  refine arm_implW (w := 8) (a := fun m => vget m o + UInt64.ofNat (8 * idx + 7)) (v := fun m => vget m r)
    (a' := fun s => s.reg o + UInt64.ofNat (8 * idx + 7)) (v' := fun s => s.reg r) ?_ (fun _ => rfl)
    (fun s => ⟨_, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩)
    fun k s m hv hk => by
      rw [hv o ho (hk o (by simp)), hv r hr (hk r (by simp))]; exact ⟨rfl, rfl⟩
  refine ((seg_two hr ho (Or.inr ⟨rfl, rfl⟩)).seq (seg_objSetTail hi (ens_lt r (Or.inr rfl)) (ens_lt o (Or.inl rfl))
    (ens_ne9 r (Or.inr rfl)) (ens_ne9 o (Or.inl rfl)))).mono ?_
  rintro m m2 ⟨m1, ⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4⟩, -⟩
  rw [a1, a2, a4] at b4
  exact ⟨fun q hq => by rw [b1 q hq, a3 q (fun e => hq (by unfold free; omega)) (fun e => hq (by unfold free; omega))],
    by rw [b2, a5], by rw [b3, a6], b4⟩

/-! ## `aset` -/

theorem seg_aset {o i r : Nat} (ho : okReg o) (hi : okReg i) (hr : okReg r) :
    Seg (emit (.aset o i r)) (fun m m' => WrM (vget m o + (vget m i <<< 2) + 7) (vget m r) 8 m m' ∧
      m'.reg 16 = vget m o + (vget m i <<< 2) + 7) := by
  have h1 := ens_lt o (Or.inl rfl); have h2 := ens_lt i (Or.inr rfl); have h3 := ens_lt r (Or.inr rfl)
  have h2' : (ensureSrc i 17).2 ≠ 16 := by
    rcases ensure_reg i 17 with e | e
    · omega
    · exact (phys_ok e).2.1
  have h3' : (ensureSrc r 17).2 ≠ 16 := by
    rcases ensure_reg r 17 with e | e
    · omega
    · exact (phys_ok e).2.1
  refine ((seg_two ho hi (Or.inl ⟨rfl, rfl⟩)).seq
    (seg_cons (dec_addImm (d := 16) (n := (ensureSrc o 16).2) (i := 7) (by decide) (by omega) (by decide))
      (seg_cons (dec_addLsl (d := 16) (n := 16) (m := (ensureSrc i 17).2) (k := 2) (by decide) (by decide) (by omega)
          (by decide) (by decide))
        ((seg_ensure hr (Or.inr rfl)).seq
          (seg_w (dec_stur (sz := 3) (n := 16) (o := 0) (by decide) (by omega) (by decide) (by decide))))))).mono ?_
  rintro m m4 ⟨m1, ⟨a1, a2, a3, a4, a5, a6⟩, m3, ⟨b1, b2, b3, b4, b5⟩, rfl⟩
  rw [ex_addI (by decide) (by omega), ex_addlsl (by decide) (by decide) h2] at b1 b2 b3 b4 b5
  rw [ex_stur h3 (by decide)]
  have e16 : m3.reg 16 = vget m o + (vget m i <<< 2) + 7 := by
    rw [b2 16 (by decide)]
    simp only [A.put, upd, if_true, if_neg h2']
    rw [a1, a2, UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat 7), ← UInt64.add_assoc]; rfl
  have er : m3.reg (ensureSrc r 17).2 = vget m r := by
    rw [b1]
    refine vget_congr a4 ?_ fun p hp => ?_
    · simp [A.put, upd, a3 29 (by decide) (by decide)]
    · have := phys_ok hp
      simp [A.put, upd, this.2.1, a3 p this.2.1 this.2.2.1]
  have em : m3.mem = m.mem := by rw [b3]; exact a4
  refine ⟨⟨fun q hq => ?_, (show _ = m3.sp from rfl).trans (b4.trans a5),
    (show _ = m3.fl from rfl).trans (b5.trans a6), ?_⟩, e16⟩
  · have q16 : q ≠ 16 := fun e => hq (by unfold free; omega)
    have q17 : q ≠ 17 := fun e => hq (by unfold free; omega)
    show m3.reg q = m.reg q
    rw [b2 q q17]; simp [A.put, upd, q16, a3 q q16 q17]
  · show writeN m3.mem (m3.reg 16 + _) _ _ = _
    rw [e16, er, em, show UInt64.ofInt (sext 0 9) = 0 by decide, UInt64.add_zero]

theorem aset_impl {o i r : Nat} (ho : okReg o) (hi : okReg i) (hr : okReg r) : ImplW (.aset o i r) [o, i, r] :=
  arm_implW (w := 8) (a := fun m => vget m o + (vget m i <<< 2) + 7) (v := fun m => vget m r)
    (a' := fun s => s.reg o + (s.reg i <<< 2) + 7) (v' := fun s => s.reg r)
    ((seg_aset ho hi hr).mono fun _ _ h => h.1) (fun _ => rfl)
    (fun s => ⟨_, rfl, rfl, rfl, .inr ⟨rfl, rfl⟩⟩)
    fun k s m hv hk => by
      rw [hv o ho (hk o (by simp)), hv i hi (hk i (by simp)), hv r hr (hk r (by simp))]; exact ⟨rfl, rfl⟩

/-! ## The slice -/

def InSlice3 : Op → Bool
  | .setcar .. | .setcdr .. | .objSet .. | .aset .. | .store .. => true
  | _ => false

def srcs3 : Op → List Nat
  | .setcar d r | .setcdr d r | .store d r _ | .objSet d _ r => [d, r]
  | .aset o i r => [o, i, r]
  | _ => []

theorem slice3 (o : Op) (hs : InSlice3 o = true) (h : o.ok) : ImplW o (srcs3 o) := by
  cases o with
  | setcar => exact setcar_impl h.1 h.2
  | setcdr => exact setcdr_impl h.1 h.2
  | objSet => exact objSet_impl h.1 h.2.1 h.2.2
  | aset => exact aset_impl h.1 h.2.1 h.2.2
  | store => exact store_impl h.1 h.2.1 h.2.2
  | _ => cases hs

end A64proof
