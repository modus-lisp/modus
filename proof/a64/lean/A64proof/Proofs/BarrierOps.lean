import A64proof.Proofs.Guard

/-!
# Slice 4: each tagged store, and `barrier_impl`
-/

namespace A64proof
open Mvmproof

variable [Loc]

variable {code : List UInt32} {base i j : Nat} {m : A} {Q Q' : A → Prop}

/-! ## The four stores -/

/-- The addresses whose cards an op marks, from one to the other. -/
def marks (s : S) : Op → UInt64 × UInt64
  | .setcar d _ | .setcdr d _ => (s.reg d, s.reg d)
  | .objSet o idx _ => if 8 * idx + 7 ≤ 255 then (s.reg o, s.reg o + 263)
      else (s.reg o + UInt64.ofNat (8 * idx + 7), s.reg o + UInt64.ofNat (8 * idx + 7))
  | .aset o i _ => (s.reg o + (s.reg i <<< 2) + 7, s.reg o + (s.reg i <<< 2) + 7)
  | _ => (0, 0)

theorem idx_ok : ∀ p < 28, ¬ (9 ≤ p ∧ p ≤ 15) → p ≠ 18 → cardRegs[cardIdx p]? = some p ∧ p ≠ 30 := by decide

theorem ens_idx (v : Nat) : cardRegs[cardIdx (ensureSrc v 16).2]? = some (ensureSrc v 16).2 ∧ (ensureSrc v 16).2 ≠ 30 := by
  refine idx_ok _ ?_ (ens_out v (Or.inl rfl)) ?_
  · rcases ensure_reg v 16 with e | e
    · omega
    · have := phys_ok e; omega
  · rcases ensure_reg v 16 with e | e
    · omega
    · have := (phys_ok e).2.2.2; unfold keep at this; omega

theorem GuardR.vget {r t : Nat} {m m' : A} (h : GuardR r t m m') (v : Nat) : vget m' v = vget m v :=
  vget_congr h.2.2.1 (h.1 29 (by decide) (by decide)) fun p hp => by
    have h1 := phys_ok hp; have h2 := h1.2.2.2; unfold keep at h2; exact h.1 p (by omega) (by omega)

/-- `WrM` after the guard. -/
theorem core_of {r t e : Nat} {a v lo hi : UInt64} {m m1 m2 : A} (h1 : GuardR r t m m1) (h2 : WrM a v 8 m1 m2)
    (he : Ent m2 e lo hi) : CoreR a v e lo hi m m2 := by
  obtain ⟨b1, b2, b3, b4⟩ := h2
  refine ⟨fun q hq h30 => ?_, by rw [b2, h1.2.1], fun h => by rw [b3, h1.2.2.2.1 h], by rw [b4, h1.2.2.1], he⟩
  rw [b1 q (by unfold free; omega), h1.1 q hq h30]

section
variable {d r : Nat} {g c : Int}

/-- A store of one template word after the guard: `setcar` and `setcdr`. -/
theorem core_cons {o : Op} {off : UInt64} (hd : okReg d) (hr : okReg r)
    (hs : Seg (emit o) (fun m m' => WrM (vget m d + off) (vget m r) 8 m m' ∧ m'.reg (ensureSrc d 16).2 = vget m d))
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (guardV r d g ++ emit o).length) < 2 ^ 64)
    (hc : (guardV r d g ++ emit o) <+: code.drop i) (hk : BarOk m)
    (hg : CallTo code base (i + (guardV r d g).length - 1) g guardSub) (hP : Pass m.mem m.tp (vget m r) (vget m d)) :
    Reach code base (i + (guardV r d g ++ emit o).length) m
      (CoreR (vget m d + off) (vget m r) (5 * cardIdx (ensureSrc d 16).2) (vget m d) (vget m d) m) := by
  rw [List.length_append, ← Nat.add_assoc] at hb ⊢
  refine ((guardV_run hr hd hp (by omega) ((List.prefix_append _ _).trans hc) hk.1 hg).1 hP).trans fun m1 hp1 h1 => ?_
  refine (hs.reach hp1 hb (prefix_right hc)).mono fun m2 ⟨h2, h3⟩ => ?_
  rw [h1.vget, h1.vget] at h2; rw [h1.vget] at h3
  exact core_of h1 h2 (.inr ⟨_, _, (ens_idx d).1, (ens_idx d).2, h3.symm, .inl ⟨rfl, rfl⟩⟩)

theorem core_aset {o i' : Nat} (ho : okReg o) (hi : okReg i') (hr : okReg r)
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (guardV r o g ++ emit (.aset o i' r)).length) < 2 ^ 64)
    (hc : (guardV r o g ++ emit (.aset o i' r)) <+: code.drop i) (hk : BarOk m)
    (hg : CallTo code base (i + (guardV r o g).length - 1) g guardSub) (hP : Pass m.mem m.tp (vget m r) (vget m o)) :
    Reach code base (i + (guardV r o g ++ emit (.aset o i' r)).length) m
      (CoreR (vget m o + (vget m i' <<< 2) + 7) (vget m r) (5 * cardIdx 16) (vget m o + (vget m i' <<< 2) + 7)
        (vget m o + (vget m i' <<< 2) + 7) m) := by
  rw [List.length_append, ← Nat.add_assoc] at hb ⊢
  refine ((guardV_run hr ho hp (by omega) ((List.prefix_append _ _).trans hc) hk.1 hg).1 hP).trans fun m1 hp1 h1 => ?_
  refine ((seg_aset ho hi hr).reach hp1 hb (prefix_right hc)).mono fun m2 ⟨h2, h3⟩ => ?_
  rw [h1.vget, h1.vget, h1.vget] at h2; rw [h1.vget, h1.vget] at h3
  exact core_of h1 h2 (.inr ⟨cardIdx 16, 16, by decide, by decide, h3.symm, .inl ⟨rfl, rfl⟩⟩)

/-- `obj-set`'s code between the guard and the mark. -/
def objMid (o idx r : Nat) : List UInt32 :=
  (ensureSrc o 16).1 ++ (objSetTail idx (ensureSrc r 17).2 (ensureSrc o 16).2 ++
    (if 8 * idx + 7 ≤ 255 then [] else [eMovReg 10 9]))

/-- `lo` and `hi` of `obj-set`, from the object. -/
def objMk (po : UInt64) (idx : Nat) : UInt64 × UInt64 :=
  if 8 * idx + 7 ≤ 255 then (po, po + 263) else (po + UInt64.ofNat (8 * idx + 7), po + UInt64.ofNat (8 * idx + 7))

/-- The mark's operand: for a large index the slot's address goes from x9 to x10. -/
theorem seg_opt9 (idx : Nat) : Seg (if 8 * idx + 7 ≤ 255 then [] else [eMovReg 10 9]) (fun m m' =>
    (∀ q, q ≠ 10 → m'.reg q = m.reg q) ∧ m'.sp = m.sp ∧ m'.fl = m.fl ∧ m'.mem = m.mem ∧
    (¬ 8 * idx + 7 ≤ 255 → m'.reg 10 = m.reg 9)) := by
  split
  · exact seg_nil.mono fun m m' e => by subst e; exact ⟨fun _ _ => rfl, rfl, rfl, rfl, fun h => absurd (by assumption) h⟩
  · refine (seg_w (dec_orrReg (d := 10) (n := 31) (m := 9) (by decide) (by decide) (by decide))).mono fun m m' e => ?_
    rw [ex_mov (by decide) (by decide)] at e
    subst e
    exact ⟨fun q h => by simp [A.put, upd, h], rfl, rfl, rfl, fun _ => by simp [A.put, upd]⟩

theorem core_objSet {o idx : Nat} (ho : okReg o) (hr : okReg r) (hidx : idx < 256)
    (hp : m.pc.toNat = base + 4 * i)
    (hb : base + 4 * (i + ((ensureSrc r 17).1 ++ (guardV r o g ++ objMid o idx r)).length) < 2 ^ 64)
    (hc : ((ensureSrc r 17).1 ++ (guardV r o g ++ objMid o idx r)) <+: code.drop i) (hk : BarOk m)
    (hg : CallTo code base (i + (ensureSrc r 17).1.length + (guardV r o g).length - 1) g guardSub) (hP : Pass m.mem m.tp (vget m r) (vget m o)) :
    Reach code base (i + ((ensureSrc r 17).1 ++ (guardV r o g ++ objMid o idx r)).length) m
      (CoreR (vget m o + UInt64.ofNat (8 * idx + 7)) (vget m r) (cardTarget (.objSet o idx r))
        (objMk (vget m o) idx).1 (objMk (vget m o) idx).2 m) := by
  rw [List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc] at hb ⊢
  have p0 := ens_lt r (Or.inr rfl); have p1 := ens_lt o (Or.inl rfl)
  refine ((seg_ensure hr (Or.inr rfl)).tp.reach hp (by omega) ((List.prefix_append _ _).trans hc)).trans
    fun m0 hp0 ⟨⟨_, a2, a3, a4, a5⟩, a6⟩ => ?_
  have hc1 := prefix_right hc
  have v0 : ∀ v, vget m0 v = vget m v := fun v => vget_congr a3 (a2 29 (by decide)) fun p hp => a2 p (phys_ok hp).2.2.1
  refine ((guardV_run hr ho hp0 (by omega) ((List.prefix_append _ _).trans hc1) (by rw [a2 18 (by decide)]; exact hk.1) hg).1
    (by rw [a3, a6, v0, v0]; exact hP)).trans fun m1 hp1 h1 => ?_
  have hc2 := prefix_right hc1
  have hS : Seg (objMid o idx r) _ := (seg_ensure ho (Or.inl rfl)).seq
    ((seg_objSetTail hidx p0 p1 (ens_ne9 r (Or.inr rfl)) (ens_ne9 o (Or.inl rfl))).seq (seg_opt9 idx))
  refine (hS.reach hp1 hb hc2).mono fun m4 h => ?_
  obtain ⟨m2, ⟨b1, b2, b3, b4, b5⟩, m3, ⟨⟨c1, c2, c3, c4⟩, c5, c6⟩, d1, d2, d3, d4, d5⟩ := h
  have nps : (ensureSrc r 17).2 ≠ 16 := by
    rcases ensure_reg r 17 with e | e
    · omega
    · exact (phys_ok e).2.1
  have po : m2.reg (ensureSrc o 16).2 = vget m o := by rw [b1, h1.vget, v0]
  have ps : m2.reg (ensureSrc r 17).2 = vget m r := by rw [b2 _ nps, h1.2.2.2.2.1, v0]
  rw [po, ps] at c4
  rw [po] at c6
  refine ⟨fun q hq h30 => ?_, by rw [d2, c2, b4, h1.2.1, a4], fun h => by rw [d3, c3, b5, h1.2.2.2.1 (by rw [a3]; exact h), a5],
    by rw [d4, c4, b3, h1.2.2.1, a3], ?_⟩
  · rw [d1 q (by omega), c5 q (by omega), b2 q (by omega), h1.1 q hq h30, a2 q (by omega)]
  · simp only [objMk, cardTarget]
    by_cases hs : 8 * idx + 7 ≤ 255
    · rw [if_pos hs, if_pos hs]
      have : m4.reg (ensureSrc o 16).2 = vget m o := by
        rw [d1 _ (by have := ens_out o (Or.inl rfl) (sc := 16); omega), c5 _ (ens_ne9 o (Or.inl rfl)), po]
      exact .inr ⟨_, _, (ens_idx o).1, (ens_idx o).2, this.symm, .inr ⟨rfl, rfl⟩⟩
    · rw [if_neg hs, if_neg hs]
      exact .inl ⟨rfl, by rw [d5 hs, c6 hs], by rw [d5 hs, c6 hs]⟩

/-! ## Every one -/

def InBarrier : Op → Bool
  | .setcar .. | .setcdr .. | .objSet .. | .aset .. => true
  | _ => false

/-- The slot an op writes. -/
def slotOf (s : S) : Op → UInt64
  | .setcar d _ => s.reg d - 1
  | .setcdr d _ => s.reg d + 7
  | .objSet o idx _ => s.reg o + UInt64.ofNat (8 * idx + 7)
  | .aset o i _ => s.reg o + (s.reg i <<< 2) + 7
  | _ => 0

/-- The value it writes. -/
def valOf (s : S) : Op → UInt64
  | .setcar _ r | .setcdr _ r | .objSet _ _ r | .aset _ _ r => s.reg r
  | _ => 0

end

/-- What the template does, in the spec's terms. -/
theorem emitG_run {o : Op} (hin : InBarrier o = true) (hok : o.ok) (g c : Int) {k : Nat → Bool} {s : S}
    (hk : ∀ r ∈ srcs3 o, k r = false) (hv : VRep k s m) (hp : m.pc.toNat = base + 4 * i)
    (hb : base + 4 * (i + (emitG g c o).length) < 2 ^ 64) (hc : emitG g c o <+: code.drop i) (hB : BarOk m)
    (ho : ∀ j : Nat, j < 8 → ¬ Sys m.mem (slotOf s o + j.toUInt64))
    (hl : tbl m.mem ≠ 0 → Linked code base (i + (emitG g c o).length - 1) (cardTarget o) c)
    (hg : CallTo code base (i + gEnd o - 1) g guardSub) (hP : ∀ p ∈ pairOf s.reg o, Pass m.mem m.tp p.1 p.2) :
    Reach code base (i + (emitG g c o).length) m (WrB (slotOf s o) (valOf s o) (marks s o).1 (marks s o).2 m) := by
  have fin : ∀ (l : List UInt32), emitG g c o = l ++ markT c →
      Reach code base (i + l.length) m (CoreR (slotOf s o) (valOf s o) (cardTarget o) (marks s o).1 (marks s o).2 m) →
      Reach code base (i + (emitG g c o).length) m (WrB (slotOf s o) (valOf s o) (marks s o).1 (marks s o).2 m) := by
    intro l e h
    have el : (emitG g c o).length = l.length + 4 := by rw [e, List.length_append]; rfl
    rw [el, ← Nat.add_assoc] at hb ⊢
    rw [el] at hl; rw [e] at hc
    exact with_mark h (by omega) (prefix_right hc) hB ho hl
  have pre : ∀ (l : List UInt32), emitG g c o = l ++ markT c → l <+: code.drop i ∧ base + 4 * (i + l.length) < 2 ^ 64 := by
    intro l e
    rw [e] at hc hb; rw [List.length_append] at hb
    exact ⟨(List.prefix_append _ _).trans hc, by omega⟩
  cases o with
  | setcar d r =>
    have ed := hv d hok.1 (hk d (by simp [srcs3])); have er := hv r hok.2 (hk r (by simp [srcs3]))
    have e : emitG g c (.setcar d r) = (guardV r d g ++ emit (.setcar d r)) ++ markT c := by simp [emitG]
    obtain ⟨p1, p2⟩ := pre _ e
    refine fin _ e ?_
    have := core_cons (g := g) (off := UInt64.ofInt (-1)) (o := .setcar d r) hok.1 hok.2
      (seg_st hok.1 hok.2 (sz := 3) (by decide) (by decide) (by decide)) hp p2 p1 hB
      (by rw [guardV_len, List.length_append, enL_eq, enL_eq]; exact hg) (by rw [ed, er]; exact hP _ rfl)
    rw [ed, er, show s.reg d + UInt64.ofInt (-1) = s.reg d - 1 by
      rw [show UInt64.ofInt (-1) = -1 by decide, ← UInt64.sub_eq_add_neg]] at this
    exact this
  | setcdr d r =>
    have ed := hv d hok.1 (hk d (by simp [srcs3])); have er := hv r hok.2 (hk r (by simp [srcs3]))
    have e : emitG g c (.setcdr d r) = (guardV r d g ++ emit (.setcdr d r)) ++ markT c := by simp [emitG]
    obtain ⟨p1, p2⟩ := pre _ e
    refine fin _ e ?_
    have := core_cons (g := g) (off := 7) (o := .setcdr d r) hok.1 hok.2
      (seg_st hok.1 hok.2 (sz := 3) (by decide) (by decide) (by decide)) hp p2 p1 hB
      (by rw [guardV_len, List.length_append, enL_eq, enL_eq]; exact hg) (by rw [ed, er]; exact hP _ rfl)
    rw [ed, er] at this
    exact this
  | aset o i' r =>
    have eo := hv o hok.1 (hk o (by simp [srcs3])); have ei := hv i' hok.2.1 (hk i' (by simp [srcs3]))
    have er := hv r hok.2.2 (hk r (by simp [srcs3]))
    have e : emitG g c (.aset o i' r) = (guardV r o g ++ emit (.aset o i' r)) ++ markT c := by simp [emitG]
    obtain ⟨p1, p2⟩ := pre _ e
    refine fin _ e ?_
    have := core_aset (g := g) hok.1 hok.2.1 hok.2.2 hp p2 p1 hB
      (by rw [guardV_len, List.length_append, enL_eq, enL_eq]; exact hg) (by rw [eo, er]; exact hP _ rfl)
    rw [eo, ei, er] at this
    exact this
  | objSet o idx r =>
    have eo := hv o hok.1 (hk o (by simp [srcs3])); have er := hv r hok.2.1 (hk r (by simp [srcs3]))
    have e : emitG g c (.objSet o idx r) = ((ensureSrc r 17).1 ++ (guardV r o g ++ objMid o idx r)) ++ markT c := by
      simp [emitG, objMid]
    obtain ⟨p1, p2⟩ := pre _ e
    refine fin _ e ?_
    have := core_objSet (g := g) hok.1 hok.2.1 hok.2.2 hp p2 p1 hB
      (by rw [guardV_len, List.length_append, enL_eq, enL_eq, Nat.add_assoc i]; exact hg) (by rw [eo, er]; exact hP _ rfl)
    rw [eo, er] at this
    exact this
  | _ => cases hin

/-- The guard refuses the store. -/
theorem emitG_stuck {o : Op} (hin : InBarrier o = true) (hok : o.ok) (g c : Int) {k : Nat → Bool} {s : S}
    (hk : ∀ r ∈ srcs3 o, k r = false) (hv : VRep k s m) (hp : m.pc.toNat = base + 4 * i)
    (hb : base + 4 * (i + (emitG g c o).length) < 2 ^ 64) (hc : emitG g c o <+: code.drop i) (h18 : m.reg 18 = 0x10000000)
    (hg : CallTo code base (i + gEnd o - 1) g guardSub) {p : UInt64 × UInt64} (hpr : pairOf s.reg o = some p) (hP : ¬ Pass m.mem m.tp p.1 p.2) :
    ∃ k, Reach code base k m (StuckR code base (i + gEnd o) m) := by
  have cons : ∀ {r d : Nat} {t : List UInt32}, okReg r → okReg d → k r = false → k d = false → emitG g c o = guardV r d g ++ t → gEnd o = enL r + enL d + 6 →
      p = (s.reg r, s.reg d) → ∃ k, Reach code base k m (StuckR code base (i + gEnd o) m) := fun {r d t} hr hd kr kd e en ep => by
    have el : (guardV r d g).length = gEnd o := by rw [guardV_len, List.length_append, enL_eq, enL_eq, en]
    rw [e] at hc hb; rw [List.length_append] at hb
    have := (guardV_run hr hd hp (by omega) ((List.prefix_append _ _).trans hc) h18 (by rw [el]; exact hg)).2 (by rw [hv r hr kr, hv d hd kd]; rw [ep] at hP; exact hP)
    rwa [el] at this
  cases o with
  | setcar d r => exact cons hok.2 hok.1 (hk r (by simp [srcs3])) (hk d (by simp [srcs3])) rfl rfl (Option.some.inj hpr).symm
  | setcdr d r => exact cons hok.2 hok.1 (hk r (by simp [srcs3])) (hk d (by simp [srcs3])) rfl rfl (Option.some.inj hpr).symm
  | aset o i' r => exact cons hok.2.2 hok.1 (hk r (by simp [srcs3])) (hk o (by simp [srcs3])) rfl rfl (Option.some.inj hpr).symm
  | objSet o idx r =>
    obtain ⟨ho, hr, _⟩ := hok
    have eo := hv o ho (hk o (by simp [srcs3])); have er := hv r hr (hk r (by simp [srcs3]))
    have ep := (Option.some.inj hpr).symm
    have hc' : (ensureSrc r 17).1 ++ (guardV r o g ++ _) <+: code.drop i := hc
    have hb' : base + 4 * (i + ((ensureSrc r 17).1 ++ (guardV r o g ++ _)).length) < 2 ^ 64 := hb
    rw [List.length_append, List.length_append] at hb'
    have el : (ensureSrc r 17).1.length + (guardV r o g).length = gEnd (.objSet o idx r) := by rw [guardV_len, List.length_append, enL_eq, enL_eq]; rfl
    obtain ⟨n1, m0, h1, hp0, ⟨_, a2, a3, a4, a5⟩, a6⟩ := (seg_ensure hr (Or.inr rfl)).tp.reach hp (by omega) ((List.prefix_append _ _).trans hc')
    have v0 : ∀ v, vget m0 v = vget m v := fun v => vget_congr a3 (a2 29 (by decide)) fun p hp => a2 p (phys_ok hp).2.2.1
    obtain ⟨k, n2, m2, h2, hp2, b1, b2, b3⟩ := (guardV_run hr ho hp0 (by omega) ((List.prefix_append _ _).trans (prefix_right hc')) (by rw [a2 18 (by decide)]; exact h18)
      (by rw [Nat.add_assoc i, el]; exact hg)).2 (by rw [a3, a6, v0, v0, eo, er]; rw [ep] at hP; exact hP)
    rw [Nat.add_assoc i, el, a3, a6] at b3
    exact ⟨k, n1 + n2, m2, by rw [run_add, h1]; exact h2, hp2, b1, fun q h h30 => by rw [b2 q h h30, a2 q (by omega)], b3⟩
  | _ => cases hin

/-- The MVM's memory is the machine's outside the spill slots and the collector's addresses. -/
def MemRepG (s : S) (m : A) : Prop := ∀ x : UInt64, Out m x → ¬ Sys m.mem x → m.mem x.toNat = s.mem x.toNat

/-- The slice's claim, for one op: the template at word `i`, its two calls at offsets `g` and `c`. -/
theorem barrier_impl {o : Op} (hin : InBarrier o = true) (hok : o.ok) (g c : Int) {k : Nat → Bool} {s s' : S}
    (hst : Mvmproof.step s o = .next s') (hk : ∀ r ∈ srcs3 o, k r = false)
    (hv : VRep k s m) (hm : MemRepG s m) (hf : FlagsOk s m) (hB : BarOk m)
    (ho : ∀ j : Nat, j < 8 → Out m (slotOf s o + j.toUInt64) ∧ ¬ Sys m.mem (slotOf s o + j.toUInt64))
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (emitG g c o).length) < 2 ^ 64)
    (hc : emitG g c o <+: code.drop i)
    (hl : tbl m.mem ≠ 0 → Linked code base (i + (emitG g c o).length - 1) (cardTarget o) c)
    (hg : CallTo code base (i + gEnd o - 1) g guardSub) (hP : ∀ p ∈ pairOf s.reg o, Pass m.mem m.tp p.1 p.2) :
    Reach code base (i + (emitG g c o).length) m (fun m' =>
      VRep k s' m' ∧ MemRepG s' m' ∧ BarOk m' ∧
      -- the flags: kept when nothing is called, else lost
      FlagsOk s'.clobber m' ∧ (tbl m.mem = 0 → readZ m.mem thr 4 = 0 → FlagsOk s' m') ∧
      -- the other registers, but x9-x17 and x30
      (∀ r, r = 18 ∨ (27 ≤ r ∧ r ≤ 29) → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
      -- memory: the word, the cards, nothing else
      ∀ x : UInt64, m'.mem x.toNat = if Marked m.mem (marks s o).1 (marks s o).2 x then 0
        else writeN m.mem (slotOf s o) (valOf s o) 8 x.toNat) := by
  obtain ⟨es1, es2, es3⟩ : s'.reg = s.reg ∧ s'.mem = writeN s.mem (slotOf s o) (valOf s o) 8 ∧
      ((s'.cc = s.cc ∧ s'.v = s.v) ∨ (s'.cc = none ∧ s'.v = none)) := by
    cases o with
    | setcar d r => cases hst; exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    | setcdr d r => cases hst; exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    | objSet o idx r => cases hst; exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    | aset o i' r => cases hst; exact ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩
    | _ => cases hin
  refine (emitG_run hin hok g c hk hv hp hb hc hB (fun j hj => (ho j hj).2) hl hg hP).mono fun m' ⟨a1, a2, a3, a4⟩ => ?_
  -- the collector's words are not in the table and not written
  have sys : ∀ x : UInt64, (x - hdr).toNat < 24 ∨ (x - thr).toNat < 4 → m'.mem x.toNat = m.mem x.toNat := fun x hx => by
    rw [a4 x, if_neg, writeN_out _ (miss (fun j hj => (ho j hj).2) (hx.imp_right .inl))]
    intro h; have := (hB.2 h.1).2 x h.2.2.1; omega
  obtain ⟨w1, w2, w3, w4⟩ := words_eq sys
  have e29 : m'.reg 29 = m.reg 29 := a1 29 (by decide) (by decide)
  have eO : ∀ x, Out m' x ↔ Out m x := fun x => by unfold Out; rw [vslot_eq e29, vslot_eq e29]
  have eS : ∀ x, Sys m'.mem x ↔ Sys m.mem x := fun x => by unfold Sys; rw [w1, w3]
  refine ⟨fun r hr hkr => ?_, fun x hx hs => ?_, ⟨by rw [a1 18 (by decide) (by decide)]; exact hB.1, ?_⟩,
    flagsOk_none _ rfl rfl, fun ht h0 => ?_, fun r hr => a1 r (by omega) (by omega), a2, a4⟩
  · rw [es1, ← hv r hr hkr]
    unfold vget
    cases hph : phys r with
    | some p =>
      have h1 := phys_ok hph; have h2 := h1.2.2.2; unfold keep at h2
      exact a1 p (by omega) (by omega)
    | none =>
      simp only
      rw [vslot_eq e29]
      refine read64_agree fun j hj => ?_
      have nO : ¬ Out m (vslot m r + j.toUInt64) := by
        have : (vslot m r + j.toUInt64 - vslot m r).toNat = j := by
          rw [add_sub_left']; show (UInt64.ofNat j).toNat = j; rw [UInt64.toNat_ofNat']; omega
        intro h
        rcases phys_none hr hph with rfl | rfl
        · have := h.1; omega
        · have := h.2; omega
      rw [a4, if_neg (fun h => nO ((hB.2 h.1).2 _ h.2.2.1).2.2)]
      exact writeN_out _ (miss (S := fun x => ¬ Out m x) (fun q hq h => h (ho q hq).1) nO)
  · rw [eO] at hx; rw [eS] at hs
    rw [a4 x, if_neg (fun h => hs (.inr (.inr ⟨h.1, h.2.2.1⟩))), es2]
    exact writeN_agree _ _ _ (hm x hx hs)
  · rw [w1, w3]; intro ht
    exact ⟨(hB.2 ht).1, fun x hx => by rw [eO]; exact (hB.2 ht).2 x hx⟩
  · rcases es3 with h | h
    · exact flagsOk_keep h.1 h.2 (a3 ht h0) hf
    · exact flagsOk_none _ h.1 h.2

end A64proof
