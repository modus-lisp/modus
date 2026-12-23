import A64proof.Proofs.Card

/-!
# Slice 4: the tagged stores with their write barriers

`barrier_impl`: `setcar setcdr obj-set aset` as a build with threads emits them (`emitG`), with
the shared-store guard in front and the card mark behind.

* The process has one thread, so the guard's gate word is 0 and its routine is not called.
* The card mark's gate is the card table's address.  When it is 0 nothing is called and the flags
  stay.  Otherwise the mark calls the routine, which has to be where the call points (`Linked`):
  the cards of the range the op passes (`marks`) are then 0, the flags are lost, and x30 with them.

The MVM's memory is the machine's outside the spill slots and the collector's own words and
table (`Sys`), and the program has to write outside both.  `slot_marked` says that the slot's own
card is among those marked, for pointers with the usual tags.
-/

namespace A64proof
open Mvmproof

variable [Loc]

variable {code : List UInt32} {base i j : Nat} {m : A} {Q Q' : A → Prop}

/-! ## The call -/

/-- `lo` and `hi` are what entry word `e` of the routine takes from `m`. -/
def Ent (m : A) (e : Nat) (lo hi : UInt64) : Prop :=
  (e = 115 ∧ lo = m.reg 10 ∧ hi = m.reg 10) ∨
  ∃ n r, cardRegs[n]? = some r ∧ r ≠ 30 ∧ lo = m.reg r ∧ ((e = 5 * n ∧ hi = lo) ∨ (e = 5 * n + 2 ∧ hi = lo + 263))

theorem ent_code : ∀ p ∈ cardRegs.zipIdx, cardEntry p.2 p.1 <+: cardSub.drop (5 * p.2) ∧ p.1 < 31 ∧ p.1 ≠ 10 ∧
    p.1 ≠ 11 ∧ p.2 < 23 := by decide

theorem common_code : (eMovReg 11 10 :: (cardBody ++ [eRet])) <+: cardSub.drop 115 := by decide

theorem common_at (h : cardSub <+: code.drop j) : (eMovReg 11 10 :: (cardBody ++ [eRet])) <+: code.drop (j + 115) :=
  prefix_drop common_code h

theorem body_at (h : cardSub <+: code.drop j) : (cardBody ++ [eRet]) <+: code.drop (j + 116) :=
  prefix_right (t := [eMovReg 11 10]) (common_at h)

theorem bnd {k : Nat} (hk : k ≤ 137) (hb : base + 4 * (j + 137) < 2 ^ 64) : base + 4 * (j + k) < 2 ^ 64 := by omega

/-- `reach_1` for the `ret`. -/
theorem reach_ret (hp : m.pc.toNat = base + 4 * i) (hc : [eRet] <+: code.drop i) (hj : (m.reg 30).toNat = base + 4 * j) :
    Reach code base j m (fun m' => m' = { m with pc := m'.pc }) :=
  (reach_1 (j := j) dec_ret hp hc (by simp only [exec]; rw [rz_of (by decide)]; exact hj)).mono fun m1 e => by rw [e]; rfl

theorem reach_mov {d r : Nat} {w : UInt32} {c : List UInt32} (hd : d < 31) (hr : r < 31) (hw : w = eMovReg d r)
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + 1) < 2 ^ 64) (hc : (w :: c) <+: code.drop i) :
    Reach code base (i + 1) m (· = m.put d (m.reg r)) := by
  subst hw
  have h := reach_1 (j := i + 1) (dec_orrReg (d := d) (n := 31) (m := r) (by omega) (by decide) (by omega)) hp hc
    (by rw [ex_mov hd hr]; exact pc_next hp hb)
  rw [ex_mov hd hr] at h; exact h

/-- The word at `common`: x11 := x10. -/
theorem reach_common (hc : cardSub <+: code.drop j) (hb : base + 4 * (j + 137) < 2 ^ 64) (hp : m.pc.toNat = base + 4 * (j + 115)) :
    Reach code base (j + 116) m (· = m.put 11 (m.reg 10)) :=
  reach_mov (i := j + 115) (d := 11) (r := 10) (w := eMovReg 11 10) (c := cardBody ++ [eRet]) (by decide) (by decide) rfl hp (bnd (k := 116) (by decide) hb) (common_at hc)

theorem reach_b {w : UInt32} {k : Nat} {c : List UInt32} (hk : k < 1024) (hw : w = eBTo k) (hp : m.pc.toNat = base + 4 * i)
    (hb : base + 4 * (i + k) < 2 ^ 64) (hc : (w :: c) <+: code.drop i) :
    Reach code base (i + k) m (fun m' => m' = { m with pc := m'.pc }) := by
  subst hw
  exact (reach_1 (j := i + k) (dec_bTo hk) hp hc (pc_jump hp hb)).mono fun m1 e => by rw [e]; rfl

/-- From an entry to `common2`. -/
theorem reach_entry {e : Nat} {lo hi : UInt64} (hc : cardSub <+: code.drop j) (hb : base + 4 * (j + 137) < 2 ^ 64)
    (hp : m.pc.toNat = base + 4 * (j + e)) (he : Ent m e lo hi) :
    Reach code base (j + 116) m (fun m' => m'.reg 10 = lo ∧ m'.reg 11 = hi ∧ (∀ r, r ≠ 10 → r ≠ 11 → m'.reg r = m.reg r) ∧
      m'.sp = m.sp ∧ m'.mem = m.mem) := by
  rcases he with ⟨rfl, rfl, rfl⟩ | ⟨n, r, hn, -, rfl, he⟩
  · refine (reach_common hc hb hp).mono fun m1 e => ?_
    subst e
    exact ⟨by simp [A.put, upd], by simp [A.put, upd], fun r _ h => by simp [A.put, upd, h], rfl, rfl⟩
  · obtain ⟨hE, h31, h10, h11, h23⟩ := ent_code (r, n) (by rw [List.mem_zipIdx_iff_getElem?]; exact hn)
    simp only at hE h31 h10 h11 h23
    have hE' := prefix_drop hE hc
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine (reach_mov (by decide) h31 rfl hp (by omega) hE').trans fun m1 hp1 e1 => ?_
      have hc1 := prefix_right (t := [eMovReg 10 r]) hE'
      have h := reach_b (k := 114 - 5 * n) (by omega) rfl hp1 (by omega) hc1
      rw [show j + 5 * n + 1 + (114 - 5 * n) = j + 115 by omega] at h
      refine h.trans fun m2 hp2 e2 => ?_
      refine (reach_common hc hb hp2).mono fun m3 e3 => ?_
      subst e3
      have r2 : ∀ q, m2.reg q = m1.reg q := fun q => by rw [e2]
      refine ⟨?_, ?_, fun q h1 h2 => ?_, ?_, ?_⟩
      · simp [A.put, upd, r2, e1]
      · simp [A.put, upd, r2, e1]
      · simp [A.put, upd, r2, e1, h1, h2]
      · show m2.sp = _; rw [e2, e1]; rfl
      · show m2.mem = _; rw [e2, e1]; rfl
    · have hE2 : [eAddImm 11 r 263, eMovReg 10 r, eBTo (112 - 5 * n)] <+: code.drop (j + (5 * n + 2)) :=
        prefix_right (t := [eMovReg 10 r, eBTo (114 - 5 * n)]) hE'
      have h1 := reach_1 (j := j + (5 * n + 2) + 1) (dec_addImm (d := 11) (n := r) (i := 263) (by decide) (by omega) (by decide)) hp hE2
        (by rw [ex_addI (by decide) h31]; exact pc_next hp (by omega))
      rw [ex_addI (by decide) h31] at h1
      refine h1.trans fun m1 hp1 e1 => ?_
      have hE3 := prefix_right (t := [eAddImm 11 r 263]) hE2
      refine (reach_mov (by decide) h31 rfl hp1 (by omega) hE3).trans fun m2 hp2 e2 => ?_
      have h := reach_b (k := 112 - 5 * n) (by omega) rfl hp2 (by omega) (prefix_right (t := [eMovReg 10 r]) hE3)
      rw [show j + (5 * n + 2) + 1 + 1 + (112 - 5 * n) = j + 116 by omega] at h
      refine h.mono fun m3 e3 => ?_
      have r3 : ∀ q, m3.reg q = m2.reg q := fun q => by rw [e3]
      refine ⟨?_, ?_, fun q h1 h2 => ?_, ?_, ?_⟩
      · rw [r3, e2]; simp [A.put, upd, e1, h11]
      · rw [r3, e2]; simp [A.put, upd, e1]
      · rw [r3, e2]; simp [A.put, upd, e1, h1, h2]
      · rw [e3, e2, e1]; rfl
      · rw [e3, e2, e1]; rfl

/-- The BL at word `i` with offset `c` goes to word `e` of a copy of the routine. -/
def Linked (code : List UInt32) (base i e : Nat) (c : Int) : Prop :=
  ∃ j, cardSub <+: code.drop j ∧ base + 4 * (j + 137) < 2 ^ 64 ∧ (i : Int) + c = j + e ∧ -2 ^ 25 ≤ c ∧ c < 2 ^ 25

theorem Ent.lt {e : Nat} {lo hi : UInt64} (h : Ent m e lo hi) : e < 116 := by
  rcases h with ⟨rfl, -, -⟩ | ⟨n, r, hn, -, -, h⟩
  · decide
  · have := (ent_code (r, n) (by rw [List.mem_zipIdx_iff_getElem?]; exact hn)).2.2.2.2
    simp only at this; omega

theorem reach_call {e : Nat} {lo hi : UInt64} {c : Int} {t : List UInt32} (hl : Linked code base i e c) (he : Ent m e lo hi)
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + 1) < 2 ^ 64) (hc : (eBl c :: t) <+: code.drop i)
    (h18 : m.reg 18 = 0x10000000) (ht : tbl m.mem ≠ 0) (hn : (ncard m.mem).toNat < 2 ^ 62) :
    Reach code base (i + 1) m (MarkR lo hi m) := by
  obtain ⟨j, hs, hjb, hje, h1, h2⟩ := hl
  have he' := he.lt
  refine (reach_1 (j := j + e) (dec_bl h1 h2) hp hc (pc_off hp (by omega) (by omega))).trans fun m1 hp1 e1 => ?_
  have r1 : ∀ q, q ≠ 30 → m1.reg q = m.reg q := fun q hq => by rw [e1]; simp [exec, upd, hq]
  have r30 : m1.reg 30 = m.pc + 4 := by rw [e1]; simp [exec, upd]
  have mm1 : m1.mem = m.mem := by rw [e1]; rfl
  have ms1 : m1.sp = m.sp := by rw [e1]; rfl
  have hen : Ent m1 e lo hi := by
    rcases he with ⟨a, b, d⟩ | ⟨n, r, hn, hr, a, b⟩
    · exact .inl ⟨a, by rw [r1 10 (by decide)]; exact b, by rw [r1 10 (by decide)]; exact d⟩
    · exact .inr ⟨n, r, hn, hr, by rw [r1 r hr]; exact a, b⟩
  refine (reach_entry hs hjb hp1 hen).trans fun m2 hp2 ⟨a1, a2, a3, a4, a5⟩ => ?_
  have hcb : (cardBody ++ [eRet]) <+: code.drop (j + 116) := body_at hs
  have mm2 : m2.mem = m.mem := by rw [a5, mm1]
  refine (reach_body (i := j + 116) (bnd (k := 135) (by decide) hjb) ((List.prefix_append _ _).trans hcb) hp2
    (by rw [a3 18 (by decide) (by decide), r1 18 (by decide), h18]) (by rw [mm2]; exact ht) (by rw [mm2]; exact hn)).trans
    fun m3 hp3 ⟨⟨b1, b2, b3, b4⟩, b5⟩ => ?_
  have h30 : m3.reg 30 = m.pc + 4 := by rw [b5, a3 30 (by decide) (by decide), r30]
  have hcr : [eRet] <+: code.drop (j + 116 + 19) := prefix_right (t := cardBody) hcb
  refine (reach_ret (j := i + 1) hp3 hcr (by rw [h30]; exact pc_next hp hb)).mono fun m4 e4 => ?_
  rw [e4]
  refine ⟨fun q h1 h2 => ?_, ?_, fun h => absurd h ht, fun x => ?_⟩
  · show m3.reg q = _; rw [b1 q h1 h2, a3 q (by omega) (by omega), r1 q h2]
  · show m3.sp = _; rw [b2, a4, ms1]
  · show m3.mem _ = _; rw [b4 x, a1, a2, mm2]

/-! ## The gates -/

/-- `cbz` over one word, taken or not. -/
theorem reach_cbz {w : UInt32} {c : List UInt32} {t k : Nat} (ht : t < 31) (hk : k < 1024) (hw : w = eCbzTo t k)
    (hp : m.pc.toNat = base + 4 * i) (hc : (w :: c) <+: code.drop i)
    (hj : (if m.reg t = 0 then i + k else i + 1) = j) (hb : base + 4 * j < 2 ^ 64) :
    Reach code base j m (fun m' => m' = { m with pc := m'.pc }) := by
  subst hw
  refine (reach_1 (j := j) (dec_cbzTo (by omega) hk) hp hc ?_).mono fun m1 e => ?_
  · simp only [exec, rz_of ht]
    split
    · rename_i h; rw [if_pos h] at hj; subst hj; exact pc_jump hp hb
    · rename_i h; rw [if_neg h] at hj; subst hj; exact pc_next hp hb
  · subst e; simp only [exec]; split <;> rfl

/-- The guard's gate word: 4 bytes, 0 when the process has one thread. -/
def thr : UInt64 := 0x10000DB8

theorem seg_gateW : Seg [eAddImm 12 18 0xDB8, eLdrw0 12 12] (fun m m' => m.reg 18 = 0x10000000 →
    (∀ r, r ≠ 12 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.fl = m.fl ∧ m'.reg 12 = readZ m.mem thr 4) := by
  refine (seg_cons (dec_addImm (i := 0xDB8) (by decide) (by decide) (by decide)) (seg_w (dec_ldrw0 (by decide) (by decide)))).mono ?_
  intro m m' h h18
  rw [ex_addI (by decide) (by decide), h18, show (0x10000000 : UInt64) + UInt64.ofNat 0xDB8 = thr by decide] at h
  subst h
  have e0 : thr + UInt64.ofNat 0 = thr := by decide
  refine ⟨fun r h1 => ?_, rfl, rfl, rfl, ?_⟩
  · simp [exec, A.put, A.wz, upd, h1]
  · simp only [exec, A.put, A.wz, A.rs, upd]; rw [if_neg (by decide)]; simp only [if_neg (show ¬ (12 : Nat) = 31 by decide), if_true]; rw [e0]; simp [upd]

theorem seg_gateX : Seg [eAddImm 12 18 0xCE0, eLdr 12 12 0] (fun m m' => m.reg 18 = 0x10000000 →
    (∀ r, r ≠ 12 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.fl = m.fl ∧ m'.reg 12 = tbl m.mem) := by
  refine (seg_cons (dec_addImm (i := 0xCE0) (by decide) (by decide) (by decide)) (seg_w (dec_ldr (by decide) (by decide) (by decide) (by decide)))).mono ?_
  intro m m' h h18
  rw [ex_addI (by decide) (by decide), h18, show (0x10000000 : UInt64) + UInt64.ofNat 0xCE0 = hdr by decide,
    ex_ldr (by decide) (by decide)] at h
  subst h
  have e0 : hdr + UInt64.ofNat 0 = hdr := by decide
  refine ⟨fun r h1 => ?_, rfl, rfl, rfl, ?_⟩
  · simp [A.put, upd, h1]
  · simp only [A.put, upd, if_true]; rw [e0]; rfl

/-- The card mark. -/
theorem reach_mark {e : Nat} {lo hi : UInt64} {c : Int} (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + 4) < 2 ^ 64)
    (hc : markT c <+: code.drop i) (h18 : m.reg 18 = 0x10000000)
    (hl : tbl m.mem ≠ 0 → Linked code base (i + 3) e c ∧ Ent m e lo hi ∧ (ncard m.mem).toNat < 2 ^ 62) :
    Reach code base (i + 4) m (MarkR lo hi m) := by
  have c0 : [eAddImm 12 18 0xCE0, eLdr 12 12 0] <+: code.drop i := (List.prefix_append _ [eCbzTo 12 2, eBl c]).trans hc
  have c2 : [eCbzTo 12 2, eBl c] <+: code.drop (i + 2) := prefix_right (t := [eAddImm 12 18 0xCE0, eLdr 12 12 0]) hc
  have c3 : [eBl c] <+: code.drop (i + 3) := prefix_right (t := [eCbzTo 12 2]) c2
  refine (seg_gateX.reach hp (by simp only [List.length_cons, List.length_nil]; omega) c0).trans fun m1 hp1 h1 => ?_
  change _ = base + 4 * (i + 2) at hp1
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 h18
  by_cases ht : tbl m.mem = 0
  · refine (reach_cbz (j := i + 4) (by decide) (by decide) rfl hp1 c2 (by rw [a5, if_pos ht]) hb).mono fun m2 e2 => ?_
    rw [e2]
    refine ⟨fun r h1 _ => a1 r (by omega), a2, fun _ => a4, fun x => ?_⟩
    rw [if_neg (fun h => h.1 ht)]; show m1.mem _ = _; rw [a3]
  · obtain ⟨hl, he, hn⟩ := hl ht
    refine (reach_cbz (j := i + 3) (by decide) (by decide) rfl hp1 c2 (by rw [a5, if_neg ht]) (by omega)).trans fun m2 hp2 e2 => ?_
    have r2 : ∀ q, q ≠ 12 → m2.reg q = m.reg q := fun q hq => by rw [e2]; exact a1 q hq
    have mm2 : m2.mem = m.mem := by rw [e2]; exact a3
    have hen : Ent m2 e lo hi := by
      rcases he with ⟨a, b, d⟩ | ⟨n, r, hn, hr, a, b⟩
      · exact .inl ⟨a, by rw [r2 10 (by decide)]; exact b, by rw [r2 10 (by decide)]; exact d⟩
      · have : r ≠ 12 := by
          have : ∀ p ∈ cardRegs.zipIdx, p.1 ≠ 12 := by decide
          exact this (r, n) (by rw [List.mem_zipIdx_iff_getElem?]; exact hn)
        exact .inr ⟨n, r, hn, hr, by rw [r2 r this]; exact a, b⟩
    refine (reach_call hl hen hp2 (by omega) c3 (by rw [r2 18 (by decide), h18]) (by rw [mm2]; exact ht)
      (by rw [mm2]; exact hn)).mono fun m3 ⟨b1, b2, b3, b4⟩ => ?_
    refine ⟨fun q h1 h2 => by rw [b1 q h1 h2, r2 q (by omega)], by rw [b2, e2]; exact a2, fun h => absurd h ht, fun x => ?_⟩
    rw [b4 x, mm2]

/-- What the guard leaves: the operands in their registers, x10-x12 and the scratch changed. -/
def GuardR (r t : Nat) (m m' : A) : Prop :=
  (∀ q, ¬ (10 ≤ q ∧ q ≤ 12) → q ≠ 16 → q ≠ 17 → m'.reg q = m.reg q) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.fl = m.fl ∧
  m'.reg (ensureSrc r 17).2 = vget m r ∧ m'.reg (ensureSrc t 16).2 = vget m t

theorem ens_out (v : Nat) {sc : Nat} (h : sc = 16 ∨ sc = 17) : ¬ (9 ≤ (ensureSrc v sc).2 ∧ (ensureSrc v sc).2 ≤ 15) := by
  rcases ensure_reg v sc with e | e
  · omega
  · have := (phys_ok e).2.2.2; unfold keep at this; omega

/-- The guard, one thread: the call is not made. -/
theorem reach_guard {r t : Nat} {g : Int} (hr : okReg r) (ht : okReg t) (hp : m.pc.toNat = base + 4 * i)
    (hb : base + 4 * (i + (guardV r t g).length) < 2 ^ 64) (hc : guardV r t g <+: code.drop i)
    (h18 : m.reg 18 = 0x10000000) (h1 : readZ m.mem thr 4 = 0) :
    Reach code base (i + (guardV r t g).length) m (GuardR r t m) := by
  have hlen : (guardV r t g).length = ((ensureSrc r 17).1 ++ (ensureSrc t 16).1).length + 6 := by
    simp [guardV, guardT, gateT]; omega
  rw [hlen] at hb ⊢
  have p0 := ens_lt r (Or.inr rfl); have p1 := ens_lt t (Or.inl rfl)
  have q0 := ens_out r (Or.inr rfl); have q1 := ens_out t (Or.inl rfl)
  have hc' : ((ensureSrc r 17).1 ++ (ensureSrc t 16).1) ++ guardT (ensureSrc r 17).2 (ensureSrc t 16).2 g <+: code.drop i := hc
  refine ((seg_two hr ht (Or.inr ⟨rfl, rfl⟩)).reach hp (by omega) ((List.prefix_append _ _).trans hc')).trans
    fun m1 hp1 ⟨a1, a2, a3, a4, a5, a6⟩ => ?_
  have cg := prefix_right hc'
  generalize ((ensureSrc r 17).1 ++ (ensureSrc t 16).1).length = L at *
  refine (reach_mov (by decide) p0 rfl hp1 (by omega) cg).trans fun m2 hp2 e2 => ?_
  have cg1 := prefix_right (t := [eMovReg 10 (ensureSrc r 17).2]) cg
  refine (reach_mov (by decide) p1 rfl hp2 (by omega) cg1).trans fun m3 hp3 e3 => ?_
  have cg2 : (([eAddImm 12 18 0xDB8, eLdrw0 12 12]) ++ [eCbzTo 12 2, eBl g]) <+: code.drop (i + L + 1 + 1) :=
    prefix_right (t := [eMovReg 11 (ensureSrc t 16).2]) cg1
  have r3 : ∀ q, q ≠ 10 → q ≠ 11 → m3.reg q = m1.reg q := fun q h1 h2 => by rw [e3, e2]; simp [A.put, upd, h1, h2]
  have mm3 : m3.mem = m.mem := by rw [e3, e2]; exact a4
  refine (seg_gateW.reach hp3 (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans cg2)).trans fun m4 hp4 h4 => ?_
  change _ = base + 4 * (i + L + 1 + 1 + 2) at hp4
  obtain ⟨b1, b2, b3, b4, b5⟩ := h4 (by rw [r3 18 (by decide) (by decide), a3 18 (by decide) (by decide), h18])
  refine (reach_cbz (j := i + (L + 6)) (by decide) (by decide) rfl hp4 (prefix_right cg2)
    (by rw [b5, mm3, if_pos h1]; omega) hb).mono fun m5 e5 => ?_
  have r5 : ∀ q, ¬ (10 ≤ q ∧ q ≤ 12) → m5.reg q = m1.reg q := fun q hq => by
    rw [e5]; show m4.reg q = _; rw [b1 q (by omega), r3 q (by omega) (by omega)]
  refine ⟨fun q h1 h2 h3 => by rw [r5 q h1, a3 q h2 h3], ?_, ?_, ?_, by rw [r5 _ (by omega), a1], by rw [r5 _ (by omega), a2]⟩
  · rw [e5]; show m4.sp = _; rw [b2, e3, e2]; exact a5
  · rw [e5]; show m4.mem = _; rw [b3, mm3]
  · rw [e5]; show m4.fl = _; rw [b4, e3, e2]; exact a6

/-! ## Store and mark together -/

/-- The collector's: the three words at `hdr`, the guard's gate word, the card table. -/
def Sys (g : Nat → UInt8) (x : UInt64) : Prop :=
  (x - hdr).toNat < 24 ∨ (x - thr).toNat < 4 ∨ (tbl g ≠ 0 ∧ (x - tbl g).toNat < (ncard g).toNat)

/-- What the barriers need of the process, and keep: x18, one thread, a table that is apart from
the words that describe it and from this frame's spill slots. -/
def BarOk (m : A) : Prop :=
  m.reg 18 = 0x10000000 ∧ readZ m.mem thr 4 = 0 ∧
  (tbl m.mem ≠ 0 → (ncard m.mem).toNat < 2 ^ 62 ∧
    ∀ x : UInt64, (x - tbl m.mem).toNat < (ncard m.mem).toNat → 24 ≤ (x - hdr).toNat ∧ 4 ≤ (x - thr).toNat ∧ Out m x)

/-- The state before the mark: the word is stored, and the mark's operand is ready. -/
def CoreR (a v : UInt64) (e : Nat) (lo hi : UInt64) (m m' : A) : Prop :=
  (∀ r, ¬ (9 ≤ r ∧ r ≤ 17) → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.fl = m.fl ∧ m'.mem = writeN m.mem a v 8 ∧ Ent m' e lo hi

/-- The store and the mark: the word at `a`, and the cards from `lo` to `hi`. -/
def WrB (a v lo hi : UInt64) (m m' : A) : Prop :=
  (∀ r, ¬ (9 ≤ r ∧ r ≤ 17) → r ≠ 30 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ (tbl m.mem = 0 → m'.fl = m.fl) ∧
  ∀ x : UInt64, m'.mem x.toNat = if Marked m.mem lo hi x then 0 else writeN m.mem a v 8 x.toNat

/-- A write whose bytes all avoid `S` misses every byte of `S`. -/
theorem miss {S : UInt64 → Prop} {a x : UInt64} {w : Nat} (h : ∀ k : Nat, k < w → ¬ S (a + k.toUInt64)) (hx : S x) :
    w ≤ (x - a).toNat := by
  refine Nat.le_of_not_lt fun hlt => h _ hlt ?_
  have : a + (x - a).toNat.toUInt64 = x := by
    rw [show (x - a).toNat.toUInt64 = x - a from UInt64.ofNat_toNat]
    apply UInt64.toNat_inj.mp; simp only [toNat_sub, toNat_add]
    have := a.toNat_lt; have := x.toNat_lt; omega
  rwa [this]

theorem hdr_n : hdr.toNat = 0x10000CE0 := rfl
theorem thr_n : thr.toNat = 0x10000DB8 := rfl

/-- Two memories that agree on the collector's words have the same table, area and gate. -/
theorem words_eq {g g' : Nat → UInt8} (h : ∀ x : UInt64, (x - hdr).toNat < 24 ∨ (x - thr).toNat < 4 → g' x.toNat = g x.toNat) :
    tbl g' = tbl g ∧ area g' = area g ∧ ncard g' = ncard g ∧ readZ g' thr 4 = readZ g thr 4 := by
  have k : ∀ i : Nat, i < 8 → i.toUInt64.toNat = i := fun i hi => by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega
  refine ⟨read64_agree fun i hi => h _ (.inl ?_), read64_agree fun i hi => h _ (.inl ?_), read64_agree fun i hi => h _ (.inl ?_), ?_⟩
  · rw [toNat_sub, toNat_add, k i hi, hdr_n]; omega
  · rw [toNat_sub, toNat_add, toNat_add, k i hi, hdr_n]; simp; omega
  · rw [toNat_sub, toNat_add, toNat_add, k i hi, hdr_n]; simp; omega
  · unfold Mvmproof.readZ; congr 1
    refine foldr_agree _ fun i hi => ?_
    have hi := List.mem_range.mp hi
    rw [h _ (.inr (by rw [toNat_sub, toNat_add, k i (by omega), thr_n]; omega))]

theorem with_mark {k e : Nat} {a v lo hi : UInt64} {c : Int} (hcore : Reach code base k m (CoreR a v e lo hi m))
    (hb : base + 4 * (k + 4) < 2 ^ 64) (hc : markT c <+: code.drop k) (hk : BarOk m)
    (ho : ∀ j : Nat, j < 8 → ¬ Sys m.mem (a + j.toUInt64)) (hl : tbl m.mem ≠ 0 → Linked code base (k + 3) e c) :
    Reach code base (k + 4) m (WrB a v lo hi m) := by
  refine hcore.trans fun m1 hp1 ⟨a1, a2, a3, a4, a5⟩ => ?_
  obtain ⟨w1, w2, w3, -⟩ := words_eq (g := m.mem) (g' := m1.mem) fun x hx => by
    rw [a4]; exact writeN_out _ (miss ho (hx.imp_right .inl))
  refine (reach_mark (lo := lo) (hi := hi) hp1 hb hc (by rw [a1 18 (by decide)]; exact hk.1) fun ht => by
    rw [w1] at ht; rw [w3]; exact ⟨hl ht, a5, (hk.2.2 ht).1⟩).mono fun m2 ⟨b1, b2, b3, b4⟩ => ?_
  refine ⟨fun r h1 h2 => by rw [b1 r (by omega) h2, a1 r h1], by rw [b2, a2], fun h => by rw [b3 (by rw [w1]; exact h), a3], fun x => ?_⟩
  have : Marked m1.mem lo hi x ↔ Marked m.mem lo hi x := by unfold Marked card; rw [w1, w2, w3]
  rw [b4 x, a4]
  by_cases h : Marked m.mem lo hi x
  · rw [if_pos (by rw [← a4]; exact this.mpr h), if_pos h]
  · rw [if_neg (by rw [← a4]; exact fun h' => h (this.mp h')), if_neg h]

end A64proof
