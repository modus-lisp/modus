import A64proof.Proofs.Stores

/-!
# The card-marking routine

`a64-emit-card-mark-sub`: x10 and x11 are the first and last address written.  The routine
finds their cards (512 bytes each) in the heap area and stores 0 in the byte of every card from
one to the other, clipped to the table; an address before or past the area marks nothing.

`Reach code base j m Q`: from `m`, the code runs to word `j`, in a state with `Q`.  It is `Seg`
for a fixed state and place, which is what calls, returns and loops need.
-/

namespace A64proof
open Mvmproof

variable [Loc]

/-! ## The instructions -/

macro "dec1" : tactic => `(tactic| (
  rw [enc_toNat (by omega)]
  unfold decode
  repeat (first | rw [if_pos (by simp only [fld_def]; omega)] | rw [if_neg (by simp only [fld_def]; omega)])))

theorem dec_cbzTo {t k : Nat} (ht : t < 32) (hk : k < 1024) : decode (eCbzTo t k).toNat = some (.cbz t k) := by
  unfold eCbzTo; dec1
  rw [show fld (0xB4000000 + k * 32 + t) 5 19 = k by simp only [fld_def]; omega,
    show fld (0xB4000000 + k * 32 + t) 0 5 = t by simp only [fld_def]; omega]
  unfold sext; rw [if_pos (by omega)]

theorem dec_bl {off : Int} (h1 : -2 ^ 25 ≤ off) (h2 : off < 2 ^ 25) : decode (eBl off).toNat = some (.bl off) := by
  unfold eBl
  have hk : (off % 2 ^ 26).toNat < 2 ^ 26 := by omega
  generalize hkk : (off % 2 ^ 26).toNat = k at hk
  dec1
  rw [show fld (0x94000000 + k) 0 26 = k by simp only [fld_def]; omega]
  congr 2; unfold sext; split <;> omega

theorem dec_ret : decode eRet.toNat = some (.ret 30) := by decide

theorem dec_ldp0 {t t2 n : Nat} (ht : t < 32) (ht2 : t2 < 32) (hn : n < 32) :
    decode (eLdp0 t t2 n).toNat = some (.ldp t t2 n 0) := by
  unfold eLdp0; dec1
  simp only [fld_def, Option.some.injEq, I.ldp.injEq]
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [show (0xA9400000 + t2 * 1024 + n * 32 + t) / 2 ^ 15 % 2 ^ 7 = 0 by omega]; decide

theorem dec_ldrw0 {t n : Nat} (ht : t < 32) (hn : n < 32) : decode (eLdrw0 t n).toNat = some (.ldrw t n 0) := by
  unfold eLdrw0; dec1
  simp only [fld_def, Option.some.injEq, I.ldrw.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem dec_strb0 {t n : Nat} (ht : t < 32) (hn : n < 32) : decode (eStrb0 t n).toNat = some (.strb t n 0) := by
  unfold eStrb0; dec1
  simp only [fld_def, Option.some.injEq, I.strb.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem dec_bcondBack {c k : Nat} (hc : c < 16) (hk0 : 0 < k) (hk : k < 1024) :
    decode (eBcondBack c k).toNat = some (.bcond c (-(k : Int))) := by
  unfold eBcondBack; dec1
  rw [show fld (0x54000000 + (2 ^ 19 - k) * 32 + c) 5 19 = 2 ^ 19 - k by simp only [fld_def]; omega,
    show fld (0x54000000 + (2 ^ 19 - k) * 32 + c) 0 4 = c by simp only [fld_def]; omega]
  congr 2; unfold sext; rw [if_neg (by omega)]; omega

theorem ex_mov {d r : Nat} (hd : d < 31) (hr : r < 31) (m : A) : exec (.logic .orr d 31 (.reg r)) m = m.put d (m.reg r) := by
  rw [ex_orrR hd, rz_of hr]; simp [A.rz]

/-- C after a compare: no borrow. -/
theorem subF_c (x y : UInt64) : (subF x y).2.2.1 = decide (y.toNat ≤ x.toNat) := by
  simp only [subF, addWithCarry, toNat_not, if_true]
  have := x.toNat_lt; have := y.toNat_lt
  apply decide_eq_decide.mpr; omega

/-! ## Running from a place in the code -/

def Reach (code : List UInt32) (base j : Nat) (m : A) (Q : A → Prop) : Prop :=
  ∃ n m', run code base n m = some m' ∧ m'.pc.toNat = base + 4 * j ∧ Q m'

variable {code : List UInt32} {base i j : Nat} {m : A} {Q Q' : A → Prop}

theorem Reach.trans {k : Nat} (h : Reach code base j m Q)
    (h' : ∀ m1, m1.pc.toNat = base + 4 * j → Q m1 → Reach code base k m1 Q') : Reach code base k m Q' := by
  obtain ⟨n1, m1, hr1, hp1, hq1⟩ := h
  obtain ⟨n2, m2, hr2, hp2, hq2⟩ := h' m1 hp1 hq1
  exact ⟨n1 + n2, m2, by rw [run_add, hr1]; exact hr2, hp2, hq2⟩

theorem Reach.mono (h : Reach code base j m Q) (h' : ∀ m1, Q m1 → Q' m1) : Reach code base j m Q' := by
  obtain ⟨n1, m1, hr1, hp1, hq1⟩ := h
  exact ⟨n1, m1, hr1, hp1, h' m1 hq1⟩

theorem Reach.here (hp : m.pc.toNat = base + 4 * j) (h : Q m) : Reach code base j m Q := ⟨0, m, rfl, hp, h⟩

theorem Seg.reach {c : List UInt32} {R : A → A → Prop} (h : Seg c R) (hp : m.pc.toNat = base + 4 * i)
    (hb : base + 4 * (i + c.length) < 2 ^ 64) (hc : c <+: code.drop i) : Reach code base (i + c.length) m (R m) :=
  h code base i m hp hb hc

/-- One instruction, wherever it goes. -/
theorem reach_1 {w : UInt32} {c : List UInt32} {ins : I} (hd : decode w.toNat = some ins)
    (hp : m.pc.toNat = base + 4 * i) (hc : (w :: c) <+: code.drop i) (hj : (exec ins m).pc.toNat = base + 4 * j) :
    Reach code base j m (· = exec ins m) := ⟨1, _, jump_step hd hp hc, hj, rfl⟩

omit [Loc] in
theorem fetch_at {i : Nat} {m : A} {w : UInt32} {c : List UInt32} (hp : m.pc.toNat = base + 4 * i) (hc : (w :: c) <+: code.drop i) :
    fetch code base m.pc.toNat = some w := by
  have hw : code[i]? = some w := by
    obtain ⟨t, ht⟩ := hc
    have := congrArg (·[0]?) ht
    simp only [List.cons_append, List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at this
    exact this.symm
  unfold fetch; rw [if_pos (by omega)]
  rw [show (m.pc.toNat - base) / 4 = i by omega]; exact hw

theorem pc_next (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + 1) < 2 ^ 64) :
    (m.pc + 4).toNat = base + 4 * (i + 1) := by
  rw [toNat_add, hp]; simp; omega

theorem pc_off {pc : UInt64} {off : Int} (hp : pc.toNat = base + 4 * i) (hj : (i : Int) + off = j)
    (hb : base + 4 * j < 2 ^ 64) : (pc + UInt64.ofInt (4 * off)).toNat = base + 4 * j := by
  have e : (UInt64.ofInt (4 * off)).toNat = (4 * off % 2 ^ 64).toNat := by
    rw [UInt64.ofInt, UInt64.toNat_ofNat']; omega
  rw [toNat_add, e, hp]; omega

/-- `b.c`, taken or not. -/
theorem reach_bcond {w : UInt32} {c : List UInt32} {cc : Nat} {off : Int} (hd : decode w.toNat = some (.bcond cc off))
    (hp : m.pc.toNat = base + 4 * i) (hc : (w :: c) <+: code.drop i)
    (hj : (if m.cond cc then (i : Int) + off else i + 1) = j) (hb : base + 4 * j < 2 ^ 64) :
    Reach code base j m (fun m' => m' = { m with pc := m'.pc }) := by
  refine (reach_1 (j := j) hd hp hc ?_).mono fun m1 e => ?_
  · simp only [exec]
    split
    · rename_i h; rw [if_pos h] at hj; exact pc_off hp hj hb
    · rename_i h; rw [if_neg h] at hj
      have : j = i + 1 := by omega
      subst this; exact pc_next hp hb
  · subst e; simp only [exec]; split <;> rfl

theorem prefix_drop {c d : List UInt32} {e : Nat} (h : c <+: d.drop e) (hd : d <+: code.drop j) :
    c <+: code.drop (j + e) := by
  obtain ⟨t, ht⟩ := hd
  refine h.trans ?_
  rw [← List.drop_drop, ← ht]
  by_cases he : e ≤ d.length
  · rw [List.drop_append_of_le_length he]; exact List.prefix_append _ _
  · rw [List.drop_eq_nil_of_le (by omega)]; exact List.nil_prefix

/-! ## The loop -/

/-- The bytes for cards `f` to `l` (at least `f`), of the table at `cb`, are 0; the rest are as before. -/
def Zeroed (cb : UInt64) (f l : Nat) (g g' : Nat → UInt8) : Prop :=
  ∀ x : UInt64, g' x.toNat = if f ≤ (x - cb).toNat ∧ ((x - cb).toNat = f ∨ (x - cb).toNat ≤ l) then 0 else g x.toNat

def LoopR (m m' : A) : Prop :=
  (∀ r, r ≠ 10 → r ≠ 12 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
  Zeroed (m.reg 13) (m.reg 10).toNat (m.reg 11).toNat m.mem m'.mem

theorem seg_iter : Seg [eAddReg 12 13 10, eStrb0 31 12, eAddImm 10 10 1, eSubsReg 31 10 11] (fun m m' =>
    (∀ r, r ≠ 10 → r ≠ 12 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.reg 10 = m.reg 10 + 1 ∧
    m'.mem = writeN m.mem (m.reg 13 + m.reg 10) 0 1 ∧ m'.fl = subF (m.reg 10 + 1) (m.reg 11)) := by
  refine (seg_cons (dec_addReg (by decide) (by decide) (by decide)) (seg_cons (dec_strb0 (by decide) (by decide))
    (seg_cons (dec_addImm (i := 1) (by decide) (by decide) (by decide))
      (seg_w (dec_subsReg (by decide) (by decide) (by decide)))))).mono ?_
  intro m m' h
  rw [ex_addR (by decide), ex_addI (by decide) (by decide), ex_cmpR] at h
  subst h
  refine ⟨fun r h1 h2 => ?_, rfl, ?_, ?_, ?_⟩
  · simp [exec, A.put, A.next, A.setNZCV, upd, h1, h2]
  · simp [exec, A.put, A.next, A.setNZCV, upd]
  · simp [exec, A.put, A.next, A.setNZCV, upd, A.rs, A.rz]
  · simp [exec, A.put, A.next, A.setNZCV, upd, A.rz, A.fl]

/-- LS after a compare. -/
theorem cond_ls {m : A} {x y : UInt64} (h : m.fl = subF x y) : m.cond 9 = decide (x.toNat ≤ y.toNat) := by
  have hc : m.c = decide (y.toNat ≤ x.toNat) := by rw [← subF_c, ← h]; rfl
  have hz : m.z = (x == y) := by rw [← sub_z, ← h]; rfl
  have e : m.cond 9 = !(m.c && !m.z) := by simp [A.cond]
  rw [e, hc, hz]
  by_cases hxy : x = y
  · subst hxy; simp
  · have : x.toNat ≠ y.toNat := fun h => hxy (UInt64.toNat_inj.mp h)
    simp only [beq_eq_false_iff_ne.mpr hxy, Bool.not_false, Bool.and_true]
    rw [← decide_not]; apply decide_eq_decide.mpr; omega

theorem writeN_1 (g : Nat → UInt8) (cb f x : UInt64) :
    writeN g (cb + f) 0 1 x.toNat = if (x - cb).toNat = f.toNat then 0 else g x.toNat := by
  have : (x - (cb + f)).toNat < 1 ↔ (x - cb).toNat = f.toNat := by
    simp only [toNat_sub, toNat_add]
    have := x.toNat_lt; have := cb.toNat_lt; have := f.toNat_lt
    omega
  unfold writeN
  rw [UInt64.ofNat_toNat]
  by_cases h : (x - cb).toNat = f.toNat
  · rw [if_pos ⟨this.mpr h, x.toNat_lt⟩, if_pos h]; simp
  · rw [if_neg (fun h' => h (this.mp h'.1)), if_neg h]

theorem reach_loop (hb : base + 4 * (i + 5) < 2 ^ 64) (hc : cardLoop <+: code.drop i) : ∀ (d : Nat) (m : A),
    m.pc.toNat = base + 4 * i → (m.reg 11).toNat < 2 ^ 63 → (m.reg 10).toNat < 2 ^ 63 →
    (m.reg 11).toNat ≤ (m.reg 10).toNat + d → Reach code base (i + 5) m (LoopR m) := by
  have hc4 : [eBcondBack 9 4] <+: code.drop (i + 4) := prefix_right (t := [eAddReg 12 13 10, eStrb0 31 12, eAddImm 10 10 1, eSubsReg 31 10 11]) hc
  have hc0 : [eAddReg 12 13 10, eStrb0 31 12, eAddImm 10 10 1, eSubsReg 31 10 11] <+: code.drop i :=
    (List.prefix_append _ [eBcondBack 9 4]).trans hc
  intro d
  induction d with
  | zero =>
    intro m hp h11 h10 hd
    refine (seg_iter.reach hp (by simp only [List.length_cons, List.length_nil]; omega) hc0).trans fun m1 hp1 ⟨a1, a2, a3, a4, a5⟩ => ?_
    have h1 : (m.reg 10 + 1).toNat = (m.reg 10).toNat + 1 := by rw [toNat_add]; simp; omega
    refine (reach_bcond (j := i + 5) (dec_bcondBack (by decide) (by decide) (by decide)) hp1 hc4
      (by rw [cond_ls a5, if_neg (by simp; omega)]; simp; omega) hb).mono fun m2 e => ?_
    rw [e]
    refine ⟨a1, a2, fun x => ?_⟩
    show m1.mem _ = _
    rw [a4, writeN_1]
    by_cases hx : (x - m.reg 13).toNat = (m.reg 10).toNat
    · rw [if_pos hx, if_pos (by omega)]
    · rw [if_neg hx, if_neg (by omega)]
  | succ d ih =>
    intro m hp h11 h10 hd
    refine (seg_iter.reach hp (by simp only [List.length_cons, List.length_nil]; omega) hc0).trans fun m1 hp1 ⟨a1, a2, a3, a4, a5⟩ => ?_
    have h1 : (m.reg 10 + 1).toNat = (m.reg 10).toNat + 1 := by rw [toNat_add]; simp; omega
    by_cases hl : (m.reg 10 + 1).toNat ≤ (m.reg 11).toNat
    · refine (reach_bcond (j := i) (dec_bcondBack (by decide) (by decide) (by decide)) hp1 hc4
        (by rw [cond_ls a5, if_pos (by simpa using hl)]; simp; omega) (by omega)).trans fun m2 hp2 e => ?_
      have e10 : m2.reg 10 = m.reg 10 + 1 := by rw [e]; exact a3
      have e11 : m2.reg 11 = m.reg 11 := by rw [e]; exact a1 11 (by decide) (by decide)
      refine (ih m2 hp2 (by rw [e11]; exact h11) (by rw [e10]; omega) (by rw [e10, e11]; omega)).mono
        fun m3 ⟨b1, b2, b3⟩ => ?_
      refine ⟨fun r h1 h2 => by rw [b1 r h1 h2, e]; exact a1 r h1 h2, by rw [b2, e]; exact a2, fun x => ?_⟩
      have e13 : m2.reg 13 = m.reg 13 := by rw [e]; exact a1 13 (by decide) (by decide)
      have em : m2.mem = m1.mem := by rw [e]
      rw [b3 x, e10, e11, e13, em, a4, writeN_1]
      by_cases hx : (x - m.reg 13).toNat = (m.reg 10).toNat
      · rw [if_neg (by omega), if_pos hx, if_pos (by omega)]
      · rw [if_neg hx]
        by_cases hy : (m.reg 10).toNat ≤ (x - m.reg 13).toNat ∧ (x - m.reg 13).toNat ≤ (m.reg 11).toNat
        · rw [if_pos (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega)]
    · refine (reach_bcond (j := i + 5) (dec_bcondBack (by decide) (by decide) (by decide)) hp1 hc4
        (by rw [cond_ls a5, if_neg (by simpa using hl)]; simp; omega) hb).mono fun m2 e => ?_
      rw [e]
      refine ⟨a1, a2, fun x => ?_⟩
      show m1.mem _ = _
      rw [a4, writeN_1]
      by_cases hx : (x - m.reg 13).toNat = (m.reg 10).toNat
      · rw [if_pos hx, if_pos (by omega)]
      · rw [if_neg hx, if_neg (by omega)]

/-! ## The routine

The table: its address, the area's start and the number of cards, three words the collector
keeps at `hdr`. -/

def hdr : UInt64 := 0x10000CE0
def tbl (g : Nat → UInt8) : UInt64 := read64 g hdr
def area (g : Nat → UInt8) : UInt64 := read64 g (hdr + 8)
def ncard (g : Nat → UInt8) : UInt64 := read64 g (hdr + 16)

/-- The card of an address: 512 bytes each, from the area's start. -/
def card (g : Nat → UInt8) (x : UInt64) : Nat := (x - area g).toNat / 512

/-- `x` is the byte of a card that writing from `lo` to `hi` marks. -/
def Marked (g : Nat → UInt8) (lo hi x : UInt64) : Prop :=
  tbl g ≠ 0 ∧ card g lo < (ncard g).toNat ∧ (x - tbl g).toNat < (ncard g).toNat ∧
  card g lo ≤ (x - tbl g).toNat ∧ ((x - tbl g).toNat = card g lo ∨ (x - tbl g).toNat ≤ card g hi)

instance (g : Nat → UInt8) (lo hi x : UInt64) : Decidable (Marked g lo hi x) := by unfold Marked; infer_instance

/-- What marking does. -/
def MarkR (lo hi : UInt64) (m m' : A) : Prop :=
  (∀ r, ¬ (10 ≤ r ∧ r ≤ 15) → r ≠ 30 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ (tbl m.mem = 0 → m'.fl = m.fl) ∧
  ∀ x : UInt64, m'.mem x.toNat = if Marked m.mem lo hi x then 0 else m.mem x.toNat

theorem lsr9 (x : UInt64) : (x >>> (9 : Nat).toUInt64).toNat = x.toNat / 512 := by
  rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ _

theorem cond_2 {m : A} {x y : UInt64} (h : m.fl = subF x y) : m.cond 2 = decide (y.toNat ≤ x.toNat) := by
  rw [← subF_c, ← h]; simp [A.cond, A.fl]
theorem cond_3 {m : A} {x y : UInt64} (h : m.fl = subF x y) : m.cond 3 = !decide (y.toNat ≤ x.toNat) := by
  rw [← subF_c, ← h]; simp [A.cond, A.fl]
theorem cond_0 {m : A} {x y : UInt64} (h : m.fl = subF x y) : m.cond 0 = (x == y) := by
  rw [← sub_z, ← h]; simp [A.cond, A.fl]

theorem seg_hdr : Seg [eAddImm 12 18 0xCE0, eLdp0 13 14 12, eSubsImm 31 13 0] (fun m m' => m.reg 18 = 0x10000000 →
    (∀ r, r ≠ 12 → r ≠ 13 → r ≠ 14 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.reg 12 = hdr ∧
    m'.reg 13 = tbl m.mem ∧ m'.reg 14 = area m.mem ∧ m'.fl = subF (tbl m.mem) 0) := by
  refine (seg_cons (dec_addImm (i := 0xCE0) (by decide) (by decide) (by decide)) (seg_cons (dec_ldp0 (by decide) (by decide) (by decide))
    (seg_w (dec_subsImm (i := 0) (by decide) (by decide) (by decide))))).mono ?_
  intro m m' h h18
  rw [ex_addI (by decide) (by decide), ex_cmpI (by decide), h18, show (0x10000000 : UInt64) + UInt64.ofNat 0xCE0 = hdr by decide] at h
  subst h
  have e0 : hdr + UInt64.ofInt 0 = hdr := by decide
  refine ⟨fun r h1 h2 h3 => ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [exec, A.put, A.next, A.setNZCV, A.wz, A.rs, upd, A.fl, tbl, area, e0, *]

theorem seg_lo : Seg [eLdr 15 12 16, eSubReg 10 10 14, eLsr 10 10 9, eSubsReg 31 10 15] (fun m m' =>
    m.reg 12 = hdr → m.reg 14 = area m.mem →
    (∀ r, r ≠ 10 → r ≠ 15 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.reg 15 = ncard m.mem ∧
    (m'.reg 10).toNat = card m.mem (m.reg 10) ∧ m'.fl = subF (m'.reg 10) (ncard m.mem)) := by
  refine (seg_cons (dec_ldr (by decide) (by decide) (by decide) (by decide)) (seg_cons (dec_subReg (by decide) (by decide) (by decide))
    (seg_cons (dec_lsr (by decide) (by decide) (by decide)) (seg_w (dec_subsReg (by decide) (by decide) (by decide)))))).mono ?_
  intro m m' h h12 h14
  rw [ex_ldr (by decide) (by decide), ex_subR (by decide), ex_lsr (by decide), ex_cmpR, h12] at h
  have e0 : hdr + UInt64.ofNat 16 = hdr + 16 := by decide
  subst h
  refine ⟨fun r h1 h2 => ?_, rfl, rfl, ?_, ?_, ?_⟩
  · simp [A.put, A.next, A.setNZCV, upd, h1, h2]
  · simp [A.put, A.next, A.setNZCV, upd, ncard, e0]
  · simp [A.put, A.next, A.setNZCV, upd, A.rz, h14, card]; exact Nat.shiftRight_eq_div_pow _ _
  · simp [A.put, A.next, A.setNZCV, upd, A.rz, A.fl, ncard, e0]

theorem seg_hi : Seg [eSubReg 11 11 14, eLsr 11 11 9, eSubsReg 31 11 15] (fun m m' =>
    (∀ r, r ≠ 11 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧
    (m'.reg 11).toNat = (m.reg 11 - m.reg 14).toNat / 512 ∧ m'.fl = subF (m'.reg 11) (m.reg 15)) := by
  refine (seg_cons (dec_subReg (by decide) (by decide) (by decide))
    (seg_cons (dec_lsr (by decide) (by decide) (by decide)) (seg_w (dec_subsReg (by decide) (by decide) (by decide))))).mono ?_
  intro m m' h
  rw [ex_subR (by decide), ex_lsr (by decide), ex_cmpR] at h
  subst h
  refine ⟨fun r h1 => ?_, rfl, rfl, ?_, ?_⟩
  · simp [A.put, A.next, A.setNZCV, upd, h1]
  · simp [A.put, A.next, A.setNZCV, upd, A.rz]; exact Nat.shiftRight_eq_div_pow _ _
  · simp [A.put, A.next, A.setNZCV, upd, A.rz, A.fl]

/-- From `common2` to the `ret`: x10 and x11 are the ends of the range. -/
theorem reach_body (hb : base + 4 * (i + 19) < 2 ^ 64) (hc : cardBody <+: code.drop i) (hp : m.pc.toNat = base + 4 * i)
    (h18 : m.reg 18 = 0x10000000) (ht : tbl m.mem ≠ 0) (hn : (ncard m.mem).toNat < 2 ^ 62) :
    Reach code base (i + 19) m (fun m' => MarkR (m.reg 10) (m.reg 11) m m' ∧ m'.reg 30 = m.reg 30) := by
  have c0 : [eAddImm 12 18 0xCE0, eLdp0 13 14 12, eSubsImm 31 13 0] <+: code.drop i := (List.prefix_append _ (eBcondTo 0 16 :: cardT1)).trans hc
  have c3 : (eBcondTo 0 16 :: cardT1) <+: code.drop (i + 3) := prefix_right (t := [eAddImm 12 18 0xCE0, eLdp0 13 14 12, eSubsImm 31 13 0]) hc
  have c4 : cardT1 <+: code.drop (i + 4) := prefix_right (t := [eBcondTo 0 16]) c3
  have c4' : [eLdr 15 12 16, eSubReg 10 10 14, eLsr 10 10 9, eSubsReg 31 10 15] <+: code.drop (i + 4) := (List.prefix_append _ (eBcondTo 2 11 :: cardT2)).trans c4
  have c8 : (eBcondTo 2 11 :: cardT2) <+: code.drop (i + 8) := prefix_right (t := [eLdr 15 12 16, eSubReg 10 10 14, eLsr 10 10 9, eSubsReg 31 10 15]) c4
  have c9 : cardT2 <+: code.drop (i + 9) := prefix_right (t := [eBcondTo 2 11]) c8
  have c9' : [eSubReg 11 11 14, eLsr 11 11 9, eSubsReg 31 11 15] <+: code.drop (i + 9) := (List.prefix_append _ (eBcondTo 3 2 :: eSubImm 11 15 1 :: cardLoop)).trans c9
  have c12 : (eBcondTo 3 2 :: eSubImm 11 15 1 :: cardLoop) <+: code.drop (i + 12) := prefix_right (t := [eSubReg 11 11 14, eLsr 11 11 9, eSubsReg 31 11 15]) c9
  have c13 : (eSubImm 11 15 1 :: cardLoop) <+: code.drop (i + 13) := prefix_right (t := [eBcondTo 3 2]) c12
  have c14 : cardLoop <+: code.drop (i + 14) := prefix_right (t := [eSubImm 11 15 1]) c13
  -- the header
  refine (seg_hdr.reach hp (by simp only [List.length_cons, List.length_nil]; omega) c0).trans fun m1 hp1 h1 => ?_
  change _ = base + 4 * (i + 3) at hp1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1 h18
  refine (reach_bcond (j := i + 4) (dec_bcondTo (by decide) (by decide)) hp1 c3
    (by rw [cond_0 a7, if_neg (by simpa using ht)]; omega) (by omega)).trans fun m2 hp2 e2 => ?_
  -- the first card
  refine (seg_lo.reach hp2 (by simp only [List.length_cons, List.length_nil]; omega) c4').trans fun m3 hp3 h3 => ?_
  change _ = base + 4 * (i + 8) at hp3
  have r2 : ∀ r, m2.reg r = m1.reg r := fun r => by rw [e2]
  have em2 : m2.mem = m.mem := by rw [e2]; exact a3
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h3 (by rw [r2, a4]) (by rw [r2, a6, em2])
  rw [em2] at b3 b4 b5 b6
  rw [r2, a1 10 (by decide) (by decide) (by decide)] at b5
  have keep3 : ∀ r, ¬ (10 ≤ r ∧ r ≤ 15) → m3.reg r = m.reg r := fun r hr => by
    rw [b1 r (by omega) (by omega), r2, a1 r (by omega) (by omega) (by omega)]
  have sp3 : m3.sp = m.sp := by rw [b2, e2]; exact a2
  by_cases hlo : (ncard m.mem).toNat ≤ card m.mem (m.reg 10)
  · -- before or past the area
    refine (reach_bcond (j := i + 19) (dec_bcondTo (by decide) (by decide)) hp3 c8
      (by rw [cond_2 b6, b5, if_pos (by simpa using hlo)]; omega) (by omega)).mono fun m4 e4 => ?_
    rw [e4]
    refine ⟨⟨fun r h1 _ => keep3 r h1, sp3, fun h => absurd h ht, fun x => ?_⟩, keep3 30 (by decide)⟩
    rw [if_neg (fun h => by have := h.2.1; omega)]
    show m3.mem _ = _; rw [b3]
  refine (reach_bcond (j := i + 9) (dec_bcondTo (by decide) (by decide)) hp3 c8
    (by rw [cond_2 b6, b5, if_neg (by simpa using hlo)]; omega) (by omega)).trans fun m4 hp4 e4 => ?_
  -- the last card
  refine (seg_hi.reach hp4 (by simp only [List.length_cons, List.length_nil]; omega) c9').trans fun m5 hp5 ⟨d1, d2, d3, d4, d5⟩ => ?_
  change _ = base + 4 * (i + 12) at hp5
  have r4 : ∀ r, m4.reg r = m3.reg r := fun r => by rw [e4]
  have e11 : m4.reg 11 = m.reg 11 := by
    rw [r4, b1 11 (by decide) (by decide), r2, a1 11 (by decide) (by decide) (by decide)]
  have e14 : m4.reg 14 = area m.mem := by rw [r4, b1 14 (by decide) (by decide), r2, a6]
  have e15 : m4.reg 15 = ncard m.mem := by rw [r4, b4]
  rw [e11, e14] at d4; rw [e15] at d5
  have hhi : (m5.reg 11).toNat = card m.mem (m.reg 11) := d4
  -- clip it, then the loop
  have clip : Reach code base (i + 14) m5 (fun m6 => (∀ r, r ≠ 11 → m6.reg r = m5.reg r) ∧ m6.sp = m5.sp ∧ m6.mem = m5.mem ∧
      (m6.reg 11).toNat = if card m.mem (m.reg 11) < (ncard m.mem).toNat then card m.mem (m.reg 11) else (ncard m.mem).toNat - 1) := by
    by_cases hh : card m.mem (m.reg 11) < (ncard m.mem).toNat
    · refine (reach_bcond (j := i + 14) (dec_bcondTo (by decide) (by decide)) hp5 c12
        (by rw [cond_3 d5, hhi, if_pos (by simpa using hh)]; omega) (by omega)).mono fun m6 e6 => ?_
      rw [e6, if_pos hh]; exact ⟨fun _ _ => rfl, rfl, rfl, hhi⟩
    · refine (reach_bcond (j := i + 13) (dec_bcondTo (by decide) (by decide)) hp5 c12
        (by rw [cond_3 d5, hhi, if_neg (by simpa using hh)]; omega) (by omega)).trans fun m6 hp6 e6 => ?_
      refine ((seg_w (dec_subImm (i := 1) (by decide) (by decide) (by decide))).reach hp6
        (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append [_] cardLoop).trans c13)).mono fun m7 e7 => ?_
      rw [ex_subI (by decide) (by decide)] at e7
      have h15 : m6.reg 15 = ncard m.mem := by rw [e6]; exact (d1 15 (by decide)).trans e15
      rw [e7, if_neg hh]
      refine ⟨fun r hr => ?_, by show m6.sp = _; rw [e6], by show m6.mem = _; rw [e6], ?_⟩
      · simp only [A.put, upd, if_neg hr]; rw [e6]
      simp only [A.put, upd, if_true, h15]
      rw [toNat_sub]; have := (ncard m.mem).toNat_lt; simp; omega
  refine clip.trans fun m6 hp6 ⟨f1, f2, f3, f4⟩ => ?_
  have g10 : (m6.reg 10).toNat = card m.mem (m.reg 10) := by rw [f1 10 (by decide), d1 10 (by decide), r4, b5]
  have g13 : m6.reg 13 = tbl m.mem := by
    rw [f1 13 (by decide), d1 13 (by decide), r4, b1 13 (by decide) (by decide), r2, a5]
  have gm : m6.mem = m.mem := by rw [f3, d3, e4]; exact b3
  have h11 : (m6.reg 11).toNat < 2 ^ 62 := by rw [f4]; split <;> omega
  refine (reach_loop (i := i + 14) (by omega) c14 _ m6 hp6 (by omega) (by omega) (Nat.le_add_left _ _)).mono fun m7 ⟨l1, l2, l3⟩ => ?_
  have keep7 : ∀ r, ¬ (10 ≤ r ∧ r ≤ 15) → m7.reg r = m.reg r := fun r hr => by
    rw [l1 r (by omega) (by omega), f1 r (by omega), d1 r (by omega), r4, keep3 r hr]
  refine ⟨⟨fun r h1 _ => keep7 r h1, by rw [l2, f2, d2, e4]; exact sp3, fun h => absurd h ht, fun x => ?_⟩, keep7 30 (by decide)⟩
  rw [l3 x, g10, g13, gm, f4]
  by_cases hm : Marked m.mem (m.reg 10) (m.reg 11) x
  · rw [if_pos hm]
    obtain ⟨-, m2, m3, m4, m5⟩ := hm
    rw [if_pos]; refine ⟨m4, ?_⟩; split <;> omega
  · rw [if_neg hm, if_neg]
    intro h; apply hm
    refine ⟨ht, by omega, ?_⟩
    split at h <;> omega

end A64proof
