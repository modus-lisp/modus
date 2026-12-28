import Mvmproof.Proofs.CollRefill
import Mvmproof.Proofs.GcCheck

/-!
# The collector's entry when nothing is collected: from the call back to the program

`refill_ok`: a full slice of the lock arena.  `limit_ok`: a limit that was taken away.  `refill_past`, `limit_past`: the comparison before the call is made again and finds room, so the program goes on where it
would have without the call.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca]

/-- The `n` bytes at `a` are none of the frame's: 13 words from `bp` up. -/
def Fre (bp a : UInt64) (n : Nat) : Prop := a.toNat + n ≤ 2 ^ 64 ∧ (a.toNat + n ≤ bp.toNat ∨ bp.toNat + 104 ≤ a.toNat)
instance (bp a : UInt64) (n : Nat) : Decidable (Fre bp a n) := by unfold Fre; infer_instance

/-- Where the call returns to. -/
def bck (m0 : X) : UInt64 := UInt64.ofNat (m0.rip + 5)
/-- What is before the call: `cmp rax, r14; jl`, or `cmp r12, r14; jl`, or something else. -/
def kin (m0 : X) : Nat := sit m0.mem (bck m0)

/-- At the call, for both ways.  The frame is `bp` up. -/
structure Ent0 (m0 : X) (bp rw_ rb : UInt64) : Prop where
  rsp : m0.reg 4 = bp + 104
  top : bp.toNat + 104 < 2 ^ 64
  rip : 9 ≤ m0.rip ∧ m0.rip + 5 < 2 ^ 64
  idl : Idl m0.mem m0.gs rw_ rb
  fre : ∀ a ∈ [0x10000DA8, read64 m0.mem 0x10000DA8 + 77904, m0.gs + 16, 0x10000FC8, 0x10000FF8, rw_, bck m0 + 18446744073709551602], Fre bp a 8

section
variable {code : List UInt8} {base : Nat} {bp rb rw_ aw : UInt64} {M P : Nat → UInt8} {m0 m : X}

theorem Fre.rd (h : Fre bp a n) {b : UInt64} (e : ∀ y, y < bp.toNat ∨ bp.toNat + 104 ≤ y → M y = P y) (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat + 8 ≤ a.toNat + n) : read64 M b = read64 P b :=
  rd_bytes (by have := h.1; omega) fun y hy => e y (by have := h.2; unfold Bw at hy; omega)

/-- What was found is there still. -/
theorem Ent0.keep (E : Ent0 m0 bp rw_ rb) (e : ∀ y, y < bp.toNat ∨ bp.toNat + 104 ≤ y → M y = m0.mem y) : Idl M m0.gs rw_ rb ∧ sit M (bck m0) = kin m0 := by
  have f := fun a h => (E.fre a h).rd e (Nat.le_refl _) (Nat.le_refl _)
  have f1 := f 0x10000DA8 (by simp)
  have f2 := f (read64 m0.mem 0x10000DA8 + 77904) (by simp)
  have f3 := f (m0.gs + 16) (by simp)
  have f5 : readZ M 0x10000FF8 4 = readZ m0.mem 0x10000FF8 4 := readZ_agree fun j hj => e _ (by
    have h := E.fre 0x10000FF8 (by simp)
    have b := Bw.of h.1 (i := j) (by omega)
    have := h.2; unfold Bw at b; omega)
  refine ⟨⟨by rw [f1]; exact E.idl.da, by rw [f1, f2]; exact E.idl.arm, (f _ (by simp)).trans E.idl.fl, by rw [f5, f3]; exact E.idl.rg, (f rw_ (by simp)).trans E.idl.rb⟩, ?_⟩
  unfold kin sit; rw [f _ (by simp)]

omit [Gca] in
/-- The way back, moved. -/
theorem bck_back (h : 9 ≤ m0.rip ∧ m0.rip + 5 < 2 ^ 64) : (bck m0).toNat = m0.rip + 5 ∧ (bck m0 + 18446744073709551602).toNat = m0.rip - 9 := by
  have : (bck m0).toNat = m0.rip + 5 := on h.2
  refine ⟨this, ?_⟩
  rw [UInt64.toNat_add, this]; show (m0.rip + 5 + 18446744073709551602) % 2 ^ 64 = _; omega

/-! ## A full slice -/

/-- At the call: this thread allocates from a slice of the lock arena, whose words are at `aw`: its begin, its frontier, its end. -/
structure Full (m0 : X) (bp aw rw_ rb : UInt64) : Prop where
  ent : Ent0 m0 bp rw_ rb
  /-- R14 is a limit -/
  r14 : m0.reg 14 ≠ 0
  r12 : m0.reg 12 ≠ 0
  rb0 : rb ≠ 0
  /-- a slice: the two spaces are one -/
  one : read64 m0.mem rb = read64 m0.mem (rb + 8)
  arw : read64 m0.mem 0x10000D98 = aw
  aw0 : aw ≠ 0
  lo : read64 m0.mem aw ≤ read64 m0.mem rb
  hi : read64 m0.mem rb < read64 m0.mem (aw + 16)
  /-- the bytes wanted are not absurdly many -/
  sz : (want m0.mem (bck m0) (m0.reg 0) (m0.reg 12)).toNat < 2 ^ 60
  /-- the arena has room for the chunk -/
  room : (read64 m0.mem (aw + 8)).toNat + (chunk (want m0.mem (bck m0) (m0.reg 0) (m0.reg 12))).toNat ≤ (read64 m0.mem (aw + 16)).toNat
  fd : Fre bp 0x10000D98 8
  fb : Fre bp rb 64
  fa : Fre bp aw 24
  ap : aw.toNat + 24 ≤ rb.toNat ∨ rb.toNat + 64 ≤ aw.toNat
  /-- the bytes before the call are none of these -/
  ca : (bck m0 + 18446744073709551602).toNat + 8 ≤ aw.toNat ∨ aw.toNat + 24 ≤ (bck m0 + 18446744073709551602).toNat
  cb : (bck m0 + 18446744073709551602).toNat + 8 ≤ rb.toNat ∨ rb.toNat + 64 ≤ (bck m0 + 18446744073709551602).toNat

/-- **Back from the call**, `nw` where the new chunk begins, `w` the bytes wanted: R12 and R14 are the chunk's, and so is an end in RAX; the other registers are as before.  The arena's frontier is after the chunk, the slice's block says the chunk;
all other memory is as before, but for the 104 bytes below the stack's top.  After a comparison it is before that again, else after the call. -/
structure Refilled (m0 : X) (bp aw rb nw w : UInt64) (m' : X) : Prop where
  rip : m'.rip = if kin m0 = szR ∨ kin m0 = szK then m0.rip - 9 else m0.rip + 5
  r0 : m'.reg 0 = if kin m0 = szR then m0.reg 0 - m0.reg 12 + nw else m0.reg 0
  r12 : m'.reg 12 = nw
  r14 : m'.reg 14 = lim nw w
  reg : ∀ p, p ≠ 0 → p ≠ 12 → p ≠ 14 → m'.reg p = m0.reg p
  sg : Sg3 m' = Sg3 m0
  af : read64 m'.mem (aw + 8) = nw + chunk w
  from_ : read64 m'.mem rb = nw
  to : read64 m'.mem (rb + 8) = nw
  size : read64 m'.mem (rb + 16) = chunk w
  alloc : read64 m'.mem (rb + 48) = nw
  limit : read64 m'.mem (rb + 56) = lim nw w
  mem : ∀ a, (a < bp.toNat ∨ bp.toNat + 104 ≤ a) → ¬ (aw.toNat + 8 ≤ a ∧ a < aw.toNat + 16) → ¬ (rb.toNat ≤ a ∧ a < rb.toNat + 24) → ¬ (rb.toNat + 48 ≤ a ∧ a < rb.toNat + 64) → m'.mem a = m0.mem a

omit [Gca] in
theorem plus {a : UInt64} {n : Nat} (h : a.toNat + n < 2 ^ 64) : (a + UInt64.ofNat n).toNat = a.toNat + n := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := n) (by omega)]; omega

theorem rfm_ok {nw w : UInt64} (h1 : rb.toNat + 64 ≤ 2 ^ 64) (h2 : aw.toNat + 24 ≤ 2 ^ 64) (ap : aw.toNat + 24 ≤ rb.toNat ∨ rb.toNat + 64 ≤ aw.toNat) :
    (read64 (rfm M aw rb nw w) (aw + 8) = nw + chunk w ∧ read64 (rfm M aw rb nw w) rb = nw ∧ read64 (rfm M aw rb nw w) (rb + 8) = nw ∧ read64 (rfm M aw rb nw w) (rb + 16) = chunk w ∧
      read64 (rfm M aw rb nw w) (rb + 48) = nw ∧ read64 (rfm M aw rb nw w) (rb + 56) = lim nw w) ∧
    ∀ a, ¬ (aw.toNat + 8 ≤ a ∧ a < aw.toNat + 16) → ¬ (rb.toNat ≤ a ∧ a < rb.toNat + 24) → ¬ (rb.toNat + 48 ≤ a ∧ a < rb.toNat + 64) → rfm M aw rb nw w a = M a := by
  have a8 : (aw + 8).toNat = aw.toNat + 8 := plus (n := 8) (by omega)
  have b8 : (rb + 8).toNat = rb.toNat + 8 := plus (n := 8) (by omega)
  have b16 : (rb + 16).toNat = rb.toNat + 16 := plus (n := 16) (by omega)
  have b48 : (rb + 48).toNat = rb.toNat + 48 := plus (n := 48) (by omega)
  have b56 : (rb + 56).toNat = rb.toNat + 56 := plus (n := 56) (by omega)
  have k {N : Nat → UInt8} {a b v : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) (h : Ap b a) := rd_apart (M := N) (v := v) ha hb h
  unfold rfm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun a n1 n2 n3 => ?_⟩
  · rw [k (by omega) (by omega) (by unfold Ap; omega), k (by omega) (by omega) (by unfold Ap; omega), k (by omega) (by omega) (by unfold Ap; omega), k (by omega) (by omega) (by unfold Ap; omega), k (by omega) (by omega) (by unfold Ap; omega)]
    exact read64_write64 _ _ _
  · rw [k (by omega) (by omega) (by unfold Ap; omega), k (by omega) (by omega) (by unfold Ap; omega), k (by omega) (by omega) (by unfold Ap; omega), k (by omega) (by omega) (by unfold Ap; omega)]
    exact read64_write64 _ _ _
  · rw [k (by omega) (by omega) (by unfold Ap; omega), k (by omega) (by omega) (by unfold Ap; omega), k (by omega) (by omega) (by unfold Ap; omega)]
    exact read64_write64 _ _ _
  · rw [k (by omega) (by omega) (by unfold Ap; omega)]
    exact read64_write64 _ _ _
  · rw [k (by omega) (by omega) (by unfold Ap; omega), k (by omega) (by omega) (by unfold Ap; omega)]
    exact read64_write64 _ _ _
  · exact read64_write64 _ _ _
  · rw [wr_out (by omega) (by unfold Bw; omega), wr_out (by omega) (by unfold Bw; omega), wr_out (by omega) (by unfold Bw; omega), wr_out (by omega) (by unfold Bw; omega), wr_out (by omega) (by unfold Bw; omega),
      wr_out (by omega) (by unfold Bw; omega)]

/-- The frame after `bkm`, and the rest. -/
theorem bkm_ok {V : Nat → UInt64} {ra old nw : UInt64} (top : bp.toNat + 104 < 2 ^ 64) (h : Frm bp M V) :
    Frm bp (bkm M bp ra (V 11) old nw) (fun k => if k = 12 then ra + 18446744073709551602 else if k = 11 then (if sit M ra = szR ∧ old ≠ 0 then V 11 - old + nw else V 11) else V k) ∧
      ∀ a, a < bp.toNat ∨ bp.toNat + 104 ≤ a → bkm M bp ra (V 11) old nw a = M a := by
  have b88 : (bp + 88).toNat = bp.toNat + 88 := fr_at top (k := 11) (by decide)
  have b96 : (bp + 96).toNat = bp.toNat + 96 := fr_at top (k := 12) (by decide)
  unfold bkm
  refine ⟨fun k hk => ?_, fun a ha => ?_⟩
  · have bk := fr_at top hk
    by_cases c : k = 12
    · subst c; exact read64_write64 _ _ _
    · rw [rd_apart (by omega) (by omega) (by unfold Ap; omega)]
      show _ = if k = 12 then _ else _
      rw [ite_eq_right c]
      by_cases d : k = 11
      · subst d; rw [ite_eq_left rfl]
        split
        · exact read64_write64 _ _ _
        · exact h 11 hk
      · rw [ite_eq_right d]
        split
        · rw [rd_apart (by omega) (by omega) (by unfold Ap; omega)]; exact h k hk
        · exact h k hk
  · rw [wr_out (by omega) (by unfold Bw; omega)]
    split
    · exact wr_out (by omega) (by unfold Bw; omega)
    · rfl

omit [Gca] in
/-- A register that is popped has its place in the frame. -/
theorem pop_at {p : Nat} (h : p < 15) (h4 : p ≠ 4) (h12 : p ≠ 12) (h14 : p ≠ 14) : ∃ i, i < 12 ∧ frO.getD i 0 = p ∧ (p ≠ 0 → i ≠ 11) := by
  have := (by decide : ∀ p, p < 15 → p = 4 ∨ p = 12 ∨ p = 14 ∨ (frO.idxOf p < 12 ∧ frO.getD (frO.idxOf p) 0 = p ∧ (p = 0 ∨ frO.idxOf p ≠ 11))) p h
  obtain ⟨a, b, c⟩ := ((this.resolve_left h4).resolve_left h12).resolve_left h14
  exact ⟨_, a, b, fun q => c.resolve_left q⟩

omit [Gca] in
theorem frw_reg {i : Nat} (h : i < 12) : frw m0 i = m0.reg (frO.getD i 0) := by
  unfold frw; split
  · omega
  · rfl

/-- **A full slice of the lock arena is given a new chunk, and nothing is collected.** -/
theorem refill_ok (F : Full m0 bp aw rw_ rb) (hT : RtAt code base gcA enT) :
    Reaches code base (Refilled m0 bp aw rb (read64 m0.mem (aw + 8)) (want m0.mem (bck m0) (m0.reg 0) (m0.reg 12))) (called m0) := by
  have E := F.ent
  have top := E.top
  have hb := bck_back E.rip
  refine (rf_push hT E.rsp top rfl).trans fun m1 ⟨e1, f1', R1, a5, ar, H1⟩ => ?_
  obtain ⟨I1, s1⟩ := E.keep e1
  have w1 := F.fb.1; have w2 := F.fa.1; have w3 := F.fb.2; have w4 := F.fa.2
  have a8 : (aw + 8).toNat = aw.toNat + 8 := plus (n := 8) (by omega)
  have a16 : (aw + 16).toNat = aw.toNat + 16 := plus (n := 16) (by omega)
  have b8 : (rb + 8).toNat = rb.toNat + 8 := plus (n := 8) (by omega)
  have q1 : read64 m1.mem rb = read64 m0.mem rb := F.fb.rd e1 (Nat.le_refl _) (by omega)
  have q2 : read64 m1.mem (rb + 8) = read64 m0.mem (rb + 8) := F.fb.rd e1 (by omega) (by omega)
  have q3 : read64 m1.mem aw = read64 m0.mem aw := F.fa.rd e1 (Nat.le_refl _) (by omega)
  have q4 : read64 m1.mem (aw + 8) = read64 m0.mem (aw + 8) := F.fa.rd e1 (by omega) (by omega)
  have q5 : read64 m1.mem (aw + 16) = read64 m0.mem (aw + 16) := F.fa.rd e1 (by omega) (by omega)
  have wq : want m1.mem (bck m0) (m0.reg 0) (m0.reg 12) = want m0.mem (bck m0) (m0.reg 0) (m0.reg 12) := by unfold want; rw [s1]; rfl
  refine (rf_find hT I1 F.rb0 (by rw [ar 14 (by decide) (by decide) (by decide)]; exact F.r14) H1).trans fun m2 ⟨R2, b0, b5, b12, H2⟩ => ?_
  refine (rf_site hT b0 (b5.trans a5) (by rw [q1, q2]; exact F.one) ((F.fd.rd e1 (Nat.le_refl _) (Nat.le_refl _)).trans F.arw) F.aw0 (by rw [q1, q3]; exact F.lo) (by rw [q1, q5]; exact F.hi)
    (ra := bck m0) (e := m0.reg 0) (f1' 12 (by decide)) (f1' 11 (by decide)) H2).trans fun m3 ⟨R3, c0, c7, c2, c11, c5, c12, H3⟩ => ?_
  refine (rf_size hT H3).trans fun m4 ⟨R4, d1, d0, d7, d11, d5, d12, H4⟩ => ?_
  have r12 : R3 12 = m0.reg 12 := c12.trans (b12.trans (ar 12 (by decide) (by decide) (by decide)))
  have rw2 : R3 2 = want m0.mem (bck m0) (m0.reg 0) (m0.reg 12) := by
    rw [c2, b12, ar 12 (by decide) (by decide) (by decide)]; exact wq
  rw [rw2] at d1
  have rm := F.room
  have lt := toNat_lt64 (read64 m0.mem (aw + 16))
  have sz := F.sz
  obtain ⟨w, hw⟩ : ∃ w, want m0.mem (bck m0) (m0.reg 0) (m0.reg 12) = w := ⟨_, rfl⟩
  rw [hw] at d1 rm sz ⊢
  refine (rf_take (w := w) hT (d0.trans c0) (d7.trans c7) d1 (by
    rw [q4, q5]; refine UInt64.le_iff_toNat_le.mpr ?_; rw [UInt64.toNat_add]; omega) H4).trans fun m5 ⟨R5, g10, g12, g14, g5, H5⟩ => ?_
  rw [q4] at g12 g14 H5
  obtain ⟨nw, hn⟩ : ∃ nw, read64 m0.mem (aw + 8) = nw := ⟨_, rfl⟩
  rw [hn] at g12 g14 H5 rm ⊢
  obtain ⟨⟨k1, k2, k3, k4, k5, k6⟩, ko⟩ := rfm_ok (M := m1.mem) (nw := nw) (w := w) w1 w2 F.ap
  have ll := lim_nat sz (nw := nw) (by omega)
  have g12' : R4 12 = m0.reg 12 := d12.trans r12
  have g5' : R5 5 = bp := g5.trans (d5.trans (c5.trans (b5.trans a5)))
  -- the frame is as it was
  have fr2 : Frm bp (rfm m1.mem aw rb nw w) (frw m0) := fun k hk => by
    have bk := fr_at top hk
    rw [← f1' k hk]
    exact rd_bytes (by omega) fun y hy => ko y (by unfold Bw at hy; omega) (by unfold Bw at hy; omega) (by unfold Bw at hy; omega)
  have s2 : sit (rfm m1.mem aw rb nw w) (bck m0) = kin m0 := by
    rw [← s1]; unfold sit
    rw [rd_bytes (M' := m1.mem) (E.fre _ (by simp)).1 fun y hy => ?_]
    have := F.ca; have := F.cb
    exact ko y (by unfold Bw at hy; omega) (by unfold Bw at hy; omega) (by unfold Bw at hy; omega)
  -- the end: `V` is the frame, `N` memory, when the registers are popped
  have fin : ∀ {N : Nat → UInt8} {V : Nat → UInt64} {R : Nat → UInt64} {m' : X}, (∀ a, a < bp.toNat ∨ bp.toNat + 104 ≤ a → N a = rfm m1.mem aw rb nw w a) →
      (V 12).toNat = (if kin m0 = szR ∨ kin m0 = szK then m0.rip - 9 else m0.rip + 5) → V 11 = (if kin m0 = szR then m0.reg 0 - m0.reg 12 + nw else m0.reg 0) → (∀ i, i < 11 → V i = frw m0 i) → R 12 = nw → R 14 = lim nw w →
      ((∀ a, a < bp.toNat ∨ bp.toNat + 96 ≤ a → m'.mem a = N a) ∧ m'.rip = (V 12).toNat ∧ m'.reg 4 = bp + 104 ∧ (∀ i, i < 12 → m'.reg (frO.getD i 0) = V i) ∧ m'.reg 12 = R 12 ∧ m'.reg 14 = R 14 ∧ Sgs m' = Sgs m0) →
      Refilled m0 bp aw rb nw w m' := by
    intro N V R m' hN v12 v11 vi x12 x14 ⟨hm, hr, h4, hp, h12, h14, hs⟩
    have o : ∀ a, a < bp.toNat ∨ bp.toNat + 104 ≤ a → m'.mem a = rfm m1.mem aw rb nw w a := fun a ha => (hm a (by omega)).trans (hN a ha)
    have wb {b : UInt64} (h : rb.toNat ≤ b.toNat ∧ b.toNat + 8 ≤ rb.toNat + 64 ∨ aw.toNat ≤ b.toNat ∧ b.toNat + 8 ≤ aw.toNat + 24) : read64 m'.mem b = read64 (rfm m1.mem aw rb nw w) b :=
      rd_bytes (by omega) fun y hy => o y (by unfold Bw at hy; omega)
    have b16 : (rb + 16).toNat = rb.toNat + 16 := plus (n := 16) (by omega)
    have b48 : (rb + 48).toNat = rb.toNat + 48 := plus (n := 48) (by omega)
    have b56 : (rb + 56).toNat = rb.toNat + 56 := plus (n := 56) (by omega)
    refine ⟨hr.trans v12, (hp 11 (by decide)).trans v11, h12.trans x12, h14.trans x14, fun p p0 p12 p14 => ?_, ?_, (wb (.inr (by omega))).trans k1, (wb (.inl (by omega))).trans k2, (wb (.inl (by omega))).trans k3,
      (wb (.inl (by omega))).trans k4, (wb (.inl (by omega))).trans k5, (wb (.inl (by omega))).trans k6, fun a h1 h2 h3 h4 => (o a h1).trans ((ko a h2 h3 h4).trans (e1 a h1))⟩
    · by_cases p4 : p = 4
      · subst p4; exact h4.trans E.rsp.symm
      · by_cases c : p < 15
        · obtain ⟨i, i1, i2, i3⟩ := pop_at c p4 p12 p14
          have := i3 p0
          rw [← i2, hp i i1, vi i (by omega), frw_reg i1]
        · have := congrFun (congrArg (·.2.2.2) hs) (p - 15)
          have e : p - 15 + 15 = p := by omega
          simp only [Sgs] at this
          rwa [e] at this
    · show (m'.fs, m'.gs, m'.xmm) = (m0.fs, m0.gs, m0.xmm)
      have h1 := congrArg (·.1) hs; have h2 := congrArg (·.2.1) hs; have h3 := congrArg (·.2.2.1) hs
      dsimp only [Sgs] at h1 h2 h3
      rw [h1, h2, h3]
  by_cases ck : kin m0 = szR ∨ kin m0 = szK
  · have c : ¬ R4 11 = 0 := by rw [d11, c11, s1, ite_eq_left ck]; decide
    rw [ite_eq_right c] at H5
    refine (rf_back hT g5' (by rw [g12, g14]; exact UInt64.lt_iff_toNat_lt.mpr (by omega)) (ra := bck m0) (e := m0.reg 0) (fr2 12 (by decide)) (fr2 11 (by decide)) (by rw [s2]; exact ck) H5).trans fun m6 ⟨R6, j5, j12, j14, H6⟩ => ?_
    obtain ⟨fb, fo⟩ := bkm_ok (ra := bck m0) (old := R5 10) (nw := R5 12) top fr2
    refine (rf_out hT top fb (j5.trans g5') (.inl rfl) H6).mono fun m' h => fin (V := fun k => if k = 12 then bck m0 + 18446744073709551602 else if k = 11 then (if sit (rfm m1.mem aw rb nw w) (bck m0) = szR ∧ R5 10 ≠ 0 then frw m0 11 - R5 10 + R5 12 else frw m0 11) else frw m0 k) (R := R6) fo ?_ ?_ ?_ (j12.trans g12) (j14.trans g14) h
    · rw [ite_eq_left rfl, ite_eq_left ck]; exact hb.2
    · show (if (11 : Nat) = 12 then _ else if (11 : Nat) = 11 then _ else _) = _
      rw [ite_eq_right (by decide), ite_eq_left rfl, s2, g10, g12', g12]
      by_cases c : kin m0 = szR
      · rw [ite_eq_left ⟨c, F.r12⟩, ite_eq_left c]; rfl
      · rw [ite_eq_right fun q => c q.1, ite_eq_right c]; rfl
    · intro i hi
      show (if i = 12 then _ else if i = 11 then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · have c : R4 11 = 0 := by rw [d11, c11, s1, ite_eq_right ck]
    rw [ite_eq_left c] at H5
    refine (rf_out hT top fr2 g5' (.inr rfl) H5).mono fun m' h => fin (V := frw m0) (R := R5) (fun _ _ => rfl) ?_ ?_ (fun _ _ => rfl) g12 g14 h
    · rw [ite_eq_right ck]; exact hb.1
    · rw [ite_eq_right fun q => ck (.inl q)]; rfl

/-! ## A limit that was taken away -/

/-- At the call: R14 is 0, and the region's block has a limit that R12 is below.  The call is from a comparison. -/
structure Taken (m0 : X) (bp rw_ rb : UInt64) : Prop where
  ent : Ent0 m0 bp rw_ rb
  r14 : m0.reg 14 = 0
  fb : Fre bp (blk rb + 56) 8
  lt : m0.reg 12 < read64 m0.mem (blk rb + 56)
  cmp : kin m0 = szR ∨ kin m0 = szK

/-- **Before the comparison again**, with the limit `l`: nothing else has changed, but for the 104 bytes below the stack's top. -/
structure Again (m0 : X) (bp l : UInt64) (m' : X) : Prop where
  rip : m'.rip = m0.rip - 9
  r14 : m'.reg 14 = l
  reg : ∀ p, p ≠ 14 → m'.reg p = m0.reg p
  sg : Sg3 m' = Sg3 m0
  mem : ∀ a, a < bp.toNat ∨ bp.toNat + 104 ≤ a → m'.mem a = m0.mem a

theorem limit_ok (T : Taken m0 bp rw_ rb) (hT : RtAt code base gcA enT) : Reaches code base (Again m0 bp (read64 m0.mem (blk rb + 56))) (called m0) := by
  have E := T.ent
  have top := E.top
  have hb := bck_back E.rip
  refine (rf_push hT E.rsp top rfl).trans fun m1 ⟨e1, f1', R1, a5, ar, H1⟩ => ?_
  obtain ⟨I1, s1⟩ := E.keep e1
  refine (rf_limit hT I1 (by rw [ar 14 (by decide) (by decide) (by decide)]; exact T.r14) H1).trans fun m2 ⟨R2, b14, b10, b5, b12, H2⟩ => ?_
  rw [T.fb.rd e1 (Nat.le_refl _) (Nat.le_refl _)] at b14
  have r12 : R2 12 = m0.reg 12 := b12.trans (ar 12 (by decide) (by decide) (by decide))
  refine (rf_back (ra := bck m0) (e := m0.reg 0) hT (b5.trans a5) (by rw [r12, b14]; exact T.lt) (f1' 12 (by decide)) (f1' 11 (by decide)) (by rw [s1]; exact T.cmp) H2).trans fun m3 ⟨R3, c5, c12, c14, H3⟩ => ?_
  obtain ⟨fb, fo⟩ := bkm_ok (ra := bck m0) (old := R2 10) (nw := R2 12) top f1'
  refine (rf_out hT top fb (c5.trans (b5.trans a5)) (.inl rfl) H3).mono fun m' ⟨hm, hr, h4, hp, h12, h14, hs⟩ => ?_
  refine ⟨hr.trans ?_, h14.trans (c14.trans b14), fun p p14 => ?_, ?_, fun a ha => (hm a (by omega)).trans ((fo a ha).trans (e1 a ha))⟩
  · exact hb.2
  · by_cases p4 : p = 4
    · subst p4; exact h4.trans E.rsp.symm
    by_cases p12 : p = 12
    · subst p12; exact h12.trans (c12.trans r12)
    by_cases c : p < 15
    · obtain ⟨i, i1, i2, -⟩ := pop_at c p4 p12 p14
      rw [← i2, hp i i1]
      rw [ite_eq_right (by omega), ← frw_reg i1]
      split
      · rename_i h; subst h; exact ite_eq_right fun q => q.2 b10
      · rfl
    · have := congrFun (congrArg (·.2.2.2) hs) (p - 15)
      have e : p - 15 + 15 = p := by omega
      simp only [Sgs] at this
      rwa [e] at this
  · show (m'.fs, m'.gs, m'.xmm) = (m0.fs, m0.gs, m0.xmm)
    have h1 := congrArg (·.1) hs; have h2 := congrArg (·.2.1) hs; have h3 := congrArg (·.2.2.1) hs
    dsimp only [Sgs] at h1 h2 h3
    rw [h1, h2, h3]

/-! ## Past the comparison -/

/-- What is before the call in the code: the comparison of the register `r` (0 or 12), a jump over the call and `n - 5` bytes more. -/
def CmpAt (code : List UInt8) (base a r n : Nat) : Prop := base ≤ a ∧ ∃ rest, code.drop (a - base) = eAlu 0x39 r 14 ++ eJccTo 12 n ++ rest

theorem cmp_past {a r n : Nat} (hr : r < 16) (hn : n < 2 ^ 31) (h : CmpAt code base a r n) (hm : m.rip = a) (lt : (m.reg r).toNat < (m.reg 14).toNat) (top : (m.reg 14).toNat < 2 ^ 63) :
    Reaches code base (fun m' => m'.rip = a + 9 + n ∧ m'.reg = m.reg ∧ m'.mem = m.mem) m := by
  obtain ⟨hb, rest, hd⟩ := h
  refine (reach_check (pre := []) (g := []) (R := fun a b => a = b) hr hn (fun _ _ _ _ _ _ _ hm => .done ⟨hm, rfl⟩) hb (by simpa [checkT] using hd) hm).mono ?_
  rintro m' ⟨m1, rfl, h1, h2, h3⟩
  rw [Co.Entry.slt_of lt top] at h3
  exact ⟨h3, h1, h2⟩

/-- **After the refill the program does not come to the call again**: the comparison finds room for the bytes wanted, and the program goes on where it says. -/
theorem refill_past {r n : Nat} (F : Full m0 bp aw rw_ rb) (hT : RtAt code base gcA enT) (hk : kin m0 = if r = 0 then szR else szK) (hr : r = 0 ∨ r = 12) (hn : n < 2 ^ 31) (hc : CmpAt code base (m0.rip - 9) r n)
    (hi : (read64 m0.mem (aw + 16)).toNat < 2 ^ 63) :
    Reaches code base (fun m' => m'.rip = m0.rip + n ∧ ∃ m1, Refilled m0 bp aw rb (read64 m0.mem (aw + 8)) (want m0.mem (bck m0) (m0.reg 0) (m0.reg 12)) m1 ∧ m'.reg = m1.reg ∧ m'.mem = m1.mem) (called m0) := by
  refine (refill_ok F hT).trans fun m1 h => ?_
  have room := F.room
  have L := lim_nat F.sz (nw := read64 m0.mem (aw + 8)) (by have := toNat_lt64 (read64 m0.mem (aw + 16)); omega)
  have rip := F.ent.rip
  have ck : kin m0 = szR ∨ kin m0 = szK := by rw [hk]; split <;> simp
  have h14 := h.r14
  refine (cmp_past (by omega) hn hc (h.rip.trans (ite_eq_left ck)) ?_ (by rw [h14]; omega)).mono fun m' ⟨a, b, c⟩ => ⟨by omega, m1, h, b, c⟩
  rw [h14]
  rcases hr with rfl | rfl
  · have e := h.r0
    rw [ite_eq_left (show kin m0 = szR from hk)] at e
    have w : want m0.mem (bck m0) (m0.reg 0) (m0.reg 12) = m0.reg 0 - m0.reg 12 := ite_eq_left (show sit m0.mem (bck m0) = szR from hk)
    rw [e, ← w, UInt64.toNat_add]; have := toNat_lt64 (lim (read64 m0.mem (aw + 8)) (want m0.mem (bck m0) (m0.reg 0) (m0.reg 12))); omega
  · rw [h.r12]; omega

/-- With the limit back, the program goes on if there is room, and comes to the call again, R14 being a limit now, if not. -/
theorem limit_past {r n : Nat} (T : Taken m0 bp rw_ rb) (hT : RtAt code base gcA enT) (hr : r < 14) (hn : n < 2 ^ 31) (hc : CmpAt code base (m0.rip - 9) r n)
    (lt : (m0.reg r).toNat < (read64 m0.mem (blk rb + 56)).toNat) (hi : (read64 m0.mem (blk rb + 56)).toNat < 2 ^ 63) :
    Reaches code base (fun m' => m'.rip = m0.rip + n ∧ m'.reg 14 = read64 m0.mem (blk rb + 56) ∧ (∀ p, p ≠ 14 → m'.reg p = m0.reg p) ∧ ∀ a, a < bp.toNat ∨ bp.toNat + 104 ≤ a → m'.mem a = m0.mem a) (called m0) := by
  refine (limit_ok T hT).trans fun m1 h => ?_
  have rip := T.ent.rip
  refine (cmp_past (by omega) hn hc h.rip (by rw [h.r14, h.reg r (by omega)]; exact lt) (by rw [h.r14]; exact hi)).mono fun m' ⟨a, b, c⟩ => ⟨by omega, by rw [b]; exact h.r14, by rw [b]; exact h.reg, by rw [c]; exact h.mem⟩
end
end Mvmproof.Gcp
