import A64proof.Block
import A64proof.Proofs.Ext
import A64proof.Proofs.Copy
import Mvmproof.Proofs.BlkAgree

/-!
# The loops of the block operations

`move_loop`: `moveT` is `memmove` (`moveB`).  `fillW_loop`, `fillB_loop`: the fills (`stosUp`).  The runs are inductions
on the bytes left; what is so far moved is `movedN` of the memory as it was.
-/
namespace A64proof
open Mvmproof

variable [Loc]

/-! ## Memory -/

theorem ofNat_sub_nat {d : UInt64} {x : Nat} (hx : x < 2 ^ 64) (h : d.toNat ≤ x) : (UInt64.ofNat x - d).toNat = x - d.toNat := by
  have := d.toNat_lt; rw [toNat_sub, UInt64.toNat_ofNat']; omega

/-- Byte `i` of a word read. -/
theorem read64_byte (m : Nat → UInt8) (a k : UInt64) (hk : k.toNat < 8) : (read64 m a >>> (8 * k)).toUInt8 = m (a + k).toNat := by
  have h : ∀ j : UInt64, (m (a + j).toNat).toNat < 256 := fun j => (m (a + j).toNat).toNat_lt
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    have e : ∀ n : Nat, k.toNat = n → n < 8 → k = UInt64.ofNat n := fun n h1 h2 => u64_eq (by rw [h1, UInt64.toNat_ofNat']; omega)
    have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h
    · exact .inl (e _ h (by decide))
    · exact .inr (.inl (e _ h (by decide)))
    · exact .inr (.inr (.inl (e _ h (by decide))))
    · exact .inr (.inr (.inr (.inl (e _ h (by decide)))))
    · exact .inr (.inr (.inr (.inr (.inl (e _ h (by decide))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (e _ h (by decide)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (e _ h (by decide))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (e _ h (by decide))))))))
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  unfold read64
  simp only []
  rw [UInt64.toNat_ofNat']
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (8 * (0 : UInt64)).toNat % 64 = 0 from rfl]; omega
  · rw [show (8 * (1 : UInt64)).toNat % 64 = 8 from rfl]; omega
  · rw [show (8 * (2 : UInt64)).toNat % 64 = 16 from rfl]; omega
  · rw [show (8 * (3 : UInt64)).toNat % 64 = 24 from rfl]; omega
  · rw [show (8 * (4 : UInt64)).toNat % 64 = 32 from rfl]; omega
  · rw [show (8 * (5 : UInt64)).toNat % 64 = 40 from rfl]; omega
  · rw [show (8 * (6 : UInt64)).toNat % 64 = 48 from rfl]; omega
  · rw [show (8 * (7 : UInt64)).toNat % 64 = 56 from rfl]; omega

/-- A word copied. -/
theorem copy8 (m : Nat → UInt8) {d s : UInt64} (hd : d.toNat + 8 < 2 ^ 64) (hs : s.toNat + 8 < 2 ^ 64) :
    write64 m d (read64 m s) = movedN m d.toNat s.toNat 8 := by
  funext x
  unfold write64 movedN
  by_cases h : d.toNat ≤ x ∧ x < d.toNat + 8
  · have e := ofNat_sub_nat (d := d) (x := x) (by omega) h.1
    rw [if_pos ⟨by omega, by omega⟩, if_pos h, read64_byte _ _ _ (by omega), toNat_add, e]; congr 1; omega
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2⟩
    have := d.toNat_lt; rw [toNat_sub, UInt64.toNat_ofNat'] at h1; omega

/-- A byte copied. -/
theorem copy1 (m : Nat → UInt8) {d s : UInt64} : writeN m d (readZ m s 1) 1 = movedN m d.toNat s.toNat 1 := by
  have e : readZ m s 1 = (m s.toNat).toUInt64 := UInt64.toNat_inj.mp (by rw [readZ1_nat]; simp)
  funext x
  rw [e, writeN1_at]; unfold movedN
  by_cases h : x = d.toNat
  · rw [if_pos h, if_pos (by omega), h, Nat.sub_self, Nat.add_zero]
  · rw [if_neg h, if_neg (by omega)]

/-- Going up: what was moved, and `w` bytes more. -/
theorem moved_up (g : Nat → UInt8) {D S k w : Nat} (h : D ≤ S ∨ S + (k + w) ≤ D) :
    movedN (movedN g D S k) (D + k) (S + k) w = movedN g D S (k + w) := by
  funext x; unfold movedN
  by_cases h1 : D + k ≤ x ∧ x < D + k + w
  · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]; congr 1; omega
  · rw [if_neg h1]
    by_cases h2 : D ≤ x ∧ x < D + k
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

/-- Going down: the top was moved, and `w` bytes more below. -/
theorem moved_down (g : Nat → UInt8) {D S k w n : Nat} (h : S < D) :
    movedN (movedN g (D + (k + w)) (S + (k + w)) n) (D + k) (S + k) w = movedN g (D + k) (S + k) (w + n) := by
  funext x; unfold movedN
  by_cases h1 : D + k ≤ x ∧ x < D + k + w
  · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : D + (k + w) ≤ x ∧ x < D + (k + w) + n
    · rw [if_pos h2, if_pos (by omega)]; congr 1; omega
    · rw [if_neg h2, if_neg (by omega)]

theorem moved_0 (g : Nat → UInt8) (D S : Nat) : movedN g D S 0 = g := by
  funext x; unfold movedN; rw [if_neg (by omega)]

/-- Two words copied, both read first. -/
theorem copy16 (m : Nat → UInt8) {d s : UInt64} (hd : d.toNat + 16 < 2 ^ 64) (hs : s.toNat + 16 < 2 ^ 64)
    (h : d.toNat ≤ s.toNat ∨ s.toNat + 16 ≤ d.toNat) :
    write64 (write64 m d (read64 m s)) (d + 8) (read64 m (s + 8)) = movedN m d.toNat s.toNat 16 := by
  have d8 : (d + 8).toNat = d.toNat + 8 := by rw [toNat_add, show (8 : UInt64).toNat = 8 from rfl]; omega
  have s8 : (s + 8).toNat = s.toNat + 8 := by rw [toNat_add, show (8 : UInt64).toNat = 8 from rfl]; omega
  have e : read64 m (s + 8) = read64 (movedN m d.toNat s.toNat 8) (s + 8) := read64_agree fun i hi => by
    have ei : (i.toUInt64).toNat = i := by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega
    unfold movedN
    rw [if_neg]
    rw [toNat_add, s8, ei]; omega
  rw [copy8 m (by omega) (by omega), e, copy8 _ (by omega) (by omega), d8, s8, moved_up m (k := 8) (w := 8) (by omega)]

/-! ## The branches -/

variable {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A} {code : List UInt32} {base i j : Nat} {g : Nat → UInt8}

theorem reach_cbzI {w : UInt32} {r : List UInt32} {t : Nat} {off : Int} (hd : decode w.toNat = some (.cbz t off)) (ht : t < 31)
    (hp : m.pc.toNat = base + 4 * i) (hc : (w :: r) <+: code.drop i) (hj : (if (m.reg t).toNat = 0 then (i : Int) + off else i + 1) = j)
    (hb : base + 4 * j < 2 ^ 64) : Reach code base j m (fun m' => m' = { m with pc := m'.pc }) := by
  have e0 : m.reg t = 0 ↔ (m.reg t).toNat = 0 := ⟨fun h => by rw [h]; rfl, fun h => u64_eq h⟩
  refine (reach_1 (j := j) hd hp hc ?_).mono fun m1 e => ?_
  · simp only [exec, rz_of ht]
    split
    · rename_i h; rw [if_pos (e0.mp h)] at hj; exact pc_off hp hj hb
    · rename_i h; rw [if_neg (fun h' => h (e0.mpr h'))] at hj
      have : j = i + 1 := by omega
      subst this; exact pc_next hp hb
  · subst e; simp only [exec]; split <;> rfl

theorem reach_bI {w : UInt32} {r : List UInt32} {off : Int} (hd : decode w.toNat = some (.b off))
    (hp : m.pc.toNat = base + 4 * i) (hc : (w :: r) <+: code.drop i) (hj : (i : Int) + off = j) (hb : base + 4 * j < 2 ^ 64) :
    Reach code base j m (fun m' => m' = { m with pc := m'.pc }) :=
  (reach_1 (j := j) hd hp hc (pc_off hp hj hb)).mono fun m1 e => by subst e; rfl

/-- The compare `cmp xr, #n`, and then CC or CS. -/
theorem seg_cmpN {w : UInt32} {r n : Nat} (hr : r < 31) (hd : decode w.toNat = some (.addsub true true 31 r (.imm (UInt64.ofNat n)))) :
    Seg [w] (fun m m' => m' = { m with pc := m'.pc, n := m'.n, z := m'.z, c := m'.c, v := m'.v } ∧ m'.fl = subF (m.reg r) (UInt64.ofNat n)) :=
  (seg_w hd).mono fun m m' e => by rw [ex_cmpI hr] at e; subst e; exact ⟨rfl, rfl⟩

theorem seg_cmpRR {w : UInt32} {r s : Nat} (hr : r < 31) (hs : s < 31) (hd : decode w.toNat = some (.addsub true true 31 r (.reg s))) :
    Seg [w] (fun m m' => m' = { m with pc := m'.pc, n := m'.n, z := m'.z, c := m'.c, v := m'.v } ∧ m'.fl = subF (m.reg r) (m.reg s)) :=
  (seg_w hd).mono fun m m' e => by rw [ex_cmpR] at e; subst e; exact ⟨rfl, by simp only [rz_of hr, rz_of hs]; rfl⟩

/-! ## One turn of each loop -/

/-- x9 and x10 `w` on (or back), x11 `w` less, and the memory. -/
def Turn (up : Bool) (w : Nat) (M : A → Nat → UInt8) (m m' : A) : Prop :=
  Fx [9, 10, 11, 12, 13] m m' ∧ m'.reg 9 = (if up then m.reg 9 + UInt64.ofNat w else m.reg 9 - UInt64.ofNat w) ∧
  m'.reg 10 = (if up then m.reg 10 + UInt64.ofNat w else m.reg 10 - UInt64.ofNat w) ∧ m'.reg 11 = m.reg 11 - UInt64.ofNat w ∧ m'.mem = M m

theorem minus (x : UInt64) (w : Nat) (hw : w = 1 ∨ w = 8) : x + UInt64.ofInt (-(w : Int)) = x - UInt64.ofNat w := by
  rcases hw with rfl | rfl
  · rw [show UInt64.ofInt (-((1 : Nat) : Int)) = -(UInt64.ofNat 1) by decide, ← UInt64.sub_eq_add_neg]
  · rw [show UInt64.ofInt (-((8 : Nat) : Int)) = -(UInt64.ofNat 8) by decide, ← UInt64.sub_eq_add_neg]

theorem turn16 : Seg [0xA8C1354C, 0xA881352C, 0xD100416B]
    (Turn true 16 fun m => write64 (write64 m.mem (m.reg 9) (read64 m.mem (m.reg 10))) (m.reg 9 + 8) (read64 m.mem (m.reg 10 + 8))) := by
  refine (seg_cons (i := .ldpPost 12 13 10 16) (by decide) <| seg_cons (i := .stpPost 12 13 9 16) (by decide) <|
    seg_w (i := .addsub true false 11 11 (.imm (UInt64.ofNat 16))) (by decide)).mono fun m m' e => ?_
  rw [ex_subI (by decide) (by decide)] at e; subst e
  refine ⟨⟨fun r hr => ?_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2]
  all_goals simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd]; try rfl

theorem turn8u : Seg [0xF840854C, 0xF800852C, 0xD100216B] (Turn true 8 fun m => write64 m.mem (m.reg 9) (read64 m.mem (m.reg 10))) := by
  refine (seg_cons (i := .ldx 3 12 10 false 8) (by decide) <| seg_cons (i := .stx 3 12 9 false 8) (by decide) <|
    seg_w (i := .addsub true false 11 11 (.imm (UInt64.ofNat 8))) (by decide)).mono fun m m' e => ?_
  rw [ex_subI (by decide) (by decide)] at e; subst e
  refine ⟨⟨fun r hr => ?_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2]
  · simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd]; try rfl
  · simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd]; try rfl
  · simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd]; try rfl
  · simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd]; rw [← readZ_8]; rfl

theorem turn8d : Seg [0xF85F8D4C, 0xF81F8D2C, 0xD100216B]
    (Turn false 8 fun m => write64 m.mem (m.reg 9 - UInt64.ofNat 8) (read64 m.mem (m.reg 10 - UInt64.ofNat 8))) := by
  refine (seg_cons (i := .ldx 3 12 10 true (-(8 : Nat))) (by decide) <| seg_cons (i := .stx 3 12 9 true (-(8 : Nat))) (by decide) <|
    seg_w (i := .addsub true false 11 11 (.imm (UInt64.ofNat 8))) (by decide)).mono fun m m' e => ?_
  rw [ex_subI (by decide) (by decide)] at e; subst e
  have M := fun x => minus x 8 (.inr rfl)
  refine ⟨⟨fun r hr => ?_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2]
  · simp only [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd, M]; simp [upd]
  · simp only [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd, M]; simp [upd]
  · simp only [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd, M]; simp [upd]
  · simp only [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd, M]; rw [← readZ_8]; simp [upd]; rfl

theorem turn1u : Seg [0x3840154C, 0x3800152C, 0xD100056B] (Turn true 1 fun m => writeN m.mem (m.reg 9) (readZ m.mem (m.reg 10) 1) 1) := by
  refine (seg_cons (i := .ldx 0 12 10 false 1) (by decide) <| seg_cons (i := .stx 0 12 9 false 1) (by decide) <|
    seg_w (i := .addsub true false 11 11 (.imm (UInt64.ofNat 1))) (by decide)).mono fun m m' e => ?_
  rw [ex_subI (by decide) (by decide)] at e; subst e
  refine ⟨⟨fun r hr => ?_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2]
  all_goals simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd]; try rfl

theorem turn1d : Seg [0x385FFD4C, 0x381FFD2C, 0xD100056B]
    (Turn false 1 fun m => writeN m.mem (m.reg 9 - UInt64.ofNat 1) (readZ m.mem (m.reg 10 - UInt64.ofNat 1) 1) 1) := by
  refine (seg_cons (i := .ldx 0 12 10 true (-(1 : Nat))) (by decide) <| seg_cons (i := .stx 0 12 9 true (-(1 : Nat))) (by decide) <|
    seg_w (i := .addsub true false 11 11 (.imm (UInt64.ofNat 1))) (by decide)).mono fun m m' e => ?_
  rw [ex_subI (by decide) (by decide)] at e; subst e
  have M := fun x => minus x 1 (.inl rfl)
  refine ⟨⟨fun r hr => ?_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2]
  all_goals simp only [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd, M]; simp [upd]

/-! ## Loops in general -/

/-- The same but for the pc and the flags. -/
def SameM (m m' : A) : Prop := m'.reg = m.reg ∧ m'.sp = m.sp ∧ m'.mem = m.mem

theorem same_pc {m m' : A} (h : m' = { m with pc := m'.pc }) : SameM m m' := by rw [h]; exact ⟨rfl, rfl, rfl⟩
theorem same_fl {m m' : A} (h : m' = { m with pc := m'.pc, n := m'.n, z := m'.z, c := m'.c, v := m'.v }) : SameM m m' := by
  rw [h]; exact ⟨rfl, rfl, rfl⟩
theorem SameM.trans {a b d : A} (h1 : SameM a b) (h2 : SameM b d) : SameM a d := ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- `x: cmp xq, #w ; b.cc out ; body ; b x`: turns while at least `w` is left. -/
theorem loopF {c1 c2 c3 : UInt32} {bd r : List UInt32} {q w : Nat} {off bk : Int} {R : A → A → Prop} {I : Nat → A → Prop} (hq : q < 31) (h0 : 0 < w)
    (hw : w < 2 ^ 32) (h1 : decode c1.toNat = some (.addsub true true 31 q (.imm (UInt64.ofNat w)))) (h2 : decode c2.toNat = some (.bcond 3 off))
    (h3 : decode c3.toNat = some (.b bk)) (hT : Seg bd R) (hbk : bk = -((2 + bd.length : Nat) : Int)) (hc : (c1 :: c2 :: (bd ++ c3 :: r)) <+: code.drop i)
    (hj : (i : Int) + 1 + off = j) (hb : base + 4 * (i + 3 + bd.length) < 2 ^ 64) (hb' : base + 4 * j < 2 ^ 64)
    (Iq : ∀ n m, I n m → (m.reg q).toNat = n) (Is : ∀ n m m', I n m → SameM m m' → I n m') (It : ∀ n m m', w ≤ n → I n m → R m m' → I (n - w) m') :
    ∀ (n : Nat) (m : A), m.pc.toNat = base + 4 * i → I n m → Reach code base j m (fun m' => ∃ r, r < w ∧ r ≤ n ∧ I r m') := by
  have e1 := prefix_right (t := [c1]) hc
  have e2 := prefix_right (t := [c2]) e1
  have e3 := prefix_right e2
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro m hp hI
    have wn : (UInt64.ofNat w).toNat = w := by rw [UInt64.toNat_ofNat']; omega
    refine ((seg_cmpN hq h1).reach hp (by simp only [List.length_singleton]; omega) ((List.prefix_append [c1] _).trans hc)).trans fun m1 hp1 ⟨a1, a2⟩ => ?_
    change _ = base + 4 * (i + 1) at hp1
    have hI1 := Is _ _ _ hI (same_fl a1)
    have hcc : m1.cond 3 = decide (n < w) := by
      rw [cond_3 a2, wn, Iq _ _ hI, ← decide_not]; exact decide_eq_decide.mpr (by omega)
    by_cases hn : n < w
    · refine (reach_bcond (j := j) h2 hp1 e1 (by rw [hcc, decide_eq_true hn, if_pos rfl]; omega) hb').mono fun m2 e => ?_
      exact ⟨n, hn, Nat.le_refl _, Is _ _ _ hI1 (same_pc e)⟩
    · refine (reach_bcond (j := i + 2) h2 hp1 e1 (by rw [hcc, decide_eq_false hn, if_neg (by decide)]; omega) (by omega)).trans fun m2 hp2 e => ?_
      refine (hT.reach (i := i + 2) hp2 (by omega) ((List.prefix_append _ _).trans e2)).trans fun m3 hp3 h => ?_
      have hI3 := It _ _ _ (by omega) (Is _ _ _ hI1 (same_pc e)) h
      refine (reach_bI (j := i) h3 hp3 e3 (by omega) (by omega)).trans fun m4 hp4 e4 => ?_
      exact (ih (n - w) (by omega) m4 hp4 (Is _ _ _ hI3 (same_pc e4))).mono fun m5 ⟨r, r1, r2, r3⟩ => ⟨r, r1, by omega, r3⟩

/-- `x: cbz xq, out ; body ; b x`: turns until nothing is left. -/
theorem loopZ {c1 c3 : UInt32} {bd r : List UInt32} {q : Nat} {off bk : Int} {R : A → A → Prop} {I : Nat → A → Prop} (hq : q < 31)
    (h1 : decode c1.toNat = some (.cbz q off))
    (h3 : decode c3.toNat = some (.b bk)) (hT : Seg bd R) (hbk : bk = -((1 + bd.length : Nat) : Int)) (hc : (c1 :: (bd ++ c3 :: r)) <+: code.drop i)
    (hj : (i : Int) + off = j) (hb : base + 4 * (i + 2 + bd.length) < 2 ^ 64) (hb' : base + 4 * j < 2 ^ 64)
    (Iq : ∀ n m, I n m → (m.reg q).toNat = n) (Is : ∀ n m m', I n m → SameM m m' → I n m') (It : ∀ n m m', 1 ≤ n → I n m → R m m' → I (n - 1) m') :
    ∀ (n : Nat) (m : A), m.pc.toNat = base + 4 * i → I n m → Reach code base j m (I 0)
  | 0, m, hp, hI => (reach_cbzI (j := j) h1 hq hp hc (by rw [Iq _ _ hI, if_pos rfl]; exact hj) hb').mono fun m1 e => Is _ _ _ hI (same_pc e)
  | n + 1, m, hp, hI => by
    have e2 := prefix_right (t := [c1]) hc
    have e3 := prefix_right e2
    refine (reach_cbzI (j := i + 1) h1 hq hp hc (by rw [Iq _ _ hI, if_neg (by omega)]; rfl) (by omega)).trans fun m2 hp2 e => ?_
    refine (hT.reach (i := i + 1) hp2 (by omega) ((List.prefix_append _ _).trans e2)).trans fun m3 hp3 h => ?_
    have hI3 := It _ _ _ (by omega) (Is _ _ _ hI (same_pc e)) h
    refine (reach_bI (j := i) h3 hp3 e3 (by omega) (by omega)).trans fun m4 hp4 e4 => ?_
    exact loopZ hq h1 h3 hT hbk hc hj hb hb' Iq Is It n m4 hp4 (Is _ _ _ hI3 (same_pc e4))

/-! ## `memmove` -/

/-- `n` bytes left of `N`, going up. -/
def Up (m0 : A) (g : Nat → UInt8) (D S N n : Nat) (m : A) : Prop :=
  Fx [9, 10, 11, 12, 13] m0 m ∧ (m.reg 9).toNat = D + (N - n) ∧ (m.reg 10).toNat = S + (N - n) ∧ (m.reg 11).toNat = n ∧ n ≤ N ∧ m.mem = movedN g D S (N - n)
/-- And going down. -/
def Down (m0 : A) (g : Nat → UInt8) (D S N n : Nat) (m : A) : Prop :=
  Fx [9, 10, 11, 12, 13] m0 m ∧ (m.reg 9).toNat = D + n ∧ (m.reg 10).toNat = S + n ∧ (m.reg 11).toNat = n ∧ n ≤ N ∧ m.mem = movedN g (D + n) (S + n) (N - n)

variable {m0 : A} {D T N : Nat}

theorem Up.same {n : Nat} (h : Up m0 g D T N n m) (e : SameM m m') : Up m0 g D T N n m' := by
  obtain ⟨a, b, d⟩ := e; obtain ⟨h1, h2⟩ := h
  unfold Up Fx; rw [a, b, d]; exact ⟨⟨h1.1, h1.2⟩, h2⟩
theorem Down.same {n : Nat} (h : Down m0 g D T N n m) (e : SameM m m') : Down m0 g D T N n m' := by
  obtain ⟨a, b, d⟩ := e; obtain ⟨h1, h2⟩ := h
  unfold Down Fx; rw [a, b, d]; exact ⟨⟨h1.1, h1.2⟩, h2⟩

theorem Up.turn {n w : Nat} {M : A → Nat → UInt8} (hD : D + N < 2 ^ 64) (hS : T + N < 2 ^ 64) (hj : D ≤ T ∨ T + N ≤ D) (hw : w ≤ n)
    (hM : M m = movedN m.mem (m.reg 9).toNat (m.reg 10).toNat w) (h : Up m0 g D T N n m) (t : Turn true w M m m') : Up m0 g D T N (n - w) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨t1, t2, t3, t4, t5⟩ := t
  have wn : (UInt64.ofNat w).toNat = w := by rw [UInt64.toNat_ofNat']; omega
  refine ⟨h1.trans t1 (fun _ h => h) (fun _ h => h), ?_, ?_, ?_, by omega, ?_⟩
  · rw [t2, if_pos rfl, toNat_add, h2, wn]; omega
  · rw [t3, if_pos rfl, toNat_add, h3, wn]; omega
  · rw [t4, toNat_sub, h4, wn]; omega
  · rw [t5, hM, h6, h2, h3, moved_up g (by omega), show N - n + w = N - (n - w) by omega]

theorem Down.turn {n w : Nat} {M : A → Nat → UInt8} (hD : D + N < 2 ^ 64) (hS : T + N < 2 ^ 64) (hj : T < D) (hw : w ≤ n)
    (hM : M m = movedN m.mem (m.reg 9 - UInt64.ofNat w).toNat (m.reg 10 - UInt64.ofNat w).toNat w) (h : Down m0 g D T N n m) (t : Turn false w M m m') :
    Down m0 g D T N (n - w) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨t1, t2, t3, t4, t5⟩ := t
  have wn : (UInt64.ofNat w).toNat = w := by rw [UInt64.toNat_ofNat']; omega
  have e9 : (m.reg 9 - UInt64.ofNat w).toNat = D + (n - w) := by rw [toNat_sub, h2, wn]; omega
  have e10 : (m.reg 10 - UInt64.ofNat w).toNat = T + (n - w) := by rw [toNat_sub, h3, wn]; omega
  refine ⟨h1.trans t1 (fun _ h => h) (fun _ h => h), ?_, ?_, ?_, by omega, ?_⟩
  · rw [t2, if_neg (by decide)]; exact e9
  · rw [t3, if_neg (by decide)]; exact e10
  · rw [t4, toNat_sub, h4, wn]; omega
  · rw [t5, hM, h6, e9, e10, show D + n = D + ((n - w) + w) by omega, show T + n = T + ((n - w) + w) by omega, moved_down g hj, show w + (N - n) = N - (n - w) by omega]

/-- What `memmove` does. -/
def MovedR (m m' : A) : Prop := Fx [9, 10, 11, 12, 13] m m' ∧ m'.mem = moveB m.mem (m.reg 9) (m.reg 10) (m.reg 11).toNat

theorem nop_reach {r : List UInt32} (hp : m.pc.toNat = base + 4 * i) (hc : (0xD503201F :: r) <+: code.drop i) (hb : base + 4 * (i + 1) < 2 ^ 64) :
    Reach code base (i + 1) m (SameM m) :=
  (reach_1 (ins := .nop) (by decide) hp hc (pc_next hp hb)).mono fun m1 e => by subst e; exact ⟨rfl, rfl, rfl⟩

theorem move_loop (hb : base + 4 * (i + 36) < 2 ^ 64) (hc : moveT <+: code.drop i) (hp : m.pc.toNat = base + 4 * i)
    (hd : (m.reg 9).toNat + (m.reg 11).toNat < 2 ^ 64) (hs : (m.reg 10).toNat + (m.reg 11).toNat < 2 ^ 64) : Reach code base (i + 36) m (MovedR m) := by
  have at' : ∀ k, moveT.drop k <+: code.drop (i + k) := fun k => prefix_drop (List.prefix_refl _) hc
  have mz : ∀ m', Fx [9, 10, 11, 12, 13] m m' → m'.mem = movedN m.mem (m.reg 9).toNat (m.reg 10).toNat (m.reg 11).toNat → MovedR m m' :=
    fun m' h1 h2 => ⟨h1, by rw [h2]; funext x; exact (moveB_nat _ hd hs x).symm⟩
  -- the end
  have fin : ∀ m1 : A, m1.pc.toNat = base + 4 * (i + 35) → MovedR m m1 → Reach code base (i + 36) m1 (MovedR m) := fun m1 hp1 h =>
    (nop_reach hp1 (at' 35) hb).mono fun m2 ⟨e1, e2, e3⟩ => by unfold MovedR Fx; rw [e1, e2, e3]; exact h
  -- up
  have up : ((m.reg 9).toNat ≤ (m.reg 10).toNat ∨ (m.reg 10).toNat + (m.reg 11).toNat ≤ (m.reg 9).toNat) →
      ∀ m1 : A, m1.pc.toNat = base + 4 * (i + 19) → Up m m.mem (m.reg 9).toNat (m.reg 10).toNat (m.reg 11).toNat (m.reg 11).toNat m1 →
      Reach code base (i + 36) m1 (MovedR m) := by
    intro hj m1 hp1 h1
    refine (loopF (j := i + 25) (q := 11) (w := 16) (I := Up m m.mem _ _ _) (bk := -5) (off := 5) (r := moveT.drop 25) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) turn16 rfl
      (at' 19) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (by omega) (fun _ _ h => h.2.2.2.1) (fun _ _ _ h e => h.same e)
      (fun n a b hw h t => h.turn hd hs hj hw (by
        have e1 := h.2.1; have e2 := h.2.2.1; have := h.2.2.2.2.1
        exact copy16 _ (by omega) (by omega) (by omega)) t) _ m1 hp1 h1).trans fun m2 hp2 ⟨n2, _, _, h2⟩ => ?_
    -- 8 more
    refine (seg_cmpN (r := 11) (n := 8) (by decide) (by decide) |>.reach hp2 (by simp only [List.length_singleton]; omega) ((List.prefix_append [_] _).trans (at' 25))).trans
      fun m3 hp3 ⟨a1, a2⟩ => ?_
    change _ = base + 4 * (i + 26) at hp3
    have h3 := h2.same (same_fl a1)
    have hcc : m3.cond 3 = decide (n2 < 8) := by
      rw [cond_3 a2, h2.2.2.2.1, ← decide_not]; exact decide_eq_decide.mpr (by rw [show (UInt64.ofNat 8).toNat = 8 from rfl]; omega)
    have mid : Reach code base (i + 30) m3 (fun m' => ∃ n', Up m m.mem (m.reg 9).toNat (m.reg 10).toNat (m.reg 11).toNat n' m') := by
      by_cases hn : n2 < 8
      · exact (reach_bcond (j := i + 30) (cc := 3) (off := 4) (by decide) hp3 (at' 26) (by rw [hcc, decide_eq_true hn, if_pos rfl]; omega) (by omega)).mono
          fun m4 e => ⟨n2, h3.same (same_pc e)⟩
      · refine (reach_bcond (j := i + 27) (cc := 3) (off := 4) (by decide) hp3 (at' 26) (by rw [hcc, decide_eq_false hn, if_neg (by decide)]; omega) (by omega)).trans
          fun m4 hp4 e => ?_
        have h4 := h3.same (same_pc e)
        refine (turn8u.reach (i := i + 27) hp4 (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans (at' 27))).mono fun m5 t =>
          ⟨n2 - 8, h4.turn hd hs hj (by omega) (by
            have e1 := h4.2.1; have e2 := h4.2.2.1; have := h4.2.2.2.2.1
            exact copy8 _ (by omega) (by omega)) t⟩
    refine mid.trans fun m4 hp4 ⟨n4, h4⟩ => ?_
    refine (loopZ (j := i + 35) (q := 11) (I := Up m m.mem _ _ _) (bk := -4) (off := 5) (r := moveT.drop 35) (by decide) (by decide) (by decide) turn1u rfl
      (at' 30) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (by omega) (fun _ _ h => h.2.2.2.1) (fun _ _ _ h e => h.same e)
      (fun n a b hw h t => h.turn hd hs hj hw (copy1 _) t) _ m4 hp4 h4).trans fun m5 hp5 h5 => ?_
    exact fin m5 hp5 (mz m5 h5.1 (by rw [h5.2.2.2.2.2, Nat.sub_zero]))
  have start : ∀ m1, SameM m m1 → Up m m.mem (m.reg 9).toNat (m.reg 10).toNat (m.reg 11).toNat (m.reg 11).toNat m1 := fun m1 ⟨e1, e2, e3⟩ => by
    unfold Up Fx; rw [e1, e2, e3, Nat.sub_self, moved_0]; exact ⟨⟨fun _ _ => rfl, rfl⟩, rfl, rfl, rfl, Nat.le_refl _, rfl⟩
  -- nothing to move
  by_cases h0 : (m.reg 11).toNat = 0
  · exact (reach_cbzI (j := i + 35) (t := 11) (off := 35) (by decide) (by decide) hp (at' 0) (by rw [if_pos h0]; omega) (by omega)).trans fun m1 hp1 e =>
      fin m1 hp1 (by
        obtain ⟨e1, e2, e3⟩ := same_pc e
        exact mz m1 ⟨fun _ _ => by rw [e1], e2⟩ (by rw [e3, h0, moved_0]))
  refine (reach_cbzI (j := i + 1) (t := 11) (off := 35) (by decide) (by decide) hp (at' 0) (by rw [if_neg h0]; omega) (by omega)).trans fun m1 hp1 e1 => ?_
  have s1 := same_pc e1
  refine (seg_cmpRR (r := 9) (s := 10) (by decide) (by decide) (by decide) |>.reach hp1 (by simp only [List.length_singleton]; omega) ((List.prefix_append [_] _).trans (at' 1))).trans
    fun m2 hp2 ⟨a1, a2⟩ => ?_
  change _ = base + 4 * (i + 2) at hp2
  have s2 := s1.trans (same_fl a1)
  rw [s1.1] at a2
  by_cases hle : (m.reg 9).toNat ≤ (m.reg 10).toNat
  · exact (reach_bcond (j := i + 19) (cc := 9) (off := 17) (by decide) hp2 (at' 2) (by rw [cond_ls a2, decide_eq_true hle, if_pos rfl]; omega) (by omega)).trans
      fun m3 hp3 e => up (.inl hle) m3 hp3 (start m3 (s2.trans (same_pc e)))
  refine (reach_bcond (j := i + 3) (cc := 9) (off := 17) (by decide) hp2 (at' 2) (by rw [cond_ls a2, decide_eq_false hle, if_neg (by decide)]; omega) (by omega)).trans
    fun m3 hp3 e3 => ?_
  have s3 := s2.trans (same_pc e3)
  -- the source's end
  refine ((seg_w (i := .addsub false false 12 10 (.reg 11)) (by decide)).seq (seg_cmpRR (r := 9) (s := 12) (w := 0xEB0C013F) (by decide) (by decide) (by decide)) |>.reach
    (i := i + 3) hp3 (by simp only [List.length_append, List.length_singleton]; omega) ((List.prefix_append [_, _] _).trans (at' 3))).trans fun m4 hp4 ⟨m4', b1, b2, b3⟩ => ?_
  change _ = base + 4 * (i + 5) at hp4
  rw [ex_addR (by decide)] at b1
  have r4' : ∀ r, r ≠ 12 → m4'.reg r = m.reg r := fun r hr => by rw [b1]; simp only [A.put, upd, if_neg hr]; rw [s3.1]
  have s4 := same_fl b2
  have r4 : ∀ r, r ≠ 12 → m4.reg r = m.reg r := fun r hr => by rw [s4.1]; exact r4' r hr
  have mm4 : m4.mem = m.mem := by rw [s4.2.2, b1]; exact s3.2.2
  have sp4 : m4.sp = m.sp := by rw [s4.2.1, b1]; exact s3.2.1
  have r12 : (m4'.reg 12).toNat = (m.reg 10).toNat + (m.reg 11).toNat := by
    rw [b1]; simp only [A.put, upd, if_true, rz_of (show (10 : Nat) < 31 by decide), rz_of (show (11 : Nat) < 31 by decide)]
    rw [s3.1, toNat_add]; omega
  rw [r4' 9 (by decide)] at b3
  by_cases hge : (m.reg 10).toNat + (m.reg 11).toNat ≤ (m.reg 9).toNat
  · refine (reach_bcond (j := i + 19) (cc := 2) (off := 14) (by decide) hp4 (at' 5) (by rw [cond_2 b3, r12, decide_eq_true hge, if_pos rfl]; omega) (by omega)).trans
      fun m5 hp5 e => up (.inr hge) m5 hp5 ?_
    obtain ⟨e1, e2, e3⟩ := same_pc e
    unfold Up; rw [e1, e3, r4 9 (by decide), r4 10 (by decide), r4 11 (by decide), Nat.sub_self, moved_0]
    exact ⟨⟨fun r hr => by rw [e1]; exact r4 r fun h => hr (by rw [h]; decide), e2.trans sp4⟩, rfl, rfl, rfl, Nat.le_refl _, mm4⟩
  -- down
  refine (reach_bcond (j := i + 6) (cc := 2) (off := 14) (by decide) hp4 (at' 5) (by rw [cond_2 b3, r12, decide_eq_false hge, if_neg (by decide)]; omega) (by omega)).trans
    fun m5 hp5 e5 => ?_
  have s5 := same_pc e5
  refine ((seg_cons (i := .addsub false false 9 9 (.reg 11)) (by decide) <| seg_w (i := .addsub false false 10 10 (.reg 11)) (by decide)).reach
    (i := i + 6) hp5 (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append [_, _] _).trans (at' 6))).trans fun m6 hp6 e6 => ?_
  rw [ex_addR (by decide), ex_addR (by decide)] at e6
  have r5 : ∀ r, r ≠ 12 → m5.reg r = m.reg r := fun r hr => by rw [s5.1]; exact r4 r hr
  have h6 : Down m m.mem (m.reg 9).toNat (m.reg 10).toNat (m.reg 11).toNat (m.reg 11).toNat m6 := by
    subst e6
    refine ⟨⟨fun r hr => ?_, s5.2.1.trans sp4⟩, ?_, ?_, ?_, Nat.le_refl _, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [A.put, upd, if_neg hr.1, if_neg hr.2.1]; exact r5 r hr.2.2.2.1
    · simp [A.put, upd, A.rz]; rw [r5 9 (by decide), r5 11 (by decide)]; omega
    · simp [A.put, upd, A.rz]; rw [r5 10 (by decide), r5 11 (by decide)]; omega
    · simp [A.put, upd]; rw [r5 11 (by decide)]
    · rw [Nat.sub_self, moved_0]; exact s5.2.2.trans mm4
  have hj : (m.reg 10).toNat < (m.reg 9).toNat := by omega
  refine (loopF (i := i + 8) (j := i + 14) (q := 11) (w := 8) (I := Down m m.mem _ _ _) (bk := -5) (off := 5) (r := moveT.drop 14) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) turn8d rfl
    (at' 8) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (by omega) (fun _ _ h => h.2.2.2.1) (fun _ _ _ h e => h.same e)
    (fun n a b hw h t => h.turn hd hs hj hw (by
      have e1 := h.2.1; have e2 := h.2.2.1; have := h.2.2.2.2.1
      have : (UInt64.ofNat 8).toNat = 8 := rfl
      exact copy8 _ (by rw [toNat_sub]; omega) (by rw [toNat_sub]; omega)) t) _ m6 hp6 h6).trans fun m7 hp7 ⟨n7, _, _, h7⟩ => ?_
  refine (loopZ (i := i + 14) (j := i + 35) (q := 11) (I := Down m m.mem _ _ _) (bk := -4) (off := 21) (r := moveT.drop 19) (by decide) (by decide) (by decide) turn1d rfl
    (at' 14) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (by omega) (fun _ _ h => h.2.2.2.1) (fun _ _ _ h e => h.same e)
    (fun n a b hw h t => h.turn hd hs hj hw (copy1 _) t) _ m7 hp7 h7).trans fun m8 hp8 h8 => ?_
  exact fin m8 hp8 (mz m8 h8.1 (by rw [h8.2.2.2.2.2, Nat.sub_zero]; rfl))

/-! ## The fills -/

/-- Byte `x` after `k` bytes `b` from `a` on. -/
def filled (g : Nat → UInt8) (a : UInt64) (b : UInt8) (k : Nat) : Nat → UInt8 := fun x => if (UInt64.ofNat x - a).toNat < k ∧ x < 2 ^ 64 then b else g x

/-- `w` bytes more. -/
theorem filled_more (g : Nat → UInt8) (a v : UInt64) {b : UInt8} {k w : Nat} (hw : w ≤ 8) (hk : k + w < 2 ^ 64)
    (hv : ∀ j : UInt64, j.toNat < w → (v >>> (8 * j)).toUInt8 = b) : writeN (filled g a b k) (a + UInt64.ofNat k) v w = filled g a b (k + w) := by
  funext x
  unfold writeN filled
  have ek : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat']; omega
  have e : (UInt64.ofNat x - (a + UInt64.ofNat k)).toNat = ((UInt64.ofNat x - a).toNat + 2 ^ 64 - k) % 2 ^ 64 := by
    rw [toNat_sub, toNat_add, toNat_sub, ek]; have := a.toNat_lt; have := (UInt64.ofNat x).toNat_lt; omega
  have := (UInt64.ofNat x - a).toNat_lt
  by_cases h : (UInt64.ofNat x - (a + UInt64.ofNat k)).toNat < w ∧ x < 2 ^ 64
  · rw [if_pos h, hv _ h.1, if_pos ⟨by omega, h.2⟩]
  · rw [if_neg h]
    by_cases h2 : (UInt64.ofNat x - a).toNat < k ∧ x < 2 ^ 64
    · rw [if_pos h2, if_pos ⟨by omega, h2.2⟩]
    · rw [if_neg h2, if_neg (by omega)]

theorem filled_0 (g : Nat → UInt8) (a : UInt64) (b : UInt8) : filled g a b 0 = g := by
  funext x; unfold filled; rw [if_neg (by omega)]

/-- `stosUp` from its other end. -/
theorem stos_snoc (g : Nat → UInt8) (v : UInt64) (w : Nat) : ∀ (k : Nat) (g : Nat → UInt8) (a : UInt64),
    stosUp g a v w (k + 1) = writeN (stosUp g a v w k) (a + UInt64.ofNat (w * k)) v w
  | 0, g, a => by simp [stosUp]
  | k + 1, g, a => by
    show stosUp (writeN g a v w) (a + UInt64.ofNat w) v w (k + 1) = _
    rw [stos_snoc g v w k, UInt64.add_assoc, ← UInt64.ofNat_add, show w + w * k = w * (k + 1) by rw [Nat.mul_succ]; omega]; rfl

theorem stos_filled (g : Nat → UInt8) (a v : UInt64) : ∀ k : Nat, k < 2 ^ 64 → stosUp g a v 1 k = filled g a v.toUInt8 k
  | 0, _ => (filled_0 _ _ _).symm
  | k + 1, h => by
    rw [stos_snoc g, stos_filled g a v k (by omega), Nat.one_mul]
    refine filled_more g a v (by decide) (by omega) fun j hj => ?_
    have : j = 0 := u64_eq (by rw [show (0 : UInt64).toNat = 0 from rfl]; omega)
    subst this; simp

/-- What a fill of words leaves: x10 words from x9 on. -/
def FillWR (m m' : A) : Prop := Fx [9, 10, 11, 12, 13] m m' ∧ m'.mem = stosUp m.mem (m.reg 9) (m.reg 11) 8 (m.reg 10).toNat

/-- `n` words left. -/
def FW (m0 : A) (n : Nat) (m : A) : Prop :=
  Fx [9, 10] m0 m ∧ m.reg 9 = m0.reg 9 + UInt64.ofNat (8 * ((m0.reg 10).toNat - n)) ∧ (m.reg 10).toNat = n ∧ n ≤ (m0.reg 10).toNat ∧
  m.mem = stosUp m0.mem (m0.reg 9) (m0.reg 11) 8 ((m0.reg 10).toNat - n)

theorem FW.same {n : Nat} (h : FW m0 n m) (e : SameM m m') : FW m0 n m' := by
  obtain ⟨a, b, d⟩ := e; obtain ⟨h1, h2⟩ := h
  unfold FW Fx; rw [a, b, d]; exact ⟨⟨h1.1, h1.2⟩, h2⟩

theorem fillW_loop (hb : base + 4 * (i + 8) < 2 ^ 64) (hc : fillWT <+: code.drop i) (hp : m.pc.toNat = base + 4 * i) :
    Reach code base (i + 8) m (FillWR m) := by
  have at' : ∀ k, fillWT.drop k <+: code.drop (i + k) := fun k => prefix_drop (List.prefix_refl _) hc
  have two : Seg [0xA8812D2B, 0xD100094A] (fun m m' => Fx [9, 10] m m' ∧ m'.reg 9 = m.reg 9 + UInt64.ofNat 16 ∧ m'.reg 10 = m.reg 10 - UInt64.ofNat 2 ∧
      m'.mem = write64 (write64 m.mem (m.reg 9) (m.reg 11)) (m.reg 9 + 8) (m.reg 11)) := by
    refine (seg_cons (i := .stpPost 11 11 9 16) (by decide) <| seg_w (i := .addsub true false 10 10 (.imm (UInt64.ofNat 2))) (by decide)).mono fun m m' e => ?_
    rw [ex_subI (by decide) (by decide)] at e; subst e
    refine ⟨⟨fun r hr => ?_, rfl⟩, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd, hr.1, hr.2]
    all_goals simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd]; try rfl
  have hlt := (m.reg 10).toNat_lt
  refine (loopF (j := i + 5) (q := 10) (w := 2) (I := FW m) (bk := -4) (off := 4) (r := fillWT.drop 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) two rfl
    (at' 0) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (by omega) (fun _ _ h => h.2.2.1) (fun _ _ _ h e => h.same e)
    (fun n a b hw h t => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      obtain ⟨t1, t2, t3, t4⟩ := t
      have r11 : a.reg 11 = m.reg 11 := h1.1 11 (by decide)
      refine ⟨h1.trans t1 (fun _ h => h) (fun _ h => h), ?_, ?_, by omega, ?_⟩
      · rw [t2, h2, UInt64.add_assoc, ← UInt64.ofNat_add]; congr 2; omega
      · rw [t3, toNat_sub, h3, show (UInt64.ofNat 2).toNat = 2 from rfl]; omega
      · rw [t4, h5, r11, h2, show (m.reg 10).toNat - (n - 2) = (m.reg 10).toNat - n + 1 + 1 by omega, stos_snoc m.mem, stos_snoc m.mem, UInt64.add_assoc,
          show 8 * ((m.reg 10).toNat - n + 1) = 8 * ((m.reg 10).toNat - n) + 8 by omega, UInt64.ofNat_add]
        rfl) _ m hp ⟨⟨fun _ _ => rfl, rfl⟩, by simp, rfl, Nat.le_refl _, by rw [Nat.sub_self]; rfl⟩).trans fun m1 hp1 ⟨n1, n2, _, h1⟩ => ?_
  have fin : ∀ m2 : A, m2.pc.toNat = base + 4 * (i + 7) → FillWR m m2 → Reach code base (i + 8) m2 (FillWR m) := fun m2 hp2 h =>
    (nop_reach hp2 (at' 7) hb).mono fun m3 ⟨e1, e2, e3⟩ => by unfold FillWR Fx; rw [e1, e2, e3]; exact h
  have sub : ∀ m2, Fx [9, 10] m m2 → Fx [9, 10, 11, 12, 13] m m2 := fun m2 h =>
    ⟨fun r hr => h.1 r fun h' => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢; omega), h.2⟩
  by_cases h0 : n1 = 0
  · subst h0
    refine (reach_cbzI (j := i + 7) (t := 10) (off := 2) (by decide) (by decide) hp1 (at' 5) (by rw [if_pos h1.2.2.1]; omega) (by omega)).trans fun m2 hp2 e => ?_
    have h2 := h1.same (same_pc e)
    exact fin m2 hp2 ⟨sub _ h2.1, by rw [h2.2.2.2.2, Nat.sub_zero]⟩
  · refine (reach_cbzI (j := i + 6) (t := 10) (off := 2) (by decide) (by decide) hp1 (at' 5) (by rw [h1.2.2.1, if_neg h0]; omega) (by omega)).trans fun m2 hp2 e => ?_
    have h2 := h1.same (same_pc e)
    refine ((seg_w (i := .str 11 9 0) (by decide)).reach (i := i + 6) hp2 (by simp only [List.length_singleton]; omega) ((List.prefix_append [_] _).trans (at' 6))).trans fun m3 hp3 e3 => ?_
    rw [ex_str' (by decide) (by decide)] at e3
    refine fin m3 hp3 ⟨sub _ (by rw [e3]; exact ⟨h2.1.1, h2.1.2⟩), ?_⟩
    have r11 : m2.reg 11 = m.reg 11 := h2.1.1 11 (by decide)
    rw [e3]; show write64 m2.mem (m2.reg 9 + UInt64.ofNat 0) (m2.reg 11) = _
    rw [h2.2.2.2.2, h2.2.1, r11, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    have : (m.reg 10).toNat = (m.reg 10).toNat - n1 + 1 := by have := h1.2.2.2.1; omega
    conv => rhs; rw [this, stos_snoc m.mem]
    rfl

/-- A byte eight times. -/
theorem rep8 : ∀ b < 256, ∀ j < 8, ((UInt64.ofNat b * 0x0101010101010101) >>> (8 * UInt64.ofNat j)).toUInt8 = UInt8.ofNat b := by decide +kernel

def FillBR (b : UInt8) (m m' : A) : Prop := Fx [9, 10, 11, 12, 13] m m' ∧ m'.mem = filled m.mem (m.reg 9) b (m.reg 10).toNat

/-- `n` bytes left. -/
def FB (m0 : A) (b : UInt8) (V : UInt64) (n : Nat) (m : A) : Prop :=
  Fx [9, 10, 11, 12] m0 m ∧ m.reg 9 = m0.reg 9 + UInt64.ofNat ((m0.reg 10).toNat - n) ∧ (m.reg 10).toNat = n ∧ m.reg 11 = V ∧ n ≤ (m0.reg 10).toNat ∧
  m.mem = filled m0.mem (m0.reg 9) b ((m0.reg 10).toNat - n)

theorem FB.same {n : Nat} {b : UInt8} {V : UInt64} (h : FB m0 b V n m) (e : SameM m m') : FB m0 b V n m' := by
  obtain ⟨a, b, d⟩ := e; obtain ⟨h1, h2⟩ := h
  unfold FB Fx; rw [a, b, d]; exact ⟨⟨h1.1, h1.2⟩, h2⟩

theorem FB.turn {n w : Nat} {b : UInt8} {V : UInt64} {a a' : A} (hw : w ≤ n) (h8 : w ≤ 8) (hv : ∀ j : UInt64, j.toNat < 8 → (V >>> (8 * j)).toUInt8 = b) (h : FB m0 b V n a)
    (t1 : Fx [9, 10] a a') (t2 : a'.reg 9 = a.reg 9 + UInt64.ofNat w) (t3 : a'.reg 10 = a.reg 10 - UInt64.ofNat w) (t4 : a'.mem = writeN a.mem (a.reg 9) (a.reg 11) w) :
    FB m0 b V (n - w) a' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hlt := (m0.reg 10).toNat_lt
  refine ⟨h1.trans t1 (fun _ h => h) (fun r h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega), ?_, ?_, (t1.1 11 (by decide)).trans h4, by omega, ?_⟩
  · rw [t2, h2, UInt64.add_assoc, ← UInt64.ofNat_add]; congr 2; omega
  · rw [t3, toNat_sub, h3, UInt64.toNat_ofNat']; omega
  · rw [t4, h6, h4, h2, filled_more _ _ _ h8 (by omega) fun j hj => hv j (by omega)]; congr 1; omega

theorem fillB_loop {b : Nat} (hB : b < 256) (h11 : m.reg 11 = UInt64.ofNat b) (hb : base + 4 * (i + 12) < 2 ^ 64) (hc : fillBT <+: code.drop i)
    (hp : m.pc.toNat = base + 4 * i) : Reach code base (i + 12) m (FillBR (UInt8.ofNat b) m) := by
  have at' : ∀ k, fillBT.drop k <+: code.drop (i + k) := fun k => prefix_drop (List.prefix_refl _) hc
  have hv : ∀ j : UInt64, j.toNat < 8 → ((UInt64.ofNat b * 0x0101010101010101) >>> (8 * j)).toUInt8 = UInt8.ofNat b := fun j hj => by
    have := rep8 b hB _ hj; rwa [UInt64.ofNat_toNat] at this
  have eight : Seg [0xF800852B, 0xD100214A] (fun m m' => Fx [9, 10] m m' ∧ m'.reg 9 = m.reg 9 + UInt64.ofNat 8 ∧ m'.reg 10 = m.reg 10 - UInt64.ofNat 8 ∧
      m'.mem = writeN m.mem (m.reg 9) (m.reg 11) 8) := by
    refine (seg_cons (i := .stx 3 11 9 false 8) (by decide) <| seg_w (i := .addsub true false 10 10 (.imm (UInt64.ofNat 8))) (by decide)).mono fun m m' e => ?_
    rw [ex_subI (by decide) (by decide)] at e; subst e
    refine ⟨⟨fun r hr => ?_, rfl⟩, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd, hr.1, hr.2]
    all_goals simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd]; try rfl
  have one : Seg [0x3800152B, 0xD100054A] (fun m m' => Fx [9, 10] m m' ∧ m'.reg 9 = m.reg 9 + UInt64.ofNat 1 ∧ m'.reg 10 = m.reg 10 - UInt64.ofNat 1 ∧
      m'.mem = writeN m.mem (m.reg 9) (m.reg 11) 1) := by
    refine (seg_cons (i := .stx 0 11 9 false 1) (by decide) <| seg_w (i := .addsub true false 10 10 (.imm (UInt64.ofNat 1))) (by decide)).mono fun m m' e => ?_
    rw [ex_subI (by decide) (by decide)] at e; subst e
    refine ⟨⟨fun r hr => ?_, rfl⟩, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd, hr.1, hr.2]
    all_goals simp [exec, A.put, A.wz, A.ws, A.rs, A.rz, upd]; try rfl
  refine ((seg_cons (i := .logic .orr 12 31 (.imm 0x0101010101010101)) (by decide) <| seg_w (i := .madd false 11 11 12 31) (by decide)).reach hp
    (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append [_, _] _).trans hc)).trans fun m1 hp1 e1 => ?_
  have h1 : FB m (UInt8.ofNat b) (UInt64.ofNat b * 0x0101010101010101) (m.reg 10).toNat m1 := by
    subst e1
    refine ⟨⟨fun r hr => ?_, rfl⟩, ?_, ?_, ?_, Nat.le_refl _, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [exec, A.wz, A.ws, A.rs, A.rz, upd, Op2.val, LOp.val, hr.2.2.1, hr.2.2.2]
    · simp [exec, A.wz, A.ws, A.rs, A.rz, upd, Op2.val, LOp.val]
    · simp [exec, A.wz, A.ws, A.rs, A.rz, upd, Op2.val, LOp.val]
    · rw [← h11]; simp [exec, A.wz, A.ws, A.rs, A.rz, upd, Op2.val, LOp.val]
    · rw [Nat.sub_self, filled_0]; rfl
  refine (loopF (i := i + 2) (j := i + 7) (q := 10) (w := 8) (I := FB m (UInt8.ofNat b) _) (bk := -4) (off := 4) (r := fillBT.drop 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eight rfl
    (at' 2) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (by omega) (fun _ _ h => h.2.2.1) (fun _ _ _ h e => h.same e)
    (fun n a a' hw h ⟨t1, t2, t3, t4⟩ => h.turn hw (by decide) hv t1 t2 t3 t4) _ m1 hp1 h1).trans fun m2 hp2 ⟨n2, _, _, h2⟩ => ?_
  refine (loopZ (i := i + 7) (j := i + 11) (q := 10) (I := FB m (UInt8.ofNat b) _) (bk := -3) (off := 4) (r := fillBT.drop 11) (by decide) (by decide) (by decide) one rfl
    (at' 7) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (by omega) (fun _ _ h => h.2.2.1) (fun _ _ _ h e => h.same e)
    (fun n a a' hw h ⟨t1, t2, t3, t4⟩ => h.turn hw (by decide) hv t1 t2 t3 t4) _ m2 hp2 h2).trans fun m3 hp3 h3 => ?_
  refine (nop_reach hp3 (at' 11) hb).mono fun m4 e => ?_
  have h4 := h3.same e
  exact ⟨⟨fun r hr => h4.1.1 r fun h' => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢; omega), h4.1.2⟩, by rw [h4.2.2.2.2.2, Nat.sub_zero]⟩

end A64proof
