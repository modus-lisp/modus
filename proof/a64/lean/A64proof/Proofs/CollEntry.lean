import A64proof.CollEnds
import A64proof.Proofs.CollRootsAll
import A64proof.Proofs.Kernel

/-!
# From the collector's entry to the first root

`Rcx.ea`: the words that the collector reads and writes besides the roots, numbered.  `Em`: memory differs from what it was in some of them only, and what is in each is known.
`Ent`: what must be so at the call for the collector to go this way: threads have never been started, there is no old space, and the space's bounds are where they belong.
`ent_ok`: it gets to the first root, the clock read once, with memory as `roots_ok` asks.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- The two words are apart. -/
def Ap (a b : UInt64) : Prop := a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat
theorem Ap.symm {a b : UInt64} (h : Ap a b) : Ap b a := h.elim .inr .inl
/-- A byte of the word at `a`. -/
def Bw (a : UInt64) (y : Nat) : Prop := a.toNat ≤ y ∧ y < a.toNat + 8
theorem Ap.not {a b : UInt64} (h : Ap a b) {y : Nat} (hy : Bw a y) : ¬ Bw b y := by unfold Ap at h; unfold Bw at *; omega
theorem Bw.of {a : UInt64} (h : a.toNat + 8 ≤ 2 ^ 64) {i : Nat} (hi : i < 8) : Bw a (a + i.toUInt64).toNat := by
  have := an (a := a.toNat) (i := i) (by omega)
  rw [UInt64.ofNat_toNat] at this; unfold Bw; omega

/-- A store leaves the other bytes alone. -/
theorem wr_out {M : Nat → UInt8} {a v : UInt64} {y : Nat} (l : a.toNat + 8 ≤ 2 ^ 64) (h : ¬ Bw a y) : write64 M a v y = M y := by
  have := wr_other (M := M) (v := v) (a := a.toNat) (b := y) l (by unfold Bw at h; omega)
  rwa [UInt64.ofNat_toNat] at this
theorem rd_bytes {M M' : Nat → UInt8} {a : UInt64} (l : a.toNat + 8 ≤ 2 ^ 64) (h : ∀ y, Bw a y → M y = M' y) : read64 M a = read64 M' a :=
  read64_agree fun _ hi => h _ (Bw.of l hi)
theorem rd_apart {M : Nat → UInt8} {a b v : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) (h : Ap b a) : read64 (write64 M a v) b = read64 M b :=
  rd_bytes hb fun _ hy => wr_out ha (h.not hy)

/-- The words: 28 of the frame, the collector's own one, and what is in low memory and in the thread's window; those from 40 on are only read. -/
def Rcx.ea (C : Rcx) : Nat → UInt64
  | 28 => UInt64.ofNat C.sp + 16 | 29 => 0x10005628 + C.z.1 | 30 => 0x10000EE0 | 31 => 0x1000FF00 | 32 => 0x10000040 | 33 => 0x10000048 | 34 => 0x10000060
  | 35 => 0x1000FF08 | 36 => 0x1000FF10 | 37 => 0x1000FF18 | 38 => 0x1000FF20 | 39 => 0x1000FF28
  | 40 => 0x10000DA8 | 41 => 0x10000EF0 | 42 => 0x10000FF8 | 43 => 0x10000F08 | 44 => 0x10005630 + C.z.1 | 45 => 0x10000050 | 46 => 0x10000058
  | 47 => 0x10000E00 | 48 => 0x10000E18 | 49 => 0x10000E40 | 50 => 0x10000D88 | 51 => 0x10000C88
  | i => UInt64.ofNat C.sp + UInt64.ofNat (if i < 18 then 64 + 8 * i else 72 + 8 * i)

/-- Which register is in which word of the frame. -/
def frO : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 26, 27, 29, 30, 28]

/-- What the entry leaves in them, called at `m0`; `t` is the time. -/
def Rcx.ev (C : Rcx) (m0 : A64proof.A) (t : UInt64) (i : Nat) : UInt64 :=
  if i < 28 then m0.rs (frO.getD i 0) else if i = 28 then 0 else if i = 29 then 1 else if i = 30 then 1 else if i = 31 then t <<< (1 : Nat).toUInt64 else read64 m0.mem (C.ea i)

/-- Memory `M`, that was `P`; `V i` is in word `i`. -/
structure Em (C : Rcx) (P : Nat → UInt8) (V : Nat → UInt64) (M : Nat → UInt8) : Prop where
  fr : ∀ a, (∀ i, i < 40 → ¬ Bw (C.ea i) a) → M a = P a
  v : ∀ i, i < 52 → read64 M (C.ea i) = V i

/-- The words are apart. -/
structure Rcx.Loc (C : Rcx) : Prop where
  tp : ∀ i, i < 52 → (C.ea i).toNat + 8 ≤ 2 ^ 64
  ap : ∀ i, i < 52 → ∀ j, j < i → Ap (C.ea i) (C.ea j)

/-- `v` is written to word `i`. -/
def set (V : Nat → UInt64) (i : Nat) (v : UInt64) (j : Nat) : UInt64 := if j = i then v else V j
def sets (ρ : Vl) (V : Nat → UInt64) : List (Nat × Ex × Ex) → Nat → UInt64
  | [] => V
  | (i, _, v) :: l => set (sets ρ V l) i (v.w ρ)

section
variable {C : Rcx} {P M M' : Nat → UInt8} {V V' : Nat → UInt64} {ρ : Vl} {m0 m : A64proof.A}

theorem Rcx.Loc.apn (h : C.Loc) {i j : Nat} (hi : i < 52) (hj : j < 52) (n : i ≠ j) : Ap (C.ea i) (C.ea j) := by
  rcases Nat.lt_or_gt_of_ne n with q | q
  · exact (h.ap j hj i q).symm
  · exact h.ap i hi j q

theorem ea_fr {i : Nat} (hi : i < 28) : C.ea i = UInt64.ofNat C.sp + UInt64.ofNat (if i < 18 then 64 + 8 * i else 72 + 8 * i) := by
  unfold Rcx.ea; split <;> first | omega | rfl
theorem Em.start : Em C P (fun i => read64 P (C.ea i)) P := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem Em.eqv (h : Em C P V M) (e : ∀ i, i < 52 → V i = V' i) : Em C P V' M := ⟨h.fr, fun i hi => (h.v i hi).trans (e i hi)⟩

theorem Em.wr (h : Em C P V M) (hl : C.Loc) {i : Nat} (hi : i < 40) {a : UInt64} (ha : a = C.ea i) (v : UInt64) : Em C P (set V i v) (write64 M a v) := by
  subst ha
  have l := hl.tp i (by omega)
  refine ⟨fun b h2 => (wr_out l (h2 i hi)).trans (h.fr b h2), fun j hj => ?_⟩
  unfold set; split
  · rename_i e; subst e; exact read64_write64 _ _ _
  · rename_i e; exact (rd_apart l (hl.tp j hj) (hl.apn hj (by omega) e)).trans (h.v j hj)

theorem Em.nest (hl : C.Loc) (hρ : ρ.m 0 = M) (h : Em C P V M) : ∀ (l : List (Nat × Ex × Ex)), (∀ q ∈ l, q.1 < 40 ∧ q.2.1.w ρ = C.ea q.1) → Em C P (sets ρ V l) ((nest l).mm ρ)
  | [], _ => by show Em C P V (ρ.m 0); rw [hρ]; exact h
  | (i, a, v) :: l, hq => (Em.nest hl hρ h l fun q hq' => hq q (List.mem_cons_of_mem _ hq')).wr hl (hq _ List.mem_cons_self).1 (hq _ List.mem_cons_self).2 _

theorem sets_get : ∀ {l : List (Nat × Ex × Ex)} {i : Nat} {q : Nat × Ex × Ex}, l.find? (fun q => q.1 == i) = some q → sets ρ V l i = q.2.2.w ρ
  | (j, a, v) :: l, i, q, h => by
    unfold sets set
    by_cases e : j = i
    · subst e; rw [List.find?_cons_of_pos (by simp)] at h; cases h; rw [ite_eq_left rfl]
    · rw [List.find?_cons_of_neg (by simpa using e)] at h; rw [ite_eq_right fun q => e q.symm]; exact sets_get h
theorem sets_non : ∀ {l : List (Nat × Ex × Ex)} {i : Nat}, l.find? (fun q => q.1 == i) = none → sets ρ V l i = V i
  | [], _, _ => rfl
  | (j, a, v) :: l, i, h => by
    have h := List.find?_eq_none.mp h
    unfold sets set
    rw [ite_eq_right fun q => h _ List.mem_cons_self (by simpa using q.symm)]
    exact sets_non (List.find?_eq_none.mpr fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem al1 {α : Type} {p : α → Prop} {a : α} {l : List α} (h : p a) (h' : ∀ q ∈ l, p q) : ∀ q ∈ a :: l, p q := List.forall_mem_cons.mpr ⟨h, h'⟩

theorem wr_in {a v : UInt64} {x : Nat} (ha : a.toNat + 8 ≤ 2 ^ 64) (h : Bw a x) : write64 M a v x = write64 M' a v x := by
  unfold Bw at h; unfold write64
  have : (UInt64.ofNat x - a).toNat < 8 ∧ x < 2 ^ 64 := by
    refine ⟨?_, by omega⟩
    rw [subN (on (by omega)) rfl h.1]; omega
  rw [ite_eq_left this, ite_eq_left this]
theorem wr_same (M : Nat → UInt8) (a : UInt64) : write64 M a (read64 M a) = M := by
  funext x
  unfold write64
  split
  · next h =>
    obtain ⟨h1, h2⟩ := h
    have hx : (a + (UInt64.ofNat x - a)).toNat = x := by
      rw [show a + (UInt64.ofNat x - a) = UInt64.ofNat x by rw [UInt64.add_comm, UInt64.sub_add_cancel], UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt h2]
    generalize UInt64.ofNat x - a = i at h1 hx
    rw [← hx]
    have hb : ∀ j : UInt64, (M (a + j).toNat).toNat < 256 := fun j => (M _).toNat_lt
    have h0 := hb 0; have h1' := hb 1; have h2' := hb 2; have h3 := hb 3
    have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
      simp only [← UInt64.toNat_inj, UInt64.reduceToNat]; omega
    apply UInt8.toNat_inj.mp
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [read64, UInt64.reduceMul, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
        Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, Nat.reducePow, Nat.reduceMod, Nat.pow_zero, Nat.div_one] <;> omega
  · rfl
/-- The word says what its bytes are. -/
theorem word_byte {a : UInt64} {x : Nat} (ha : a.toNat + 8 ≤ 2 ^ 64) (h : Bw a x) : M x = write64 M' a (read64 M a) x :=
  ((wr_in (M := M') (M' := M) ha h).trans (congrFun (wr_same M a) x)).symm
theorem word_eq {a : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64) (e : read64 M a = read64 M' a) {x : Nat} (h : Bw a x) : M x = M' x :=
  (word_byte (M' := M') ha h).trans ((congrArg (fun w => write64 M' a w x) e).trans (congrFun (wr_same M' a) x))

/-- Two such memories are the same. -/
theorem Em.same (h : Em C P V M) (h' : Em C P V' M') (hl : C.Loc) (e : ∀ i, i < 40 → V i = V' i) : M = M' := by
  funext a
  by_cases c : ∃ i, i < 40 ∧ Bw (C.ea i) a
  · obtain ⟨i, hi, b⟩ := c
    exact word_eq (hl.tp i (by omega)) (by rw [h.v i (by omega), h'.v i (by omega), e i hi]) b
  · have c' : ∀ i, i < 40 → ¬ Bw (C.ea i) a := fun i hi b => c ⟨i, hi, b⟩
    rw [h.fr a c', h'.fr a c']

/-- A word of theirs, read; and 4 bytes of one that has not been written. -/
theorem Em.ld (h : Em C P V M) (hρ : ρ.m 0 = M) (i : Nat) (hi : i < 52) {e : Ex} (he : e.w ρ = C.ea i) : (Ex.ld (.mem 0) e 8).w ρ = V i := by
  show readZ (ρ.m 0) (e.w ρ) 8 = _
  rw [he, readZ_8, hρ]; exact h.v i hi
theorem Em.ld4 (h : Em C P V M) (hl : C.Loc) (hρ : ρ.m 0 = M) (i : Nat) (h1 : 40 ≤ i) (hi : i < 52) {e : Ex} (he : e.w ρ = C.ea i) : (Ex.ld (.mem 0) e 4).w ρ = readZ P (C.ea i) 4 := by
  show readZ (ρ.m 0) (e.w ρ) 4 = _
  rw [he, hρ]
  exact readZ_agree fun j hj => h.fr _ fun k hk => (hl.apn hi (by omega) (by omega)).not (Bw.of (hl.tp i hi) (by omega))

/-! ## What a run asks, checked -/

/-- Expressions for some of the words. -/
abbrev Nms := List (Ex × Nat)
def Nms.ix (l : Nms) (e : Ex) : Option Nat := (l.find? (·.1 == e)).map (·.2)
/-- It asks that two of them are apart. -/
def Cn.easy (l : Nms) : Cn → Bool
  | .dj a n b m => decide (n ≤ 8) && m == 8 && match l.ix a, l.ix b with | some i, some j => i != j | _, _ => false
  | _ => false

theorem Nms.ix_ok {l : Nms} {e : Ex} {i : Nat} (h : l.ix e = some i) : (e, i) ∈ l := by
  obtain ⟨⟨e', i'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
  have := eq_of_beq (List.find?_some (p := fun x : Ex × Nat => x.1 == e) h1); dsimp only at this h2
  subst this; subst h2; exact List.mem_of_find?_eq_some h1

/-- What is left to show are the questions `qs`. -/
theorem cs_ok (hl : C.Loc) (l : Nms) (qs : List Cn) {cs : List Cn} (hc : cs.all (fun c => Cn.easy l c || qs.contains c) = true)
    (hn : ∀ p ∈ l, p.2 < 52 ∧ p.1.w ρ = C.ea p.2) (hq : ∀ c ∈ qs, c.holds ρ) : ∀ c ∈ cs, c.holds ρ := by
  intro c hc'
  have h := List.all_eq_true.mp hc c hc'
  rcases Bool.or_eq_true_iff.mp h with h | h
  · cases c with
    | dj a n b k =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h1
      have h0 := of_decide_eq_true h0; have h1 := eq_of_beq h1; subst h1
      cases ea : l.ix a with
      | none => rw [ea] at h2; exact absurd h2 Bool.false_ne_true
      | some i =>
        cases eb : l.ix b with
        | none => rw [ea, eb] at h2; exact absurd h2 Bool.false_ne_true
        | some j =>
          rw [ea, eb] at h2
          have pa := hn _ (Nms.ix_ok ea); have pb := hn _ (Nms.ix_ok eb)
          have ne : i ≠ j := fun e => by simp [e] at h2
          intro x hx
          rw [pa.2, pb.2]
          have A := hl.apn pa.1 pb.1 ne
          have ta := hl.tp _ pa.1; have tb := hl.tp _ pb.1
          have b := Bw.of ta (i := x) (by omega)
          unfold Bw at b; unfold Ap at A
          have := u64 (C.ea j)
          rw [UInt64.toNat_sub]; omega
    | q _ _ => exact absurd h Bool.false_ne_true
  · exact hq c (List.contains_iff_mem.mp h)

/-! ## The entry -/

/-- Where the entry's pieces are. -/
structure Rcx.EntC (C : Rcx) : Prop where
  a : RtAt C.code C.base (C.A + 4 * 1278) entAW entAT
  b : RtAt C.code C.base (C.A + 4 * 1409) entBW entBT
  t : fetch C.code C.base (C.A + 4 * 1449) = some clkW9
  c : RtAt C.code C.base (C.A + 4 * 1450) entCW entCT
  d : RtAt C.code C.base (C.A + 4 * 1606) entDW entDT

/-- At the call: threads have never been started, nobody collects, no test is on, there is no old space; the space's bounds. -/
structure Ent (C : Rcx) (m0 : A64proof.A) (t : UInt64) : Prop where
  loc : C.Loc
  /-- memory when the first root is looked at is that at the call, but for the words written -/
  em : Em C m0.mem (C.ev m0 t) C.M0
  sp : m0.sp = UInt64.ofNat C.sp + 304
  lt : C.sp < 2 ^ 64
  x18 : m0.reg 18 = C.x18
  fx : (m0.tp, m0.q) = C.z
  da : read64 m0.mem 0x10000DA8 = 0
  cnt : read64 m0.mem 0x10000EE0 = 0
  sn : read64 m0.mem 0x10000EF0 = 0
  gate : readZ m0.mem 0x10000FF8 4 = 0
  reg : read64 m0.mem 0x10000F08 = 0
  ft : read64 m0.mem (0x10005630 + C.z.1) = 0
  old : read64 m0.mem 0x10000D88 = 0
  lo : (sarW (read64 m0.mem 0x10000040) 1).toNat = C.G.lo
  ts : (sarW (read64 m0.mem 0x10000048) 1).toNat = C.G.ts
  hi : (sarW (read64 m0.mem 0x10000040) 1 + sarW (read64 m0.mem 0x10000050) 1).toNat = C.G.hi
  te : (sarW (read64 m0.mem 0x10000048) 1 + sarW (read64 m0.mem 0x10000050) 1).toNat = C.G.te
  sb : (sarW (read64 m0.mem 0x10000058) 1).toNat = C.sb
  pb : (sarW (read64 m0.mem 0x10000E00) 1).toNat = C.G.pb
  b : (sarW (read64 m0.mem 0x10000E18) 1).toNat = C.G.b
  c : (sarW (read64 m0.mem 0x10000E40) 1).toNat = C.G.c

theorem Rch.k {κ : Nat → Ans} {code : List UInt32} {base : Nat} {Q : A64proof.A → Prop} {l : List KEv} (h : Rch code base Q m) : GoesK κ code base m l (fun m' l' => Q m' ∧ l' = l) := by
  obtain ⟨m', ⟨k, h1⟩, h2⟩ := h; exact ⟨k, m', l, run_k h1, h2, rfl⟩
theorem Pt.next {A pc A' pc' : Nat} {z : Fx} {R : Nat → UInt64} (h : Pt A z pc M R m) (e : A + 4 * pc = A' + 4 * pc') : Pt A' z pc' M R m := ⟨by rw [← e]; exact h.pc, h.reg, h.mem, h.fx⟩

theorem init_ok {A : Nat} {z : Fx} {R : Nat → UInt64} : ∀ i, i < 32 → (Cs.init.gs i).w (Vl.at A z M R) = R i := fun i hi => by
  have e : ∀ i, i < 32 → Cs.init.gs i = .x i := by decide
  rw [e i hi]; show (if i < 32 then R i else _) = _; rw [ite_eq_left hi]

/-- The frame's words, the last first. -/
def frL : List (Nat × Ex × Ex) := (List.range 28).reverse.map fun i => (i, .add (.x 31) (.k (18446744073709551376 + UInt64.ofNat (if i < 18 then 8 * i else 8 * i + 8))), .x (frO.getD i 0))

theorem ent_a (E : Ent C m0 t) (hc : C.EntC) (hp : m0.pc = UInt64.ofNat (C.A + 4 * 1278)) :
    Rch C.code C.base (fun m' => ∃ R, R 31 = UInt64.ofNat C.sp + 64 ∧ R 18 = C.x18 ∧ Em C m0.mem (fun i => if i < 28 then m0.rs (frO.getD i 0) else read64 m0.mem (C.ea i)) m'.mem ∧ Pt (C.A + 4 * 1409) C.z 0 m'.mem R m') m0 := by
  have hl := E.loc
  have H : Pt (C.A + 4 * 1278) C.z 0 m0.mem m0.rs m0 := ⟨hp, fun _ _ => rfl, rfl, E.fx⟩
  have e31 : m0.rs 31 = UInt64.ofNat C.sp + 304 := E.sp
  have hn : ∀ q ∈ frL, q.1 < 40 ∧ q.2.1.w (Vl.at (C.A + 4 * 1278) C.z m0.mem m0.rs) = C.ea q.1 := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi : i < 28 := List.mem_range.mp (List.mem_reverse.mp hi)
    refine ⟨Nat.lt_of_lt_of_le hi (by decide), ?_⟩
    have fk : ∀ i, i < 28 → 304 + (18446744073709551376 + UInt64.ofNat (if i < 18 then 8 * i else 8 * i + 8)) = UInt64.ofNat (if i < 18 then 64 + 8 * i else 72 + 8 * i) := by decide
    show m0.rs 31 + (18446744073709551376 + UInt64.ofNat (if i < 18 then 8 * i else 8 * i + 8)) = C.ea i
    rw [e31, UInt64.add_assoc, fk i hi, ea_fr hi]
  have h1 := Em.start.nest hl (ρ := Vl.at (C.A + 4 * 1278) C.z m0.mem m0.rs) rfl frL hn
  refine (seg eA hc.a rfl rfl rfl init_ok H ?_).mono fun m1 h => ?_
  · refine cs_ok hl ((.k 0x10000DA8, 40) :: frL.map fun q => (q.2.1, q.1)) [.q (.eq (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0)) true] (by decide) ?_ (al_mem (q_e (u := 0) (v := 0) true ((Em.start (C := C).ld rfl 40 (by decide) rfl).trans E.da) rfl rfl) nofun)
    refine List.forall_mem_cons.mpr ⟨⟨by decide, rfl⟩, fun p hp => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨Nat.lt_of_lt_of_le (hn q hq).1 (by decide), (hn q hq).2⟩
  · refine ⟨_, ?_, ?_, ?_, (Pt.me h).next (by omega)⟩
    · show m0.rs 31 + 18446744073709551376 = _
      rw [e31, UInt64.add_assoc]; rfl
    · exact E.x18
    · rw [h.mem]
      refine Em.eqv h1 fun i hi => ?_
      by_cases c : i < 28
      · rw [ite_eq_left c]
        have : ∀ i, i < 28 → (frL.find? fun q => q.1 == i).map (·.2.2) = some (.x (frO.getD i 0)) ∧ frO.getD i 0 < 32 := by decide
        obtain ⟨q, h1, h2⟩ := Option.map_eq_some_iff.mp (this i c).1
        rw [sets_get h1, h2]
        show (if frO.getD i 0 < 32 then _ else _) = _; rw [ite_eq_left (this i c).2]
      · rw [ite_eq_right c]
        have : ∀ i, i < 52 → ¬ i < 28 → (frL.find? fun q => q.1 == i) = none := by decide
        exact sets_non (this i hi c)

/-- What is in the words, those of `T` having been written. -/
def Rcx.vat (C : Rcx) (m0 : A64proof.A) (t : UInt64) (n : Nat) (i : Nat) : UInt64 := if i < n then C.ev m0 t i else read64 m0.mem (C.ea i)

theorem ent_b (E : Ent C m0 t) (hc : C.EntC) {R : Nat → UInt64} (h31 : R 31 = UInt64.ofNat C.sp + 64) (h18 : R 18 = C.x18)
    (he : Em C m0.mem (fun i => if i < 28 then m0.rs (frO.getD i 0) else read64 m0.mem (C.ea i)) m.mem) (H : Pt (C.A + 4 * 1409) C.z 0 m.mem R m) :
    Rch C.code C.base (fun m' => ∃ R, R 31 = UInt64.ofNat C.sp + 64 ∧ R 18 = C.x18 ∧
      Em C m0.mem (fun i => if i < 28 then m0.rs (frO.getD i 0) else if i = 29 then 1 else if i = 30 then 1 else read64 m0.mem (C.ea i)) m'.mem ∧ Pt (C.A + 4 * 1449) C.z 0 m'.mem R m') m := by
  have hl := E.loc
  have r30 : (Ex.ld (.mem 0) (.k 0x10000EE0) 8).w (Vl.at (C.A + 4 * 1409) C.z m.mem R) = 0 := (he.ld rfl 30 (by decide) rfl).trans E.cnt
  have r41 : (Ex.ld (.mem 0) (.k 0x10000EF0) 8).w (Vl.at (C.A + 4 * 1409) C.z m.mem R) = 0 := (he.ld rfl 41 (by decide) rfl).trans E.sn
  have n29 : (Ex.add (.k 0x10005628) (.x 41)).w (Vl.at (C.A + 4 * 1409) C.z m.mem R) = C.ea 29 := rfl
  have h1 := he.nest hl (ρ := Vl.at (C.A + 4 * 1409) C.z m.mem R) rfl [(30, .k 0x10000EE0, .add (.ld (.mem 0) (.k 0x10000EE0) 8) (.k 1)), (29, .add (.k 0x10005628) (.x 41), .k 1)]
    (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, n29⟩ nofun))
  refine (seg eB hc.b rfl rfl rfl init_ok H ?_).mono fun m1 h => ?_
  · refine cs_ok hl [(.k 0x10000EE0, 30), (.add (.k 0x10005628) (.x 41), 29), (.k 0x10000EF0, 41)] [.q (.lt (.add (.ld (.mem 0) (.k 0x10000EE0) 8) (.k 1)) (.k 2)) true, .q (.eq (.ld (.mem 0) (.k 0x10000EF0) 8) (.k 0)) true] (by decide)
      (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, n29⟩ (al1 ⟨by decide, rfl⟩ nofun))) (al_mem ?_ (al_mem (q_e (u := 0) (v := 0) true r41 rfl rfl) nofun))
    have q : (Ex.add (.ld (.mem 0) (.k 0x10000EE0) 8) (.k 1)).w (Vl.at (C.A + 4 * 1409) C.z m.mem R) = 1 := by rw [Ex.w_add, r30]; rfl
    exact q_lt (congrArg UInt64.toNat q) (show (2 : UInt64).toNat = 2 from rfl) rfl
  · refine ⟨_, ?_, ?_, ?_, (Pt.me h).next (by omega)⟩
    · exact h31
    · exact h18
    rw [h.mem]
    refine Em.eqv h1 fun i hi => ?_
    simp only [sets, set, r30, Ex.w_add]
    by_cases c : i = 30
    · subst c; rfl
    · by_cases c' : i = 29
      · subst c'; rfl
      · simp only [c, c', ite_false]

theorem ent_c (E : Ent C m0 t) (hc : C.EntC) {R : Nat → UInt64} (h31 : R 31 = UInt64.ofNat C.sp + 64) (h18 : R 18 = C.x18) (h9 : R 9 = t)
    (he : Em C m0.mem (fun i => if i < 28 then m0.rs (frO.getD i 0) else if i = 29 then 1 else if i = 30 then 1 else read64 m0.mem (C.ea i)) m.mem) (H : Pt (C.A + 4 * 1450) C.z 0 m.mem R m) :
    Rch C.code C.base (fun m' => ∃ R, R 31 = UInt64.ofNat C.sp ∧ R 18 = C.x18 ∧ R 17 = 0x10000040 ∧ m'.mem = C.M0 ∧ Pt (C.A + 4 * 1606) C.z 0 C.M0 R m') m := by
  have hl := E.loc
  have r42 : (Ex.ld (.mem 0) (.k 0x10000FF8) 4).w (Vl.at (C.A + 4 * 1450) C.z m.mem R) = 0 := (he.ld4 hl rfl 42 (by decide) (by decide) rfl).trans E.gate
  have r43 : (Ex.ld (.mem 0) (.k 0x10000F08) 8).w (Vl.at (C.A + 4 * 1450) C.z m.mem R) = 0 := (he.ld rfl 43 (by decide) rfl).trans E.reg
  have r40 : (Ex.ld (.mem 0) (.k 0x10000DA8) 8).w (Vl.at (C.A + 4 * 1450) C.z m.mem R) = 0 := (he.ld rfl 40 (by decide) rfl).trans E.da
  have n28 : (Ex.add (.x 31) (.k 18446744073709551568)).w (Vl.at (C.A + 4 * 1450) C.z m.mem R) = C.ea 28 := by
    show R 31 + 18446744073709551568 = _; rw [h31, UInt64.add_assoc]; rfl
  have h1 := he.nest hl (ρ := Vl.at (C.A + 4 * 1450) C.z m.mem R) rfl [(28, .add (.x 31) (.k 18446744073709551568), .k 0), (31, .k 0x1000FF00, .shl (.x 9) 1)]
    (al1 ⟨by decide, n28⟩ (al1 ⟨by decide, rfl⟩ nofun))
  refine (seg eC hc.c rfl rfl rfl init_ok H ?_).mono fun m1 h => ?_
  · exact cs_ok hl [(.k 0x10000DA8, 40), (.add (.x 31) (.k 18446744073709551568), 28)] [.q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) true, .q (.eq (.ld (.mem 0) (.k 0x10000F08) 8) (.k 0)) true, .q (.eq (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0)) true] (by decide)
      (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, n28⟩ nofun))
      (al_mem (q_e (u := 0) (v := 0) true r42 rfl rfl) (al_mem (q_e (u := 0) (v := 0) true r43 rfl rfl) (al_mem (q_e (u := 0) (v := 0) true r40 rfl rfl) nofun)))
  · have e : m1.mem = C.M0 := by
      rw [h.mem]
      refine Em.same h1 E.em hl fun i hi => ?_
      simp only [sets, set]
      unfold Rcx.ev
      by_cases c : i = 28
      · subst c; rfl
      · by_cases c' : i = 31
        · subst c'; show R 9 <<< _ = t <<< _; rw [h9]
        · simp only [c, c', ite_false]
    refine ⟨_, ?_, ?_, ?_, e, by have := (Pt.me h).next (A' := C.A + 4 * 1606) (pc' := 0) (by omega); rw [e] at this; exact this⟩
    · show R 31 + 18446744073709551552 = _
      rw [h31, UInt64.add_assoc]; exact UInt64.add_zero _
    · exact h18
    · rfl

theorem Ent.r (E : Ent C m0 t) {i : Nat} (h1 : 32 ≤ i) (h2 : i < 52) : read64 C.M0 (C.ea i) = read64 m0.mem (C.ea i) := by
  rw [E.em.v i h2]; unfold Rcx.ev; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem Ent.r4 (E : Ent C m0 t) : readZ C.M0 0x10000FF8 4 = 0 := (E.em.ld4 (ρ := Vl.at 0 C.z C.M0 fun _ => 0) (e := .k 0x10000FF8) E.loc rfl 42 (by decide) (by decide) rfl).trans E.gate

theorem ent_d (E : Ent C m0 t) (hc : C.EntC) {R : Nat → UInt64} (h31 : R 31 = UInt64.ofNat C.sp) (h18 : R 18 = C.x18) (h17 : R 17 = 0x10000040) (H : Pt (C.A + 4 * 1606) C.z 0 C.M0 R m) :
    Rch C.code C.base (fun m' => ∃ R, Rg C.G R ∧ (R 21).toNat = C.G.ts ∧ (R 31).toNat = C.sp ∧ (R 23).toNat = C.sb ∧ R 18 = C.x18 ∧ Pt (C.A + 4 * 1708) C.z 0 C.M0 R m') m := by
  have rd : ∀ {e : Ex} {i : Nat} {a : UInt64}, 32 ≤ i → i < 52 → C.ea i = a → e.w (Vl.at (C.A + 4 * 1606) C.z C.M0 R) = a → (Ex.ld (.mem 0) e 8).w (Vl.at (C.A + 4 * 1606) C.z C.M0 R) = read64 m0.mem a := fun h1 h2 h3 h4 => by
    rw [Ex.w_ld, h4, readZ_8, ← h3]; exact E.r h1 h2
  have q17 : ∀ {k a : UInt64}, 0x10000040 + k = a → (Ex.add (.x 17) (.k k)).w (Vl.at (C.A + 4 * 1606) C.z C.M0 R) = a := fun h => by rw [← h, ← h17]; rfl
  have a40 := rd (e := .x 17) (i := 32) (by decide) (by decide) rfl h17
  have a48 := rd (e := .add (.x 17) (.k 8)) (i := 33) (by decide) (by decide) rfl (q17 rfl)
  have a50 := rd (e := .add (.x 17) (.k 16)) (i := 45) (by decide) (by decide) rfl (q17 rfl)
  have a58 := rd (e := .add (.x 17) (.k 24)) (i := 46) (by decide) (by decide) rfl (q17 rfl)
  have a47 := rd (e := .k 0x10000E00) (i := 47) (by decide) (by decide) rfl rfl
  have a4b := rd (e := .k 0x10000E18) (i := 48) (by decide) (by decide) rfl rfl
  have a4c := rd (e := .k 0x10000E40) (i := 49) (by decide) (by decide) rfl rfl
  have a44 := rd (e := .add (.k 0x10005630) (.x 41)) (i := 44) (by decide) (by decide) rfl rfl
  have a43 := rd (e := .k 0x10000F08) (i := 43) (by decide) (by decide) rfl rfl
  have a4d := rd (e := .k 0x10000D88) (i := 50) (by decide) (by decide) rfl rfl
  refine (seg eD hc.d rfl rfl rfl init_ok H ?_).mono fun m1 h => ?_
  · exact al_mem (q_e (u := 0) (v := 0) true (a44.trans E.ft) rfl rfl) (al_mem (q_e (u := 0) (v := 0) true E.r4 rfl rfl) (al_mem (q_e (u := 0) (v := 0) true (a43.trans E.reg) rfl rfl)
      (al_mem (q_e (u := 0) (v := 0) true (a4d.trans E.old) rfl rfl) nofun)))
  · refine ⟨_, ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, h.next (by omega)⟩
    · exact (congrArg (fun w => (sarW w 1).toNat) a4c).trans E.c
    · exact (congrArg (fun w => (sarW w 1).toNat) a40).trans E.lo
    · exact (congr (congrArg (fun w v => (sarW w 1 + sarW v 1).toNat) a40) a50).trans E.hi
    · exact (congrArg (fun w => (sarW w 1).toNat) a48).trans E.ts
    · exact (congr (congrArg (fun w v => (sarW w 1 + sarW v 1).toNat) a48) a50).trans E.te
    · exact (congrArg (fun w => (sarW w 1).toNat) a47).trans E.pb
    · exact (congrArg (fun w => (sarW w 1).toNat) a4b).trans E.b
    · exact (congrArg (fun w => (sarW w 1).toNat) a48).trans E.ts
    · show (R 31).toNat = _; rw [h31, on E.lt]
    · exact (congrArg (fun w => (sarW w 1).toNat) a58).trans E.sb
    · exact h18

/-- **From the call to the first root**: the clock is read once. -/
theorem ent_ok {κ : Nat → Ans} {l : List KEv} (E : Ent C m0 (κ l.length).ret) (hc : C.EntC) (hp : m0.pc = UInt64.ofNat (C.A + 4 * 1278)) :
    GoesK κ C.code C.base m0 l (fun m' l' => (∃ M, l' = ⟨clkCall false, M⟩ :: l) ∧ ∃ R, Rg C.G R ∧ (R 21).toNat = C.G.ts ∧ (R 31).toNat = C.sp ∧ (R 23).toNat = C.sb ∧ R 18 = C.x18 ∧ Pt (C.A + 4 * 1708) C.z 0 C.M0 R m') := by
  refine ((ent_a E hc hp).trans fun m1 ⟨R1, a, a', b, c⟩ => ent_b E hc a a' b c).k.bind fun m1 l1 ⟨⟨R1, a, a', b, c⟩, el⟩ => ?_
  subst el
  have lt : C.A + 4 * 1450 < 2 ^ 64 := by have := hc.c.top; omega
  have pc1 : m1.pc.toNat = C.A + 4 * 1449 := by rw [c.pc, on (by omega)]
  refine (clk9_goes (κ := κ) (l := l1) (m := m1) (by rw [pc1]; exact hc.t)).bind fun m2 l2 ⟨e1, e2⟩ => ?_
  subst e1; subst e2
  have H : Pt (C.A + 4 * 1450) C.z 0 (m1.clkret9 (κ l1.length)).mem (upd R1 9 (κ l1.length).ret) (m1.clkret9 (κ l1.length)) := by
    refine ⟨?_, fun i hi => ?_, rfl, c.fx⟩
    · show m1.pc + 4 = _; rw [c.pc]; exact pc_next (A := C.A + 4 * 1449) 0
    · rw [← show upd m1.rs 9 (κ l1.length).ret i = upd R1 9 (κ l1.length).ret i by unfold upd; split; rfl; exact c.reg i hi]
      unfold A64proof.A.rs A64proof.A.clkret9 upd
      by_cases h : i = 9
      · subst h; rfl
      · simp only [h, ite_false]
  refine ((ent_c (m := m1.clkret9 (κ l1.length)) (R := upd R1 9 (κ l1.length).ret) E hc a a' (upd_eq ..) b H).trans fun m3 ⟨R3, a3, a', b3, _, d3⟩ => ent_d E hc a3 a' b3 d3).k.mono fun m4 l4 ⟨h, e⟩ => ⟨⟨m1.mem, e⟩, h⟩
end
end A64proof.Gcr
