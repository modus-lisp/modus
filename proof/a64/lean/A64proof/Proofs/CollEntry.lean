import A64proof.CollEnds
import A64proof.Proofs.CollRootsAll
import A64proof.Proofs.TouchK

/-!
# From the collector's entry to the first root

`Rcx.ea`: the words that the collector reads and writes besides the roots, numbered.  `Em`: memory differs from what it was in some of them only, and what is in each is known.
`Ent`: what must be so at the call for the collector to go this way: threads have never been started, or it is one of several that collects its own heap (`Rcx.Who`); there is no old space, and the space's bounds are where they belong.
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
  | 28 => UInt64.ofNat C.sp + 16 | 29 => 0x10005628 + C.z.1 | 30 => 0x10000EE0 | 31 => 0x1000FF00 | 32 => C.rb | 33 => C.rb + 8 | 34 => C.rb + 32
  | 35 => 0x1000FF08 | 36 => 0x1000FF10 | 37 => 0x1000FF18 | 38 => 0x1000FF20 | 39 => 0x1000FF28
  | 40 => 0x10000DA8 | 41 => 0x10000EF0 | 42 => 0x10000FF8 | 43 => 0x10000F08 | 44 => 0x10005630 + C.z.1 | 45 => C.rb + 16 | 46 => C.rb + 24
  | 47 => 0x10000E00 | 48 => 0x10000E18 | 49 => 0x10000E40 | 50 => 0x10000D88 | 51 => 0x10000C88
  | i => UInt64.ofNat C.sp + UInt64.ofNat (if i < 18 then 64 + 8 * i else 72 + 8 * i)

/-- Which register is in which word of the frame. -/
def frO : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 26, 27, 29, 30, 28]

/-- Which thread calls: the only one, threads never having been started; or one of several, that is asked for nothing by the others and has asked for a collection (x25 is not 0). -/
def Rcx.Who (C : Rcx) (m0 : A64proof.A) : Prop :=
  (C.One m0.mem ∧ read64 m0.mem 0x10000DA8 = 0) ∨
  (C.Thr m0.mem ∧ read64 m0.mem 0x10000DA8 = C.da ∧ C.da ≠ 0 ∧ read64 m0.mem (C.xa 3) ≠ 0 ∧ read64 m0.mem (C.xa 4) = 0 ∧ m0.reg 25 ≠ 0 ∧ ∀ j, j < 5 → (C.xa j).toNat + 8 ≤ 2 ^ 64 ∧ ∀ i, i < 40 → Ap (C.xa j) (C.ea i))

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
variable {C : Rcx} {P M M' N : Nat → UInt8} {V V' : Nat → UInt64} {ρ : Vl} {m0 m : A64proof.A}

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

/-- A word that is apart from those that are written. -/
theorem Em.xw (h : Em C P V M) {a : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64) (hd : ∀ i, i < 40 → Ap a (C.ea i)) : read64 M a = read64 P a := rd_bytes ha fun _ hy => h.fr _ fun i hi => (hd i hi).not hy
/-- The block is found in such a memory too. -/
theorem Rcx.Who.lk (h : C.Who m0) (hl : C.Loc) (he : Em C m0.mem V M) : C.Look M := by
  have hg : readZ M 0x10000FF8 4 = readZ m0.mem 0x10000FF8 4 := readZ_agree fun j hj => he.fr _ fun k hk => (hl.apn (i := 42) (by decide) (by omega) (by omega)).not (Bw.of (hl.tp 42 (by decide)) (by omega))
  have hr : read64 M 0x10000F08 = read64 m0.mem 0x10000F08 := he.xw (hl.tp 43 (by decide)) fun i hi => hl.apn (i := 43) (by decide) (by omega) (by omega)
  rcases h with ⟨h, -⟩ | ⟨h, -, -, -, -, -, ap⟩
  · exact Rcx.Look.keep (.inl h) hg hr fun n => absurd h.gate n.gate
  · exact Rcx.Look.keep (.inr h) hg hr fun _ j hj => he.xw (ap j (by omega)).1 (ap j (by omega)).2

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

/-! ## None of the words is the others' -/

/-- The words, and those that say which thread this is and what the others ask, are none of the others'. -/
structure Rcx.Oe [Oth] (C : Rcx) : Prop where
  w : ∀ i, i < 52 → ∀ j : Nat, j < 8 → ¬ Oth.D (C.ea i + j.toUInt64).toNat
  x : ∀ i, i < 5 → ∀ j : Nat, j < 8 → ¬ Oth.D (C.xa i + j.toUInt64).toNat
theorem Rcx.Oe.none : @Rcx.Oe Oth.none C := @Rcx.Oe.mk Oth.none C (fun _ _ _ _ => id) fun _ _ _ _ => id

/-- The `n` words `a i` are none of the others'. -/
def Ow [Oth] (a : Nat → UInt64) (n : Nat) : Prop := ∀ i, i < n → ∀ j : Nat, j < 8 → ¬ Oth.D (a i + j.toUInt64).toNat
theorem Ow.none {a : Nat → UInt64} {n : Nat} : @Ow Oth.none a n := fun _ _ _ _ => id
theorem Ow.at_ [Oth] {a : Nat → UInt64} {n : Nat} (o : Ow a n) (l : Nms) {T : List (Ex × Nat)} (hT : T.all (fun p => decide (p.2 ≤ 8) && (l.ix p.1).isSome) = true) (hn : ∀ p ∈ l, p.2 < n ∧ p.1.w ρ = a p.2) : OffE Oth.D ρ T := by
  intro p hp i hi
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hT p hp)
  have h1 := of_decide_eq_true h1
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h2
  have q := hn _ (Nms.ix_ok hj)
  rw [q.2]; exact o _ q.1 i (by omega)
/-- Places that are some of the words. -/
theorem Rcx.Oe.at_ [Oth] (o : C.Oe) (l : Nms) {T : List (Ex × Nat)} (hT : T.all (fun p => decide (p.2 ≤ 8) && (l.ix p.1).isSome) = true) (hn : ∀ p ∈ l, p.2 < 52 ∧ p.1.w ρ = C.ea p.2) : OffE Oth.D ρ T := Ow.at_ (a := C.ea) o.w l hT hn
theorem Rcx.Oe.lk [Oth] (o : C.Oe) (h : C.Look M) (B : Nat) (R : Nat → UInt64):
    ((∀ c ∈ [gtQ true, .q (.eq (.ld (.mem 0) (.k 0x10000F08) 8) (.k 0)) true], c.holds (Vl.at B C.z M R)) ∧ OffE Oth.D (Vl.at B C.z M R) [(.k 268439544, 4), (.k 268439304, 8)] ∧ C.rb = 0x10000040) ∨
    ((∀ c ∈ [gtQ false, .q (.eq lkE (.k 0)) false], c.holds (Vl.at B C.z M R)) ∧
      OffE Oth.D (Vl.at B C.z M R) [(.k 268439544, 4), (.add (.k 268500968) (.x 41), 8), (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16), 8),
        (.add (.k 268439304) (.shl (.ld (.mem 0) (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16)) 8) 2), 8)] ∧ lkE.w (Vl.at B C.z M R) = C.rb) :=
  h.askO (fun i hi => o.w 42 (by decide) i (by omega)) (o.w 43 (by decide)) (fun _ j hj => o.x j (by omega)) B R

/-- The words that all who collect use: how many do, when the last one began, and what they count. -/
abbrev Cmn (i : Nat) : Prop := i = 30 ∨ i = 31 ∨ (35 ≤ i ∧ i ≤ 39)
/-- `Oe`, but those and the flag may be the others'. -/
structure Rcx.Oq [Oth] (C : Rcx) : Prop where
  w : ∀ i, i < 52 → ¬ Cmn i → ∀ j : Nat, j < 8 → ¬ Oth.D (C.ea i + j.toUInt64).toNat
  x : ∀ i, i < 4 → ∀ j : Nat, j < 8 → ¬ Oth.D (C.xa i + j.toUInt64).toNat
theorem Rcx.Oq.none : @Rcx.Oq Oth.none C := @Rcx.Oq.mk Oth.none C (fun _ _ _ _ _ => id) fun _ _ _ _ => id
theorem Rcx.Oe.q [Oth] (o : C.Oe) : C.Oq := ⟨fun i hi _ => o.w i hi, fun i hi => o.x i (by omega)⟩
instance [Oth] : CoeOut C.Oe C.Oq := ⟨Rcx.Oe.q⟩
theorem Rcx.Oq.at_ [Oth] (o : C.Oq) (l : Nms) {T : List (Ex × Nat)} (hT : T.all (fun p => decide (p.2 ≤ 8) && (l.ix p.1).isSome) = true) (hn : ∀ p ∈ l, p.2 < 52 ∧ p.1.w ρ = C.ea p.2) (hc : (l.all fun p => decide (¬ Cmn p.2)) = true := by decide) : OffE Oth.D ρ T := by
  intro p hp i hi
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hT p hp)
  have h1 := of_decide_eq_true h1
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h2
  have q := hn _ (Nms.ix_ok hj)
  rw [q.2]; exact o.w _ q.1 (of_decide_eq_true (List.all_eq_true.mp hc _ (Nms.ix_ok hj))) i (by omega)
theorem Rcx.Oq.lk [Oth] (o : C.Oq) (h : C.Look M) (B : Nat) (R : Nat → UInt64):
    ((∀ c ∈ [gtQ true, .q (.eq (.ld (.mem 0) (.k 0x10000F08) 8) (.k 0)) true], c.holds (Vl.at B C.z M R)) ∧ OffE Oth.D (Vl.at B C.z M R) [(.k 268439544, 4), (.k 268439304, 8)] ∧ C.rb = 0x10000040) ∨
    ((∀ c ∈ [gtQ false, .q (.eq lkE (.k 0)) false], c.holds (Vl.at B C.z M R)) ∧
      OffE Oth.D (Vl.at B C.z M R) [(.k 268439544, 4), (.add (.k 268500968) (.x 41), 8), (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16), 8),
        (.add (.k 268439304) (.shl (.ld (.mem 0) (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16)) 8) 2), 8)] ∧ lkE.w (Vl.at B C.z M R) = C.rb) :=
  h.askO (fun i hi => o.w 42 (by decide) (by decide) i (by omega)) (o.w 43 (by decide) (by decide)) (fun _ j hj => o.x j (by omega)) B R

/-- The others read none of the words `a i` with `S i`. -/
def Unr [Oth] (S : Nat → Prop) (a : Nat → UInt64) : Prop := ∀ i, S i → ∀ j : Nat, j < 8 → ¬ Oth.R (a i + j.toUInt64).toNat
theorem Unr.nr [Oth] [Oth.Nr] {S : Nat → Prop} {a : Nat → UInt64} : Unr S a := fun _ _ _ _ => Oth.Nr.r _
theorem Unr.nest [Oth] {S : Nat → Prop} {a : Nat → UInt64} (o : Unr S a) : ∀ (l : List (Nat × Ex × Ex)), (∀ q ∈ l, S q.1 ∧ q.2.1.w ρ = a q.1) → OffE Oth.R ρ (nest l).adr
  | [], _ => off_nil
  | _ :: l, h => off_w (h _ List.mem_cons_self).2 (o _ (h _ List.mem_cons_self).1) (Unr.nest o l fun q hq => h q (List.mem_cons_of_mem _ hq))

/-! ## The entry -/

/-- Where the entry's pieces are. -/
structure Rcx.EntC (C : Rcx) : Prop where
  a : RtAt C.code C.base (C.A + 4 * 1278) entAW entAT
  h : RtAt C.code C.base (C.A + 4 * 1306) entHW entHT
  i : RtAt C.code C.base (C.A + 4 * 1374) entIW entIT
  b : RtAx C.code C.base (C.A + 4 * 1409) entBW entBT
  t : fetch C.code C.base (C.A + 4 * 1449) = some clkW9
  c : RtAt C.code C.base (C.A + 4 * 1450) entCW entCT
  d : RtAt C.code C.base (C.A + 4 * 1606) entDW entDT

/-- At the call: nobody collects, no test is on, there is no old space; the space's bounds.  `M`: memory once the entry has written its words. -/
structure EntB (C : Rcx) (m0 : A64proof.A) (t : UInt64) (M : Nat → UInt8) : Prop where
  loc : C.Loc
  /-- it is that at the call, but for them -/
  em : Em C m0.mem (C.ev m0 t) M
  sp : m0.sp = UInt64.ofNat C.sp + 304
  lt : C.sp < 2 ^ 64
  x18 : m0.reg 18 = C.x18
  fx : (m0.tp, m0.q) = C.z
  who : C.Who m0
  cnt : read64 m0.mem 0x10000EE0 = 0
  sn : read64 m0.mem 0x10000EF0 = 0
  ft : read64 m0.mem (0x10005630 + C.z.1) = 0
  old : C.rb = 0x10000040 → read64 m0.mem 0x10000D88 = 0
  lo : (sarW (read64 m0.mem C.rb) 1).toNat = C.G.lo
  ts : (sarW (read64 m0.mem (C.rb + 8)) 1).toNat = C.G.ts
  hi : (sarW (read64 m0.mem C.rb) 1 + sarW (read64 m0.mem (C.rb + 16)) 1).toNat = C.G.hi
  te : (sarW (read64 m0.mem (C.rb + 8)) 1 + sarW (read64 m0.mem (C.rb + 16)) 1).toNat = C.G.te
  sb : (sarW (read64 m0.mem (C.rb + 24)) 1).toNat = C.sb
  pb : (sarW (read64 m0.mem 0x10000E00) 1).toNat = C.G.pb
  b : (sarW (read64 m0.mem 0x10000E18) 1).toNat = C.G.b
  c : (sarW (read64 m0.mem 0x10000E40) 1).toNat = C.G.c
/-- And the first root is looked at in this memory: no one is to be stopped, for the space is not the first one's, or there are no other threads. -/
structure Ent (C : Rcx) (m0 : A64proof.A) (t : UInt64) : Prop extends EntB C m0 t C.M0 where
  own : C.rb = 0x10000040 → read64 m0.mem 0x10000DA8 = 0

theorem Rch.k {κ : Nat → Ans} {code : List UInt32} {base : Nat} {Q : A64proof.A → Prop} {l : List KEv} (h : Rch code base Q m) : GoesK κ code base m l (fun m' l' => Q m' ∧ l' = l) := by
  obtain ⟨m', ⟨k, h1⟩, h2⟩ := h.go; exact ⟨k, m', l, run_k h1, h2, rfl⟩
theorem Pt.next {A pc A' pc' : Nat} {z : Fx} {R : Nat → UInt64} (h : Pt A z pc M R m) (e : A + 4 * pc = A' + 4 * pc') : Pt A' z pc' M R m := ⟨by rw [← e]; exact h.pc, h.reg, h.mem, h.fx⟩

theorem init_ok {A : Nat} {z : Fx} {R : Nat → UInt64} : ∀ i, i < 32 → (Cs.init.gs i).w (Vl.at A z M R) = R i := fun i hi => by
  have e : ∀ i, i < 32 → Cs.init.gs i = .x i := by decide
  rw [e i hi]; show (if i < 32 then R i else _) = _; rw [ite_eq_left hi]

/-- The frame's words, the last first. -/
def frL : List (Nat × Ex × Ex) := (List.range 28).reverse.map fun i => (i, .add (.x 31) (.k (18446744073709551376 + UInt64.ofNat (if i < 18 then 8 * i else 8 * i + 8))), .x (frO.getD i 0))

theorem ent_a [Oth] [Oth.Nr] (E : EntB C m0 t N) (hc : C.EntC) (hp : m0.pc = UInt64.ofNat (C.A + 4 * 1278)) (o : C.Oe := by exact .none) :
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
  have e25 : m0.rs 25 = m0.reg 25 := rfl
  have : Rch C.code C.base (fun m' => ∃ R, (R 31 = UInt64.ofNat C.sp + 64 ∧ R 18 = C.x18 ∧ R 25 = m0.reg 25) ∧ Em C m0.mem (fun i => if i < 28 then m0.rs (frO.getD i 0) else read64 m0.mem (C.ea i)) m'.mem ∧ Pt (C.A + 4 * 1278) C.z 19 m'.mem R m') m0 := by
   refine (segQ eA eAT hc.a rfl rfl rfl init_ok H nofun (o.at_ (frL.map fun q => (q.2.1, q.1)) (by decide) fun p hp => by obtain ⟨q, h, rfl⟩ := List.mem_map.mp hp; exact ⟨Nat.lt_trans (hn q h).1 (by decide), (hn q h).2⟩)).mono fun m1 h => ?_
   · refine ⟨_, ⟨?_, ?_, ?_⟩, ?_, Pt.me h⟩
     · show m0.rs 31 + 18446744073709551376 = _
       rw [e31, UInt64.add_assoc]; rfl
     · exact E.x18
     · exact e25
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
  refine this.trans fun m1 ⟨R, ⟨r31, r18, r25⟩, he, H⟩ => ?_
  have r40 : (Ex.ld (.mem 0) (.k 0x10000DA8) 8).w (Vl.at (C.A + 4 * 1278) C.z m1.mem R) = read64 m0.mem 0x10000DA8 := he.ld rfl 40 (by decide) rfl
  rcases E.who with ⟨-, da⟩ | ⟨tr, da, n0, ar, st, n25, ap⟩
  · exact (segQ eAo eAoT hc.a rfl rfl rfl init_ok H (al_mem (q_e (u := 0) (v := 0) true (r40.trans da) rfl rfl) nofun) (off_w (a := C.ea 40) rfl (o.w 40 (by decide)) off_nil)).mono fun m2 h => by
      refine ⟨_, ?_, ?_, ?_, (Pt.me h).next (by omega)⟩
      · exact r31
      · exact r18
      · rw [h.mem]; exact he
  have x : ∀ j, j < 5 → read64 m1.mem (C.xa j) = read64 m0.mem (C.xa j) := fun j hj => he.xw (ap j hj).1 (ap j hj).2
  have w1 : ∀ {A : Nat} {R : Nat → UInt64}, (Ex.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16)).w (Vl.at A C.z m1.mem R) = C.xa 1 := by
    intro A R; show readZ m1.mem (0x1000FFE8 + C.z.1) 8 + 16 = _
    rw [readZ_8]; exact congrArg (· + 16) ((x 0 (by decide)).trans tr.v0)
  have w3' : (Ex.add (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0x13050)).w (Vl.at (C.A + 4 * 1278) C.z m1.mem R) = C.xa 3 := by
    show Ex.w _ _ + 0x13050 = _; rw [r40, da]; rfl
  have w3 : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0x13050)) 8).w (Vl.at (C.A + 4 * 1278) C.z m1.mem R) = read64 m0.mem (C.xa 3) := by
    show readZ m1.mem (Ex.w _ _) 8 = _; rw [w3', readZ_8]; exact x 3 (by decide)
  refine (segQ eAt eAtT hc.a rfl rfl rfl init_ok H (al_mem (q_e false (r40.trans da) rfl (dF n0)) (al_mem (q_e false w3 rfl (dF ar)) nofun)) (off_w (a := C.ea 40) rfl (o.w 40 (by decide)) (off_w (a := C.xa 3) w3' (o.x 3 (by decide)) off_nil))).trans fun m2 h => ?_
  refine (segQ eH eHT hc.h rfl rfl rfl init_ok (h.next (A' := C.A + 4 * 1306) (pc' := 0) (by omega)) (al_mem (q_e (u := 0) (v := 0) true (((readZ_8 _ _).trans (x 4 (by decide))).trans st) rfl rfl) nofun) (off_w (a := C.xa 0) rfl (o.x 0 (by decide)) (off_w (a := C.xa 1) w1 (o.x 1 (by decide)) (off_w (a := C.xa 4) rfl (o.x 4 (by decide)) off_nil)))).trans fun m3 h => ?_
  exact (segQ eI eIT hc.i rfl rfl rfl init_ok (h.next (A' := C.A + 4 * 1374) (pc' := 0) (by omega)) (al_mem (q_e (v := 0) false r25 rfl (dF n25)) nofun) off_nil).mono fun m4 h => by
    refine ⟨_, ?_, ?_, ?_, (Pt.me h).next (by omega)⟩
    · exact r31
    · exact r18
    · rw [h.mem]; exact he

/-- What is in the words, those of `T` having been written. -/
def Rcx.vat (C : Rcx) (m0 : A64proof.A) (t : UInt64) (n : Nat) (i : Nat) : UInt64 := if i < n then C.ev m0 t i else read64 m0.mem (C.ea i)

theorem ent_b [Oth] [Oth.Nr] (E : EntB C m0 t N) (hc : C.EntC) {R : Nat → UInt64} (h31 : R 31 = UInt64.ofNat C.sp + 64) (h18 : R 18 = C.x18)
    (he : Em C m0.mem (fun i => if i < 28 then m0.rs (frO.getD i 0) else read64 m0.mem (C.ea i)) m.mem) (H : Pt (C.A + 4 * 1409) C.z 0 m.mem R m) (o : C.Oe := by exact .none) :
    Rch C.code C.base (fun m' => ∃ R, R 31 = UInt64.ofNat C.sp + 64 ∧ R 18 = C.x18 ∧
      Em C m0.mem (fun i => if i < 28 then m0.rs (frO.getD i 0) else if i = 29 then 1 else if i = 30 then 1 else read64 m0.mem (C.ea i)) m'.mem ∧ Pt (C.A + 4 * 1449) C.z 0 m'.mem R m') m := by
  have hl := E.loc
  have r30 : (Ex.ld (.mem 0) (.k 0x10000EE0) 8).w (Vl.at (C.A + 4 * 1409) C.z m.mem R) = 0 := (he.ld rfl 30 (by decide) rfl).trans E.cnt
  have r41 : (Ex.ld (.mem 0) (.k 0x10000EF0) 8).w (Vl.at (C.A + 4 * 1409) C.z m.mem R) = 0 := (he.ld rfl 41 (by decide) rfl).trans E.sn
  have n29 : (Ex.add (.k 0x10005628) (.x 41)).w (Vl.at (C.A + 4 * 1409) C.z m.mem R) = C.ea 29 := rfl
  have h1 := he.nest hl (ρ := Vl.at (C.A + 4 * 1409) C.z m.mem R) rfl [(30, .k 0x10000EE0, .add (.ld (.mem 0) (.k 0x10000EE0) 8) (.k 1)), (29, .add (.k 0x10005628) (.x 41), .k 1)]
    (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, n29⟩ nofun))
  refine (segX eB eBT hc.b rfl rfl rfl init_ok H ?_ (o.at_ [(.k 0x10000EE0, 30), (.add (.k 0x10005628) (.x 41), 29), (.k 0x10000EF0, 41)] (by decide) (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, n29⟩ (al1 ⟨by decide, rfl⟩ nofun))))).mono fun m1 h => ?_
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

/-- To where the collector asks again whether there are other threads. -/
theorem ent_c [Oth] [Oth.Nr] (E : EntB C m0 t N) (hc : C.EntC) {R : Nat → UInt64} (h31 : R 31 = UInt64.ofNat C.sp + 64) (h18 : R 18 = C.x18) (h9 : R 9 = t)
    (he : Em C m0.mem (fun i => if i < 28 then m0.rs (frO.getD i 0) else if i = 29 then 1 else if i = 30 then 1 else read64 m0.mem (C.ea i)) m.mem) (H : Pt (C.A + 4 * 1450) C.z 0 m.mem R m) (o : C.Oe := by exact .none) :
    Rch C.code C.base (fun m' => ∃ R, (R 31 = UInt64.ofNat C.sp ∧ R 18 = C.x18 ∧ R 17 = C.rb ∧ R 16 = 0x10000DA8) ∧ Pt (C.A + 4 * 1450) C.z 31 N R m') m := by
  have hl := E.loc
  -- the time
  have h1 := he.wr hl (i := 31) (by decide) (a := 0x1000FF00) rfl (R 9 <<< (1 : Nat).toUInt64)
  have s1 : Rch C.code C.base (fun m' => ∃ R', (R' 31 = UInt64.ofNat C.sp + 64 ∧ R' 18 = C.x18) ∧ Em C m0.mem _ m'.mem ∧ Pt (C.A + 4 * 1450) C.z 4 m'.mem R' m') m :=
    (segQ eC eCT hc.c rfl rfl rfl init_ok H nofun (off_w (a := C.ea 31) rfl (o.w 31 (by decide)) off_nil)).mono fun m1 H1 => by
      refine ⟨_, ⟨?_, ?_⟩, ?_, Pt.me H1⟩
      · exact h31
      · exact h18
      · rw [H1.mem]; exact h1
  refine s1.trans fun m1 ⟨R1, ⟨a31, a18⟩, h1, H1⟩ => ?_
  -- the block
  have s2 : Rch C.code C.base (fun m' => ∃ R', (R' 31 = UInt64.ofNat C.sp + 64 ∧ R' 18 = C.x18 ∧ R' 17 = C.rb) ∧ Pt (C.A + 4 * 1450) C.z 27 m1.mem R' m') m1 := by
    rcases o.lk (E.who.lk hl h1) (C.A + 4 * 1450) R1 with ⟨q, q', e⟩ | ⟨q, q', w⟩
    · exact (segQ eCo eCoT hc.c rfl rfl rfl init_ok H1 q q').mono fun m2 H2 => by refine ⟨_, ⟨?_, ?_, ?_⟩, H2⟩; exact a31; exact a18; exact e.symm
    · exact (segQ eCt eCtT hc.c rfl rfl rfl init_ok H1 q q').mono fun m2 H2 => by refine ⟨_, ⟨?_, ?_, ?_⟩, H2⟩; exact a31; exact a18; exact w
  refine s2.trans fun m2 ⟨R2, ⟨b31, b18, b17⟩, H2⟩ => ?_
  -- the collector's own word
  have n28 : R2 31 + 18446744073709551568 = C.ea 28 := by rw [b31, UInt64.add_assoc]; rfl
  have h3 := h1.wr hl (i := 28) (by decide) n28 0
  refine (segQ eCs eCsT hc.c rfl rfl rfl init_ok H2 nofun (off_w n28 (o.w 28 (by decide)) off_nil)).mono fun m3 H3 => ?_
  have e3 : m3.mem = N := by
    rw [H3.mem]
    refine Em.same h3 E.em hl fun i hi => ?_
    simp only [set]
    unfold Rcx.ev
    by_cases c : i = 28
    · subst c; rfl
    · by_cases c' : i = 31
      · subst c'; show R 9 <<< _ = t <<< _; rw [h9]
      · simp only [c, c', ite_false]
  rw [← e3]
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, Pt.me H3⟩
  · show R2 31 + 18446744073709551552 = _
    rw [b31, UInt64.add_assoc]; exact UInt64.add_zero _
  · exact b18
  · exact b17
  · rfl

/-- No one is to be stopped. -/
theorem ent_c2 [Oth] (E : Ent C m0 t) (hc : C.EntC) {R3 : Nat → UInt64} {m3 : A64proof.A} (c31 : R3 31 = UInt64.ofNat C.sp) (c18 : R3 18 = C.x18) (c17 : R3 17 = C.rb) (c16 : R3 16 = 0x10000DA8) (H3 : Pt (C.A + 4 * 1450) C.z 31 C.M0 R3 m3) (o : C.Oq := by exact .none) :
    Rch C.code C.base (fun m' => ∃ R, R 31 = UInt64.ofNat C.sp ∧ R 18 = C.x18 ∧ R 17 = C.rb ∧ m'.mem = C.M0 ∧ Pt (C.A + 4 * 1606) C.z 0 C.M0 R m') m3 := by
  have r40 : (Ex.ld (.mem 0) (.x 16) 8).w (Vl.at (C.A + 4 * 1450) C.z C.M0 R3) = read64 m0.mem 0x10000DA8 := E.em.ld rfl 40 (by decide) c16
  have fi : ∀ {m4 : A64proof.A} {R4 : Nat → UInt64}, Pt (C.A + 4 * 1450) C.z 156 C.M0 R4 m4 → R4 31 = UInt64.ofNat C.sp → R4 18 = C.x18 → R4 17 = C.rb →
      ∃ R, R 31 = UInt64.ofNat C.sp ∧ R 18 = C.x18 ∧ R 17 = C.rb ∧ m4.mem = C.M0 ∧ Pt (C.A + 4 * 1606) C.z 0 C.M0 R m4 := fun h a b c => ⟨_, a, b, c, h.mem, h.next (by omega)⟩
  rcases E.who with ⟨-, da⟩ | ⟨tr, da, n0, ar, -, -, ap⟩
  · exact (segQ eEo eEoT hc.c rfl rfl rfl init_ok H3 (al_mem (q_e (u := 0) (v := 0) true (r40.trans da) rfl rfl) nofun) (off_w (a := C.ea 40) c16 (o.w 40 (by decide) (by decide)) off_nil)).mono fun m4 h => fi h c31 c18 c17
  · have w3' : (Ex.add (.ld (.mem 0) (.x 16) 8) (.k 0x13050)).w (Vl.at (C.A + 4 * 1450) C.z C.M0 R3) = C.xa 3 := by
      show Ex.w _ _ + 0x13050 = _; rw [r40, da]; rfl
    have w3 : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.x 16) 8) (.k 0x13050)) 8).w (Vl.at (C.A + 4 * 1450) C.z C.M0 R3) = read64 m0.mem (C.xa 3) := by
      show readZ C.M0 (Ex.w _ _) 8 = _; rw [w3', readZ_8]; exact E.em.xw (ap 3 (by decide)).1 (ap 3 (by decide)).2
    exact (segQ eEt eEtT hc.c rfl rfl rfl init_ok H3 (al_mem (q_e false (r40.trans da) rfl (dF n0)) (al_mem (q_e false w3 rfl (dF ar)) (al_mem (q_e (a := .x 17) (b := .k 0x10000040) (u := R3 17) (v := 0x10000040) false rfl rfl (dF fun q => n0 (da.symm.trans (E.own (c17.symm.trans q))))) nofun))) (off_w (a := C.ea 40) c16 (o.w 40 (by decide) (by decide)) (off_w (a := C.xa 3) w3' (o.x 3 (by decide)) off_nil))).mono fun m4 h => fi h c31 c18 c17

/-- What the entry has not written. -/
theorem EntB.r (E : EntB C m0 t N) {i : Nat} (h1 : 32 ≤ i) (h2 : i < 52) : read64 N (C.ea i) = read64 m0.mem (C.ea i) := by
  rw [E.em.v i h2]; unfold Rcx.ev; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
/-- The registers the collector works with, up to the first root. -/
theorem ent_d [Oth] (E : EntB C m0 t N) (er : ∀ {i : Nat}, 32 ≤ i → i < 52 → read64 C.M0 (C.ea i) = read64 m0.mem (C.ea i)) (lk : C.Look C.M0) (hc : C.EntC) {R : Nat → UInt64} (h31 : R 31 = UInt64.ofNat C.sp) (h18 : R 18 = C.x18) (h17 : R 17 = C.rb) (H : Pt (C.A + 4 * 1606) C.z 0 C.M0 R m) (o : C.Oq := by exact .none) :
    Rch C.code C.base (fun m' => ∃ R, Rg C.G R ∧ (R 21).toNat = C.G.ts ∧ (R 31).toNat = C.sp ∧ (R 23).toNat = C.sb ∧ R 18 = C.x18 ∧ Pt (C.A + 4 * 1708) C.z 0 C.M0 R m') m := by
  have rd : ∀ {e : Ex} {i : Nat} {a : UInt64}, 32 ≤ i → i < 52 → C.ea i = a → e.w (Vl.at (C.A + 4 * 1606) C.z C.M0 R) = a → (Ex.ld (.mem 0) e 8).w (Vl.at (C.A + 4 * 1606) C.z C.M0 R) = read64 m0.mem a := fun h1 h2 h3 h4 => by
    rw [Ex.w_ld, h4, readZ_8, ← h3]; exact er h1 h2
  have q17 : ∀ {k a : UInt64}, C.rb + k = a → (Ex.add (.x 17) (.k k)).w (Vl.at (C.A + 4 * 1606) C.z C.M0 R) = a := fun h => by rw [← h, ← h17]; rfl
  have a40 := rd (a := C.rb) (e := .x 17) (i := 32) (by decide) (by decide) rfl h17
  have a48 := rd (a := C.rb + 8) (e := .add (.x 17) (.k 8)) (i := 33) (by decide) (by decide) rfl (q17 rfl)
  have a50 := rd (a := C.rb + 16) (e := .add (.x 17) (.k 16)) (i := 45) (by decide) (by decide) rfl (q17 rfl)
  have a58 := rd (a := C.rb + 24) (e := .add (.x 17) (.k 24)) (i := 46) (by decide) (by decide) rfl (q17 rfl)
  have a47 := rd (a := 0x10000E00) (e := .k 0x10000E00) (i := 47) (by decide) (by decide) rfl rfl
  have a4b := rd (a := 0x10000E18) (e := .k 0x10000E18) (i := 48) (by decide) (by decide) rfl rfl
  have a4c := rd (a := 0x10000E40) (e := .k 0x10000E40) (i := 49) (by decide) (by decide) rfl rfl
  have a44 := rd (a := 0x10005630 + C.z.1) (e := .add (.k 0x10005630) (.x 41)) (i := 44) (by decide) (by decide) rfl rfl
  have a4d : read64 C.M0 0x10000D88 = read64 m0.mem 0x10000D88 := er (i := 50) (by decide) (by decide)
  have ft := q_e (ρ := Vl.at (C.A + 4 * 1606) C.z C.M0 R) (b := .k 0) (u := 0) (v := 0) true (a44.trans E.ft) rfl rfl
  have fi : ∀ {m1 : A64proof.A} {R1 : Nat → UInt64}, Pt (C.A + 4 * 1606) C.z 59 C.M0 R1 m1 → R1 16 = C.rb →
      (Rg C.G R1 ∧ (R1 21).toNat = C.G.ts ∧ (R1 31).toNat = C.sp ∧ (R1 23).toNat = C.sb ∧ R1 18 = C.x18) →
      Rch C.code C.base (fun m' => ∃ R, Rg C.G R ∧ (R 21).toNat = C.G.ts ∧ (R 31).toNat = C.sp ∧ (R 23).toNat = C.sb ∧ R 18 = C.x18 ∧ Pt (C.A + 4 * 1708) C.z 0 C.M0 R m') m1 := fun {m1 R1} H1 e16 ⟨g, a, b, c, d⟩ => by
    by_cases e : C.rb = 0x10000040
    · have od : (Ex.ld (.mem 0) (.k 0x10000D88) 8).w (Vl.at (C.A + 4 * 1606) C.z C.M0 R1) = 0 := by
        show readZ C.M0 0x10000D88 8 = 0
        rw [readZ_8, a4d]; exact E.old e
      exact (segQ eFo eFoT hc.d rfl rfl rfl init_ok H1 (al_mem (q_e (a := .x 16) (b := .k 0x10000040) (u := R1 16) (v := 0x10000040) true rfl rfl (dT (e16.trans e))) (al_mem (q_e (u := 0) (v := 0) true od rfl rfl) nofun)) (off_w (a := C.ea 50) rfl (o.w 50 (by decide) (by decide)) off_nil)).mono fun m2 h => by
        refine ⟨_, ?_, ?_, ?_, ?_, ?_, h.next (by omega)⟩
        · exact ⟨g.r2, g.r3, g.r5, g.r6, g.r8, g.c, g.lo, g.hi, g.ts, g.te, g.pb, g.b⟩
        · exact a
        · exact b
        · exact c
        · exact d
    · exact (segQ eFt eFtT hc.d rfl rfl rfl init_ok H1 (al_mem (q_e (a := .x 16) (b := .k 0x10000040) (u := R1 16) (v := 0x10000040) false rfl rfl (dF fun q => e (e16.symm.trans q))) nofun) off_nil).mono fun m2 h => by
        refine ⟨_, ?_, ?_, ?_, ?_, ?_, h.next (by omega)⟩
        · exact ⟨g.r2, g.r3, g.r5, g.r6, g.r8, g.c, g.lo, g.hi, g.ts, g.te, g.pb, g.b⟩
        · exact a
        · exact b
        · exact c
        · exact d
  have b1 := (congrArg (fun w => (sarW w 1).toNat) a4c).trans E.c
  have b2 := (congrArg (fun w => (sarW w 1).toNat) a40).trans E.lo
  have b3 := (congr (congrArg (fun w v => (sarW w 1 + sarW v 1).toNat) a40) a50).trans E.hi
  have b4 := (congrArg (fun w => (sarW w 1).toNat) a48).trans E.ts
  have b5 := (congr (congrArg (fun w v => (sarW w 1 + sarW v 1).toNat) a48) a50).trans E.te
  have b6 := (congrArg (fun w => (sarW w 1).toNat) a47).trans E.pb
  have b7 := (congrArg (fun w => (sarW w 1).toNat) a4b).trans E.b
  have b8 := (congrArg (fun w => (sarW w 1).toNat) a58).trans E.sb
  have b9 : (R 31).toNat = C.sp := by rw [h31, on E.lt]
  have o9 : OffE Oth.D (Vl.at (C.A + 4 * 1606) C.z C.M0 R) [(.add (.k 268457520) (.x 41), 8), (.x 17, 8), (.add (.x 17) (.k 8), 8), (.add (.x 17) (.k 16), 8), (.add (.x 17) (.k 24), 8), (.k 268439040, 8), (.k 268439064, 8), (.k 268439104, 8)] :=
    o.at_ [(.add (.k 268457520) (.x 41), 44), (.x 17, 32), (.add (.x 17) (.k 8), 33), (.add (.x 17) (.k 16), 45), (.add (.x 17) (.k 24), 46), (.k 268439040, 47), (.k 268439064, 48), (.k 268439104, 49)] (by decide)
      (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, h17⟩ (al1 ⟨by decide, q17 rfl⟩ (al1 ⟨by decide, q17 rfl⟩ (al1 ⟨by decide, q17 rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ nofun))))))))
  rcases o.lk lk (C.A + 4 * 1606) R with ⟨q, q', e⟩ | ⟨q, q', w⟩
  · exact (segQ eDo eDoT hc.d rfl rfl rfl init_ok H (al_mem ft q) (off_app o9 q')).trans fun m1 h => fi h e.symm ⟨⟨rfl, rfl, rfl, rfl, rfl, b1, b2, b3, b4, b5, b6, b7⟩, b4, b9, b8, h18⟩
  · exact (segQ eDt eDtT hc.d rfl rfl rfl init_ok H (al_mem ft q) (off_app o9 q')).trans fun m1 h => fi h w ⟨⟨rfl, rfl, rfl, rfl, rfl, b1, b2, b3, b4, b5, b6, b7⟩, b4, b9, b8, h18⟩

/-- From the call to where the collector asks again whether there are other threads: the clock is read once. -/
theorem ent_1 [Oth] [Oth.Nr] {κ : Nat → Ans} {l : List KEv} (E : EntB C m0 (κ l.length).ret N) (hc : C.EntC) (hp : m0.pc = UInt64.ofNat (C.A + 4 * 1278)) (o : C.Oe := by exact .none) :
    RchK κ C.code C.base m0 l (fun m' l' => (∃ M, l' = ⟨clkCall false, M⟩ :: l) ∧ ∃ R, (R 31 = UInt64.ofNat C.sp ∧ R 18 = C.x18 ∧ R 17 = C.rb ∧ R 16 = 0x10000DA8) ∧ Pt (C.A + 4 * 1450) C.z 31 N R m') := by
  refine ((ent_a E hc hp o).trans fun m1 ⟨R1, a, a', b, c⟩ => ent_b E hc a a' b c o).kt.bind fun m1 l1 ⟨⟨R1, a, a', b, c⟩, el⟩ => ?_
  subst el
  have lt : C.A + 4 * 1450 < 2 ^ 64 := by have := hc.c.top; omega
  have pc1 : m1.pc.toNat = C.A + 4 * 1449 := by rw [c.pc, on (by omega)]
  refine (RchK.clk9 (κ := κ) (l := l1) (m := m1) (by rw [pc1]; exact hc.t)).bind fun m2 l2 ⟨e1, e2⟩ => ?_
  subst e1; subst e2
  have H : Pt (C.A + 4 * 1450) C.z 0 (m1.clkret9 (κ l1.length)).mem (upd R1 9 (κ l1.length).ret) (m1.clkret9 (κ l1.length)) := by
    refine ⟨?_, fun i hi => ?_, rfl, c.fx⟩
    · show m1.pc + 4 = _; rw [c.pc]; exact pc_next (A := C.A + 4 * 1449) 0
    · rw [← show upd m1.rs 9 (κ l1.length).ret i = upd R1 9 (κ l1.length).ret i by unfold upd; split; rfl; exact c.reg i hi]
      unfold A64proof.A.rs A64proof.A.clkret9 upd
      by_cases h : i = 9
      · subst h; rfl
      · simp only [h, ite_false]
  exact (ent_c (m := m1.clkret9 (κ l1.length)) (R := upd R1 9 (κ l1.length).ret) E hc a a' (upd_eq ..) b H o).kt.mono fun m3 l3 ⟨h, e⟩ => ⟨⟨m1.mem, e⟩, h⟩

/-- **From the call to the first root**: the clock is read once. -/
theorem ent_ok [Oth] [Oth.Nr] {κ : Nat → Ans} {l : List KEv} (E : Ent C m0 (κ l.length).ret) (hc : C.EntC) (hp : m0.pc = UInt64.ofNat (C.A + 4 * 1278)) (o : C.Oe := by exact .none) :
    RchK κ C.code C.base m0 l (fun m' l' => (∃ M, l' = ⟨clkCall false, M⟩ :: l) ∧ ∃ R, Rg C.G R ∧ (R 21).toNat = C.G.ts ∧ (R 31).toNat = C.sp ∧ (R 23).toNat = C.sb ∧ R 18 = C.x18 ∧ Pt (C.A + 4 * 1708) C.z 0 C.M0 R m') := by
  refine (ent_1 E.toEntB hc hp o).bind fun m1 l1 ⟨e, R1, ⟨a, b, c, d⟩, H1⟩ => (Rch.kt ?_).mono fun m2 l2 ⟨h, el⟩ => ⟨by rw [el]; exact e, h⟩
  exact (ent_c2 E hc a b c d H1 o).trans fun m3 ⟨R3, a3, a', b3, _, d3⟩ => ent_d E.toEntB (fun a b => E.r a b) (E.who.lk E.loc E.em) hc a3 a' b3 d3 o
end
end A64proof.Gcr
