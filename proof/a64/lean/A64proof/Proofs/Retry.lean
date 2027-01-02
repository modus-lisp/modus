import A64proof.Proofs.MidRun
import A64proof.Proofs.CollEntry

/-!
# A block that uses words which others use at the same time

`Under` (`MidRun.lean`) is of blocks that touch nothing of what others write.  A thread that collects does touch such words at a few places: the count of those who collect goes up at its start and down at its end, with a LDAXR and a STLXR; so does a second one, when the first one was not 0; and the time is stored.
Any number of threads may do that at once, each for its own heap.  So nothing is known of what is in those words (`Shd`), and a STLXR may fail, and then the thread goes round once more.

* `Flow P Q mk`: at each place `P j` the next step is one of those: whatever is in `D` then, it leads to a run that touches nothing of `D` and ends at another such place, or at the end, `Q`.
* `UndF P Q mk`: the thread is somewhere on that way, whatever others have written into `D`.
* `mk` is 1 where the thread has counted itself, and 0 elsewhere; it changes with the step that changes the count, and by as much (`Cnt`).  So the count is the sum of all threads' marks if each keeps to that (`Tally`).
* `Own1`: what is asked of a piece of a thread's own, that others may be at work beside.  `Under` is one (`own1_under`), and `UndF` is (`Flow.own1`).
-/
namespace A64proof
open Mvmproof
variable {D R : Nat → Prop} {g M' : Nat → UInt8} {κ : Nat → Ans} {code : List UInt32} {base : Nat} {x : A × List KEv} {v : UInt64} {y : (A × List KEv) × UInt64}

/-- The words that all who collect use: how many do, how often it was more than one; when the last one began, and the five of the statistics: how long they took, how many there were. -/
def Shd (y : Nat) : Prop := (0x10000EE0 ≤ y ∧ y < 0x10000EF0) ∨ (0x1000FF00 ≤ y ∧ y < 0x1000FF30)
/-- When the last one began: a tagged number, as all of them store it. -/
def Tmw (M : Nat → UInt8) : Prop := ∃ t : UInt64, read64 M 0x1000FF00 = t <<< (1 : Nat).toUInt64
/-- The count goes from `M` to `M'` as the mark goes from `μ` to `μ'`. -/
structure Cnt (μ : UInt64) (M : Nat → UInt8) (μ' : UInt64) (M' : Nat → UInt8) : Prop where
  c : read64 M' 0x10000EE0 + μ = read64 M 0x10000EE0 + μ'
  t : Tmw M → Tmw M'
theorem Cnt.same {μ : UInt64} {M M' : Nat → UInt8} (h : ∀ y, Shd y → M' y = M y) : Cnt μ M μ M' where
  c := by rw [Gcr.rd_bytes (by decide) fun y hy => h y (.inl (by unfold Gcr.Bw at hy; have : (0x10000EE0 : UInt64).toNat = 0x10000EE0 := rfl; omega))]
  t := fun ⟨t, e⟩ => ⟨t, (Gcr.rd_bytes (by decide) fun y hy => h y (.inr (by unfold Gcr.Bw at hy; have : (0x1000FF00 : UInt64).toNat = 0x1000FF00 := rfl; omega))).trans e⟩

/-- **A thread's own piece.**  `U`: it is somewhere in it, `μ` being its mark and `v` what its last LDAXR found; `F`: it is at the end, and `e` is its mark there.  Its steps lead on, and leave what is in `D` or `R`, but for `Shd`; the count changes with the mark; and it is where it was when others have written into `D`. -/
structure Own1 (D R : Nat → Prop) (κ : Nat → Ans) (code : List UInt32) (base : Nat) (U : UInt64 → A × List KEv → UInt64 → Prop) (F : A × List KEv → Prop) (e : UInt64) : Prop where
  own : ∀ {μ x v y}, U μ x v → OwnX κ code base (x, v) y → (F x ∧ μ = e) ∨ ∃ μ', U μ' y.1 y.2 ∧ (∀ b, D b ∨ R b → ¬ Shd b → y.1.1.mem b = x.1.mem b) ∧ Cnt μ x.1.mem μ' y.1.1.mem
  oth : ∀ {μ x v M'}, U μ x v → (∀ y, ¬ D y → M' y = x.1.mem y) → U μ ({ x.1 with mem := M' }, x.2) v
  goes : ∀ {μ x v}, U μ x v → (F x ∧ μ = e) ∨ ∃ y, OwnX κ code base (x, v) y

/-- `Under`, the number of steps not said; the mark is `μ0` all the way. -/
def Und1 (D R : Nat → Prop) (κ : Nat → Ans) (code : List UInt32) (base : Nat) (Q : A → List KEv → Prop) (μ0 μ : UInt64) (x : A × List KEv) (_ : UInt64) : Prop := μ = μ0 ∧ ∃ k, Under D R κ code base Q k x
theorem own1_under {Q : A → List KEv → Prop} {μ0 : UInt64} (hR : ∃ y, R y) (hS : ∀ y, Shd y → D y) : Own1 D R κ code base (Und1 D R κ code base Q μ0) (Done D Q) μ0 where
  own := fun ⟨e, _, h⟩ o => (h.own hR o).imp (fun d => ⟨d, e⟩) fun ⟨⟨n, _, h⟩, _, k⟩ => ⟨_, ⟨e, n, h⟩, fun b hb _ => k b hb, .same fun y hy => k y (.inl (hS y hy))⟩
  oth := fun ⟨e, _, h⟩ a => ⟨e, _, h.oth a⟩
  goes := fun ⟨e, _, h⟩ => (h.goes hR _).imp_left fun d => ⟨d, e⟩

/-- It may be allowed to load what others write. -/
theorem Gcr.RchK.tt {F : Prop} {Q : A → List KEv → Prop} {m : A} {l : List KEv} (h : @Gcr.RchK ⟨D, R, F⟩ κ code base m l Q) : @Gcr.RchK ⟨D, R, True⟩ κ code base m l Q := by
  obtain ⟨k, h⟩ := h; exact ⟨k, h.to⟩
/-- `RchK`, after others have written. -/
theorem rchk_under {Q : A → List KEv → Prop} {m : A} {l L : List KEv} (h : @Gcr.RchK ⟨D, R, True⟩ κ code base m l Q) (e : LogO D l L) (g : Nat → UInt8) : ∃ k, Under D R κ code base Q k (m.lay D g, L) := by
  obtain ⟨k, h⟩ := h
  exact ⟨k, m, l, g, h.to, e, rfl⟩

section
variable {ι : Type} {P : ι → UInt64 → A → List KEv → Prop} {Q : A → List KEv → Prop} {mk : Option ι → UInt64}

/-- What holds at a place, `v` being what the last LDAXR found; `none` is the end. -/
def pl (P : ι → UInt64 → A → List KEv → Prop) (Q : A → List KEv → Prop) : Option ι → UInt64 → A → List KEv → Prop
  | some j, v => P j v
  | none, _ => Q
/-- **One step, whatever is in `D`**, and from there a run to a place or to the end. -/
def Stp (D R : Nat → Prop) (κ : Nat → Ans) (code : List UInt32) (base : Nat) (P : ι → UInt64 → A → List KEv → Prop) (Q : A → List KEv → Prop) (mk : Option ι → UInt64) (μ v : UInt64) (m : A) (l : List KEv) : Prop :=
  ∀ (L : List KEv) (g : Nat → UInt8), (∃ y, OwnX κ code base ((m.lay D g, L), v) y) ∧ ∀ y, OwnX κ code base ((m.lay D g, L), v) y →
    ∃ o m' g', y.1 = (m'.lay D g', L) ∧ @Gcr.RchK ⟨D, R, True⟩ κ code base m' l (pl P Q o y.2) ∧ (∀ b, D b ∨ R b → ¬ Shd b → y.1.1.mem b = lay D g m.mem b) ∧ Cnt μ (lay D g m.mem) (mk o) y.1.1.mem
/-- **The way**: such a step at each place. -/
def Flow (D R : Nat → Prop) (κ : Nat → Ans) (code : List UInt32) (base : Nat) (P : ι → UInt64 → A → List KEv → Prop) (Q : A → List KEv → Prop) (mk : Option ι → UInt64) : Prop :=
  ∀ j v m l, P j v m l → Stp D R κ code base P Q mk (mk (some j)) v m l
def UndF (D R : Nat → Prop) (κ : Nat → Ans) (code : List UInt32) (base : Nat) (P : ι → UInt64 → A → List KEv → Prop) (Q : A → List KEv → Prop) (mk : Option ι → UInt64) (μ : UInt64) (x : A × List KEv) (v : UInt64) : Prop :=
  ∃ o k, mk o = μ ∧ Under D R κ code base (pl P Q o v) k x

theorem Flow.own1 (hR : ∃ y, R y) (hS : ∀ y, Shd y → D y) (W : Flow D R κ code base P Q mk) : Own1 D R κ code base (UndF D R κ code base P Q mk) (Done D Q) (mk none) where
  own := by
    intro μ x v y ⟨o, k, e, h⟩ s
    rcases h.own hR s with d | ⟨⟨n, _, h⟩, ev, q⟩
    · cases o with
      | none => exact .inl ⟨d, e.symm⟩
      | some j =>
        obtain ⟨m, l, g, h1, h2, h3⟩ := d
        obtain ⟨x1, L⟩ := x
        obtain rfl : x1 = m.lay D g := h3
        obtain ⟨o', m', g', e1, w, kp, c⟩ := (W _ _ _ _ h1 L g).2 y s
        obtain ⟨k', u⟩ := rchk_under w h2 g'
        refine .inr ⟨mk o', ⟨o', k', rfl, by rw [e1]; exact u⟩, kp, ?_⟩
        subst e; exact c
    · exact .inr ⟨μ, ⟨o, n, e, by rw [ev]; exact h⟩, fun b hb _ => q b hb, .same fun y hy => q y (.inl (hS y hy))⟩
  oth := fun ⟨o, _, e, h⟩ a => ⟨o, _, e, h.oth a⟩
  goes := by
    intro μ x v ⟨o, k, e, h⟩
    rcases h.goes hR v with d | q
    · cases o with
      | none => exact .inl ⟨d, e.symm⟩
      | some j =>
        obtain ⟨m, l, g, h1, h2, h3⟩ := d
        obtain ⟨x1, L⟩ := x
        obtain rfl : x1 = m.lay D g := h3
        exact .inr (W _ _ _ _ h1 L g).1
    · exact .inr q

/-! ## Ways put together -/
section
variable {ι' α : Type} {P' : ι' → UInt64 → A → List KEv → Prop} {Q' : A → List KEv → Prop} {mk' : Option ι' → UInt64} {m : A} {l : List KEv} {μ : UInt64}
/-- To other places: each of the old ones leads to one of them. -/
theorem Stp.mono {F : Prop} (h : Stp D R κ code base P Q mk μ v m l) (f : ∀ o, ∃ o', mk' o' = mk o ∧ ∀ v m l, pl P Q o v m l → @Gcr.RchK ⟨D, R, F⟩ κ code base m l (pl P' Q' o' v)) : Stp D R κ code base P' Q' mk' μ v m l := fun L g => by
  obtain ⟨a, b⟩ := h L g
  refine ⟨a, fun y s => ?_⟩
  obtain ⟨o, m', g', e, w, kp, c⟩ := b y s
  obtain ⟨o', e', q⟩ := f o
  exact ⟨o', m', g', e, letI : Gcr.Oth := ⟨D, R, True⟩; w.bind fun m l h => (q _ m l h).tt, kp, by rw [e']; exact c⟩
/-- **A way for each `a`** is a way for some `a`. -/
theorem Flow.ex {P : α → ι → UInt64 → A → List KEv → Prop} {Q : α → A → List KEv → Prop} (h : ∀ a, Flow D R κ code base (P a) (Q a) mk) : Flow D R κ code base (fun j v m l => ∃ a, P a j v m l) (fun m l => ∃ a, Q a m l) mk := fun j v m l ⟨a, p⟩ =>
  (h a j v m l p).mono (F := True) fun o => ⟨o, rfl, fun v m l q => by
    refine ⟨0, .done ?_⟩
    cases o with
    | none => exact ⟨a, q⟩
    | some j => exact ⟨a, q⟩⟩
/-- The places of two ways, and the marks. -/
def plS (P : ι → UInt64 → A → List KEv → Prop) (P' : ι' → UInt64 → A → List KEv → Prop) : ι ⊕ ι' → UInt64 → A → List KEv → Prop
  | .inl j => P j
  | .inr j => P' j
def mkS (mk : Option ι → UInt64) (mk' : Option ι' → UInt64) : Option (ι ⊕ ι') → UInt64
  | some (.inl j) => mk (some j)
  | some (.inr j) => mk' (some j)
  | none => mk' none
/-- **One way after the other**: from the end of the first a run leads to the place `j` of the second. -/
theorem Flow.seq {F : Prop} (h : Flow D R κ code base P Q mk) (h' : Flow D R κ code base P' Q' mk') (j : ι') (e : mk' (some j) = mk none) (c : ∀ v m l, Q m l → @Gcr.RchK ⟨D, R, F⟩ κ code base m l (P' j v)) :
    Flow D R κ code base (plS P P') Q' (mkS mk mk') := fun i v m l p => by
  cases i with
  | inl i =>
    exact (h i v m l p).mono (F := F) fun o => by
      cases o with
      | some o => exact ⟨some (.inl o), rfl, fun v m l q => ⟨0, .done q⟩⟩
      | none => exact ⟨some (.inr j), e, fun v m l q => c v m l q⟩
  | inr i =>
    exact (h' i v m l p).mono (F := True) fun o => by
      cases o with
      | some o => exact ⟨some (.inr o), rfl, fun v m l q => ⟨0, .done q⟩⟩
      | none => exact ⟨none, rfl, fun v m l q => ⟨0, .done q⟩⟩
end

/-! ## The three steps -/
variable {m : A} {l : List KEv} {μ : UInt64}

/-- A store into `D`. -/
theorem lay_wr {M : Nat → UInt8} {a u : UInt64} (l : a.toNat + 8 ≤ 2 ^ 64) (d : ∀ y, Gcr.Bw a y → D y) : lay D (write64 (lay D g M) a u) M = write64 (lay D g M) a u := by
  funext y
  by_cases h : D y
  · exact lay_in h
  · rw [lay_out h, Gcr.wr_out l fun b => h (d y b), lay_out h]

/-- **A LDAXR**: what it finds may be anything. -/
theorem Stp.ldx {F : Prop} {t n : Nat} {o : Option ι} (i : insAt code base m = some (.ldaxr t n)) (w : ∀ u, @Gcr.RchK ⟨D, R, F⟩ κ code base (m.wn t u) l (pl P Q o u)) (e : mk o = μ) : Stp D R κ code base P Q mk μ v m l := fun L g => by
  have i' : insAt code base (m.lay D g) = some (.ldaxr t n) := i
  refine ⟨⟨_, .load i'⟩, fun y s => ?_⟩
  obtain rfl := s.ldx i'
  refine ⟨o, m.wn t (read64 (lay D g m.mem) (m.rs n)), g, by rw [← wn_lay]; rfl, (w _).tt, fun b _ _ => ?_, ?_⟩
  · dsimp only; rw [exec_mem rfl]; rfl
  · rw [e]; exact .same fun y _ => by dsimp only; rw [exec_mem rfl]; rfl

/-- **A STLXR** to a word of `Shd`: it stores, nobody having written there since the LDAXR; or it fails. -/
theorem Stp.stx {F F' : Prop} {s t n : Nat} {o o' : Option ι} {a : UInt64} (i : insAt code base m = some (.stlxr s t n)) (ea : m.rs n = a) (la : a.toNat + 8 ≤ 2 ^ 64) (hs : ∀ y, Gcr.Bw a y → Shd y) (hS : ∀ y, Shd y → D y)
    (w : @Gcr.RchK ⟨D, R, F⟩ κ code base (m.wn s 0) l (pl P Q o v)) (w' : @Gcr.RchK ⟨D, R, F'⟩ κ code base (m.wn s 1) l (pl P Q o' v)) (e : mk o' = μ)
    (c : ∀ M : Nat → UInt8, read64 M a = v → Cnt μ M (mk o) (write64 M a (m.rz t))) : Stp D R κ code base P Q mk μ v m l := fun L g => by
  have i' : insAt code base (m.lay D g) = some (.stlxr s t n) := i
  refine ⟨⟨_, .fail i'⟩, fun y st => ?_⟩
  rcases st.stx i' with ⟨rfl, f⟩ | rfl
  · have ex : exec (.stlxr s t n) (m.lay D g) = (m.wn s 0).lay D (write64 (lay D g m.mem) a (m.rz t)) := by
      have q : m.lay D (write64 (lay D g m.mem) a (m.rz t)) = { m with mem := write64 (lay D g m.mem) a (m.rz t) } := by unfold A.lay; rw [lay_wr la fun y hy => hS y (hs y hy)]
      rw [← wn_lay, q, ← ea]; rfl
    have em : (exec (.stlxr s t n) (m.lay D g)).mem = write64 (lay D g m.mem) a (m.rz t) := by
      rw [ex]; show lay D _ (m.wn s 0).mem = _; rw [A.wn_mem, lay_wr la fun y hy => hS y (hs y hy)]
    refine ⟨o, m.wn s 0, _, by dsimp only; rw [ex], w.tt, fun b _ nb => ?_, ?_⟩
    · dsimp only; rw [em]; exact Gcr.wr_out la fun q => nb (hs b q)
    · dsimp only; rw [em]; exact c _ (by rw [← ea]; exact f)
  · have em : ((m.lay D g).stfail s).mem = lay D g m.mem := A.wn_mem
    refine ⟨o', m.wn s 1, g, by rw [← wn_lay]; rfl, w'.tt, fun b _ _ => by dsimp only; rw [em], ?_⟩
    rw [e]; exact .same fun y _ => by dsimp only; rw [em]

/-- **A store** to a word of `Shd`. -/
theorem Stp.str {F : Prop} {t n off : Nat} {o : Option ι} {a : UInt64} (i : insAt code base m = some (.str t n off)) (ea : m.rs n + UInt64.ofNat off = a) (la : a.toNat + 8 ≤ 2 ^ 64) (hs : ∀ y, Gcr.Bw a y → Shd y) (hS : ∀ y, Shd y → D y)
    (w : @Gcr.RchK ⟨D, R, F⟩ κ code base m.on l (pl P Q o v)) (c : ∀ M : Nat → UInt8, Cnt μ M (mk o) (write64 M a (m.rz t))) : Stp D R κ code base P Q mk μ v m l := fun L g => by
  have i' : insAt code base (m.lay D g) = some (.str t n off) := i
  refine ⟨⟨_, .other (stepK_m (mstep_ins i')) fun j h => by rw [show insAt code base (m.lay D g) = some (.str t n off) from i] at h; cases h; rfl⟩, fun y st => ?_⟩
  obtain rfl := st.ins i' rfl
  have ex : exec (.str t n off) (m.lay D g) = m.on.lay D (write64 (lay D g m.mem) a (m.rz t)) := by
    unfold A.lay; rw [show m.on.mem = m.mem from rfl, lay_wr la fun y hy => hS y (hs y hy), ← ea]; rfl
  have em : (exec (.str t n off) (m.lay D g)).mem = write64 (lay D g m.mem) a (m.rz t) := by rw [← ea]; rfl
  refine ⟨o, m.on, _, by dsimp only; rw [ex], w.tt, fun b _ nb => ?_, ?_⟩
  · dsimp only; rw [em]; exact Gcr.wr_out la fun q => nb (hs b q)
  · dsimp only; rw [em]; exact c _
end

/-! ## What such a step does to the count -/
theorem Cnt.up {M : Nat → UInt8} {v u : UInt64} (h : read64 M 0x10000EE0 = v) (e : u = v + 1) : Cnt 0 M 1 (write64 M 0x10000EE0 u) where
  c := by rw [read64_write64, h, e]; exact UInt64.add_zero _
  t := fun ⟨t, q⟩ => ⟨t, (Gcr.rd_apart (by decide) (by decide) (by unfold Gcr.Ap; decide)).trans q⟩
theorem Cnt.down {M : Nat → UInt8} {v u : UInt64} (h : read64 M 0x10000EE0 = v) (e : u = v + 18446744073709551615) : Cnt 1 M 0 (write64 M 0x10000EE0 u) where
  c := by rw [read64_write64, h, e, UInt64.add_assoc]; rfl
  t := fun ⟨t, q⟩ => ⟨t, (Gcr.rd_apart (by decide) (by decide) (by unfold Gcr.Ap; decide)).trans q⟩
theorem Cnt.wit {M : Nat → UInt8} {μ u : UInt64} : Cnt μ M μ (write64 M 0x10000EE8 u) where
  c := by rw [Gcr.rd_apart (by decide) (by decide) (by unfold Gcr.Ap; decide)]
  t := fun ⟨t, q⟩ => ⟨t, (Gcr.rd_apart (by decide) (by decide) (by unfold Gcr.Ap; decide)).trans q⟩
theorem Cnt.time {M : Nat → UInt8} {μ u t : UInt64} (e : u = t <<< (1 : Nat).toUInt64) : Cnt μ M μ (write64 M 0x1000FF00 u) where
  c := by rw [Gcr.rd_apart (by decide) (by decide) (by unfold Gcr.Ap; decide)]
  t := fun _ => ⟨t, (read64_write64 _ _ _).trans e⟩

/-! ## The count is the sum of the marks -/
/-- The sum of the first `n` marks. -/
def msum (μ : Nat → UInt64) : Nat → UInt64
  | 0 => 0
  | n + 1 => msum μ n + μ n
theorem msum_put {μ : Nat → UInt64} {j : Nat} {u : UInt64} : ∀ n, msum (fun i => if i = j then u else μ i) n = if j < n then msum μ n - μ j + u else msum μ n
  | 0 => rfl
  | n + 1 => by
    unfold msum; rw [msum_put n]
    by_cases h : j < n
    · rw [if_pos h, if_neg (show ¬ n = j by omega), if_pos (show j < n + 1 by omega)]
      simp only [UInt64.sub_eq_add_neg]; ac_rfl
    · rw [if_neg h]
      by_cases e : n = j
      · subst e; rw [if_pos rfl, if_pos (Nat.lt_succ_self _), UInt64.add_sub_cancel]
      · rw [if_neg e, if_neg (show ¬ j < n + 1 by omega)]
theorem msum_one {μ : Nat → UInt64} {i : Nat} : ∀ n, (∀ j, j < n → j ≠ i → μ j = 0) → msum μ n = if i < n then μ i else 0
  | 0, _ => rfl
  | n + 1, h => by
    unfold msum; rw [msum_one n fun j hj => h j (by omega)]
    by_cases e : n = i
    · subst e; rw [if_neg (Nat.lt_irrefl _), if_pos (Nat.lt_succ_self _), UInt64.zero_add]
    · rw [h n (Nat.lt_succ_self _) e, UInt64.add_zero]
      by_cases c : i < n
      · rw [if_pos c, if_pos (show i < n + 1 by omega)]
      · rw [if_neg c, if_neg (show ¬ i < n + 1 by omega)]

/-- **The count is how many have counted themselves**: `μ j` is thread `j`'s mark. -/
structure Tally (μ : Nat → UInt64) (M : Nat → UInt8) : Prop where
  c : read64 M 0x10000EE0 = msum μ 16
  t : Tmw M
/-- It stays so, if each thread's steps change count and mark by the same. -/
theorem Tally.step {μ : Nat → UInt64} {M M' : Nat → UInt8} {j : Nat} {u : UInt64} (h : Tally μ M) (hj : j < 16) (c : Cnt (μ j) M u M') : Tally (fun i => if i = j then u else μ i) M' where
  c := by
    rw [msum_put, if_pos hj, ← h.c, ← UInt64.add_sub_cancel (a := read64 M' 0x10000EE0) (b := μ j), c.c]
    simp only [UInt64.sub_eq_add_neg]; ac_rfl
  t := c.t h.t
/-- **Only thread `i` has counted itself**: the count is 1. -/
theorem Tally.one {μ : Nat → UInt64} {M : Nat → UInt8} {i : Nat} (h : Tally μ M) (hi : i < 16) (h1 : μ i = 1) (h0 : ∀ j, j < 16 → j ≠ i → μ j = 0) : read64 M 0x10000EE0 = 1 := by
  rw [h.c, msum_one 16 h0, if_pos hi, h1]
end A64proof
