import A64proof.CollStop
import A64proof.Proofs.Retry
import A64proof.Proofs.CollStop

/-!
# From the call to the flag

What the collecting thread does by itself before it takes the flag, with others running beside it.

* `way_a`: words 1278 to 1305.  The registers go to the frame; it is looked whether there are threads.  Then comes the look at the flag, which is `ComeAll.lean`'s, and ends at word 1374.
* `way_b1`: words 1374 to 1447, up to where the count of those who collect goes up, a LDAXR and a STLXR.
* `way_c1`, `way_c2`, `way_c3`: from there to word 1492, where `Take.lean` begins: the clock, the space's block, the thread table.
* `way_loop`: all of it from word 1374 on, the pair included: a `Loop`.

`Rcx.i2` has the words that it uses on the second way: four that it writes, seven that it only reads.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- Where a run in `entBT` stops: at each LDAXR and STLXR, and at the end. -/
def stB : List Nat := [8, 10, 16, 18, 40]
goes_def wE := Cs.goes entBT stB 8 Cs.init []
goes_def wB := Cs.goes entBT stB 9 Cs.init []
goes_def wA := Cs.goes entBT stB 0 Cs.init []
goes_def wC := Cs.goes entBT stB 10 Cs.init [true, true]
touch_def wET := Cs.goesT entBT stB 8 Cs.init []
touch_def wEW := Cs.runW entBT stB 2000 8 Cs.init []
touch_def wBT := Cs.goesT entBT stB 9 Cs.init []
touch_def wAT := Cs.goesT entBT stB 0 Cs.init []
touch_def wCT := Cs.goesT entBT stB 10 Cs.init [true, true]
touch_def wBW := Cs.runW entBT stB 2000 9 Cs.init []
touch_def wAW := Cs.runW entBT stB 2000 0 Cs.init []
touch_def wCW := Cs.runW entBT stB 2000 10 Cs.init [true, true]

theorem RtAx.lies {code : List UInt32} {base A : Nat} {W : List UInt32} {T : List I} (h : RtAx code base A W T) : Lies code base A T := by
  have hl : T.length ≤ W.length := by
    refine Nat.le_of_not_lt fun q => ?_
    obtain ⟨w, hw, -⟩ := decAll_get h.dec (List.getElem?_eq_getElem q)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp hw).1
  refine ⟨by have := h.top; omega, fun j i hi _ => ?_⟩
  obtain ⟨w, hw, hd⟩ := decAll_get h.dec hi
  have hj : j < W.length := (List.getElem?_eq_some_iff.mp hw).1
  have := h.ge; have := h.al
  unfold fetch
  rw [ite_eq_left ⟨by omega, by omega⟩, show (A + 4 * j - base) / 4 = (A - base) / 4 + j by omega, h.at_ j hj, hw, Option.bind_some]
  exact hd

section
variable {C : Rcx} {κ : Nat → Ans} {M : Nat → UInt8} {m : A64proof.A} {l : List KEv} {R : Nat → UInt64} {t : UInt64}

/-- **The registers go to the frame.** -/
theorem way_a [o : Oth] (hl : C.Loc) (hc : C.EntC) (hp : m.pc = UInt64.ofNat (C.A + 4 * 1278)) (hs : m.sp = UInt64.ofNat C.sp + 304) (fx : (m.tp, m.q) = C.z)
    (da : read64 m.mem 0x10000DA8 = C.da) (n0 : C.da ≠ 0) (ar : read64 m.mem (C.xa 3) ≠ 0) (l3 : (C.xa 3).toNat + 8 ≤ 2 ^ 64) (a3 : ∀ i, i < 28 → Ap (C.xa 3) (C.ea i))
    (od : Ow C.ea 28) (o1 : ∀ j : Nat, j < 8 → ¬ Oth.D ((0x10000DA8 : UInt64) + j.toUInt64).toNat) (o2 : ∀ j : Nat, j < 8 → ¬ Oth.D (C.xa 3 + j.toUInt64).toNat) (u : Unr (· < 28) C.ea) :
    Rch C.code C.base (fun m' => (m'.pc = UInt64.ofNat (C.A + 4 * 1306) ∧ (m'.tp, m'.q) = C.z ∧ m'.sp = UInt64.ofNat C.sp + 64 ∧ m'.reg 9 = C.da + 0x13000 ∧ ∀ i, i < 31 → i ≠ 9 → i ≠ 16 → m'.reg i = m.reg i) ∧
      Em C m.mem (fun i => if i < 28 then m.rs (frO.getD i 0) else read64 m.mem (C.ea i)) m'.mem) m := by
  have H : Pt (C.A + 4 * 1278) C.z 0 m.mem m.rs m := ⟨hp, fun _ _ => rfl, rfl, fx⟩
  have e31 : m.rs 31 = UInt64.ofNat C.sp + 304 := hs
  have hn : ∀ q ∈ frL, q.1 < 28 ∧ q.2.1.w (Vl.at (C.A + 4 * 1278) C.z m.mem m.rs) = C.ea q.1 := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi : i < 28 := List.mem_range.mp (List.mem_reverse.mp hi)
    refine ⟨hi, ?_⟩
    have fk : ∀ i, i < 28 → 304 + (18446744073709551376 + UInt64.ofNat (if i < 18 then 8 * i else 8 * i + 8)) = UInt64.ofNat (if i < 18 then 64 + 8 * i else 72 + 8 * i) := by decide
    show m.rs 31 + (18446744073709551376 + UInt64.ofNat (if i < 18 then 8 * i else 8 * i + 8)) = C.ea i
    rw [e31, UInt64.add_assoc, fk i hi, ea_fr hi]
  have h1 := Em.start.nest hl (ρ := Vl.at (C.A + 4 * 1278) C.z m.mem m.rs) rfl frL fun q hq => ⟨Nat.lt_trans (hn q hq).1 (by decide), (hn q hq).2⟩
  refine (segQ eA eAT hc.a rfl rfl rfl init_ok H nofun (od.at_ (frL.map fun q => (q.2.1, q.1)) (by decide) fun p hp => by obtain ⟨q, h, rfl⟩ := List.mem_map.mp hp; exact hn q h) (u.nest (S := (· < 28)) frL hn)).trans fun m1 h => ?_
  have he : Em C m.mem (fun i => if i < 28 then m.rs (frO.getD i 0) else read64 m.mem (C.ea i)) m1.mem := by
    rw [h.mem]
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
  have H1 := Pt.me h
  have fr : ∀ {a : UInt64}, a.toNat + 8 ≤ 2 ^ 64 → (∀ i, i < 28 → Ap a (C.ea i)) → read64 m1.mem a = read64 m.mem a := fun la ha => rd_bytes la fun y hy => by
    by_cases q : ∃ i, i < 40 ∧ Bw (C.ea i) y
    · obtain ⟨i, hi, b⟩ := q
      have i28 : ¬ i < 28 := fun c => (ha i c).not hy b
      exact word_eq (hl.tp i (by omega)) (by rw [he.v i (by omega), ite_eq_right i28]) b
    · exact he.fr y fun i hi b => q ⟨i, hi, b⟩
  have r40 := (fr (a := 0x10000DA8) (by decide) fun i hi => hl.apn (i := 40) (by decide) (by omega) (by omega)).trans da
  have e40 : (Ex.ld (.mem 0) (.k 0x10000DA8) 8).w (Vl.at (C.A + 4 * 1278) C.z m1.mem (fun i => (Cs.init.gs i).w (Vl.at (C.A + 4 * 1278) C.z m.mem m.rs))) = C.da := (readZ_8 _ _).trans r40
  have e3 : ∀ {R : Nat → UInt64}, (Ex.add (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0x13050)).w (Vl.at (C.A + 4 * 1278) C.z m1.mem R) = C.xa 3 := by
    intro R; show readZ m1.mem 0x10000DA8 8 + 0x13050 = _; rw [readZ_8, r40]; rfl
  have w3 : ∀ {R : Nat → UInt64}, (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0x13050)) 8).w (Vl.at (C.A + 4 * 1278) C.z m1.mem R) = read64 m.mem (C.xa 3) := by
    intro R; show readZ m1.mem (Ex.w _ _) 8 = _; rw [e3, readZ_8]; exact fr l3 a3
  refine (segQ eAt eAtT hc.a rfl rfl rfl init_ok H1 (al_mem (q_e (v := 0) false ((readZ_8 _ _).trans r40) rfl (dF n0)) (al_mem (q_e (v := 0) false w3 rfl (dF ar)) nofun))
    (off_w (a := 0x10000DA8) rfl o1 (off_w (a := C.xa 3) e3 o2 off_nil)) off_nil).mono fun m2 h2 => ⟨⟨h2.pc.trans (by rw [Nat.add_assoc]), h2.fx, ?_, ?_, fun i hi h9 h16 => ?_⟩, by rw [h2.mem]; exact he⟩
  · refine (h2.reg 31 (by decide)).trans ?_
    show m.rs 31 + 18446744073709551376 = _
    rw [e31, UInt64.add_assoc]; rfl
  · have q := h2.reg 9 (by decide)
    refine (show m2.reg 9 = m2.rs 9 from rfl).trans (q.trans ?_)
    show readZ m1.mem 0x10000DA8 8 + 0x13000 = _
    rw [readZ_8, r40]
  · have rs : ∀ {m : A64proof.A}, m.rs i = m.reg i := by intro m; unfold A64proof.A.rs; rw [ite_eq_right (by omega)]
    have q := h2.reg i (by omega)
    rw [← rs (m := m2), ← rs (m := m), q]
    have : i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## From the look at the flag to where it is taken -/

/-- The words of the second way: 0 to 3 are written (its own word in the frame, that the thread collects, how many do, when it began), the others only read (is a test on; are there regions; the thread table; the CPU's block, its number, its region; are there threads). -/
def Rcx.i2 (C : Rcx) : Nat → UInt64
  | 0 => C.ea 28 | 1 => C.ea 29 | 2 => 0x10000EE0 | 3 => 0x1000FF00 | 4 => 0x10000EF0 | 5 => 0x10000FF8 | 6 => 0x10000DA8 | i => C.xa (i - 7)
/-- They are apart, and none of them is the others' to write; none that is written do they read. -/
structure Rcx.I2 [_root_.A64proof.Gcr.Oth] (C : Rcx) : Prop where
  ln : ∀ i, i < 11 → (C.i2 i).toNat + 8 ≤ 2 ^ 64
  ap : ∀ i, i < 11 → ∀ j, j < 4 → i ≠ j → Ap (C.i2 i) (C.i2 j)
  od : Ow C.i2 11
  un : Unr (· < 4) C.i2
/-- What is in those that are only read: no test is on, there are threads, and it is the first one's region. -/
structure Rcx.Now2 (C : Rcx) (M : Nat → UInt8) : Prop where
  sn : read64 M (C.i2 4) = 0
  thr : C.Thr M
  da : read64 M (C.i2 6) = C.da
  n0 : C.da ≠ 0
  ar : read64 M (C.i2 10) ≠ 0
  first : C.rb = 0x10000040
/-- Memory after it: `k` of the four words have been written, in the order 1, 2, 3, 0. -/
def Rcx.m2 (C : Rcx) (t : UInt64) (M : Nat → UInt8) (k : Nat) : Nat → UInt8 :=
  let M1 := if 1 ≤ k then write64 M (C.i2 1) 1 else M
  let M2 := if 2 ≤ k then write64 M1 (C.i2 2) 1 else M1
  let M3 := if 3 ≤ k then write64 M2 (C.i2 3) (t <<< (1 : Nat).toUInt64) else M2
  if 4 ≤ k then write64 M3 (C.i2 0) 0 else M3
/-- The registers that all of it leaves alone, but for SP. -/
def Rcx.Kp (C : Rcx) (R0 R : Nat → UInt64) : Prop := ∀ i ∈ [5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], R i = R0 i

section
variable [_root_.A64proof.Gcr.Oth] {R0 : Nat → UInt64}

theorem Rcx.I2.rd (h : C.I2) {i j : Nat} (hi : i < 11) (hj : j < 4) (n : i ≠ j) (v : UInt64) : read64 (write64 M (C.i2 j) v) (C.i2 i) = read64 M (C.i2 i) := rd_apart (h.ln j (by omega)) (h.ln i hi) (h.ap i hi j hj n)
omit [_root_.A64proof.Gcr.Oth] in
theorem Rcx.m2_ind (C : Rcx) (t : UInt64) (k : Nat) {P : (Nat → UInt8) → Prop} (h0 : P M) (s : ∀ {M j v}, j < 4 → P M → P (write64 M (C.i2 j) v)) : P (C.m2 t M k) := by
  have f : ∀ {c : Prop} [Decidable c] {M : Nat → UInt8} {j : Nat} {v : UInt64}, j < 4 → P M → P (if c then write64 M (C.i2 j) v else M) := fun hj h => by
    split
    · exact s hj h
    · exact h
  show P (if 4 ≤ k then write64 (if 3 ≤ k then write64 (if 2 ≤ k then write64 (if 1 ≤ k then write64 M (C.i2 1) 1 else M) (C.i2 2) 1 else _) (C.i2 3) (t <<< (1 : Nat).toUInt64) else _) (C.i2 0) 0 else _)
  exact f (by decide) (f (by decide) (f (by decide) (f (by decide) h0)))
omit [_root_.A64proof.Gcr.Oth] in
theorem Rcx.m2_2 (C : Rcx) : C.m2 t M 2 = write64 (C.m2 t M 1) (C.i2 2) 1 := by simp [Rcx.m2]
omit [_root_.A64proof.Gcr.Oth] in
theorem Rcx.m2_3 (C : Rcx) : C.m2 t M 3 = write64 (C.m2 t M 2) (C.i2 3) (t <<< (1 : Nat).toUInt64) := by simp [Rcx.m2]
omit [_root_.A64proof.Gcr.Oth] in
theorem Rcx.m2_4 (C : Rcx) : C.m2 t M 4 = write64 (C.m2 t M 3) (C.i2 0) 0 := by simp [Rcx.m2]
/-- What is only read stays. -/
theorem Rcx.I2.keep (h : C.I2) (t : UInt64) (k : Nat) {i : Nat} (h4 : 4 ≤ i) (hi : i < 11) : read64 (C.m2 t M k) (C.i2 i) = read64 M (C.i2 i) :=
  C.m2_ind t k (P := fun N => read64 N (C.i2 i) = read64 M (C.i2 i)) rfl fun hj e => (h.rd hi hj (by omega) _).trans e
theorem Rcx.I2.gate (h : C.I2) (t : UInt64) (k : Nat) : readZ (C.m2 t M k) 0x10000FF8 4 = readZ M 0x10000FF8 4 :=
  C.m2_ind t k (P := fun N => readZ N 0x10000FF8 4 = readZ M 0x10000FF8 4) rfl fun {_ j _} hj e =>
    (readZ_agree fun i hi => wr_out (h.ln j (by omega)) ((h.ap 5 (by decide) j hj (by omega)).not (Bw.of (h.ln 5 (by decide)) (by omega)))).trans e
theorem Rcx.I2.thr (h : C.I2) (q : C.Thr M) (t : UInt64) (k : Nat) : C.Thr (C.m2 t M k) :=
  ⟨by rw [h.gate]; exact q.gate, (h.keep t k (i := 7) (by decide) (by decide)).trans q.v0, (h.keep t k (i := 8) (by decide) (by decide)).trans q.v1, (h.keep t k (i := 9) (by decide) (by decide)).trans q.v2, q.n0⟩

/-- At the LDAXR of the count; at the STLXR, 0 having been found. -/
def Rcx.X2 (C : Rcx) (M : Nat → UInt8) (R0 : Nat → UInt64) (l0 : List KEv) (m : A64proof.A) (l : List KEv) : Prop :=
  l = l0 ∧ ∃ R, Pt (C.A + 4 * 1409) C.z 8 (C.m2 0 M 1) R m ∧ R 10 = 0x10000EE0 ∧ R 31 = UInt64.ofNat C.sp + 64 ∧ C.Kp R0 R
def Rcx.Y2 (C : Rcx) (M : Nat → UInt8) (R0 : Nat → UInt64) (l0 : List KEv) (v : UInt64) (m : A64proof.A) (l : List KEv) : Prop :=
  v = 0 ∧ l = l0 ∧ ∃ R, Pt (C.A + 4 * 1409) C.z 10 (C.m2 0 M 1) R m ∧ R 10 = 0x10000EE0 ∧ R 11 = 1 ∧ R 31 = UInt64.ofNat C.sp + 64 ∧ C.Kp R0 R
/-- **At word 1492**, with the thread table in x9: `Take.lean` begins. -/
def Rcx.Q2 (C : Rcx) (κ : Nat → Ans) (M : Nat → UInt8) (R0 : Nat → UInt64) (l0 : List KEv) (m : A64proof.A) (l : List KEv) : Prop :=
  (∃ N, l = ⟨clkCall false, N⟩ :: l0) ∧ ∃ R, Pt (C.A + 4 * 1492) C.z 0 (C.m2 (κ l0.length).ret M 4) R m ∧ R 9 = C.da + 0x13000 ∧ R 17 = C.rb ∧ R 31 = UInt64.ofNat C.sp ∧ C.Kp R0 R

omit [_root_.A64proof.Gcr.Oth] in
theorem ks2 {s : Cs} {A : Nat} {M : Nat → UInt8} (h : ([5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].all fun i => s.gs i == .x i) = true) (k : C.Kp R0 R) : C.Kp R0 fun i => (s.gs i).w (Vl.at A C.z M R) := fun i hi => by
  have e : s.gs i = .x i := beq_iff_eq.mp (List.all_eq_true.mp h i hi)
  have l : ∀ i ∈ [5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], i < 32 := by decide
  show (s.gs i).w _ = _
  rw [e]; show (if i < 32 then R i else _) = _
  rw [ite_eq_left (l i hi)]; exact k i hi
theorem Rch.of_quiet {D' R' : Nat → Prop} {code : List UInt32} {base : Nat} {k : Nat} {m m' : A64proof.A} {Q : A64proof.A → Prop} (h : Quiet D' R' code base k m m') (hD : ∀ y, Oth.D y → D' y) (hR : ∀ y, Oth.R y → R' y) (q : Q m') : Rch code base Q m := by
  refine ⟨k, m', ?_, q⟩
  induction h with
  | refl => exact .refl _
  | step o n e w _ ih => exact .step (fun p hp i hi x => o p hp i hi (hD _ x)) e (fun y r => w y (hR y r)) (.inr n) (ih q)

theorem stopsB : ∀ j i, entBT[j]? = some i → isEx i = true → stB.contains j = true := by
  have h : ∀ j, j < entBT.length → (entBT[j]?.elim true fun i => !isEx i || stB.contains j) = true := by decide +kernel
  intro j i hi hx
  have := h j (List.getElem?_eq_some_iff.mp hi).1
  rw [hi] at this; simpa [hx] using this

theorem Rcx.I2.off (h : C.I2) {ρ : Vl} (nm : List (Ex × Nat)) {T : List (Ex × Nat)} (hT : T.all (fun p => decide (p.2 ≤ 8) && (Nms.ix nm p.1).isSome) = true) (hn : ∀ p ∈ nm, p.2 < 11 ∧ p.1.w ρ = C.i2 p.2) : OffE _root_.A64proof.Gcr.Oth.D ρ T := h.od.at_ nm hT hn
theorem Rcx.I2.wrt (h : C.I2) {ρ : Vl} {e : Ex} {i : Nat} (hi : i < 4) (he : e.w ρ = C.i2 i) : OffE _root_.A64proof.Gcr.Oth.R ρ [(e, 8)] := off_w he (h.un i hi) off_nil

omit [_root_.A64proof.Gcr.Oth] in
theorem off_w' {D : Nat → Prop} {a b : UInt64} (e : a = b) (h : ∀ j : Nat, j < 8 → ¬ D (b + j.toUInt64).toNat) : Off D [(a, 8)] := by
  subst e; intro p hp i hi; rw [List.mem_singleton.mp hp] at hi ⊢; exact h i hi
/-- Up to the count. -/
theorem way_b1 (h : C.I2) (hc : C.EntC) (H : Pt (C.A + 4 * 1374) C.z 0 M R m) (h31 : R 31 = UInt64.ofNat C.sp + 64) (h25 : R 25 ≠ 0) (k : C.Kp R0 R) :
    RchK κ C.code C.base m l (C.X2 M R0 l) := by
  refine ((segQ eI eIT hc.i rfl rfl rfl init_ok H (al_mem (q_e (v := 0) false rfl rfl (dF h25)) nofun) off_nil).trans fun m1 h1 => ?_).kt.mono fun m' l' ⟨q, e⟩ => ⟨e, q⟩
  have H1 := h1.next (A' := C.A + 4 * 1409) (pc' := 0) (by omega)
  obtain ⟨n, m2, q, H2⟩ := segN (D := _root_.A64proof.Gcr.Oth.D) (K := _root_.A64proof.Gcr.Oth.R) wA wAT hc.b.lies stopsB (by decide) H1 nofun
    (h.off [(.add (.k 268457512) (.x 41), 1)] (by decide) (al1 ⟨by decide, rfl⟩ nofun)) (h.wrt (i := 1) (by decide) rfl)
  refine Rch.of_quiet q (fun _ => id) (fun _ => id) ⟨_, H2, rfl, h31, ks2 (by decide) (ks2 (by decide) k)⟩

/-- **The time is stored.** -/
theorem way_c1 (h : C.I2) (hc : C.EntC) (H : Pt (C.A + 4 * 1450) C.z 0 (C.m2 t M 2) R m) (h9 : R 9 = t) (h31 : R 31 = UInt64.ofNat C.sp + 64) (k : C.Kp R0 R) :
    Rch C.code C.base (fun m' => ∃ R, Pt (C.A + 4 * 1450) C.z 4 (C.m2 t M 3) R m' ∧ R 31 = UInt64.ofNat C.sp + 64 ∧ C.Kp R0 R) m :=
  (segQ eC eCT hc.c rfl rfl rfl init_ok H nofun (off_w (a := C.i2 3) rfl (h.od _ (by decide)) off_nil) (h.wrt (i := 3) (by decide) rfl)).mono fun m1 H1 =>
    ⟨_, H1.of (show write64 (C.m2 t M 2) (C.i2 3) (R 9 <<< (1 : Nat).toUInt64) = _ by rw [h9, C.m2_3]), h31, ks2 (by decide) k⟩
/-- **The space's block.** -/
theorem way_c2 {N : Nat → UInt8} (h : C.I2) (hc : C.EntC) (T : C.Thr N) (H : Pt (C.A + 4 * 1450) C.z 4 N R m) (h31 : R 31 = UInt64.ofNat C.sp + 64) (k : C.Kp R0 R) :
    Rch C.code C.base (fun m' => ∃ R, Pt (C.A + 4 * 1450) C.z 27 N R m' ∧ R 17 = C.rb ∧ R 31 = UInt64.ofNat C.sp + 64 ∧ C.Kp R0 R) m := by
  have w0 : (Ex.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8).w (Vl.at (C.A + 4 * 1450) C.z N R) = C.cb := (readZ_8 _ _).trans T.v0
  have w1 : (Ex.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16)).w (Vl.at (C.A + 4 * 1450) C.z N R) = C.xa 1 := congrArg (· + (16 : UInt64)) w0
  have v1 : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16)) 8).w (Vl.at (C.A + 4 * 1450) C.z N R) = C.cpu := by
    show readZ N (Ex.w _ _) 8 = _; rw [w1, readZ_8]; exact T.v1
  have w2 : (Ex.add (.k 268439304) (.shl (.ld (.mem 0) (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16)) 8) 2)).w (Vl.at (C.A + 4 * 1450) C.z N R) = C.xa 2 := congrArg (fun u : UInt64 => 268439304 + u <<< (2 : Nat).toUInt64) v1
  have w3 : (Ex.ld (.mem 0) (.add (.k 268439304) (.shl (.ld (.mem 0) (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16)) 8) 2)) 8).w (Vl.at (C.A + 4 * 1450) C.z N R) = C.rb := by
    show readZ N (Ex.w _ _) 8 = _; rw [w2, readZ_8]; exact T.v2
  exact (segQ eCt eCtT hc.c rfl rfl rfl init_ok H (al_mem (q_e (v := 0) false rfl rfl (dF T.gate)) (al_mem (q_e (v := 0) false w3 rfl (dF T.n0)) nofun))
    (off_w (a := C.i2 5) (n := 4) rfl (fun j hj => h.od 5 (by decide) j (by omega)) (off_w (a := C.i2 7) rfl (h.od _ (by decide)) (off_w (a := C.i2 8) w1 (h.od _ (by decide)) (off_w (a := C.i2 9) w2 (h.od _ (by decide)) off_nil)))) off_nil).mono fun m1 H1 =>
    ⟨_, H1, w3, h31, ks2 (by decide) k⟩
/-- **Its own word, and the thread table again.** -/
theorem way_c3 (h : C.I2) (hc : C.EntC) (n2 : C.Now2 M) (H : Pt (C.A + 4 * 1450) C.z 27 (C.m2 t M 3) R m) (h17 : R 17 = C.rb) (h31 : R 31 = UInt64.ofNat C.sp + 64) (k : C.Kp R0 R) :
    Rch C.code C.base (fun m' => ∃ R, Pt (C.A + 4 * 1492) C.z 0 (C.m2 t M 4) R m' ∧ R 9 = C.da + 0x13000 ∧ R 17 = C.rb ∧ R 31 = UInt64.ofNat C.sp ∧ C.Kp R0 R) m := by
  have n0 : R 31 + 18446744073709551568 = C.i2 0 := by rw [h31, UInt64.add_assoc]; rfl
  refine (segQ eCs eCsT hc.c rfl rfl rfl init_ok H nofun (off_w n0 (h.od _ (by decide)) off_nil) (h.wrt (i := 0) (by decide) n0)).trans fun m1 H1 => ?_
  have H1 := H1.of (show write64 (C.m2 t M 3) (R 31 + 18446744073709551568) 0 = C.m2 t M 4 by rw [n0, C.m2_4])
  have e31 : R 31 + 18446744073709551552 = UInt64.ofNat C.sp := by rw [h31, UInt64.add_assoc]; exact UInt64.add_zero _
  have r6 := (h.keep (M := M) t 4 (i := 6) (by decide) (by decide)).trans n2.da
  have w0 : ∀ {R : Nat → UInt64}, R 16 = 0x10000DA8 → (Ex.ld (.mem 0) (.x 16) 8).w (Vl.at (C.A + 4 * 1450) C.z (C.m2 t M 4) R) = C.da := fun {R} e => by
    show readZ (C.m2 t M 4) (R 16) 8 = _; rw [e, readZ_8]; exact r6
  have w1 : ∀ {R : Nat → UInt64}, R 16 = 0x10000DA8 → (Ex.add (.ld (.mem 0) (.x 16) 8) (.k 77904)).w (Vl.at (C.A + 4 * 1450) C.z (C.m2 t M 4) R) = C.i2 10 := fun e => congrArg (· + (77904 : UInt64)) (w0 e)
  have w2 : ∀ {R : Nat → UInt64}, R 16 = 0x10000DA8 → (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.x 16) 8) (.k 77904)) 8).w (Vl.at (C.A + 4 * 1450) C.z (C.m2 t M 4) R) = read64 M (C.i2 10) := fun {R} e => by
    show readZ (C.m2 t M 4) (Ex.w _ _) 8 = _; rw [w1 e, readZ_8]; exact h.keep t 4 (by decide) (by decide)
  refine (segQ eEs eEsT hc.c rfl rfl rfl init_ok H1 (al_mem (q_e (v := 0) false (w0 rfl) rfl (dF n2.n0)) (al_mem (q_e (v := 0) false (w2 rfl) rfl (dF n2.ar)) (al_mem (q_e (a := .x 17) (b := .k 0x10000040) (u := R 17) (v := 0x10000040) true rfl rfl (dT (h17.trans n2.first))) nofun)))
    (off_w (a := C.i2 6) rfl (h.od _ (by decide)) (off_w (a := C.i2 10) (w1 rfl) (h.od _ (by decide)) off_nil)) off_nil).mono fun m2 H2 =>
    ⟨_, H2.next (by omega), congrArg (· + (77824 : UInt64)) (w0 rfl), h17, e31, ks2 (by decide) (ks2 (by decide) k)⟩
omit [_root_.A64proof.Gcr.Oth] in
theorem Pt.jump {A k : Nat} {z : Fx} (H : Pt A z k M R m) (j : Nat) : Pt A z j M R { m with pc := UInt64.ofNat (A + 4 * j) } := ⟨rfl, H.reg, H.mem, H.fx⟩
/-- **The count goes up**, as often as it takes. -/
theorem way_loop (h : C.I2) (hc : C.EntC) (n2 : C.Now2 M) (c0 : read64 M (C.i2 2) = 0) :
    Loop _root_.A64proof.Gcr.Oth.D _root_.A64proof.Gcr.Oth.R κ C.code C.base (C.X2 M R0 l0) (C.Y2 M R0 l0) (C.Q2 κ M R0 l0) :=
  have w0 : read64 (C.m2 0 M 1) (C.i2 2) = 0 := by rw [show C.m2 0 M 1 = write64 M (C.i2 1) 1 by simp [Rcx.m2], h.rd (by decide) (by decide) (by decide)]; exact c0
  {
  x := by
    intro m l ⟨e, R, H, h10, h31, k⟩
    subst e
    have w1 : (Ex.add (.ld (.mem 0) (.x 10) 8) (.k 1)).w (Vl.at (C.A + 4 * 1409) C.z (C.m2 0 M 1) R) = 1 := by
      show readZ (C.m2 0 M 1) (R 10) 8 + 1 = 1; rw [h10, readZ_8]; exact (congrArg (· + (1 : UInt64)) w0)
    have w2 : m.rs 10 = C.i2 2 := (H.reg 10 (by decide)).trans h10
    obtain ⟨a, n, m', q, H'⟩ := seg1 (D := _root_.A64proof.Gcr.Oth.D) (K := _root_.A64proof.Gcr.Oth.R) wE wET hc.b.lies stopsB (show entBT[8]? = some (.ldaxr 11 10) from rfl) rfl rfl rfl H nofun off_nil off_nil
    refine ⟨11, 10, a, ?_, (Rch.of_quiet q (fun _ => id) (fun _ => id) ?_).kt.mono fun _ _ ⟨q, e⟩ => ⟨?_, e, q⟩⟩
    · exact off_w' ((H.reg 10 (by decide)).trans h10) (h.od 2 (by decide))
    · exact ⟨_, H', h10, w1, h31, ks2 (by decide) k⟩
    · rw [H.mem, w2]; exact w0
  y := by
    intro v m l ⟨e0, e, R, H, h10, h11, h31, k⟩
    subst e; subst e0
    have x10 : m.rs 10 = C.i2 2 := (H.reg 10 (by decide)).trans h10
    have r4 : (Ex.ld (.mem 0) (.k 268439280) 8).w (Vl.at (C.A + 4 * 1409) C.z (C.m2 0 M 1) R) = 0 := (readZ_8 _ _).trans ((h.keep (M := M) 0 1 (i := 4) (by decide) (by decide)).trans n2.sn)
    obtain ⟨a, n, m', q, H'⟩ := seg1 (D := _root_.A64proof.Gcr.Oth.D) (K := _root_.A64proof.Gcr.Oth.R) wC wCT hc.b.lies stopsB (show entBT[10]? = some (.stlxr 12 11 10) from rfl) rfl rfl rfl H
      (al_mem (q_lt (u := 1) (v := 2) (congrArg UInt64.toNat h11) rfl rfl) (al_mem (c_dj (a := (C.i2 4).toNat) (b := (C.i2 2).toNat) rfl (congrArg UInt64.toNat h10) (h.ln 4 (by decide)) (h.ln 2 (by decide)) (h.ap 4 (by decide) 2 (by decide) (by decide)))
        (al_mem (q_e (v := 0) true r4 rfl rfl) nofun))) (off_w (a := C.i2 4) rfl (h.od _ (by decide)) off_nil) off_nil
    refine ⟨12, 11, 10, a, off_w' x10 (h.od 2 (by decide)), off_w' x10 (h.un 2 (by decide)), ?_, ?_, ?_⟩
    · rw [H.mem, x10]; exact w0
    · refine (Rch.of_quiet q (fun _ => id) (fun _ => id) (Q := fun m => ∃ R, Pt (C.A + 4 * 1449) C.z 0 (C.m2 (κ l.length).ret M 2) R m ∧ R 31 = UInt64.ofNat C.sp + 64 ∧ C.Kp R0 R) ?_).kt.bind fun m1 l1 ⟨⟨R1, H1, a31, k1⟩, el⟩ => ?_
      · exact ⟨_, (H'.next (by omega)).of (by rw [C.m2_2]; show write64 (C.m2 0 M 1) (R 10) (R 11) = _; rw [h10, h11]; rfl), h31, ks2 (by decide) k⟩
      · subst el
        refine (RchK.clk9 (κ := κ) (l := l1) (m := m1) (by rw [H1.pc, on (by have := hc.c.top; omega)]; exact hc.t)).bind fun m2 l2 ⟨e1, e2⟩ => ?_
        subst e1; subst e2
        have H2 := (H1.clk (κ l1.length)).next (A' := C.A + 4 * 1450) (pc' := 0) (by omega)
        have k2 : C.Kp R0 (upd R1 9 (κ l1.length).ret) := fun i hi => by
          have : ∀ i ∈ [5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], i ≠ 9 := by decide
          unfold upd; rw [ite_eq_right (this i hi)]; exact k1 i hi
        exact ((way_c1 h hc H2 (upd_eq ..) a31 k2).trans fun m3 ⟨R3, H3, b31, k3⟩ => (way_c2 h hc (h.thr n2.thr _ _) H3 b31 k3).trans fun m4 ⟨R4, H4, c17, c31, k4⟩ => way_c3 h hc n2 H4 c17 c31 k4).kt.mono fun m5 l5 ⟨x, y⟩ => ⟨⟨m1.mem, y⟩, x⟩
    · have hf := Pk.failed (C := ⟨C.code, C.base, C.A + 4 * 1409, C.z, 0, 0, 0, 0, R⟩) H (q := 12) (by decide)
      have i11 : insAt C.code C.base (m.stfail 12) = some (.cbnzw 12 (-3)) := hc.b.lies.ins (show entBT[11]? = some (.cbnzw 12 (-3)) from rfl) nofun hf.pc
      have z12 : (m.stfail 12).rz 12 = 1 := (hf.reg 12 (by decide))
      have ex : exec (.cbnzw 12 (-3)) (m.stfail 12) = { m.stfail 12 with pc := UInt64.ofNat (C.A + 4 * 1409 + 4 * 8) } := by
        show (if ((m.stfail 12).rz 12).toNat % 2 ^ 32 = 0 then _ else _) = _
        rw [z12, ite_eq_right (by decide), hf.pc, pc_tgt (pc := 11) (u := 8) (off := -3) rfl]
      have tn : Off _root_.A64proof.Gcr.Oth.D (mtouch C.code C.base (m.stfail 12)) := by
        unfold mtouch; rw [show (fetch C.code C.base (m.stfail 12).pc.toNat).bind (fun w => decode w.toNat) = _ from i11]; exact fun _ hp => by cases hp
      have st := (mstep_ins i11).trans (congrArg some ex)
      have P1 : Pt (C.A + 4 * 1409) C.z 8 (C.m2 0 M 1) (fun i => if i = 12 then 1 else R i) { m.stfail 12 with pc := UInt64.ofNat (C.A + 4 * 1409 + 4 * 8) } := Pt.jump hf 8
      generalize { m.stfail 12 with pc := UInt64.ofNat (C.A + 4 * 1409 + 4 * 8) } = m1 at st ex P1
      refine (Rch.one (Q := fun m => ∃ R, Pt (C.A + 4 * 1409) C.z 8 (C.m2 0 M 1) R m ∧ R 10 = 0x10000EE0 ∧ R 31 = UInt64.ofNat C.sp + 64 ∧ C.Kp R0 R) st tn
        ⟨_, P1, h10, h31, fun i hi => ?_⟩ (.inr fun i q => by rw [i11] at q; cases q; rfl) fun y _ => (congrFun (P1.mem.trans hf.mem.symm) y)).kt.mono fun _ _ ⟨q, e⟩ => ⟨e, q⟩
      have : ∀ i ∈ [5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], i ≠ 12 := by decide
      show (if i = 12 then 1 else R i) = _
      rw [ite_eq_right (this i hi)]; exact k i hi }
end
end
end A64proof.Gcr
