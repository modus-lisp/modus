import A64proof.CollStop
import A64proof.Proofs.Retry
import A64proof.Proofs.CollStop

/-!
# From the call to the flag

What the collecting thread does by itself before it takes the flag, with others running beside it.

* `way_a`: words 1278 to 1305.  The registers go to the frame; it is looked whether there are threads.  Then comes the look at the flag, which is `ComeAll.lean`'s, and ends at word 1374.
* `way_b1`: words 1374 to 1416, up to where the count of those who collect goes up, a LDAXR and a STLXR.
* `way_time`, `way_c2`, `way_c3`: from after the count to word 1492, where `Take.lean` begins: the clock, the space's block, the thread table.
* `way_in`: all of it from the count on: a `Flow` (`Retry.lean`) of five places (`Wp`), as others may collect their own heaps at the same time, and count themselves and store the time in the same words.

`Rcx.i2` has the other words that it uses on the second way: two that it writes, seven that it only reads.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- Where a run in `entBT` stops: at each LDAXR and STLXR, and at the end. -/
def stB : List Nat := [8, 10, 16, 18, 40]
goes_def wA := Cs.goes entBT stB 0 Cs.init []
goes_def wB := Cs.goes entBT stB 9 Cs.init []
goes_def wG := Cs.goes entBT stB 12 Cs.init [true, true]
goes_def wH := Cs.goes entBT stB 12 Cs.init [false]
goes_def wI := Cs.goes entBT stB 17 Cs.init []
goes_def wJ := Cs.goes entBT stB 20 Cs.init [true]
goes_def wT := Cs.goes entCT [3] 0 Cs.init []
touch_def wAT := Cs.goesT entBT stB 0 Cs.init []
touch_def wBT := Cs.goesT entBT stB 9 Cs.init []
touch_def wGT := Cs.goesT entBT stB 12 Cs.init [true, true]
touch_def wHT := Cs.goesT entBT stB 12 Cs.init [false]
touch_def wIT := Cs.goesT entBT stB 17 Cs.init []
touch_def wJT := Cs.goesT entBT stB 20 Cs.init [true]
touch_def wTT := Cs.goesT entCT [3] 0 Cs.init []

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

/-- The words of the second way: 0 and 1 are written (its own word in the frame, that the thread collects), the others only read (is a test on; are there regions; the thread table; the CPU's block, its number, its region; are there threads). -/
def Rcx.i2 (C : Rcx) : Nat → UInt64
  | 0 => C.ea 28 | 1 => C.ea 29 | 2 => 0x10000EF0 | 3 => 0x10000FF8 | 4 => 0x10000DA8 | i => C.xa (i - 5)
/-- They are apart, and none of them is the others' to write; none that is written do they read.  The words that all who collect use are the others' to write. -/
structure Rcx.I2 [_root_.A64proof.Gcr.Oth] (C : Rcx) : Prop where
  ln : ∀ i, i < 9 → (C.i2 i).toNat + 8 ≤ 2 ^ 64
  ap : ∀ i, i < 9 → ∀ j, j < 2 → i ≠ j → Ap (C.i2 i) (C.i2 j)
  od : Ow C.i2 9
  un : Unr (· < 2) C.i2
  sh : ∀ y, Shd y → _root_.A64proof.Gcr.Oth.D y
/-- What is in those that are only read: no test is on, and there are threads. -/
structure Rcx.Now1 (C : Rcx) (M : Nat → UInt8) : Prop where
  sn : read64 M (C.i2 2) = 0
  thr : C.Thr M
  da : read64 M (C.i2 4) = C.da
  n0 : C.da ≠ 0
  ar : read64 M (C.i2 8) ≠ 0
/-- And it is the first one's region. -/
structure Rcx.Now2 (C : Rcx) (M : Nat → UInt8) : Prop extends C.Now1 M where
  first : C.rb = 0x10000040
/-- Memory when it has said that it collects; and when its own word in the frame is written too.  What is in the words of `Shd` is not said. -/
def Rcx.mA (C : Rcx) (M : Nat → UInt8) : Nat → UInt8 := write64 M (C.i2 1) 1
def Rcx.mZ (C : Rcx) (M : Nat → UInt8) : Nat → UInt8 := write64 (C.mA M) (C.i2 0) 0
/-- The registers that all of it leaves alone, but for SP. -/
def Rcx.Kp (C : Rcx) (R0 R : Nat → UInt64) : Prop := ∀ i ∈ [5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], R i = R0 i

theorem ks2 {C : Rcx} {M : Nat → UInt8} {R R0 : Nat → UInt64} {s : Cs} {A : Nat} (h : ([5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].all fun i => s.gs i == .x i) = true) (k : C.Kp R0 R) : C.Kp R0 fun i => (s.gs i).w (Vl.at A C.z M R) := fun i hi => by
  have e : s.gs i = .x i := beq_iff_eq.mp (List.all_eq_true.mp h i hi)
  have l : ∀ i ∈ [5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], i < 32 := by decide
  show (s.gs i).w _ = _
  rw [e]; show (if i < 32 then R i else _) = _
  rw [ite_eq_left (l i hi)]; exact k i hi
theorem Rcx.Kp.upd {C : Rcx} {R R0 : Nat → UInt64} (k : C.Kp R0 R) {q : Nat} {u : UInt64} (h : q ∉ [5, 6, 7, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]) : C.Kp R0 (upd R q u) := fun i hi => by
  have n : ¬ i = q := fun e => h (by rw [← e]; exact hi)
  unfold Mvmproof.upd; rw [ite_eq_right n]; exact k i hi

/-! ### A register written, and the way on after a STLXR -/
section
variable {code : List UInt32} {base A pc q : Nat} {T : List I} {z : Fx} {R : Nat → UInt64} {u : UInt64} {off : Int}
/-- `cbnz` on what a STLXR has said: on, or back. -/
theorem Rch.cbnz [_root_.A64proof.Gcr.Oth] (hT : Lies code base A T) (i : T[pc]? = some (.cbnzw q off)) (hq : q < 31) {b : Nat} (ht : tgt pc off = some b) (H : Pt A z pc M R m) (h : R q = 0 ∨ R q = 1) :
    Rch code base (Pt A z (if R q = 0 then pc + 1 else b) M R) m := by
  have i6 : insAt code base m = some (.cbnzw q off) := hT.ins i nofun H.pc
  have r : m.rz q = R q := by have := H.reg q (by omega); unfold _root_.A64proof.A.rs at this; unfold _root_.A64proof.A.rz; rw [ite_eq_right (by omega)] at this ⊢; exact this
  have ex : exec (.cbnzw q off) m = { m with pc := UInt64.ofNat (A + 4 * (if R q = 0 then pc + 1 else b)) } := by
    show (if (m.rz q).toNat % 2 ^ 32 = 0 then _ else _) = _
    rw [r]
    rcases h with h | h <;> rw [h]
    · rw [ite_eq_left (by decide), ite_eq_left rfl, ← pc_next (A := A) pc, ← H.pc]
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), H.pc, pc_tgt ht]
  have tn : Off _root_.A64proof.Gcr.Oth.D (mtouch code base m) := by
    unfold mtouch; rw [show (fetch code base m.pc.toNat).bind (fun w => decode w.toNat) = _ from i6]; exact fun _ hp => by cases hp
  exact Rch.one ((mstep_ins i6).trans (congrArg some ex)) tn ⟨rfl, H.reg, H.mem, H.fx⟩ (.inr fun i q => by rw [i6] at q; cases q; rfl) fun y _ => rfl
end

section
variable [_root_.A64proof.Gcr.Oth] {R0 : Nat → UInt64}

theorem Rcx.I2.rd (h : C.I2) {i j : Nat} (hi : i < 9) (hj : j < 2) (n : i ≠ j) (v : UInt64) : read64 (write64 M (C.i2 j) v) (C.i2 i) = read64 M (C.i2 i) := rd_apart (h.ln j (by omega)) (h.ln i hi) (h.ap i hi j hj n)
/-- What is only read stays. -/
theorem Rcx.I2.now1 (h : C.I2) (n : C.Now1 M) {j : Nat} (hj : j < 2) (v : UInt64) : C.Now1 (write64 M (C.i2 j) v) := by
  have k : ∀ {i : Nat}, i < 9 → 2 ≤ i → read64 (write64 M (C.i2 j) v) (C.i2 i) = read64 M (C.i2 i) := fun hi h2 => h.rd hi hj (by omega) v
  exact ⟨(k (by decide) (by decide)).trans n.sn,
   ⟨by rw [show readZ (write64 M (C.i2 j) v) 0x10000FF8 4 = readZ M 0x10000FF8 4 from readZ_agree fun i hi => wr_out (h.ln j (by omega)) ((h.ap 3 (by decide) j hj (by omega)).not (Bw.of (h.ln 3 (by decide)) (by omega)))]; exact n.thr.gate,
    (k (i := 5) (by decide) (by decide)).trans n.thr.v0, (k (i := 6) (by decide) (by decide)).trans n.thr.v1, (k (i := 7) (by decide) (by decide)).trans n.thr.v2, n.thr.n0⟩,
   (k (by decide) (by decide)).trans n.da, n.n0, by rw [k (by decide) (by decide)]; exact n.ar⟩
theorem Rcx.I2.now (h : C.I2) (n : C.Now2 M) {j : Nat} (hj : j < 2) (v : UInt64) : C.Now2 (write64 M (C.i2 j) v) := ⟨h.now1 n.toNow1 hj v, n.first⟩

theorem Rch.of_quiet {D' R' : Nat → Prop} {code : List UInt32} {base : Nat} {k : Nat} {m m' : A64proof.A} {Q : A64proof.A → Prop} (h : Quiet D' R' code base k m m') (hD : ∀ y, Oth.D y → D' y) (hR : ∀ y, Oth.R y → R' y) (q : Q m') : Rch code base Q m := by
  refine ⟨k, ?_⟩
  induction h with
  | refl => exact .done q
  | step o n e w _ ih => exact .step (fun p hp i hi x => o p hp i hi (hD _ x)) e (fun y r => w y (hR y r)) (.inr n) (ih q)

theorem stopsB : ∀ j i, entBT[j]? = some i → isEx i = true → stB.contains j = true := by
  have h : ∀ j, j < entBT.length → (entBT[j]?.elim true fun i => !isEx i || stB.contains j) = true := by decide +kernel
  intro j i hi hx
  have := h j (List.getElem?_eq_some_iff.mp hi).1
  rw [hi] at this; simpa [hx] using this

theorem Rcx.I2.off (h : C.I2) {ρ : Vl} (nm : List (Ex × Nat)) {T : List (Ex × Nat)} (hT : T.all (fun p => decide (p.2 ≤ 8) && (Nms.ix nm p.1).isSome) = true) (hn : ∀ p ∈ nm, p.2 < 9 ∧ p.1.w ρ = C.i2 p.2) : OffE _root_.A64proof.Gcr.Oth.D ρ T := h.od.at_ nm hT hn
theorem Rcx.I2.wrt (h : C.I2) {ρ : Vl} {e : Ex} {i : Nat} (hi : i < 2) (he : e.w ρ = C.i2 i) : OffE _root_.A64proof.Gcr.Oth.R ρ [(e, 8)] := off_w he (h.un i hi) off_nil

/-! ### The five places -/

/-- At the LDAXR and at the STLXR of the count; at those of the second one, if there were others; and where the time is stored. -/
inductive Wp | lc | sc | lw | sw | tm
/-- What it has at all of them. -/
def Rcx.W2 (C : Rcx) (M : Nat → UInt8) (R0 : Nat → UInt64) (A pc : Nat) (X : (Nat → UInt64) → Prop) (m : A64proof.A) : Prop := ∃ R, Pt A C.z pc (C.mA M) R m ∧ X R ∧ R 31 = UInt64.ofNat C.sp + 64 ∧ C.Kp R0 R
def Rcx.P2 (C : Rcx) (M : Nat → UInt8) (R0 : Nat → UInt64) (l0 : List KEv) : Wp → UInt64 → A64proof.A → List KEv → Prop
  | .lc, _, m, l => C.W2 M R0 (C.A + 4 * 1409) 8 (fun R => R 10 = 0x10000EE0) m ∧ l = l0
  | .sc, v, m, l => C.W2 M R0 (C.A + 4 * 1409) 10 (fun R => R 10 = 0x10000EE0 ∧ R 11 = v + 1) m ∧ l = l0
  | .lw, _, m, l => C.W2 M R0 (C.A + 4 * 1409) 16 (fun R => R 10 = 0x10000EE8) m ∧ l = l0
  | .sw, _, m, l => C.W2 M R0 (C.A + 4 * 1409) 18 (fun R => R 10 = 0x10000EE8) m ∧ l = l0
  | .tm, _, m, l => C.W2 M R0 (C.A + 4 * 1450) 3 (fun R => R 16 = 0x1000FF00 ∧ ∃ t : UInt64, R 9 = t <<< (1 : Nat).toUInt64) m ∧ ∃ N, l = ⟨clkCall false, N⟩ :: l0
/-- **At word 1492**, with the thread table in x9: `Take.lean` begins. -/
def Rcx.Q2 (C : Rcx) (M : Nat → UInt8) (R0 : Nat → UInt64) (l0 : List KEv) (m : A64proof.A) (l : List KEv) : Prop :=
  (∃ N, l = ⟨clkCall false, N⟩ :: l0) ∧ ∃ R, Pt (C.A + 4 * 1492) C.z 0 (C.mZ M) R m ∧ R 9 = C.da + 0x13000 ∧ R 17 = C.rb ∧ R 31 = UInt64.ofNat C.sp ∧ C.Kp R0 R
/-- It has counted itself from the first STLXR on. -/
def mk2 : Option Wp → UInt64 | some .lc => 0 | some .sc => 0 | _ => 1

omit [_root_.A64proof.Gcr.Oth] in
theorem off_w' {D : Nat → Prop} {a b : UInt64} (e : a = b) (h : ∀ j : Nat, j < 8 → ¬ D (b + j.toUInt64).toNat) : Off D [(a, 8)] := by
  subst e; intro p hp i hi; rw [List.mem_singleton.mp hp] at hi ⊢; exact h i hi
/-- To the count. -/
theorem way_up (h : C.I2) (hc : C.EntC) (H1 : Pt (C.A + 4 * 1409) C.z 0 M R m) (h31 : R 31 = UInt64.ofNat C.sp + 64) (k : C.Kp R0 R) (v : UInt64) :
    RchK κ C.code C.base m l (C.P2 M R0 l .lc v) := by
  obtain ⟨n, m2, q, H2⟩ := segN (D := _root_.A64proof.Gcr.Oth.D) (K := _root_.A64proof.Gcr.Oth.R) wA wAT hc.b.lies stopsB (by decide) H1 nofun
    (h.off [(.add (.k 268457512) (.x 41), 1)] (by decide) (al1 ⟨by decide, rfl⟩ nofun)) (h.wrt (i := 1) (by decide) rfl)
  exact (Rch.of_quiet q (fun _ => id) (fun _ => id) ⟨_, H2, rfl, h31, ks2 (by decide) k⟩).kt
theorem way_b1 (h : C.I2) (hc : C.EntC) (H : Pt (C.A + 4 * 1374) C.z 0 M R m) (h31 : R 31 = UInt64.ofNat C.sp + 64) (h25 : R 25 ≠ 0) (k : C.Kp R0 R) (v : UInt64) :
    RchK κ C.code C.base m l (C.P2 M R0 l .lc v) := by
  refine (segQ eI eIT hc.i rfl rfl rfl init_ok H (al_mem (q_e (v := 0) false rfl rfl (dF h25)) nofun) off_nil).kt.bind fun m1 l1 ⟨h1, e⟩ => ?_
  subst e
  exact way_up h hc (h1.next (by omega)) h31 (ks2 (by decide) k) v

/-- **The clock**, and to where the time is stored. -/
theorem way_time (hc : C.EntC) (H1 : Pt (C.A + 4 * 1409) C.z 40 (C.mA M) R m) (h31 : R 31 = UInt64.ofNat C.sp + 64) (k : C.Kp R0 R) (v : UInt64) : RchK κ C.code C.base m l (C.P2 M R0 l .tm v) := by
  refine (RchK.clk9 (κ := κ) (l := l) (m := m) (by rw [H1.pc, on (by have := hc.c.top; omega)]; exact hc.t)).bind fun m2 l2 ⟨e1, e2⟩ => ?_
  subst e1; subst e2
  have H2 := ((H1.next (A' := C.A + 4 * 1449) (pc' := 0) (by omega)).clk (κ l.length)).next (A' := C.A + 4 * 1450) (pc' := 0) (by omega)
  refine (segQ wT wTT hc.c rfl rfl rfl init_ok H2 nofun off_nil).kt.mono fun m3 l3 ⟨H3, e⟩ => ⟨⟨_, H3, ⟨rfl, (κ l.length).ret, ?_⟩, h31, ks2 (by decide) (k.upd (by decide))⟩, m.mem, e⟩
  show (Mvmproof.upd R 9 (κ l.length).ret 9) <<< _ = _
  rw [upd_eq]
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
    (off_w (a := C.i2 3) (n := 4) rfl (fun j hj => h.od 3 (by decide) j (by omega)) (off_w (a := C.i2 5) rfl (h.od _ (by decide)) (off_w (a := C.i2 6) w1 (h.od _ (by decide)) (off_w (a := C.i2 7) w2 (h.od _ (by decide)) off_nil)))) off_nil).mono fun m1 H1 =>
    ⟨_, H1, w3, h31, ks2 (by decide) k⟩
/-- **Its own word, and the thread table again.** -/
theorem way_c3 (h : C.I2) (hc : C.EntC) (n2 : C.Now2 M) (H : Pt (C.A + 4 * 1450) C.z 27 (C.mA M) R m) (h17 : R 17 = C.rb) (h31 : R 31 = UInt64.ofNat C.sp + 64) (k : C.Kp R0 R) :
    Rch C.code C.base (fun m' => ∃ R, Pt (C.A + 4 * 1492) C.z 0 (C.mZ M) R m' ∧ R 9 = C.da + 0x13000 ∧ R 17 = C.rb ∧ R 31 = UInt64.ofNat C.sp ∧ C.Kp R0 R) m := by
  have n0 : R 31 + 18446744073709551568 = C.i2 0 := by rw [h31, UInt64.add_assoc]; rfl
  refine (segQ eCs eCsT hc.c rfl rfl rfl init_ok H nofun (off_w n0 (h.od _ (by decide)) off_nil) (h.wrt (i := 0) (by decide) n0)).trans fun m1 H1 => ?_
  have H1 := H1.of (show write64 (C.mA M) (R 31 + 18446744073709551568) 0 = C.mZ M by rw [n0]; rfl)
  have e31 : R 31 + 18446744073709551552 = UInt64.ofNat C.sp := by rw [h31, UInt64.add_assoc]; exact UInt64.add_zero _
  have n4 : C.Now2 (C.mZ M) := h.now (h.now n2 (by decide) _) (by decide) _
  have w0 : ∀ {R : Nat → UInt64}, R 16 = 0x10000DA8 → (Ex.ld (.mem 0) (.x 16) 8).w (Vl.at (C.A + 4 * 1450) C.z (C.mZ M) R) = C.da := fun {R} e => by
    show readZ (C.mZ M) (R 16) 8 = _; rw [e, readZ_8]; exact n4.da
  have w1 : ∀ {R : Nat → UInt64}, R 16 = 0x10000DA8 → (Ex.add (.ld (.mem 0) (.x 16) 8) (.k 77904)).w (Vl.at (C.A + 4 * 1450) C.z (C.mZ M) R) = C.i2 8 := fun e => congrArg (· + (77904 : UInt64)) (w0 e)
  have w2 : ∀ {R : Nat → UInt64}, R 16 = 0x10000DA8 → (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.x 16) 8) (.k 77904)) 8).w (Vl.at (C.A + 4 * 1450) C.z (C.mZ M) R) = read64 (C.mZ M) (C.i2 8) := fun {R} e => by
    show readZ (C.mZ M) (Ex.w _ _) 8 = _; rw [w1 e, readZ_8]
  refine (segQ eEs eEsT hc.c rfl rfl rfl init_ok H1 (al_mem (q_e (v := 0) false (w0 rfl) rfl (dF n2.n0)) (al_mem (q_e (v := 0) false (w2 rfl) rfl (dF n4.ar)) (al_mem (q_e (a := .x 17) (b := .k 0x10000040) (u := R 17) (v := 0x10000040) true rfl rfl (dT (h17.trans n2.first))) nofun)))
    (off_w (a := C.i2 4) rfl (h.od _ (by decide)) (off_w (a := C.i2 8) (w1 rfl) (h.od _ (by decide)) off_nil)) off_nil).mono fun m2 H2 =>
    ⟨_, H2.next (by omega), congrArg (· + (77824 : UInt64)) (w0 rfl), h17, e31, ks2 (by decide) (ks2 (by decide) k)⟩

theorem shd_word {a : UInt64} (h : a = 0x10000EE0 ∨ a = 0x10000EE8 ∨ a = 0x1000FF00) : ∀ y, Bw a y → Shd y := fun y hy => by
  unfold Bw at hy; unfold Shd
  rcases h with rfl | rfl | rfl
  · have : (0x10000EE0 : UInt64).toNat = 0x10000EE0 := rfl; omega
  · have : (0x10000EE8 : UInt64).toNat = 0x10000EE8 := rfl; omega
  · have : (0x1000FF00 : UInt64).toNat = 0x1000FF00 := rfl; omega

/-- At word 1477, the region's block in x17. -/
def Rcx.Qr (C : Rcx) (M : Nat → UInt8) (R0 : Nat → UInt64) (l0 : List KEv) (m : A64proof.A) (l : List KEv) : Prop :=
  (∃ N, l = ⟨clkCall false, N⟩ :: l0) ∧ ∃ R, Pt (C.A + 4 * 1450) C.z 27 (C.mA M) R m ∧ R 17 = C.rb ∧ R 31 = UInt64.ofNat C.sp + 64 ∧ C.Kp R0 R
/-- **The count goes up**, as often as it takes, whoever else collects; and on to where the region is known. -/
theorem way_in1 (h : C.I2) (hc : C.EntC) (n2 : C.Now1 M) : Flow _root_.A64proof.Gcr.Oth.D _root_.A64proof.Gcr.Oth.R κ C.code C.base (C.P2 M R0 l0) (C.Qr M R0 l0) mk2 := by
  have nA : C.Now1 (C.mA M) := h.now1 n2 (by decide) _
  have sn : ∀ {A : Nat} {R : Nat → UInt64}, (Ex.ld (.mem 0) (.k 268439280) 8).w (Vl.at A C.z (C.mA M) R) = 0 := (readZ_8 _ _).trans nA.sn
  intro j v m l hp
  cases j with
  | lc =>
    obtain ⟨⟨R, H, h10, h31, k⟩, e⟩ := hp; subst e
    refine .ldx (F := _root_.A64proof.Gcr.Oth.F) (t := 11) (n := 10) (o := some .sc) (hc.b.lies.ins (show entBT[8]? = some (.ldaxr 11 10) from rfl) nofun H.pc) (fun u => ?_) rfl
    obtain ⟨n, m', q, H'⟩ := segN (D := _root_.A64proof.Gcr.Oth.D) (K := _root_.A64proof.Gcr.Oth.R) wB wBT hc.b.lies stopsB (by decide) (H.wn (q := 11) (by decide) u) nofun off_nil off_nil
    exact (Rch.of_quiet q (fun _ => id) (fun _ => id) ⟨_, H', ⟨h10, congrArg (· + (1 : UInt64)) (show Mvmproof.upd R 11 u 11 = u from upd_eq ..)⟩, h31, ks2 (by decide) (k.upd (by decide))⟩).kt
  | sc =>
    obtain ⟨⟨R, H, ⟨h10, h11⟩, h31, k⟩, e⟩ := hp; subst e
    have x10 : m.rs 10 = 0x10000EE0 := (H.reg 10 (by decide)).trans h10
    have x11 : m.rz 11 = v + 1 := (H.reg 11 (by decide)).trans h11
    have K : ∀ u, C.Kp R0 (upd R 12 u) := fun u => k.upd (by decide)
    have two : ∀ {o : Option Wp}, mk2 o = 1 → ∀ N : Nat → UInt8, read64 N 0x10000EE0 = v → Cnt 0 N (mk2 o) (write64 N 0x10000EE0 (m.rz 11)) := fun e N q => by rw [e]; exact .up q x11
    have back : RchK κ C.code C.base (m.wn 12 1) l (pl (C.P2 M R0 l) (C.Qr M R0 l) (some .lc) v) :=
      (Rch.cbnz hc.b.lies (show entBT[11]? = some (.cbnzw 12 (-3)) from rfl) (by decide) (b := 8) rfl (H.wn (q := 12) (by decide) 1) (.inr (upd_eq ..))).kt.mono fun m1 l1 ⟨H1, e⟩ => ⟨⟨_, H1, h10, h31, K 1⟩, e⟩
    have on_ := Rch.cbnz hc.b.lies (show entBT[11]? = some (.cbnzw 12 (-3)) from rfl) (by decide) (b := 8) rfl (H.wn (q := 12) (by decide) 0) (.inl (upd_eq ..))
    have i := hc.b.lies.ins (show entBT[10]? = some (.stlxr 12 11 10) from rfl) nofun H.pc
    by_cases c : (v + 1).toNat < 2
    · refine .stx (F := _root_.A64proof.Gcr.Oth.F) (F' := _root_.A64proof.Gcr.Oth.F) (o := some .tm) i x10 (by decide) (shd_word (.inl rfl)) h.sh ?_ back rfl (two rfl)
      refine on_.kt.bind fun m1 l1 ⟨H1, e⟩ => ?_
      subst e
      obtain ⟨n, m', q, H'⟩ := segN (D := _root_.A64proof.Gcr.Oth.D) (K := _root_.A64proof.Gcr.Oth.R) wG wGT hc.b.lies stopsB (by decide) H1
        (al_mem (q_lt (u := (v + 1).toNat) (v := 2) (congrArg UInt64.toNat h11) rfl (dT c)) (al_mem (q_e (v := 0) true sn rfl rfl) nofun)) (off_w (a := C.i2 2) rfl (h.od _ (by decide)) off_nil) off_nil
      refine (Rch.of_quiet q (fun _ => id) (fun _ => id) (Q := Pt _ _ _ _ _) H').kt.bind fun m2 l2 ⟨H2, e⟩ => ?_
      subst e
      exact way_time hc H2 h31 (ks2 (by decide) (K 0)) v
    · refine .stx (F := _root_.A64proof.Gcr.Oth.F) (F' := _root_.A64proof.Gcr.Oth.F) (o := some .lw) i x10 (by decide) (shd_word (.inl rfl)) h.sh ?_ back rfl (two rfl)
      refine on_.kt.bind fun m1 l1 ⟨H1, e⟩ => ?_
      subst e
      obtain ⟨n, m', q, H'⟩ := segN (D := _root_.A64proof.Gcr.Oth.D) (K := _root_.A64proof.Gcr.Oth.R) wH wHT hc.b.lies stopsB (by decide) H1
        (al_mem (q_lt (u := (v + 1).toNat) (v := 2) (congrArg UInt64.toNat h11) rfl (dF c)) nofun) off_nil off_nil
      exact (Rch.of_quiet q (fun _ => id) (fun _ => id) ⟨_, H', rfl, h31, ks2 (by decide) (K 0)⟩).kt
  | lw =>
    obtain ⟨⟨R, H, h10, h31, k⟩, e⟩ := hp; subst e
    refine .ldx (F := _root_.A64proof.Gcr.Oth.F) (t := 11) (n := 10) (o := some .sw) (hc.b.lies.ins (show entBT[16]? = some (.ldaxr 11 10) from rfl) nofun H.pc) (fun u => ?_) rfl
    obtain ⟨n, m', q, H'⟩ := segN (D := _root_.A64proof.Gcr.Oth.D) (K := _root_.A64proof.Gcr.Oth.R) wI wIT hc.b.lies stopsB (by decide) (H.wn (q := 11) (by decide) u) nofun off_nil off_nil
    exact (Rch.of_quiet q (fun _ => id) (fun _ => id) ⟨_, H', h10, h31, ks2 (by decide) (k.upd (by decide))⟩).kt
  | sw =>
    obtain ⟨⟨R, H, h10, h31, k⟩, e⟩ := hp; subst e
    have x10 : m.rs 10 = 0x10000EE8 := (H.reg 10 (by decide)).trans h10
    have K : ∀ u, C.Kp R0 (upd R 12 u) := fun u => k.upd (by decide)
    refine .stx (F := _root_.A64proof.Gcr.Oth.F) (F' := _root_.A64proof.Gcr.Oth.F) (o := some .tm) (o' := some .lw) (hc.b.lies.ins (show entBT[18]? = some (.stlxr 12 11 10) from rfl) nofun H.pc) x10 (by decide) (shd_word (.inr (.inl rfl))) h.sh ?_ ?_ rfl fun N _ => .wit
    · refine (Rch.cbnz hc.b.lies (show entBT[19]? = some (.cbnzw 12 (-3)) from rfl) (by decide) (b := 16) rfl (H.wn (q := 12) (by decide) 0) (.inl (upd_eq ..))).kt.bind fun m1 l1 ⟨H1, e⟩ => ?_
      subst e
      obtain ⟨n, m', q, H'⟩ := segN (D := _root_.A64proof.Gcr.Oth.D) (K := _root_.A64proof.Gcr.Oth.R) wJ wJT hc.b.lies stopsB (by decide) H1
        (al_mem (q_e (v := 0) true sn rfl rfl) nofun) (off_w (a := C.i2 2) rfl (h.od _ (by decide)) off_nil) off_nil
      refine (Rch.of_quiet q (fun _ => id) (fun _ => id) (Q := Pt _ _ _ _ _) H').kt.bind fun m2 l2 ⟨H2, e⟩ => ?_
      subst e
      exact way_time hc H2 h31 (ks2 (by decide) (K 0)) v
    · exact (Rch.cbnz hc.b.lies (show entBT[19]? = some (.cbnzw 12 (-3)) from rfl) (by decide) (b := 16) rfl (H.wn (q := 12) (by decide) 1) (.inr (upd_eq ..))).kt.mono fun m1 l1 ⟨H1, e⟩ => ⟨⟨_, H1, h10, h31, K 1⟩, e⟩
  | tm =>
    obtain ⟨⟨R, H, ⟨h16, t, h9⟩, h31, k⟩, N, e⟩ := hp
    refine .str (F := _root_.A64proof.Gcr.Oth.F) (t := 9) (n := 16) (off := 0) (o := none) (a := 0x1000FF00) (hc.c.toRtAx.lies.ins (show entCT[3]? = some (.str 9 16 0) from rfl) nofun H.pc) (by rw [H.reg 16 (by decide), h16]; rfl) (by decide) (shd_word (.inr (.inr rfl))) h.sh ?_ fun N => .time ((H.reg 9 (by decide)).trans h9)
    have H1 : Pt (C.A + 4 * 1450) C.z 4 (C.mA M) R m.on := ⟨by show m.pc + 4 = _; rw [H.pc]; exact pc_next (A := C.A + 4 * 1450) 3, H.reg, H.mem, H.fx⟩
    exact (way_c2 h hc nA.thr H1 h31 k).kt.mono fun m5 l5 ⟨x, y⟩ => ⟨⟨N, y.trans e⟩, x⟩
/-- **And on to where the flag is taken**, if it is the first one's region. -/
theorem way_in (h : C.I2) (hc : C.EntC) (n2 : C.Now2 M) : Flow _root_.A64proof.Gcr.Oth.D _root_.A64proof.Gcr.Oth.R κ C.code C.base (C.P2 M R0 l0) (C.Q2 M R0 l0) mk2 := fun j v m l p =>
  (way_in1 h hc n2.toNow1 j v m l p).mono fun o => ⟨o, rfl, fun v m l q => by
    cases o with
    | some j => exact ⟨0, .done q⟩
    | none =>
      obtain ⟨⟨N, e⟩, R, H, c17, c31, k⟩ := q
      exact (way_c3 h hc n2 H c17 c31 k).kt.mono fun m5 l5 ⟨x, y⟩ => ⟨⟨N, y.trans e⟩, x⟩⟩
end
end
end A64proof.Gcr
