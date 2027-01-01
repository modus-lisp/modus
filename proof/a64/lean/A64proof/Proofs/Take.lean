import A64proof.Take
import A64proof.Proofs.ParkAll

/-!
# The flag is taken, and the others are waited for: from one shared word to the next

As `Proofs/Park.lean`, for the collector's side.  `Tk.F c j`: how the machine is at cut point `c`, when record `j` is the one that is looked at.
What others leave alone is the same all the way (`Tk.D`): the thread's own words and five that no one writes.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- Where the code is, TPIDR_EL0 and the vector registers, the thread table's page, the block of the first region, the CPU's block, SP; the thread's number; the registers that stay. -/
structure Tk where
  code : List UInt32
  base : Nat
  P : Nat
  z : Fx
  da : UInt64
  rb : UInt64
  cb : UInt64
  sp : UInt64
  me : Nat
  K0 : Nat → UInt64

namespace Tk
def cpu (C : Tk) : UInt64 := UInt64.ofNat (2 * C.me)
/-- What the flag gets. -/
def tok (C : Tk) : UInt64 := UInt64.ofNat (2 * C.me + 2)
def tb (C : Tk) : UInt64 := C.da + 0x13000
/-- Record `j`. -/
def rc (C : Tk) (j : Nat) : UInt64 := C.da + 0x13100 + UInt64.ofNat (128 * j)
/-- The words.  0 to 9 the thread's own: the table, the token, whether it stops the others, the loop's counter; the time of the wait; x3, x8, x1, x2 pushed (or by `park` x3, x4, x1, x2).
10 to 14, which no one writes: where the table is, the CPU's block, its number, its region, whether there are regions.  15 the flag; 16 whether the collector sleeps; 17, 18 how often it has slept and in vain.
19 to 23 are `park`'s: the frontier, the published SP, three counts.  From 24 the 16 records' states. -/
def w (C : Tk) : Nat → UInt64
  | 0 => C.sp | 1 => C.sp + 8 | 2 => C.sp + 16 | 3 => C.sp + 24 | 4 => C.sp + 18446744073709551568 | 5 => C.sp + 18446744073709551576
  | 6 => C.sp + 18446744073709551584 | 7 => C.sp + 18446744073709551592 | 8 => C.sp + 18446744073709551600 | 9 => C.sp + 18446744073709551608
  | 10 => 0x10000DA8 | 11 => 0x1000FFE8 + C.z.1 | 12 => C.cb + 16 | 13 => 0x10000F08 + C.cpu <<< (2 : Nat).toUInt64 | 14 => 0x10000FF8
  | 15 => 0x10000FC8 | 16 => C.da + 0x130C0 | 17 => C.da + 0x130D0 | 18 => C.da + 0x130D8
  | 19 => C.rb + 48 | 20 => C.rc C.me + 112 | 21 => C.da + 0x130C8 | 22 => C.da + 0x130E0 | 23 => C.da + 0x130E8
  | i => C.da + 0x13168 + UInt64.ofNat (128 * (i - 24))

structure Ok (C : Tk) : Prop where
  lies : Lies C.code C.base C.P takT
  park : Lies C.code C.base C.P parkT
  svc : ∀ j ∈ [54, 85, 404], fetch C.code C.base (C.P + 4 * j) = some wSvc
  clr : fetch C.code C.base (C.P + 4 * 355) = some wClrex
  me : C.me < 16
  ln : ∀ i, i < 40 → (C.w i).toNat + 8 ≤ 2 ^ 64
  ap : ∀ i, i < 40 → ∀ j, j < 40 → i ≠ j → Ap (C.w i) (C.w j)
  rb0 : C.rb ≠ 0

/-- What no one writes. -/
structure Fix (C : Tk) (M : Nat → UInt8) : Prop where
  tab : read64 M (C.w 10) = C.da
  tls : read64 M (C.w 11) = C.cb
  num : read64 M (C.w 12) = C.cpu
  blk : read64 M (C.w 13) = C.rb
  gate : readZ M (C.w 14) 4 ≠ 0

def D (C : Tk) (y : Nat) : Prop := ¬ ∃ i, i < 15 ∧ Bw (C.w i) y
def ws : Nat → List Nat | 348 => [0, 1] | 364 => [2, 3] | 378 => [3] | 391 => [6, 7, 8, 9] | 404 => [4, 5] | _ => []
def K (C : Tk) (c : Nat) (y : Nat) : Prop := ∀ i ∈ ws c, ¬ Bw (C.w i) y

/-- The registers that stay. -/
def krL : List Nat := [5, 6, 7, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
def Kr (C : Tk) (R : Nat → UInt64) : Prop := ∀ i ∈ krL, R i = C.K0 i

def B (C : Tk) (r : Nat → UInt64) : Prop := r 0 = C.tb ∧ r 1 = C.tok
/-- Record `j`, another's, is looked at; the counter is one ahead. -/
def L (C : Tk) (j : Nat) (R r : Nat → UInt64) : Prop := (j < 16 ∧ j ≠ C.me) ∧ C.B r ∧ r 2 = 1 ∧ r 3 = UInt64.ofNat (j + 1) ∧ R 14 = C.rc j
def Fc (C : Tk) : Nat → Nat → (Nat → UInt64) → (Nat → UInt64) → Prop
  | 348, _, R, r | 351, _, R, r => C.B r ∧ R 31 = C.sp ∧ R 14 = C.rc C.me ∧ R 11 = C.w 15 ∧ R 13 = C.tok
  | 355, _, R, r => C.B r ∧ R 31 = C.sp ∧ R 14 = C.rc C.me
  | 0, _, R, r => C.B r ∧ R 31 = C.sp ∧ R 14 = C.rc C.me ∧ R 30 = UInt64.ofNat (C.P + 4 * 357)
  | 364, j, R, r => j ≤ 16 ∧ C.B r ∧ r 2 = 1 ∧ r 3 = UInt64.ofNat j ∧ R 31 = C.sp
  | 378, j, R, r => C.L j R r ∧ R 31 = C.sp ∧ R 11 = C.w (24 + j)
  | 383, j, R, r => C.L j R r ∧ R 31 = C.sp ∧ R 11 = C.w (24 + j) ∧ R 9 = C.tb ∧ R 10 = 1
  | 385, j, R, r => C.L j R r ∧ R 31 = C.sp ∧ R 11 = C.w (24 + j) ∧ R 9 = C.tb
  | 391, j, R, r | 393, j, R, r => C.L j R r ∧ R 31 = C.w 6 ∧ R 11 = C.w (24 + j) ∧ R 9 = C.tb ∧ R 0 = C.w 17
  | 404, j, R, r => C.L j R r ∧ r 4 = 0 ∧ r 5 = 10000000 ∧ R 31 = C.w 4 ∧ R 11 = C.w (24 + j) ∧ R 0 = C.w 16 ∧ R 1 = 128 ∧ R 2 = 1 ∧ R 3 = C.w 4 ∧ R 8 = 98
  | 409, j, R, r => C.L j R r ∧ R 31 = C.w 6 ∧ R 11 = C.w (24 + j)
  | 417, j, R, r | 419, j, R, r => C.L j R r ∧ R 31 = C.w 6 ∧ R 0 = C.w 18
  | 426, j, R, r | 427, j, R, r => j = 16 ∧ C.B r ∧ r 2 = 1 ∧ r 3 = 16 ∧ R 31 = C.sp ∧ R 9 = C.tb
  | _, _, _, _ => False
/-- **The machine at cut point `c`.** -/
def F (C : Tk) (c j : Nat) (m : A64proof.A) : Prop := ∃ R, Pt C.P C.z c m.mem R m ∧ C.Kr R ∧ C.Fc c j R (fun i => read64 m.mem (C.w i))
abbrev To (C : Tk) (c j : Nat) : A64proof.A → Prop := Way C.D (C.K c) C.code C.base (C.F c j)

section
variable {C : Tk} {c c' j j' i' : Nat} {R R' : Nat → UInt64} {r r' : Nat → UInt64} {M : Nat → UInt8} {m m1 : A64proof.A}

theorem Fc.same (h : C.Fc c j R r) (e : ∀ i, i < 15 → r' i = r i) : C.Fc c j R r' := by
  unfold Fc at h ⊢
  split at h
  all_goals first
    | exact h.elim
    | (simp only [L, B, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide)] at h ⊢; exact h)

theorem Ok.nD (ok : C.Ok) {i : Nat} (h : i < 15) : ∀ j : Nat, j < 8 → ¬ C.D (C.w i + j.toUInt64).toNat := fun _ hj d => d ⟨i, h, Bw.of (ok.ln i (by omega)) hj⟩
theorem Ok.rd (ok : C.Ok) {i j : Nat} (hi : i < 40) (hj : j < 40) (hn : i ≠ j) (v : UInt64) : read64 (write64 M (C.w j) v) (C.w i) = read64 M (C.w i) := rd_apart (ok.ln j hj) (ok.ln i hi) (ok.ap i hi j hj hn)
theorem F.lay (ok : C.Ok) (h : C.F c j m) (g : Nat → UInt8) : C.F c j (m.lay C.D g) := by
  obtain ⟨R, a, b, d⟩ := h
  exact ⟨R, ⟨a.pc, a.reg, rfl, a.fx⟩, b, d.same fun i h1 => read64_lay (ok.nD h1)⟩

theorem stops : ∀ j i, takT[j]? = some i → isEx i = true → tcuts.contains j = true := by
  have h : ∀ j, j < takT.length → (takT[j]?.elim true fun i => !isEx i || tcuts.contains j) = true := by decide +kernel
  intro j i hi hx
  have := h j (List.getElem?_eq_some_iff.mp hi).1
  rw [hi] at this; simpa [hx] using this

def ks (s : Cs) : Bool := krL.all fun i => s.gs i == .x i
theorem ks_ok {s' : Cs} (h : ks s' = true) (k : C.Kr R) : C.Kr fun i => (s'.gs i).w (Vl.at C.P C.z M R) := fun i hi => by
  have e : s'.gs i = .x i := beq_iff_eq.mp (List.all_eq_true.mp h i hi)
  have l : ∀ i ∈ krL, i < 32 := by decide
  show (s'.gs i).w _ = _
  rw [e]; show (if i < 32 then R i else _) = _
  rw [ite_eq_left (l i hi)]; exact k i hi

variable {or : List Bool} {s' : Cs} {cs : List Cn} {L : List (Ex × Nat)} {i : I} {n : Nat}
/-- From a cut point: one step, then the way to the next. -/
theorem Ok.cut' (ok : C.Ok) (hg : tkG c or = (c', s', cs)) (hl : tkT c or = L) (H : Pt C.P C.z c M R m) (k : C.Kr R) (hi : takT[c]? = some i) (h1 : (Cs.step takT c Cs.init or).isSome = true) (hn : (Cs.init.touch i).length = n)
    (hk : ks s' = true) (hcs : ∀ x ∈ cs, x.holds (Vl.at C.P C.z M R)) (ho : OffE C.D (Vl.at C.P C.z M R) (L.drop n)) (hw : OffE (C.K c') (Vl.at C.P C.z M R) ((tkW c or).drop (Cs.init.touchW i).length))
    {M' : Nat → UInt8} (hM : s'.m.mm (Vl.at C.P C.z M R) = M') (hF : C.Fc c' j' (fun i => (s'.gs i).w (Vl.at C.P C.z M R)) (fun i => read64 M' (C.w i))) : insAt C.code C.base m = some i ∧ C.To c' j' (exec i m) := by
  obtain ⟨a, q, m', h2, h3⟩ := seg1 (D := C.D) (K := C.K c') hg hl ok.lies stops hi h1 hn rfl H hcs ho hw
  refine ⟨a, q, m', h2, fun g => F.lay ok ⟨_, h3.me, ks_ok hk k, ?_⟩ g⟩
  rw [h3.mem, hM]; exact hF
/-- From elsewhere: all of it is the way. -/
theorem Ok.way' (ok : C.Ok) (hg : tkG c or = (c', s', cs)) (hl : tkT c or = L) (H : Pt C.P C.z c M R m) (k : C.Kr R) (hx : (takT[c]?.elim true fun i => !isEx i) = true)
    (hk : ks s' = true) (hcs : ∀ x ∈ cs, x.holds (Vl.at C.P C.z M R)) (ho : OffE C.D (Vl.at C.P C.z M R) L) (hw : OffE (C.K c') (Vl.at C.P C.z M R) (tkW c or))
    {M' : Nat → UInt8} (hM : s'.m.mm (Vl.at C.P C.z M R) = M') (hF : C.Fc c' j' (fun i => (s'.gs i).w (Vl.at C.P C.z M R)) (fun i => read64 M' (C.w i))) : C.To c' j' m := by
  obtain ⟨q, m', h2, h3⟩ := segN (D := C.D) (K := C.K c') hg hl ok.lies stops (fun i q => by rw [q] at hx; simpa using hx) H hcs ho hw
  refine ⟨q, m', h2, fun g => F.lay ok ⟨_, h3.me, ks_ok hk k, ?_⟩ g⟩
  rw [h3.mem, hM]; exact hF
theorem offW {D' : Nat → Prop} {ρ : Vl} (h : (c, or, n) ∈ tkE) : OffE D' ρ ((tkW c or).drop n) := by
  have := List.isEmpty_iff.mp (List.all_eq_true.mp tkW_e _ h)
  dsimp only at this; rw [this]; exact off_nil
/-- The same, of the runs that write no more. -/
theorem Ok.cut (ok : C.Ok) (hg : tkG c or = (c', s', cs)) (hl : tkT c or = L) (H : Pt C.P C.z c M R m) (k : C.Kr R) (hi : takT[c]? = some i) (h1 : (Cs.step takT c Cs.init or).isSome = true) (hn : (Cs.init.touch i).length = n)
    (hk : ks s' = true) (hcs : ∀ x ∈ cs, x.holds (Vl.at C.P C.z M R)) (ho : OffE C.D (Vl.at C.P C.z M R) (L.drop n))
    {M' : Nat → UInt8} (hM : s'.m.mm (Vl.at C.P C.z M R) = M') (hF : C.Fc c' j' (fun i => (s'.gs i).w (Vl.at C.P C.z M R)) (fun i => read64 M' (C.w i))) (hw : (c, or, (Cs.init.touchW i).length) ∈ tkE := by decide) : insAt C.code C.base m = some i ∧ C.To c' j' (exec i m) :=
  ok.cut' hg hl H k hi h1 hn hk hcs ho (offW hw) hM hF
theorem Ok.way (ok : C.Ok) (hg : tkG c or = (c', s', cs)) (hl : tkT c or = L) (H : Pt C.P C.z c M R m) (k : C.Kr R) (hx : (takT[c]?.elim true fun i => !isEx i) = true)
    (hk : ks s' = true) (hcs : ∀ x ∈ cs, x.holds (Vl.at C.P C.z M R)) (ho : OffE C.D (Vl.at C.P C.z M R) L)
    {M' : Nat → UInt8} (hM : s'.m.mm (Vl.at C.P C.z M R) = M') (hF : C.Fc c' j' (fun i => (s'.gs i).w (Vl.at C.P C.z M R)) (fun i => read64 M' (C.w i))) (hw : (c, or, 0) ∈ tkE := by decide) : C.To c' j' m :=
  ok.way' hg hl H k hx hk hcs ho (offW hw) hM hF

/-- Places that are the thread's own words, and places on the way to `c`. -/
theorem Ok.o (ok : C.Ok) {ρ : Vl} {i : Nat} (h : i < 15) {e : Ex} {l : List (Ex × Nat)} (he : e.w ρ = C.w i) (hl : OffE C.D ρ l) : OffE C.D ρ ((e, 8) :: l) := off_w he (ok.nD h) hl
theorem Ok.k (ok : C.Ok) {ρ : Vl} {c i : Nat} (h : i ∈ ws c) (h2 : i < 40) {e : Ex} {l : List (Ex × Nat)} (he : e.w ρ = C.w i) (hl : OffE (C.K c) ρ l) : OffE (C.K c) ρ ((e, 8) :: l) := off_w he (fun _ hj d => d _ h (Bw.of (ok.ln _ h2) hj)) hl
/-- After stores to words other than `i`. -/
theorem Ok.kept (ok : C.Ok) {v : UInt64} (hi : i' < 40) (h : read64 M (C.w i') = v) (hj : j < 40) (hn : i' ≠ j) (u : UInt64) : read64 (write64 M (C.w j) u) (C.w i') = v := (ok.rd hi hj hn u).trans h
theorem Ok.b (ok : C.Ok) (h : C.B fun i => read64 M (C.w i)) (hj : j < 40) (h1 : 1 < j) (u : UInt64) : C.B fun i => read64 (write64 M (C.w j) u) (C.w i) :=
  ⟨ok.kept (by decide) h.1 hj (by omega) u, ok.kept (by decide) h.2 hj (by omega) u⟩
theorem wm {a v : Ex} (e : a.w (Vl.at C.P C.z M R) = C.w j) : (Ex.wr (.mem 0) a v 8).mm (Vl.at C.P C.z M R) = write64 M (C.w j) (v.w (Vl.at C.P C.z M R)) := by
  rw [Ex.mm_wr, writeN_8, e]; rfl
theorem ld {a : Ex} {v : UInt64} (e : a.w (Vl.at C.P C.z M R) = C.w j) (h : read64 M (C.w j) = v) : (Ex.ld (.mem 0) a 8).w (Vl.at C.P C.z M R) = v := by rw [Ex.w_ld, readZ_8, e]; exact h

theorem w_rec (j : Nat) : C.w (24 + j) = C.rc j + 104 := by
  rw [Nat.add_comm]
  show C.da + 0x13168 + UInt64.ofNat (128 * j) = C.da + 0x13100 + UInt64.ofNat (128 * j) + 104
  generalize UInt64.ofNat (128 * j) = X
  rw [show (0x13168 : UInt64) = 0x13100 + 104 by decide]; ac_rfl
theorem n64 : ∀ j, j < 17 → UInt64.ofNat j <<< (7 : Nat).toUInt64 = UInt64.ofNat (128 * j) ∧ UInt64.ofNat j + 1 = UInt64.ofNat (j + 1) ∧ UInt64.ofNat (2 * j) <<< (6 : Nat).toUInt64 = UInt64.ofNat (128 * j) ∧ UInt64.ofNat (2 * j) + 2 = UInt64.ofNat (2 * j + 2) ∧ (UInt64.ofNat j).toNat = j := by decide
theorem n64t : ∀ j, j < 16 → ∀ i, i < 16 → (UInt64.ofNat (j + 1) <<< (1 : Nat).toUInt64 = UInt64.ofNat (2 * i + 2) ↔ j = i) := by decide
theorem recE (j : Nat) : UInt64.ofNat (128 * j) + C.tb + 256 = C.rc j := by
  show UInt64.ofNat (128 * j) + (C.da + 0x13000) + 256 = C.da + 0x13100 + UInt64.ofNat (128 * j)
  rw [UInt64.add_comm (UInt64.ofNat _), UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat _), ← UInt64.add_assoc, UInt64.add_assoc C.da]; rfl
theorem tbk (k : UInt64) : C.tb + k = C.da + (0x13000 + k) := UInt64.add_assoc _ _ _

/-- **The way in**: x9 has the table. -/
theorem t0 (ok : C.Ok) (hf : C.Fix m.mem) (H : Pt C.P C.z 334 m.mem R m) (k : C.Kr R) (h31 : R 31 = C.sp) (h9 : R 9 = C.tb) : C.To 348 0 m := by
  have q1 : (Ex.ld (.mem 0) ((Ex.k 268500968).add (.x 41)) 8).w (Vl.at C.P C.z m.mem R) = C.cb := ld (j := 11) rfl hf.tls
  have n2 : ((Ex.ld (.mem 0) ((Ex.k 268500968).add (.x 41)) 8).add (.k 16)).w (Vl.at C.P C.z m.mem R) = C.w 12 := congrArg (· + (16 : UInt64)) q1
  have q2 := ld (j := 12) n2 hf.num
  have n0 : (Ex.x 31).w (Vl.at C.P C.z m.mem R) = C.w 0 := h31
  have n1 : ((Ex.x 31).add (.k 8)).w (Vl.at C.P C.z m.mem R) = C.w 1 := congrArg (· + (8 : UInt64)) h31
  have ar := n64 C.me (by have := ok.me; omega)
  have tk : ((Ex.ld (.mem 0) ((Ex.ld (.mem 0) ((Ex.k 268500968).add (.x 41)) 8).add (.k 16)) 8).add (.k 2)).w (Vl.at C.P C.z m.mem R) = C.tok := (congrArg (· + (2 : UInt64)) q2).trans ar.2.2.2.1
  refine ok.way' t334 t334T H k x334 rfl nofun (ok.o (i := 11) (by decide) rfl (ok.o (i := 12) (by decide) n2 (ok.o (i := 0) (by decide) n0 (ok.o (i := 1) (by decide) n1 off_nil))))
    (by rw [t334W]; exact ok.k (i := 0) (by decide) (by decide) n0 (ok.k (i := 1) (by decide) (by decide) n1 off_nil)) (M' := write64 (write64 m.mem (C.w 0) C.tb) (C.w 1) C.tok)
    (by rw [← n1, ← n0, ← tk, ← h9]; show writeN (writeN _ _ _ 8) _ _ 8 = _; rw [writeN_8, writeN_8]; rfl) ⟨⟨?_, read64_write64 _ _ _⟩, h31, ?_, rfl, tk⟩
  · exact ok.kept (by decide) (read64_write64 _ _ _) (by decide) (by decide) _
  · show Ex.w _ _ <<< _ + R 9 + 256 = _
    rw [q2, h9]; show UInt64.ofNat (2 * C.me) <<< (6 : Nat).toUInt64 + _ + _ = _; rw [ar.2.2.1]; exact recE _
/-- The flag. -/
theorem c348 (ok : C.Ok) (h : C.F 348 j m) : insAt C.code C.base m = some (.ldaxr 12 11) ∧ m.rs 11 = C.w 15 ∧ ((read64 m.mem (C.w 15) = 0 ∧ C.To 351 0 (exec (.ldaxr 12 11) m)) ∨ (read64 m.mem (C.w 15) ≠ 0 ∧ C.To 355 0 (exec (.ldaxr 12 11) m))) := by
  obtain ⟨R, H, k, b, b31, b14, b11, b13⟩ := h
  have e := ld (M := m.mem) (R := R) (a := .x 11) (j := 15) b11 rfl
  by_cases z : read64 m.mem (C.w 15) = 0
  · have q := ok.cut (j' := 0) t348f t348fT H k i348 s348f rfl rfl (Pk.q0 true e (dT z)) off_nil rfl ⟨b, b31, b14, b11, b13⟩
    exact ⟨q.1, (H.reg 11 (by decide)).trans b11, .inl ⟨z, q.2⟩⟩
  · have q := ok.cut (j' := 0) t348t t348tT H k i348 s348t rfl rfl (Pk.q0 false e (dF z)) off_nil rfl ⟨b, b31, b14⟩
    exact ⟨q.1, (H.reg 11 (by decide)).trans b11, .inr ⟨z, q.2⟩⟩
/-- After a STLXR that has not stored; after a system call that writes nothing; after `clrex`. -/
theorem failed (H : Pt C.P C.z c M R m) {q : Nat} (hq : q < 31) : Pt C.P C.z (c + 1) M (fun i => if i = q then 1 else R i) (m.stfail q) :=
  Pk.failed (C := ⟨C.code, C.base, C.P, C.z, 0, 0, 0, 0, R⟩) H hq
theorem called (H : Pt C.P C.z c M R m) {a : Ans} (ha : a.put m.mem = m.mem) : Pt C.P C.z (c + 1) M (fun i => if i = 0 then a.ret else R i) (m.sysret a) :=
  Pk.called (C := ⟨C.code, C.base, C.P, C.z, 0, 0, 0, 0, R⟩) H ha
theorem onn (H : Pt C.P C.z c M R m) : Pt C.P C.z (c + 1) M R m.on := ⟨by show m.pc + 4 = _; rw [H.pc]; exact pc_next c, H.reg, H.mem, H.fx⟩
theorem Kr.set (k : C.Kr R) {q : Nat} (hq : krL.contains q = false) (v : UInt64) : C.Kr fun i => if i = q then v else R i := fun i hi => by
  show (if i = q then v else R i) = _
  rw [ite_eq_right fun e => by subst e; rw [List.contains_iff_mem.mpr hi] at hq; cases hq]; exact k i hi

/-- It is taken, or not. -/
theorem c351 (ok : C.Ok) (h : C.F 351 j m) : insAt C.code C.base m = some (.stlxr 10 13 11) ∧ (m.rs 11 = C.w 15 ∧ m.rz 13 = C.tok) ∧ C.To 364 0 (exec (.stlxr 10 13 11) m) ∧ C.To 348 0 (m.stfail 10) := by
  obtain ⟨R, H, k, b, b31, b14, b11, b13⟩ := h
  have n2 : ((Ex.x 31).add (.k 16)).w (Vl.at C.P C.z m.mem R) = C.w 2 := congrArg (· + (16 : UInt64)) b31
  have n3 : ((Ex.x 31).add (.k 24)).w (Vl.at C.P C.z m.mem R) = C.w 3 := congrArg (· + (24 : UInt64)) b31
  have q := ok.cut' (j' := 0) t351 t351T H k i351 s351 rfl rfl nofun (ok.o (i := 2) (by decide) n2 (ok.o (i := 3) (by decide) n3 off_nil))
    (by rw [t351W]; exact ok.k (i := 2) (by decide) (by decide) n2 (ok.k (i := 3) (by decide) (by decide) n3 off_nil)) (M' := write64 (write64 (write64 m.mem (C.w 15) (R 13)) (C.w 2) 1) (C.w 3) 0)
    (by rw [← n3, ← n2, ← b11]; show writeN (writeN (writeN _ _ _ 8) _ _ 8) _ _ 8 = _; rw [writeN_8, writeN_8, writeN_8]; rfl)
    ⟨by decide, ok.b (j := 3) (ok.b (j := 2) (ok.b (j := 15) b (by decide) (by decide) _) (by decide) (by decide) _) (by decide) (by decide) _, ok.kept (by decide) (read64_write64 _ _ _) (by decide) (by decide) _, read64_write64 _ _ _, b31⟩
  exact ⟨q.1, ⟨(H.reg 11 (by decide)).trans b11, (H.reg 13 (by decide)).trans b13⟩, q.2,
    ok.way t352t t352tT (failed H (by decide)) (k.set (by decide) 1) x352 rfl (Pk.q0 (u := 1) false rfl (by decide)) off_nil rfl ⟨b, b31, b14, rfl, b13⟩⟩
/-- Someone else has it: to `park`. -/
theorem c355 (ok : C.Ok) (h : C.F 355 j m) : fetch C.code C.base m.pc.toNat = some wClrex ∧ C.To 0 0 m.on := by
  obtain ⟨R, H, k, b, b31, b14⟩ := h
  exact ⟨by rw [ok.lies.pcN (T := takT) (pc := 355) (i := hole) rfl H.pc]; exact ok.clr, ok.way t356 t356T (onn H) k x356 rfl nofun off_nil rfl ⟨b, b31, b14, (UInt64.ofNat_add _ _).symm⟩⟩
/-- And back from there. -/
theorem r357 (ok : C.Ok) (H : Pt C.P C.z 357 m.mem R m) (k : C.Kr R) (b : C.B fun i => read64 m.mem (C.w i)) (b31 : R 31 = C.sp) (b14 : R 14 = C.rc C.me) : C.To 348 0 m := by
  have n0 : (Ex.x 31).w (Vl.at C.P C.z m.mem R) = C.w 0 := b31
  have n1 : ((Ex.x 31).add (.k 8)).w (Vl.at C.P C.z m.mem R) = C.w 1 := congrArg (· + (8 : UInt64)) b31
  exact ok.way t357 t357T H k x357 rfl nofun (ok.o (i := 0) (by decide) n0 (ok.o (i := 1) (by decide) n1 off_nil)) rfl ⟨b, b31, b14, rfl, ld (j := 1) n1 b.2⟩

/-- **The head of the loop**: no record is left; it is the thread's own; it is another's. -/
theorem c364 (ok : C.Ok) (h : C.F 364 j m) : insAt C.code C.base m = some (.ldr 10 31 24) ∧ ((j = 16 ∧ C.To 426 16 (exec (.ldr 10 31 24) m)) ∨ (j < 16 ∧ j = C.me ∧ C.To 364 (j + 1) (exec (.ldr 10 31 24) m)) ∨
    ((j < 16 ∧ j ≠ C.me) ∧ C.To 378 j (exec (.ldr 10 31 24) m))) := by
  obtain ⟨R, H, k, j16, b, b2, b3, b31⟩ := h
  have ar := n64 j (by omega)
  have n0 : (Ex.x 31).w (Vl.at C.P C.z m.mem R) = C.w 0 := b31
  have n1 : ((Ex.x 31).add (.k 8)).w (Vl.at C.P C.z m.mem R) = C.w 1 := congrArg (· + (8 : UInt64)) b31
  have n3 : ((Ex.x 31).add (.k 24)).w (Vl.at C.P C.z m.mem R) = C.w 3 := congrArg (· + (24 : UInt64)) b31
  have q3 := ld (j := 3) n3 b3
  have q0 := ld (j := 0) n0 b.1
  have q1 := ld (j := 1) n1 b.2
  by_cases hj : j < 16
  · have x1 : (Cn.q (.lt (.ld (.mem 0) ((Ex.x 31).add (.k 24)) 8) (.k 16)) true).holds (Vl.at C.P C.z m.mem R) := q_lt (u := j) (v := 16) ((congrArg UInt64.toNat q3).trans ar.2.2.2.2) rfl (dT hj)
    have q4 : (((Ex.ld (.mem 0) ((Ex.x 31).add (.k 24)) 8).add (.k 1)).shl 1).w (Vl.at C.P C.z m.mem R) = UInt64.ofNat (j + 1) <<< (1 : Nat).toUInt64 := by
      show (Ex.w _ _ + 1) <<< _ = _; rw [q3, ar.2.1]
    have o3 : OffE C.D (Vl.at C.P C.z m.mem R) [(.x 31, 8), ((Ex.x 31).add (.k 24), 8), ((Ex.x 31).add (.k 8), 8)] := ok.o (i := 0) (by decide) n0 (ok.o (i := 3) (by decide) n3 (ok.o (i := 1) (by decide) n1 off_nil))
    have hM : (Ex.wr (.mem 0) ((Ex.x 31).add (.k 24)) ((Ex.ld (.mem 0) ((Ex.x 31).add (.k 24)) 8).add (.k 1)) 8).mm (Vl.at C.P C.z m.mem R) = write64 m.mem (C.w 3) (UInt64.ofNat (j + 1)) :=
      (wm (j := 3) n3).trans (congrArg (write64 m.mem (C.w 3)) ((congrArg (· + (1 : UInt64)) q3).trans ar.2.1))
    have b' : C.B fun i => read64 (write64 m.mem (C.w 3) (UInt64.ofNat (j + 1))) (C.w i) := ok.b (j := 3) b (by decide) (by decide) _
    have b2' := ok.kept (i' := 2) (j := 3) (by decide) b2 (by decide) (by decide) (UInt64.ofNat (j + 1))
    by_cases own : j = C.me
    · have q := ok.cut' (j' := j + 1) t364ft t364ftT H k i364 s364ft rfl rfl (al_mem x1 (al_mem (q_e true q4 q1 (dT ((n64t j hj C.me ok.me).mpr own))) nofun)) o3
        (by rw [t364ftW]; exact ok.k (i := 3) (by decide) (by decide) n3 off_nil) hM ⟨by omega, b', b2', read64_write64 _ _ _, b31⟩
      exact ⟨q.1, .inr (.inl ⟨hj, own, q.2⟩)⟩
    · have r14 : (((Ex.ld (.mem 0) ((Ex.x 31).add (.k 24)) 8).shl 7).add (.ld (.mem 0) (.x 31) 8)).w (Vl.at C.P C.z m.mem R) = UInt64.ofNat (128 * j) + C.tb := by
        show Ex.w _ _ <<< _ + Ex.w _ _ = _; rw [q3, q0, ar.1]
      have q := ok.cut' (j' := j) t364ff t364ffT H k i364 s364ff rfl rfl (al_mem x1 (al_mem (q_e false q4 q1 (dF fun e => own ((n64t j hj C.me ok.me).mp e))) nofun)) o3
        (by rw [t364ffW]; exact ok.k (i := 3) (by decide) (by decide) n3 off_nil) hM
        ⟨⟨⟨hj, own⟩, b', b2', read64_write64 _ _ _, (congrArg (· + (256 : UInt64)) r14).trans (recE j)⟩, b31, by rw [w_rec, ← recE, UInt64.add_assoc]; exact congrArg (· + (360 : UInt64)) r14⟩
      exact ⟨q.1, .inr (.inr ⟨⟨hj, own⟩, q.2⟩)⟩
  · obtain rfl : j = 16 := by omega
    have q := ok.cut (j' := 16) t364t t364tT H k i364 s364t rfl rfl (al_mem (q_lt (u := 16) (v := 16) (congrArg UInt64.toNat q3) rfl rfl) nofun) (ok.o (i := 0) (by decide) n0 off_nil) rfl ⟨rfl, b, b2, b3, b31, q0⟩
    exact ⟨q.1, .inl ⟨rfl, q.2⟩⟩

theorem L.same {j : Nat} (h : C.L j R r) (e : ∀ i, i < 4 → r' i = r i) (h14 : R' 14 = R 14) : C.L j R' r' := by
  simp only [L, B, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), h14] at h ⊢; exact h
theorem L.nx {j : Nat} (h : C.L j R r) (b31 : R' 31 = C.sp) : C.Fc 364 (j + 1) R' r := ⟨by have := h.1.1; omega, h.2.1, h.2.2.1, h.2.2.2.1, b31⟩
theorem q3 {e : Ex} {ρ : Vl} {u : UInt64} (t : Bool) (h : e.w ρ = u) (d : decide (u = 3) = t) : ∀ x ∈ [Cn.q (.eq e (.k 3)) t], x.holds ρ := al_mem (q_e (v := 3) t h rfl d) nofun

/-- **Does it run?** -/
theorem c378 (ok : C.Ok) (h : C.F 378 j m) : insAt C.code C.base m = some (.ldr 10 11 0) ∧ ((read64 m.mem (C.w (24 + j)) ≠ 3 ∧ C.To 364 (j + 1) (exec (.ldr 10 11 0) m)) ∨ C.To 383 j (exec (.ldr 10 11 0) m)) := by
  obtain ⟨R, H, k, b, b31, b11⟩ := h
  have e := ld (M := m.mem) (R := R) (a := .x 11) (j := 24 + j) b11 rfl
  by_cases z : read64 m.mem (C.w (24 + j)) = 3
  · have q := ok.cut (j' := j) t378f t378fT H k i378 s378f rfl rfl (q3 true e (dT z)) (ok.o (i := 0) (by decide) b31 off_nil) rfl ⟨b, b31, b11, ld (j := 0) b31 b.2.1.1, rfl⟩
    exact ⟨q.1, .inr q.2⟩
  · have q := ok.cut (j' := j + 1) t378t t378tT H k i378 s378t rfl rfl (q3 false e (dF z)) off_nil rfl (L.nx b b31)
    exact ⟨q.1, .inl ⟨z, q.2⟩⟩
/-- It says that it sleeps. -/
theorem c383 (ok : C.Ok) (h : C.F 383 j m) : insAt C.code C.base m = some (.str 10 9 192) ∧ m.rs 9 + UInt64.ofNat 192 = C.w 16 ∧ C.To 385 j (exec (.str 10 9 192) m) := by
  obtain ⟨R, H, k, b, b31, b11, b9, b10⟩ := h
  have n : ((Ex.x 9).add (.k 192)).w (Vl.at C.P C.z m.mem R) = C.w 16 := (congrArg (· + (192 : UInt64)) b9).trans (tbk _)
  have q := ok.cut (j' := j) t383 t383T H k i383 s383 rfl rfl nofun off_nil (wm (j := 16) n) ⟨b.same (fun i hi => ok.rd (by omega) (by decide) (by omega) _) rfl, b31, b11, b9⟩
  exact ⟨q.1, by rw [H.reg 9 (by decide)]; exact n, q.2⟩
/-- And looks again. -/
theorem c385 (ok : C.Ok) (h : C.F 385 j m) : insAt C.code C.base m = some (.ldr 10 11 0) ∧ ((read64 m.mem (C.w (24 + j)) ≠ 3 ∧ C.To 364 (j + 1) (exec (.ldr 10 11 0) m)) ∨ C.To 391 j (exec (.ldr 10 11 0) m)) := by
  obtain ⟨R, H, k, b, b31, b11, b9⟩ := h
  have e := ld (M := m.mem) (R := R) (a := .x 11) (j := 24 + j) b11 rfl
  by_cases z : read64 m.mem (C.w (24 + j)) = 3
  · have n : ∀ a : UInt64, ((Ex.x 31).add (.k a)).w (Vl.at C.P C.z m.mem R) = C.sp + a := fun a => congrArg (· + a) b31
    have q := ok.cut' (j' := j) t385f t385fT H k i385 s385f rfl rfl (q3 true e (dT z)) (ok.o (i := 8) (by decide) (n _) (ok.o (i := 9) (by decide) (n _) (ok.o (i := 6) (by decide) (n _) (ok.o (i := 7) (by decide) (n _) off_nil))))
      (by rw [t385fW]; exact ok.k (i := 8) (by decide) (by decide) (n _) (ok.k (i := 9) (by decide) (by decide) (n _) (ok.k (i := 6) (by decide) (by decide) (n _) (ok.k (i := 7) (by decide) (by decide) (n _) off_nil))))
      (M' := write64 (write64 (write64 (write64 m.mem (C.w 8) (R 1)) (C.w 9) (R 2)) (C.w 6) (R 3)) (C.w 7) (R 8))
      (by rw [← show _ = C.w 7 from n _, ← show _ = C.w 6 from n _, ← show _ = C.w 8 from n _, ← show _ = C.w 9 from n _]; show writeN (writeN (writeN (writeN _ _ _ 8) _ _ 8) _ _ 8) _ _ 8 = _; rw [writeN_8, writeN_8, writeN_8, writeN_8]; rfl)
      ⟨b.same (fun i hi => (ok.rd (j := 7) (by omega) (by decide) (by omega) _).trans ((ok.rd (j := 6) (by omega) (by decide) (by omega) _).trans ((ok.rd (j := 9) (by omega) (by decide) (by omega) _).trans (ok.rd (j := 8) (by omega) (by decide) (by omega) _)))) rfl,
        n _, b11, b9, (congrArg (· + (208 : UInt64)) b9).trans (tbk _)⟩
    exact ⟨q.1, .inr q.2⟩
  · have q := ok.cut (j' := j + 1) t385t t385tT H k i385 s385t rfl rfl (q3 false e (dF z)) off_nil rfl (L.nx b b31)
    exact ⟨q.1, .inl ⟨z, q.2⟩⟩
theorem c391 (ok : C.Ok) (h : C.F 391 j m) : insAt C.code C.base m = some (.ldaxr 1 0) ∧ C.To 393 j (exec (.ldaxr 1 0) m) := by
  obtain ⟨R, H, k, b, b31, b11, b9, b0⟩ := h
  exact ok.cut t391 t391T H k i391 s391 rfl rfl nofun off_nil rfl ⟨b, b31, b11, b9, b0⟩
theorem s4 : C.w 6 + 18446744073709551600 = C.w 4 := UInt64.add_assoc _ _ _
theorem s5 : C.w 6 + 18446744073709551608 = C.w 5 := UInt64.add_assoc _ _ _
/-- One more sleep. -/
theorem c393 (ok : C.Ok) (h : C.F 393 j m) : insAt C.code C.base m = some (.stlxr 3 1 0) ∧ m.rs 0 = C.w 17 ∧ C.To 404 j (exec (.stlxr 3 1 0) m) ∧ C.To 391 j (m.stfail 3) := by
  obtain ⟨R, H, k, b, b31, b11, b9, b0⟩ := h
  have n4 : ((Ex.x 31).add (.k 18446744073709551600)).w (Vl.at C.P C.z m.mem R) = C.w 4 := (congrArg (· + (18446744073709551600 : UInt64)) b31).trans s4
  have n5 : ((Ex.x 31).add (.k 18446744073709551608)).w (Vl.at C.P C.z m.mem R) = C.w 5 := (congrArg (· + (18446744073709551608 : UInt64)) b31).trans s5
  have q := ok.cut' (j' := j) t393 t393T H k i393 s393 rfl rfl nofun (ok.o (i := 4) (by decide) n4 (ok.o (i := 5) (by decide) n5 off_nil))
    (by rw [t393W]; exact ok.k (i := 4) (by decide) (by decide) n4 (ok.k (i := 5) (by decide) (by decide) n5 off_nil)) (M' := write64 (write64 (write64 m.mem (C.w 17) (R 1)) (C.w 4) 0) (C.w 5) 10000000)
    (by rw [← n4, ← n5, ← b0]; show writeN (writeN (writeN _ _ _ 8) _ _ 8) _ _ 8 = _; rw [writeN_8, writeN_8, writeN_8]; rfl)
    ⟨b.same (fun i hi => (ok.rd (j := 5) (by omega) (by decide) (by omega) _).trans ((ok.rd (j := 4) (by omega) (by decide) (by omega) _).trans (ok.rd (j := 17) (by omega) (by decide) (by omega) _))) rfl,
      ok.kept (by decide) (read64_write64 _ _ _) (by decide) (by decide) _, read64_write64 _ _ _, n4, b11, (congrArg (· + (192 : UInt64)) b9).trans (tbk _), rfl, rfl, n4, rfl⟩
  exact ⟨q.1, (H.reg 0 (by decide)).trans b0, q.2, ok.way t394t t394tT (failed H (by decide)) (k.set (by decide) 1) x394 rfl (Pk.q0 (u := 1) false rfl (by decide)) off_nil rfl ⟨b, b31, b11, b9, b0⟩⟩
theorem s8 : C.w 6 + 32 = C.sp := (UInt64.add_assoc _ _ _).trans (UInt64.add_zero _)
theorem s9 : C.w 4 + 48 = C.sp := (UInt64.add_assoc _ _ _).trans (UInt64.add_zero _)
theorem s6 : C.w 4 + 16 = C.w 6 := UInt64.add_assoc _ _ _
theorem s7 (k : UInt64) : C.w 6 + k = C.sp + (18446744073709551584 + k) := UInt64.add_assoc _ _ _
/-- What pops x3, x8, x1, x2 reads. -/
theorem Ok.pops (ok : C.Ok) {ρ : Vl} {e0 e1 e2 e3 : Ex} (h0 : e0.w ρ = C.w 6) (h1 : e1.w ρ = C.w 7) (h2 : e2.w ρ = C.w 8) (h3 : e3.w ρ = C.w 9) : OffE C.D ρ [(e0, 8), (e1, 8), (e2, 8), (e3, 8)] :=
  ok.o (i := 6) (by decide) h0 (ok.o (i := 7) (by decide) h1 (ok.o (i := 8) (by decide) h2 (ok.o (i := 9) (by decide) h3 off_nil)))
/-- Back from the sleep: the time was up, or not. -/
theorem c404 (ok : C.Ok) (h : C.F 404 j m) {a : Ans} (ha : a.put m.mem = m.mem) : C.To 378 j (m.sysret a) ∨ C.To 409 j (m.sysret a) := by
  obtain ⟨R, H, k, b, -, -, b31, b11, -⟩ := h
  have k' : C.Kr _ := k.set (q := 0) (by decide) a.ret
  have n : ∀ u : UInt64, R 31 + u = C.sp + (18446744073709551568 + u) := fun u => (congrArg (· + u) b31).trans (UInt64.add_assoc _ _ _)
  by_cases z : a.ret + 110 = 0
  · exact .inr (ok.way t405f t405fT (called H ha) k' x405 rfl (Pk.q0 true rfl (dT z)) off_nil rfl ⟨b.same (fun _ _ => rfl) rfl, n _, b11⟩)
  · exact .inl (ok.way t405t t405tT (called H ha) k' x405 rfl (Pk.q0 false rfl (dF z)) (ok.pops (n _) (n _) (n _) (n _)) rfl
      ⟨b.same (fun _ _ => rfl) rfl, (congrArg (· + (48 : UInt64)) b31).trans s9, (congrArg (· + (104 : UInt64)) b.2.2.2.2).trans (w_rec j).symm⟩)
/-- Whether a wake was lost. -/
theorem c409 (ok : C.Ok) (hf : C.Fix m.mem) (h : C.F 409 j m) : insAt C.code C.base m = some (.ldr 10 11 0) ∧ (C.To 378 j (exec (.ldr 10 11 0) m) ∨ C.To 417 j (exec (.ldr 10 11 0) m)) := by
  obtain ⟨R, H, k, b, b31, b11⟩ := h
  have e := ld (M := m.mem) (R := R) (a := .x 11) (j := 24 + j) b11 rfl
  have n : ∀ u : UInt64, R 31 + u = C.sp + (18446744073709551584 + u) := fun u => (congrArg (· + u) b31).trans (UInt64.add_assoc _ _ _)
  by_cases z : read64 m.mem (C.w (24 + j)) = 3
  · have q := ok.cut (j' := j) t409t t409tT H k i409 s409t rfl rfl (q3 true e (dT z)) (ok.pops b31 (n _) (n _) (n _)) rfl
      ⟨b.same (fun _ _ => rfl) rfl, (congrArg (· + (32 : UInt64)) b31).trans s8, (congrArg (· + (104 : UInt64)) b.2.2.2.2).trans (w_rec j).symm⟩
    exact ⟨q.1, .inl q.2⟩
  · have q := ok.cut (j' := j) t409f t409fT H k i409 s409f rfl rfl (q3 false e (dF z)) (ok.o (i := 10) (by decide) rfl off_nil) rfl ⟨b, b31, congrArg (· + (78040 : UInt64)) (ld (j := 10) rfl hf.tab)⟩
    exact ⟨q.1, .inr q.2⟩
theorem c417 (ok : C.Ok) (h : C.F 417 j m) : insAt C.code C.base m = some (.ldaxr 1 0) ∧ C.To 419 j (exec (.ldaxr 1 0) m) := by
  obtain ⟨R, H, k, b, b31, b0⟩ := h
  exact ok.cut t417 t417T H k i417 s417 rfl rfl nofun off_nil rfl ⟨b, b31, b0⟩
theorem c419 (ok : C.Ok) (h : C.F 419 j m) : insAt C.code C.base m = some (.stlxr 3 1 0) ∧ m.rs 0 = C.w 18 ∧ C.To 378 j (exec (.stlxr 3 1 0) m) ∧ C.To 417 j (m.stfail 3) := by
  obtain ⟨R, H, k, b, b31, b0⟩ := h
  have n : ∀ u : UInt64, R 31 + u = C.sp + (18446744073709551584 + u) := fun u => (congrArg (· + u) b31).trans (UInt64.add_assoc _ _ _)
  have dj : ∀ {i : Nat}, i < 15 → ∀ {e : Ex}, e.w (Vl.at C.P C.z m.mem R) = C.w i → (Cn.dj e 8 (.x 0) 8).holds (Vl.at C.P C.z m.mem R) := fun h1 _ h4 =>
    c_dj (congrArg UInt64.toNat h4) (congrArg UInt64.toNat b0) (ok.ln _ (by omega)) (ok.ln 18 (by decide)) (ok.ap _ (by omega) 18 (by decide) (by omega))
  have q := ok.cut (j' := j) t419 t419T H k i419 s419 rfl rfl (al_mem (dj (i := 6) (by decide) b31) (al_mem (dj (i := 7) (by decide) (n _)) (al_mem (dj (i := 8) (by decide) (n _)) (al_mem (dj (i := 9) (by decide) (n _)) nofun))))
    (ok.pops b31 (n _) (n _) (n _)) (wm (j := 18) b0) ⟨b.same (fun i hi => ok.rd (by omega) (by decide) (by omega) _) rfl, (congrArg (· + (32 : UInt64)) b31).trans s8, (congrArg (· + (104 : UInt64)) b.2.2.2.2).trans (w_rec j).symm⟩
  exact ⟨q.1, (H.reg 0 (by decide)).trans b0, q.2, ok.way t420t t420tT (failed H (by decide)) (k.set (by decide) 1) x420 rfl (Pk.q0 (u := 1) false rfl (by decide)) off_nil rfl ⟨b.same (fun _ _ => rfl) rfl, b31, b0⟩⟩
/-- **None runs**: it does not sleep any more. -/
theorem c426 (ok : C.Ok) (h : C.F 426 j m) : insAt C.code C.base m = some (.str 31 9 192) ∧ m.rs 9 + UInt64.ofNat 192 = C.w 16 ∧ C.To 427 16 (exec (.str 31 9 192) m) := by
  obtain ⟨R, H, k, rfl, b, b2, b3, b31, b9⟩ := h
  have n : ((Ex.x 9).add (.k 192)).w (Vl.at C.P C.z m.mem R) = C.w 16 := (congrArg (· + (192 : UInt64)) b9).trans (tbk _)
  have q := ok.cut (j' := 16) t426 t426T H k i426 s426 rfl rfl nofun off_nil (wm (j := 16) n) ⟨rfl, ok.b (j := 16) b (by decide) (by decide) _, ok.kept (by decide) b2 (by decide) (by decide) _, ok.kept (by decide) b3 (by decide) (by decide) _, b31, b9⟩
  exact ⟨q.1, by rw [H.reg 9 (by decide)]; exact n, q.2⟩
end
end Tk
end A64proof.Gcr
